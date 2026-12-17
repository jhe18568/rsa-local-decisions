import SoftShelteringPoissonRain.Front.Rightmost
import SoftShelteringPoissonRain.Front.Slices

noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical

namespace RsaFormal.ForceFront

namespace Window

variable {P : Type*} [MeasurableSpace P] {W : Window P}

abbrev Family (W : Window P) := ℝ → W.Query → ℝ

def sample (g : Mark P) (M : W.Family) (b : W.Query) (q : Drop P) :=
  if b q.1 = W.T then g q * M (W.right q.1) (b.cut q) else 0

def flux (g : Mark P) (M : W.Family) (b : W.Query) (p : P) :=
  ∫ t, sample g M b (p,t) ∂W.time

/-- This diagonal measurability suffices for a measurable gain of a
family. The response constructed from the rain has it. -/
def Testable (M : W.Family) :=
  ∀ b : W.Query, Measurable (fun q : Drop P => M (W.right q.1) (b.cut q))

theorem Testable.sample_meas {M : W.Family} (h : Testable M) (g : Mark P) (b : W.Query) :
    Measurable (sample g M b) :=
  Measurable.ite (measurableSet_eq_fun (b.meas.comp measurable_fst) measurable_const)
    (g.meas.mul (h b)) measurable_const

theorem Testable.flux_meas {M : W.Family} (h : Testable M) (g : Mark P) (b : W.Query) :
    Measurable (flux g M b) :=
  (h.sample_meas g b).stronglyMeasurable.integral_prod_right'.measurable

theorem E_pos (x y : ℝ) (b : W.Query) : 0 < E x y b := Real.exp_pos _

variable [Inhabited P]

theorem testable_response (g : Mark P) : Testable (W := W) (response g) :=
  fun b => response_meas g (x := fun q : Drop P => W.right q.1) (W.mr.comp measurable_fst)
    (b := b.cut) b.cut_meas

theorem sample_bounds (g : Mark P) (b : W.Query) (q : Drop P) :
    sample g (response g) b q ∈ Icc (0 : ℝ) 1 := by
  unfold sample
  split
  · have h := response_bounds g (W.right q.1) (b.cut q)
    exact ⟨mul_nonneg (g.bounds q).1 h.1,
      (mul_le_of_le_one_left h.1 (g.bounds q).2).trans h.2⟩
  · exact ⟨le_rfl,zero_le_one⟩

theorem flux_bounds (g : Mark P) (b : W.Query) (p : P) :
    flux g (response g) b p ∈ Icc 0 W.T := by
  have hn := fun t => (sample_bounds g b (p,t)).1
  refine ⟨integral_nonneg hn,?_⟩
  have h : 0 ≤ flux g (response g) b p := integral_nonneg hn
  rw [← Real.norm_of_nonneg h, ← one_mul W.T, ← W.time_mass]
  exact norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun t =>
    (Real.norm_of_nonneg (hn t)).trans_le (sample_bounds g b _).2)

private def piece (g : Mark P) (x y : ℝ) (b : W.Query) (q : Drop P) :=
  if W.right q.1 ∈ Ico x y then E (W.right q.1) y b * sample g (response g) b q else 0

private theorem piece_bounds (g : Mark P) (x y : ℝ) (b : W.Query) (q : Drop P) :
    piece g x y b q ∈ Icc (0 : ℝ) 1 := by
  unfold piece
  split
  · rename_i h
    have m := sample_bounds g b q
    exact ⟨mul_nonneg (E_pos _ _ b).le m.1,
      (mul_le_of_le_one_left m.1 (E_le_one h.2.le b)).trans m.2⟩
  · exact ⟨le_rfl,zero_le_one⟩

private theorem piece_integrable (g : Mark P) (x y : ℝ) (b : W.Query) :
    Integrable (piece g x y b) W.spacetime := by
  have hm : Measurable (piece g x y b) :=
    Measurable.ite (measurableSet_Ico.preimage (W.mr.comp measurable_fst))
      (((E_meas y b).comp (W.mr.comp measurable_fst)).mul
        ((testable_response g).sample_meas g b)) measurable_const
  exact (integrable_const 1).mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun q =>
    (Real.norm_of_nonneg (piece_bounds g x y b q).1).trans_le (piece_bounds g x y b q).2)

theorem real_mecke (g : Mark P) {x y : ℝ} (h : x ≤ y) (b : W.Query)
    (h0 : ∀ u, W.μ (W.right ⁻¹' {u}) = 0) :
    response g y b = E x y b * response g x b + ∫ q, piece g x y b q ∂W.spacetime := by
  have hp : 0 ≤ᵐ[W.spacetime] piece g x y b :=
    Filter.Eventually.of_forall fun q => (piece_bounds g x y b q).1
  have ha := mul_nonneg (E_pos x y b).le (response_bounds g x b).1
  have hb := integral_nonneg_of_ae hp
  apply (ENNReal.ofReal_eq_ofReal_iff (response_bounds g y b).1 (add_nonneg ha hb)).mp
  rw [ENNReal.ofReal_add ha hb, ofReal_integral_eq_lintegral_ofReal (piece_integrable g x y b) hp,
    ENNReal.ofReal_mul (E_pos x y b).le, ofReal_response, ofReal_response, spatial_mecke g h b h0]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [W.ae_time] with q hq
  simp only [piece,sample,eligible,mem_ofPred_eq,hq,true_and,mem_Ico]
  by_cases hx : x ≤ W.right q.1 <;> by_cases hy : W.right q.1 < y <;>
    by_cases ht : b q.1 = W.T <;>
    simp [hx,hy,ht, ENNReal.ofReal_mul (E_pos _ _ b).le,
      ENNReal.ofReal_mul (g.bounds q).1, ofReal_response]

end Window

namespace Scene
open Window

variable (S : Scene)

def loss (x : ℝ) (b : S.window.Query) := S.slice S.lo x b

def gain (g : Mark Pose) (M : S.window.Family) (x : ℝ) (b : S.window.Query) :=
  S.slice S.hi x (flux g M b)

/-- Expanded gain at an individual slice. No integral is taken over the
time of a retained mark a second time. -/
theorem gain_eq (g : Mark Pose) (M : S.window.Family) (x : ℝ) (b : S.window.Query) :
    S.gain g M x b =
      ∫ z, let p := atEdge S.hi x z
           if p ∈ S.F ∧ b p = S.T then
             ∫ t in Ioo 0 S.T, g (p,t) * M x (b.cut (p,t))
           else 0 ∂transverse := by
  unfold gain slice
  apply integral_congr_ae
  filter_upwards with z
  have e : S.window.right (atEdge S.hi x z) = x := edge_at _ _ _
  by_cases hp : atEdge S.hi x z ∈ S.F <;> by_cases ht : b (atEdge S.hi x z) = S.window.T <;>
    simp [hp, indicator, flux, sample, ht, e, show S.T = S.window.T from rfl, time]

theorem loss_meas (b : S.window.Query) : Measurable fun x => S.loss x b :=
  S.slice_meas S.lo_continuous.measurable b.meas

theorem gain_meas (g : Mark Pose) {M : S.window.Family} (hm : Testable M) (b : S.window.Query) :
    Measurable fun x => S.gain g M x b :=
  S.slice_meas S.hi_continuous.measurable (hm.flux_meas g b)

/-- Common bound for both front rates. -/
def bound := S.T * S.width

theorem bound_nonneg : 0 ≤ S.bound := mul_nonneg S.pos.le S.width_nonneg

theorem loss_bounds (x : ℝ) (b : S.window.Query) : S.loss x b ∈ Icc 0 S.bound := by
  have h : 0 ≤ S.loss x b := integral_nonneg fun _ => indicator_nonneg (fun p _ => (b.bounds p).1) _
  refine ⟨h,?_⟩
  rw [← abs_of_nonneg h]
  exact S.slice_bound _ _ S.pos.le fun p => (abs_of_nonneg (b.bounds p).1).trans_le (b.bounds p).2

theorem gain_bounds (g : Mark Pose) (x : ℝ) (b : S.window.Query) :
    S.gain g (response g) x b ∈ Icc 0 S.bound := by
  have h : 0 ≤ S.gain g (response g) x b :=
    integral_nonneg fun _ => indicator_nonneg (fun p _ => (flux_bounds g b p).1) _
  refine ⟨h,?_⟩
  rw [← abs_of_nonneg h]
  exact S.slice_bound _ _ S.pos.le fun p =>
    (abs_of_nonneg (flux_bounds g b p).1).trans_le (flux_bounds g b p).2

theorem loss_integral {x y : ℝ} (h : x ≤ y) (b : S.window.Query) :
    charge y b - charge x b = ∫ r in x..y, S.loss r b := by
  rw [charge_diff h, intervalIntegral.integral_of_le h, ← integral_Ico_eq_integral_Ioc]
  refine Eq.trans ?_ (S.slice_set S.lo_continuous.measurable b.integrable
    (measurableSet_Ico (a := x) (b := y)))
  apply integral_congr_ae
  filter_upwards with p
  by_cases h' : S.window.left p ∈ Ico x y
  · rw [ite_eq_left h',ite_eq_left (show edge S.lo p ∈ Ico x y from h')]
  · rw [ite_eq_right h',ite_eq_right (show edge S.lo p ∉ Ico x y from h')]

theorem survival {x y : ℝ} (h : x ≤ y) (b : S.window.Query) :
    E x y b = Real.exp (-(∫ r in x..y, S.loss r b)) := by
  rw [← S.loss_integral h b, neg_sub, E]


theorem spatial_integral (g : Mark Pose) {x y : ℝ} (h : x ≤ y) (b : S.window.Query) :
    response g y b = E x y b * response g x b +
      ∫ r in x..y, E r y b * S.gain g (response g) r b := by
  have hi := piece_integrable g x y b
  rw [real_mecke g h b S.right_null]
  congr 1
  rw [spacetime,integral_prod _ hi, S.slice_integral S.hi_continuous.measurable hi.integral_prod_left,
    intervalIntegral.integral_of_le h, ← integral_Ico_eq_integral_Ioc,
    ← integral_indicator measurableSet_Ico]
  apply integral_congr_ae
  filter_upwards with r
  by_cases hr : r ∈ Ico x y
  · rw [indicator_of_mem hr, gain, slice, slice, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    have er : S.window.right (atEdge S.hi r z) = r := edge_at _ _ _
    by_cases hz : atEdge S.hi r z ∈ S.F
    · simp only [indicator_of_mem hz, piece, er, hr, ↓reduceIte, integral_const_mul,flux]
    · simp [hz,indicator]
  · rw [indicator_of_notMem hr, slice]
    apply integral_eq_zero_of_ae
    filter_upwards with z
    have er : S.window.right (atEdge S.hi r z) = r := edge_at _ _ _
    simp [indicator,piece,er,hr]

end Scene
end RsaFormal.ForceFront
