import SoftShelteringPoissonRain.Local.Config

/-! # Conflict transport on the initial domain and its restrictions -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Local
open Window

variable {S : Scene}

variable {w v : Pose → ℝ} {E C : ℝ} {D A : Set Pose}

def mass (S : Scene) (w : Pose → ℝ) := ∫ p, w p ∂S.window.μ

def transport (S : Scene) (w : Pose → ℝ) (x : Pose) :=
  ∫ p in ban S x, w p ∂S.window.μ

theorem mass_nn (S : Scene) (hw : Envelope w) : 0 ≤ mass S w :=
  integral_nonneg fun p => hw.nonneg p

theorem ae_domain (S : Scene) : ∀ᵐ p ∂S.window.μ, p ∈ S.F := ae_restrict_mem S.borel

theorem Envelope.const (h : 0 ≤ C) : Envelope (fun _ => C) :=
  ⟨measurable_const,C,fun _ => ⟨h,le_rfl⟩⟩

theorem Envelope.add (hw : Envelope w) (hv : Envelope v) :
    Envelope (fun p => w p + v p) := by
  obtain ⟨B,hb⟩ := hw.2
  obtain ⟨C,hc⟩ := hv.2
  exact ⟨hw.1.add hv.1,B+C,fun p =>
    ⟨add_nonneg (hb p).1 (hc p).1,add_le_add (hb p).2 (hc p).2⟩⟩

theorem Envelope.smul (h : 0 ≤ C) (hw : Envelope w) : Envelope (fun p => C * w p) := by
  obtain ⟨B,hb⟩ := hw.2
  exact ⟨measurable_const.mul hw.1, C*B,fun p => ⟨mul_nonneg h (hb p).1,
    mul_le_mul_of_nonneg_left (hb p).2 h⟩⟩

theorem Envelope.mul (hw : Envelope w) (hv : Envelope v) : Envelope (fun p => w p * v p) := by
  obtain ⟨B,hb⟩ := hw.2
  obtain ⟨C,hc⟩ := hv.2
  exact ⟨hw.1.mul hv.1,B*C,fun p =>
    ⟨mul_nonneg (hb p).1 (hc p).1,mul_le_mul (hb p).2 (hc p).2 (hc p).1
      ((hb p).1.trans (hb p).2)⟩⟩

theorem Envelope.indicator (hw : Envelope w) (hD : MeasurableSet D) :
    Envelope (D.indicator w) := by
  obtain ⟨B,hb⟩ := hw.2
  refine ⟨hw.1.indicator hD,B,fun p => ?_⟩
  by_cases hp : p ∈ D
  · rw [indicator_of_mem hp]; exact hb p
  · rw [indicator_of_notMem hp]; exact ⟨le_rfl,(hb p).1.trans (hb p).2⟩

theorem Envelope.restrict_le (hw : Envelope w) (S : Scene) {D A : Set Pose} (he : D ⊆ A) :
    (∫ p in D, w p ∂S.window.μ) ≤ ∫ p in A, w p ∂S.window.μ :=
  integral_mono_measure (Measure.restrict_mono he le_rfl)
    (Filter.Eventually.of_forall hw.nonneg) (hw.integrable S).integrableOn

theorem Envelope.le_mass (hw : Envelope w) (S : Scene) (D : Set Pose) :
    (∫ p in D, w p ∂S.window.μ) ≤ mass S w :=
  setIntegral_le_integral (hw.integrable S) (Filter.Eventually.of_forall hw.nonneg)

theorem degree_env (S : Scene) (Y) : Envelope (degree S Y) :=
  ⟨degree_meas S Y,total S,fun p => ⟨degree_nn S Y p,degree_total S Y p⟩⟩

theorem transport_env (S : Scene) (hw : Envelope w) : Envelope (transport S w) := by
  have he (x) : transport S w x = ∫ p, (ban S x).indicator w p ∂S.window.μ :=
    (integral_indicator (ban_meas S x)).symm
  refine ⟨?_,mass S w,fun p => ⟨integral_nonneg hw.nonneg,hw.le_mass S _⟩⟩
  have hm : Measurable (fun z : Pose × Pose => (ban S z.1).indicator w z.2) :=
    Measurable.ite (hit_comp S (u := Prod.snd) (v := Prod.fst) measurable_snd measurable_fst) (hw.1.comp measurable_snd)
      measurable_const
  rw [show transport S w = _ from funext he]
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem double_hit (S : Scene) {A B : Set Pose} (hw : Envelope w) :
    (∫ x in A, ∫ p in B ∩ ban S x, w p ∂S.window.μ ∂S.window.μ) =
    ∫ p in B, S.window.μ.real (A ∩ ban S p) * w p ∂S.window.μ := by
  let F (x p : Pose) := if S.collide p x then w p else 0
  have hm : Measurable (Function.uncurry F) := Measurable.ite
    (hit_comp S (u := Prod.snd) (v := Prod.fst) measurable_snd measurable_fst) (hw.1.comp measurable_snd) measurable_const
  have hi : Integrable (Function.uncurry F)
      ((S.window.μ.restrict A).prod (S.window.μ.restrict B)) := by
    obtain ⟨C,hb⟩ := hw.2
    apply int_abs hm (C := C)
    intro z
    dsimp only [Function.uncurry,F]
    split
    · exact (abs_of_nonneg (hb _).1).trans_le (hb _).2
    · rw [abs_zero]; exact (hb z.2).1.trans (hb _).2
  have h₁ (x) : (∫ p in B ∩ ban S x, w p ∂S.window.μ) =
      ∫ p in B, F x p ∂S.window.μ := by
    rw [inter_comm,← Measure.restrict_restrict (ban_meas S x),← integral_indicator (ban_meas S x)]
    rfl
  have h₂ (p) : (∫ x in A, F x p ∂S.window.μ) =
      S.window.μ.real (A ∩ ban S p) * w p := by
    have he : (fun x => F x p) = (ban S p).indicator (fun _ => w p) := by
      funext x
      have h : S.collide p x ↔ S.collide x p := ⟨sym S,sym S⟩
      by_cases hh : S.collide p x <;> simp [F,indicator,ban,hh,← h]
    rw [he,integral_indicator_const _ (ban_meas S p),measureReal_restrict_apply (ban_meas S p),
      inter_comm,smul_eq_mul]
  simp_rw [h₁,← h₂]
  exact integral_integral_swap hi

theorem transport_mass (hE : Ceiling S E) (hw : Envelope w) :
    mass S (transport S w) ≤ E * mass S w := by
  have he : mass S (transport S w) =
      ∫ p, S.window.μ.real (ban S p) * w p ∂S.window.μ := by
    simpa only [mass,transport,univ_inter,Measure.restrict_univ] using
      double_hit S (A := univ) (B := univ) hw
  have hm : Envelope (fun p => S.window.μ.real (ban S p)) :=
    ⟨Midpoint.excluded_meas S.window, total S,fun p => ⟨measureReal_nonneg,
      measureReal_mono (subset_univ _)⟩⟩
  rw [he,mass,← integral_const_mul]
  exact integral_mono_ae ((hm.mul hw).integrable S) ((hw.integrable S).const_mul E)
    ((ae_domain S).mono fun p hp => mul_le_mul_of_nonneg_right (hE.2 _ hp) (hw.nonneg p))

/-- Intersections of two conflict neighborhoods within the remaining domain. -/
def common (S : Scene) (Y : State) (x p : Pose) :=
  S.window.μ.real (removed S Y x ∩ ban S p)

theorem common_eq (S : Scene) (Y x p) :
    common S Y x p = degree S Y p - degree S (insert x Y) p := by
  have he : removed S (insert x Y) p = removed S Y p \ ban S x := by
    rw [removed,removed,free_add]
    ext; simp [and_left_comm,and_comm]
  rw [common,degree,degree,he]
  have hi : removed S Y x ∩ ban S p = removed S Y p ∩ ban S x := by
    rw [removed,removed,inter_assoc,inter_assoc,inter_comm (ban S x)]
  rw [hi]
  exact eq_sub_of_add_eq' (measureReal_sdiff_add_inter (ban_meas S x))

theorem common_sym (S : Scene) (Y x p) : common S Y x p = common S Y p x := by
  rw [common,common,removed,removed,inter_assoc,inter_assoc,inter_comm (ban S x)]

theorem common_env (S : Scene) (Y x) : Envelope (common S Y x) := by
  refine ⟨?_,total S,fun p => ⟨measureReal_nonneg,measureReal_mono (subset_univ _)⟩⟩
  rw [show common S Y x = _ from funext (common_eq S Y x)]
  exact (degree_meas S Y).sub (degree_meas S (insert x Y))

theorem common_integral (S : Scene) (Y x) :
    mass S (common S Y x) = ∫ q in removed S Y x, S.window.μ.real (ban S q) ∂S.window.μ := by
  simpa only [mass,common,univ_inter,Measure.restrict_univ,setIntegral_const,smul_eq_mul,mul_one] using
    double_hit S (A := univ) (B := removed S Y x) (Envelope.const zero_le_one)

theorem common_mass (hE : Ceiling S E) (Y) {x} (hx : x ∈ S.F) :
    mass S (common S Y x) ≤ E^2 := by
  rw [common_integral]
  have h := setIntegral_mono_on (μ := S.window.μ) (s := removed S Y x)
    (f := fun q => S.window.μ.real (ban S q))
    (Midpoint.bounded_integrable (Midpoint.excluded_meas S.window)
      (Midpoint.excluded_bounds S.window)) (integrable_const E)
    (removed_meas S Y x) (fun q hq => hE.2 q hq.1.1)
  rw [setIntegral_const,smul_eq_mul] at h
  exact h.trans ((mul_le_mul_of_nonneg_right (degree_le S hE Y hx) hE.1.le).trans_eq (sq E).symm)

end RsaFormal.ForceFront.Local
