import SoftShelteringPoissonRain.Front.Sweep

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront
open Window

namespace Window
variable {P : Type*} [MeasurableSpace P] {W : Window P}

theorem Query.block_congr (a : Record P) {b c : W.Query} {p : P} (h : b p = c p) :
    b.block a p = c.block a p := by
  apply eq_of_forall_le_iff
  intro t
  rw [le_block,le_block,h]

theorem charge_congr (x : ℝ) {b c : W.Query} (h : b.val =ᵐ[W.μ] c.val) :
    charge x b = charge x c := by
  apply integral_congr_ae
  filter_upwards [h] with p hp
  rw [hp]

theorem response_congr [Inhabited P] (g : Mark P) (x : ℝ) {b c : W.Query}
    (h : b.val =ᵐ[W.μ] c.val) : response g x b = response g x c := by
  have hd : ∀ᵐ q ∂W.spacetime, q ∈ {q : Drop P | b q.1 = c q.1} :=
    Measure.quasiMeasurePreserving_fst.ae h
  have ha := process_inside W.spacetime
    (measurableSet_eq_fun (b.meas.comp measurable_fst) (c.meas.comp measurable_fst)) hd
  rw [response,response,response_tables,response_tables]
  congr 1
  apply lintegral_congr_ae
  rw [tables_eq]
  filter_upwards [Measure.ae_smul_measure ha _] with a he
  have m : admissible x b a ↔ admissible x c a := by
    refine and_congr_right fun _ => forall_congr' fun i => ?_
    have hi : b (a.2 i).1 = c (a.2 i).1 := he i
    simp [eligible,hi]
  have he' : (b.block a).val =ᵐ[W.μ] (c.block a).val :=
    h.mono fun _ hp => Query.block_congr a hp
  simp only [weight,m,charge_congr x he']

def closedQuery (W : Window P) : W.Query :=
  ⟨fun _ => 0,measurable_const,fun _ => ⟨le_rfl,W.pos.le⟩⟩

theorem closed_response [Inhabited P] (g : Mark P) (x : ℝ) :
    response g x W.closedQuery = 1 := by
  have he (a : Record P) : score g x W.closedQuery
      (accepted W.C (active x W.closedQuery) a) = 1 := by
    have hw : winners W.C (active x W.closedQuery) a.2 = ∅ := by
      ext i
      rw [wins _ _ _ i]
      simp [active,closedQuery]
    rw [accepted,hw]
    simp [score,inside,subrow,marks]
    exact Finset.prod_eq_one fun i _ => Fin.elim0 i
  simp [response,responseN,he]

end Window
namespace Scene
variable (S : Scene)

/-- Changing the representative affects at most a null set of slices. -/
theorem slice_congr {s : ℝ → ℝ} (hs : Measurable s) {f g : Pose → ℝ}
    (h : f =ᵐ[S.window.μ] g) :
    (fun r => S.slice s r f) =ᵐ[volume] fun r => S.slice s r g := by
  have hh : S.F.indicator f =ᵐ[SoftSheltering.poseMeasure] S.F.indicator g := by
    have he : ∀ᵐ p ∂SoftSheltering.poseMeasure, p ∈ S.F → f p = g p :=
      (ae_restrict_iff' S.borel).mp h
    filter_upwards [he] with p hp
    by_cases hm : p ∈ S.F <;> simp [indicator,hm,hp]
  filter_upwards [Measure.ae_ae_of_ae_prod ((coords_preserving hs).quasiMeasurePreserving.ae hh)]
    with r hr
  exact integral_congr_ae hr

theorem rates_congr (g : Mark Pose) {b c : S.window.Query} (h : b.val =ᵐ[S.window.μ] c.val) :
    ∀ᵐ r : ℝ, S.loss r b = S.loss r c ∧
      S.gain g (response g) r b = S.gain g (response g) r c := by
  refine (S.slice_congr S.lo_continuous.measurable h).and
    (S.slice_congr S.hi_continuous.measurable ?_)
  filter_upwards [h] with p he
  apply integral_congr_ae
  filter_upwards with t
  have ht : (b.cut (p,t)).val =ᵐ[S.window.μ] (c.cut (p,t)).val := by
    filter_upwards [h] with q hq
    simp [Query.cut,hq]
  simp only [sample,he,response_congr g _ ht]

/-- The Borel representative T on the single left support slice, zero elsewhere. -/
def sliceQuery (r : ℝ) : S.window.Query where
  val p := if S.window.left p = r then S.T else 0
  meas := Measurable.ite (measurableSet_eq_fun S.window.ml measurable_const)
    measurable_const measurable_const
  bounds p := by
    split
    · exact ⟨S.pos.le,le_rfl⟩
    · exact ⟨le_rfl,S.pos.le⟩

theorem sliceQuery_response (g : Mark Pose) (r x : ℝ) : response g x (S.sliceQuery r) = 1 := by
  rw [← closed_response (W := S.window) g x]
  apply response_congr
  have he : ∀ᵐ p ∂S.window.μ, S.window.left p ≠ r := by
    rw [ae_iff]
    simp only [not_not]
    exact S.left_null r
  filter_upwards [he] with p hp
  simp [sliceQuery,hp,closedQuery]

theorem sliceQuery_loss (r : ℝ) : S.loss r (S.sliceQuery r) = S.loss r S.window.full := by
  apply integral_congr_ae
  filter_upwards with z
  have he : S.window.left (atEdge S.lo r z) = r := edge_at _ _ _
  simp [indicator, sliceQuery,he,full,show S.window.T = S.T from rfl]

theorem strict_edges (p : Pose) : S.window.left p < S.window.right p := by
  obtain ⟨z,hz⟩ := S.solid.image (SoftSheltering.poseMotion p).apply
  exact S.overlap (not_disjoint_iff.mpr ⟨z,hz,hz⟩)

theorem sliceQuery_gain (g : Mark Pose) (M : S.window.Family) (r : ℝ) :
    S.gain g M r (S.sliceQuery r) = 0 := by
  rw [S.gain_eq]
  apply integral_eq_zero_of_ae
  filter_upwards with z
  have he : S.window.right (atEdge S.hi r z) = r := edge_at _ _ _
  have hn := ((S.strict_edges _).trans_eq he).ne
  simp [sliceQuery,hn,S.pos.ne]

theorem loss_total :
    (∫ r, S.loss r S.window.full) = S.window.μ.real univ * S.T := by
  have h := S.slice_integral S.lo_continuous.measurable S.window.full.integrable
  change (∫ p : Pose, S.T ∂S.window.μ) = (∫ r, S.loss r S.window.full) at h
  rw [integral_const,smul_eq_mul] at h
  exact h.symm

/-- The null exceptional set cannot be chosen before the query, even for
one fixed mark function, on any window of positive pose measure. -/
theorem no_common_exception (g : Mark Pose) (h : 0 < S.window.μ.real univ) :
    ¬ (∀ᵐ x : ℝ, ∀ b : S.window.Query, HasDerivAt (fun r => response g r b)
      (-S.loss x b * response g x b + S.gain g (response g) x b) x) := by
  intro hall
  have he : (fun r => S.loss r S.window.full) =ᵐ[volume] 0 := by
    filter_upwards [hall] with r hr
    have hd := hr (S.sliceQuery r)
    simp only [S.sliceQuery_response,S.sliceQuery_loss,S.sliceQuery_gain,mul_one,add_zero] at hd
    exact neg_eq_zero.mp (hd.unique (hasDerivAt_const r (1 : ℝ)))
  exact (mul_pos h S.pos).ne' (S.loss_total.symm.trans (integral_eq_zero_of_ae he))

/-- A strict time comparison alone admits a conflicting earlier proposal.
Full-clock screening rejects it even if the retained arrival is later. -/
theorem later_blocker {p q : Pose} (hh : S.collide p q) {t u : ℝ}
    (ht : 0 < t) (htu : t < u) (hu : u < S.T) :
    t < S.window.full.cut (q,u) p ∧ S.window.full.cut (q,u) p ≠ S.window.T := by
  have he : S.window.C.hit p q := hh
  change t < (if S.window.C.hit p q then min S.T (max 0 u) else S.T) ∧
    (if S.window.C.hit p q then min S.T (max 0 u) else S.T) ≠ S.T
  simp [he,max_eq_right (ht.trans htu).le,min_eq_right hu.le,htu,hu.ne]

end Scene
end RsaFormal.ForceFront
