import SoftShelteringPoissonRain.Late.Propagation

/-! # The kept-input coupling has exactly the ordinary cropped RSA law -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Late
open Window Midpoint

open Local Targets

section Restrict
variable {D : Set (Drop Pose)} (μ : Measure (Drop Pose)) [IsFiniteMeasure μ]

theorem tables_cut (hD : MeasurableSet D) :
    tables (μ.restrict D) = (tables μ).restrict {a | inside D a} := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [← lintegral_indicator (inside_meas D hD),tables_integral _ hf,
    tables_integral _ (hf.indicator (inside_meas D hD))]
  congr 1
  funext n
  let B := univ.pi (fun _ : Fin n => D)
  have hB : MeasurableSet B := MeasurableSet.univ_pi fun _ => hD
  have he : iidArray (μ.restrict D) n = (iidArray μ n).restrict B :=
    (Measure.restrict_pi_pi _ _).symm
  rw [he,← lintegral_indicator hB]
  congr 1
  apply lintegral_congr
  intro x
  have hx : x ∈ B ↔ inside D ⟨n,x⟩ := by simp [B,inside,mem_pi]
  simp [indicator,hx]

/-- Thinning the shared input by D and running the original decision rule
there has exactly the accepted-table law for the restricted intensity. -/
theorem cut_law (C : Collision Pose) (hD : MeasurableSet D)
    (ht : ∀ u, μ (Prod.snd ⁻¹' {u}) = 0) {f : Rain → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ a, f (accepted C D a) ∂process μ) =
      ∫⁻ a, f (accepted C univ a) ∂process (μ.restrict D) := by
  have ht' (t) : μ.restrict D (Prod.snd ⁻¹' {t}) = 0 :=
    le_bot_iff.mp ((Measure.restrict_le_self _).trans_eq (ht t))
  rw [density C D _ hD ht hf,density C univ _ MeasurableSet.univ ht' hf,tables_cut μ hD,
    ← lintegral_indicator (inside_meas D hD)]
  apply lintegral_congr
  intro a
  have he : (μ.restrict D).real (hole C univ a) = μ.real (hole C D a) := by
    rw [measureReal_def,Measure.restrict_apply' hD]
    have e : hole C univ a ∩ D = hole C D a := by ext; simp [hole,and_comm]
    rw [e]; rfl
  by_cases ha : inside D a <;> simp [indicator,ha,he,show inside univ a from fun _ => trivial]

end Restrict

namespace Tiling
variable {S : Scene} {ι : Type} (G : Tiling S ι)
variable {R A : Finset ι} {E : ℝ}

def crop (A : Finset ι) : Scene :=
  { S with F := G.patch A, borel := G.patch_meas A, bounded := S.bounded.subset (G.patch_sub A) }

/-- The cropped partition keeps exactly the selected whole cells. -/
def trimmed (A : Finset ι) : Tiling (G.crop A) A where
  cell i := G.cell i.val
  borel _ := G.borel _
  sub i _ hp := (G.mem_patch hp).mpr i.property
  cover p hp := by
    obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp (show p ∈ G.patch A from hp)
    exact ⟨⟨i,hi⟩,h⟩
  separate := fun h h' => Subtype.ext (G.separate h h')
  clique _ := G.clique _

theorem crop_pose (A : Finset ι) : (G.crop A).window.μ = S.window.μ.restrict (G.patch A) :=
  (Measure.restrict_restrict_of_subset (G.patch_sub A)).symm

private theorem prod_cut {μ μ' : Measure Pose} [IsFiniteMeasure μ] (ν : Measure ℝ)
    [IsFiniteMeasure ν] {U : Set Pose} (h : μ' = μ.restrict U) :
    μ'.prod ν = (μ.prod ν).restrict (Prod.fst ⁻¹' U) := by
  rw [h,Measure.restrict_prod_eq_prod_univ]
  have he : U ×ˢ (univ : Set ℝ) = Prod.fst ⁻¹' U := by ext; simp
  rw [he]

private theorem cut_windows (W W' : Window Pose) {U : Set Pose}
    (hm : W'.μ = W.μ.restrict U) (ht : W'.T = W.T) :
    W'.spacetime = W.spacetime.restrict (Prod.fst ⁻¹' U) := by
  have he : W'.time = W.time := by unfold time; rw [ht]
  unfold spacetime
  rw [he]
  exact prod_cut _ hm

theorem crop_space (A : Finset ι) :
    (G.crop A).window.spacetime = S.window.spacetime.restrict (Prod.fst ⁻¹' G.patch A) := by
  exact cut_windows S.window (G.crop A).window (G.crop_pose A) rfl

theorem crop_ceiling (A : Finset ι) (hE : Ceiling S E) : Ceiling (G.crop A) E := by
  refine ⟨hE.1,fun p hp => ?_⟩
  change (G.crop A).window.μ.real (ban S p) ≤ E
  rw [G.crop_pose,measureReal_restrict_apply (ban_meas S _)]
  exact (measureReal_mono inter_subset_left).trans (hE.2 p (G.patch_sub A hp))

def replay (A : Finset ι) (a : Rain) := accepted S.window.C (Prod.fst ⁻¹' G.patch A) a

theorem replay_meas (A : Finset ι) : Measurable (G.replay A) :=
  measurable_accepted _ _ ((G.patch_meas A).preimage measurable_fst)

theorem crop_expect (A : Finset ι) {f : Test} (hf : Reads f) (hn : ∀ Y, 0 ≤ f Y) :
    P (G.crop A) f = ∫ a, f (out (G.replay A a)) ∂law S := by
  have hm : Measurable (fun a => f (out a)) :=
    Measurable.comp (g := fun a => f (cfg a)) hf poses_meas
  rw [P,integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => hn _)
    (P_meas _ hf).aestronglyMeasurable,integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ => hn _) (hm.comp (G.replay_meas A)).aestronglyMeasurable,
    G.crop_space]
  exact congrArg ENNReal.toReal (cut_law _ S.window.C ((G.patch_meas A).preimage measurable_fst)
    S.window.no_time_atoms hm.ennreal_ofReal).symm

end Tiling
end RsaFormal.ForceFront.Late
