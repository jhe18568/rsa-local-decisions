import SoftShelteringPoissonRain.Late.Unit
import SoftShelteringPoissonRain.Late.Crop

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Late
open Window Midpoint

open Local Targets

/-- A readout depends only on the poses in B, on configurations legal in
the original domain. It can be arbitrary on incompatible configurations. -/
def Rooted (S : Scene) (B : Set Pose) (f : Test) :=
  ∀ Y Z, Legal S Y → Legal S Z → (∀ p ∈ B, p ∈ Y ↔ p ∈ Z) → f Y = f Z

variable {S : Scene} {ι : Type} {f : Test}

theorem absence (S : Scene) (a : Rain) (p : Pose) (D : Set (Drop Pose)) :
    p ∉ out (accepted S.window.C D a) ↔
      ∀ i ∈ winners S.window.C D a.2, (a.2 i).1 ≠ p := by
  rw [out_mem,not_exists,accepted]
  exact subrow_all _ _ (fun q : Drop Pose => q.1 ≠ p)

theorem legal_accepted {a : Rain} (hs : inside (S.F ×ˢ Ioo 0 S.T) a)
    (ht : Function.Injective (Prod.snd ∘ a.2)) (D : Set (Drop Pose)) :
    Legal S (out (accepted S.window.C D a)) :=
  out_legal ((split_greedy S.window.C D ht (winners S.window.C D a.2)).mpr rfl).1
    (fun i => (accepted_inside S.window.C hs D i).1)

namespace Tiling
variable (G : Tiling S ι) {R A : Finset ι} {r D J b : ℕ} {v h E t₀ : ℝ} {l : Cells}

theorem agree {a : Rain} (ha : a ∉ G.disagreement R A) :
    ∀ p ∈ G.patch R, p ∈ out (S.rsa a) ↔ p ∈ out (G.replay A a) := by
  intro p hp
  rw [← not_iff_not,Scene.rsa,replay,absence,absence]
  have he (j) (hj : (a.2 j).1 = p) : takes S (G.patch A) a false j ↔ takes S (G.patch A) a true j :=
    by_contra fun hn => ha ⟨j,(differs_iff _ _ _ _).mpr hn,hj.symm ▸ hp⟩
  exact ⟨fun h j hj hp' => h j ((he j hp').mpr hj) hp',
    fun h j hj hp' => h j ((he j hp').mp hj) hp'⟩

theorem coupling (A : Finset ι) (hf : UnitTest f) (hr : Rooted S (G.patch R) f) :
    |P (G.crop A) f - P S f| ≤ (law S).real (G.disagreement R A) := by
  have hm : Measurable (fun a => f (out a)) :=
    Measurable.comp (g := fun a => f (cfg a)) hf.1 poses_meas
  have hi : Integrable (fun a => f (out (G.replay A a))) (law S) :=
    bounded_integrable (hm.comp (G.replay_meas A)) fun _ => hf.2 _
  have hj := P_int S hf.regular
  have hd := G.disagreement_meas R A
  have he : (law S).real (G.disagreement R A) =
      ∫ a, (G.disagreement R A).indicator (fun _ => (1:ℝ)) a ∂law S := by
    rw [integral_indicator_const _ hd,smul_eq_mul,mul_one]
  rw [G.crop_expect A hf.1 (fun Y => (hf.2 Y).1),P,← integral_sub hi hj,he]
  refine abs_integral_le_integral_abs.trans (integral_mono_ae (hi.sub hj).abs
    ((integrable_const _).indicator hd) ?_)
  filter_upwards [S.raw_support,S.distinct_arrivals] with a hs ht
  by_cases ha : a ∈ G.disagreement R A
  · rw [indicator_of_mem ha]
    exact abs_sub_le_iff.mpr
      ⟨(sub_le_self _ (hf.2 _).1).trans (hf.2 _).2,(sub_le_self _ (hf.2 _).1).trans (hf.2 _).2⟩
  · have eq := hr (out (S.rsa a)) (out (G.replay A a))
      (legal_accepted hs ht _) (legal_accepted hs ht _) (G.agree ha)
    simp [ha,indicator,eq]

variable [Fintype ι]

theorem local_cut (hA : G.ball R r ⊆ A) (hv : 0 ≤ v)
    (hc : ∀ i, S.window.μ.real (G.cell i) ≤ v) (hJ : R.card ≤ J)
    (hd : ∀ i, (G.neighbors i).card ≤ D) (hf : UnitTest f) (hr : Rooted S (G.patch R) f)
    (hl : Mesh h 0 S.T l) :
    0 < Z (G.crop A).window l ∧ Z (G.crop A).window l ≤ 1 ∧
    Qf (G.crop A) l f - spatial J D r v S.T ≤ P S f ∧
    P S f ≤ 1 - Qf (G.crop A) l (fun Y => 1-f Y) + spatial J D r v S.T ∧
    |approx (G.crop A) l f - P S f| ≤ 1 - Z (G.crop A).window l + spatial J D r v S.T := by
  have hs := (G.coupling A hf hr).trans (G.propagation hA hv hc hJ hd)
  obtain ⟨hl₁,hl₂,hl₃⟩ := hf.test_gap (G.crop A) hl
  have hz := normalized (G.crop A).window hl MeasurableSet.univ
  exact ⟨hz.1,hz.2.1,by linarith only [hl₁,(abs_sub_le_iff.mp hs).1],
    by linarith only [hl₂,(abs_sub_le_iff.mp hs).2],
    (abs_sub_le _ (P (G.crop A) f) _).trans (add_le_add hl₃ hs)⟩


theorem late_midpoint (R : Finset ι) (r : ℕ) (hv : 0 ≤ v)
    (hc : ∀ i, S.window.μ.real (G.cell i) ≤ v) (hJ : R.card ≤ J)
    (hd : ∀ i, (G.neighbors i).card ≤ D) (hf : UnitTest f) (hr : Rooted S (G.patch R) f)
    (hE : Ceiling S E) (ht : 0 < t₀) (he : E*t₀ ≤ 1) (hb : 0 < b) :
    |approx (G.crop (G.ball R r)) (dyadic b t₀ S.T) f - P S f| ≤
      3 * (G.ball R r).card / (8 * (b:ℝ)^2) + spatial J D r v S.T := by
  have hm := (dyadic_mesh ht S.pos hb).2.1
  have hs := G.local_cut (Finset.Subset.refl (G.ball R r)) hv hc hJ hd hf hr hm
  have hz := (G.trimmed (G.ball R r)).dyadic_defect (G.crop_ceiling _ hE) ht he hb
  have hh := hz.2.1.trans hz.2.2
  rw [Fintype.card_coe] at hh
  exact hs.2.2.2.2.trans (add_le_add hh le_rfl)

end Tiling
end RsaFormal.ForceFront.Late
