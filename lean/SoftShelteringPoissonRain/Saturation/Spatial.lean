import SoftShelteringPoissonRain.Saturation.Rings

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Saturation
open Local Midpoint Window Late

open SoftSheltering Filter
open RsaFormal.ForceFront.Late.Frame
variable {S U : Scene} {F : Late.Frame} {Ω : Set Pose} {t : ℝ}

variable {s h : ℝ} {j : Index} {l : Cells} {B : Set Pose} {f : Test}

def errorAt (S : Scene) (F : Late.Frame) (t s : ℝ) (r : ℕ) :=
  spatial (F.C s) (F.C F.d - 1) r (F.v (shapeE S.K)) t

/-- Compare a *fixed* finite crop to a growing family of empty-start
ordinary systems before taking any terminal limit. -/
theorem local_comparison (hf : F.Fits S.K) (hΩ : MeasurableSet Ω) (hb : Turns Ω)
    (ht : 0 < t) (hB : B ⊆ S.F) (hw : B ⊆ disk F Ω j s)
    (hu : UnitTest f) (hr : LocalOn Ω B f) (hl : Mesh h 0 t l) (r : ℕ) :
    Qf (site S hf hΩ hb ht j (reach F s r)) l f - errorAt S F t s r ≤ now S Ω t f := by
  let L := fun k => site S hf hΩ hb ht j (reach F s k)
  have hs (k) : (L k).F ⊆ Ω := fun _ hp => hp.1
  have hc := prefix_limit (L := L) hΩ hb (fun _ => rfl) hs (fun _ => rfl)
    (sites_exhaust hf j s) hB hu hr
  apply ge_of_tendsto hc
  filter_upwards [eventually_ge_atTop r] with k hk
  have hf' : F.Fits (L k).K := hf
  let G := grid (L k) hf'
  let R := band F (L k) j s
  let A := band F (L k) j (reach F s r)
  have hr' : B ⊆ G.patch R := by
    refine Subset.trans ?_ (patch_band hf' j s).symm.subset
    exact fun _ hp => ⟨⟨(hw hp).1,(hw hp).2.trans (reach_ge hf s k)⟩,(hw hp).2⟩
  have hA : G.ball R r ⊆ A := band_ball hf' j s r
  have hE := shape_ceiling (L k)
  have hx := (G.local_cut hA (le_min (sq_nonneg _) hE.1.le) (grid_mass hf' hE)
    (band_card hf' j s) (degree hf') hu (hr.root (hs k) hr') hl).2.2.1
  have he : G.crop A = L r := subsite hf hΩ hb ht j (reach_mono hf s hk)
  exact (congrArg (fun V => Qf V l f - errorAt S F t s r) he.symm).trans_le hx

theorem site_card (hf : F.Fits S.K) (hΩ : MeasurableSet Ω) (hb : Turns Ω)
    (ht : 0 < t) (j : Index) (s : ℝ) :
    Fintype.card (F.Label (site S hf hΩ hb ht j s)) ≤ F.C s := by
  let U := site S hf hΩ hb ht j s
  rw [← Finset.card_univ]
  refine count hf.step j ?_
  intro i _
  obtain ⟨p,hp,he⟩ := (F.finite_keys U).mem_toFinset.mp i.property
  rw [← he]
  exact hp.2

theorem site_defect (hf : F.Fits S.K) (hΩ : MeasurableSet Ω) (hb : Turns Ω)
    (ht : 0 < t) (j : Index) (s : ℝ) {b : ℕ} (hpos : 0 < b) :
    1 - Midpoint.Z (site S hf hΩ hb ht j s).window (dyadic b (shapeE S.K)⁻¹ t) ≤
      3 * F.C s / (8 * (b:ℝ)^2) := by
  let U := site S hf hΩ hb ht j s
  have hE := shape_ceiling U
  have hz := (grid U hf).dyadic_defect hE (inv_pos.mpr hE.1)
    (mul_inv_cancel₀ hE.1.ne').le hpos
  exact (hz.2.1.trans hz.2.2).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (site_card hf hΩ hb ht j s)) (by norm_num))
    (by positivity))

namespace Zone
variable (Z : Zone S)

theorem interval (he : Z.Encloses Ω) (hf : F.Fits S.K)
    (hΩ : MeasurableSet Ω) (hb : Turns Ω) (ht : 0 < t)
    (hw : Z.W ⊆ disk F Ω j s) (hl : Mesh h 0 t l) (r : ℕ) :
    Z.bounds Ω t (site S hf hΩ hb ht j (reach F s r)) l (errorAt S F t s r) :=
  Z.assemble hΩ he ht.le (fun _ hu hr =>
    local_comparison hf hΩ hb ht Z.W_sub hw hu hr hl r)

end Zone
end RsaFormal.ForceFront.Saturation
