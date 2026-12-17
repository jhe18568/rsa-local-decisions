import SoftShelteringPoissonRain.Late.Remaining

/-! # The local bound only needs observations on legal configurations -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Late
open Window Midpoint

open Local Targets
namespace Tiling
variable {S : Scene} {ι : Type} [Fintype ι] (G : Tiling S ι)
variable {i j : ι} {n r D : ℕ} {R A : Finset ι} {v : ℝ}

omit [Fintype ι] in
theorem crop_legal {Y : State} (hy : Legal (G.crop A) Y) : Legal S Y :=
  ⟨fun p hp => G.patch_sub _ (hy.1 p hp),hy.2⟩

theorem local_cut_on {J : ℕ} (hA : G.ball R r ⊆ A) (hv : 0 ≤ v)
    (hc : ∀ i, S.window.μ.real (G.cell i) ≤ v) (hJ : R.card ≤ J)
    (hd : ∀ i, (G.neighbors i).card ≤ D) {f : Test}
    (hf : Measurable (fun a : {a : CloudP // Legal S (cfg a)} => f (cfg a.val)))
    (hb : ∀ Y, Legal S Y → f Y ∈ Icc (0:ℝ) 1) (hr : Rooted S (G.patch R) f)
    {h : ℝ} {l : Cells} (hl : Mesh h 0 S.T l) :
    0 < Z (G.crop A).window l ∧ Z (G.crop A).window l ≤ 1 ∧
    Qf (G.crop A) l f - spatial J D r v S.T ≤ P S f ∧
    P S f ≤ 1 - Qf (G.crop A) l (fun Y => 1-f Y) + spatial J D r v S.T ∧
    |approx (G.crop A) l f - P S f| ≤ 1 - Z (G.crop A).window l + spatial J D r v S.T := by
  let g : Test := fun Y => if Legal S Y then f Y else 0
  have he (Y) (hy : Legal S Y) : g Y = f Y := ite_eq_left hy
  have hg : UnitTest g := by
    constructor
    · have hm := hf.dite (g := fun _ => (0 : ℝ)) measurable_const (Local.legal_meas S)
      unfold Reads
      convert hm using 1
      funext a
      unfold g
      exact dite_eq_ite.symm
    · intro Y
      by_cases hy : Legal S Y
      · exact (he Y hy).symm ▸ hb Y hy
      · simp [g,hy]
  have hs : Rooted S (G.patch R) g := by
    intro Y Z hy hz ha
    rw [he _ hy,he _ hz,hr _ _ hy hz ha]
  have h := G.local_cut hA hv hc hJ hd hg hs hl
  have hq (Y) (hy : Legal (G.crop A) Y) : g Y = f Y := he _ (G.crop_legal hy)
  have hq' (Y) (hy : Legal (G.crop A) Y) : 1-g Y = 1-f Y := by rw [hq Y hy]
  unfold approx at h ⊢
  rwa [P_congr he,Qf_congr _ hq,Qf_congr _ hq'] at h

end Tiling
end RsaFormal.ForceFront.Late
