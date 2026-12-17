import SoftShelteringPoissonRain.Fluctuation.Counts.Near

/-! # Explicit single and union query radii for every pair of subcells -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

open Grid

namespace Counts

variable {S : Scene} {d t η : ℝ} {T : ℝ≥0∞} {m : ℕ} (P : Division S (poses 0 d))

theorem in_disk (hd : 0 < d) (z : Point) : poses z d ⊆ around z d := by
  intro p hp
  have hx : dist p.2 z ≤ d/2 := by
    obtain ⟨_,⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := hp
    rw [Prod.dist_eq,max_le_iff,Real.dist_eq,Real.dist_eq,abs_le,abs_le]
    constructor <;> constructor <;> linarith
  have hs : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  exact (diagonal_length hx).trans (by nlinarith)

theorem cell_setup (hd : 0 < d) (hr : enclosing S (d/2)) {z C}
    (hm : MeasurableSet C) (hs : C ⊆ poses z d) : Setup S plane C z d d :=
  ⟨plane_meas,plane_turns,hm,hs.trans (poses_sub _ _),hs.trans (in_disk hd z),
    (one_setup hr 0).reach,hd.le,hd.le⟩

theorem dual_setup (hd : 0 < d) (hr : enclosing S (d/2)) {z C D}
    (hc : Setup S plane C 0 d d) (he : Setup S plane D z d d) :
    Setup S plane (C ∪ D) 0 (d+euclid z 0) d :=
  ⟨plane_meas,plane_turns,hc.target.union he.target,union_subset hc.subset he.subset,
    union_subset (hc.encloses.trans (around_mono (le_add_of_nonneg_right (euclid_nn _ _))))
      (fun p hp => (euclid_tri p.2 z _).trans (add_le_add (he.encloses hp) le_rfl)),
    (one_setup hr 0).reach,add_nonneg hd.le (euclid_nn _ _),hd.le⟩

def readPrices (T : ℝ≥0∞) (n : ℕ) (i : Site) (a b : P.ι) : Quotes :=
  let z := centre 0 d i
  let D := (P.moved z).cell b
  ⟨voidBand S plane (P.cell a) T 0 d d n,voidBand S plane D T z d d n,
    voidBand S plane (P.cell a ∪ D) T 0 (d+euclid z 0) d n⟩

theorem price_valid (hd : 0 < d) (hr : enclosing S (d/2)) (T m) (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ i ∈ block m, ∀ a b : P.ι,
      (readPrices P T n i a b).valid S T (P.cell a) ((P.moved (centre 0 d i)).cell b) η := by
  rw [eventually_all_finset]
  intro i _
  rw [eventually_all]
  intro a
  rw [eventually_all]
  intro b
  have h₁ := cell_setup hd hr (P.meas a) (P.sub a)
  let Q := P.moved (centre 0 d i)
  have h₂ := cell_setup hd hr (Q.meas b) (Q.sub b)
  have h₃ := dual_setup hd hr h₁ h₂
  filter_upwards [(void_limit h₁ T).eventually (ge_mem_nhds hη),
    (void_limit h₂ T).eventually (ge_mem_nhds hη),
    (void_limit h₃ T).eventually (ge_mem_nhds hη)] with n ha hb hc
  exact ⟨void_valid h₁ T _,void_valid h₂ T _,void_valid h₃ T _,ha,hb,hc⟩

end Counts

end RsaFormal.ForceFront.Fluctuation
