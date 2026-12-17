import SoftShelteringPoissonRain.Fluctuation.Lattice.Covariance

/-! # Finite-age and all-age bounds for any two root-supported pose targets -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

namespace Grid

variable {S : Scene} {z y : Point} {d t : ℝ} {j : ℕ} {C H : Set Pose} {T : ℝ≥0∞}

def radius (d : ℝ) (j : ℕ) := (4*(j:ℝ)+1)*d

theorem radius_eq (d j) : width d (2*j) = radius d j := by
  unfold width radius; push_cast; ring

theorem error_meas (S : Scene) (z d n T) : MeasurableSet {ω | disagree S z d n T (raw ω)} := by
  let P := patch z d n
  have h : Measurable fun w : Sample × Atom =>
      w.2 ∈ space P ∧ chosen S (crop z d n (raw w.1)) w.2 := by
    have hm := (chosen_meas S).comp ((cut_meas ((patch_meas z d n).preimage
      (measurable_fst (β := ℝ)))).prodMap (measurable_id (α := Atom)))
    simp only [Function.comp_def,Prod.map_fst,Prod.map_snd,id_eq,raw_cut] at hm
    exact (((patch_meas _ _ _).mem.comp measurable_snd.fst).and hm)
  have he (ω) : disagree S z d n T (raw ω) ↔
      ∃ p ∈ raw ω, p.1 ∈ poses z d ∧ p ∈ active T ∧
        ¬(chosen S (raw ω) p ↔ p ∈ space P ∧ chosen S (crop z d n (raw ω)) p) := by
    apply exists_congr
    intro p
    apply and_congr_right
    intro hp
    simp only [changed,Set.mem_sdiff,winnersAt,mem_ofPred_eq,hp,mem_inter_iff,crop,true_and,P]
    tauto
  simp only [he]
  exact (search measurable_id (P := fun ω p => p.1 ∈ poses z d ∧ p ∈ active T ∧
      ¬(chosen S (raw ω) p ↔ p ∈ space P ∧ chosen S (crop z d n (raw ω)) p))
    (((poses_meas z d).mem.comp measurable_snd.fst).and
      (((active_meas T).mem.comp measurable_snd).and ((chosen_meas S).iff h).not))).setOf

theorem finite_far (hd : 0 < d) (hr : enclosing S (d/2)) (hc : MeasurableSet C)
    (hh : MeasurableSet H) (hc' : C ⊆ poses z d) (hh' : H ⊆ poses y d)
    (hs : radius d j ≤ dist z y) (ht : 0 ≤ t) :
    |K S plane C H (ENNReal.ofReal t)| ≤ 2*pathCost (d^2*t) (2*j+2) := by
  rw [two_mul]
  exact (far S hc hh hc' hh' ((radius_eq _ _).trans_le hs) _).trans
    (add_le_add (finite_error hd hr ht _ _) (finite_error hd hr ht _ _))

theorem all_far (hd : 0 < d) (hr : enclosing S (d/2)) (hc : MeasurableSet C)
    (hh : MeasurableSet H) (hc' : C ⊆ poses z d) (hh' : H ⊆ poses y d)
    (hs : radius d j ≤ dist z y) (ht : 0 ≤ t) (hj : 1 ≤ j) (T : ℝ≥0∞) :
    |K S plane C H T| ≤ 2*combined S d t j := by
  rw [two_mul]
  exact (far S hc hh hc' hh' ((radius_eq _ _).trans_le hs) _).trans
    (add_le_add (all_error hd hr ht _ hj _) (all_error hd hr ht _ hj _))

end Grid

end RsaFormal.ForceFront.Fluctuation
