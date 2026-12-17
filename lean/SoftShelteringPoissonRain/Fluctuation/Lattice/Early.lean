import SoftShelteringPoissonRain.Fluctuation.Lattice.Routes

/-! # Finite horizon and the early part of an escape trace -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

theorem real_mono_ae {α} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {A B : Set α}
    (h : ∀ᵐ x ∂μ, x ∈ A → x ∈ B) : μ.real A ≤ μ.real B :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)

theorem plane_support : ∀ᵐ ω ∂storm, raw ω ⊆ space plane := by
  rw [← Pocket.plane_law]
  exact (raw_inside plane_meas).mono fun _ h _ hp => (h hp).1

namespace Grid

def early (z : Point) (d t : ℝ) (i : Site) (k : ℕ) :=
  ⋃ r : Route k, {ω | descends (fun l => cell z d (path i r l)) (k+1) 0 t (raw ω)}

def pathCost (z : ℝ) (n : ℕ) := 8^(n-1) * (z^n / n.factorial)

variable {S : Scene} {z : Point} {d t : ℝ} {W : Sky} {m n k : ℕ} {x : Track}
  {ω : Sample} {T : ℝ≥0∞}

theorem Trail.early (h : Trail z d W m x) (hw : W ⊆ raw ω) (hs : raw ω ⊆ space plane)
    (ht : raw ω ⊆ univ ×ˢ Ioi (0:ℝ)) (hd : 0 < d) (hk : k ≤ m) (hv : (x 0).2 < t) :
    ω ∈ Grid.early z d t (loc z d (x 0)) k := by
  obtain ⟨r,hr⟩ := h.routes hk
  exact mem_iUnion.mpr ⟨r,h.descend hw (hw.trans hs) (hw.trans ht) hd hk hr hv⟩

theorem early_le (hd : 0 < d) (ht : 0 ≤ t) (z i k) :
    storm.real (early z d t i k) ≤ pathCost (d^2*t) (k+1) := by
  have h (r : Route k) :
      storm.real {ω | descends (fun l => cell z d (path i r l)) (k+1) 0 t (raw ω)}
        ≤ (d^2*t)^(k+1)/(k+1).factorial := by
    have he (l) : poseMeasure.real (cell z d (path i r l)) ≤ d^2 := by
      rw [measureReal_def,cell_mass _ _ hd.le,ENNReal.toReal_ofReal (sq_nonneg _)]
    have hp := constant_path (fun _ => poses_meas _ _) (fun _ => poses_bounded _ _)
      (sq_nonneg _) he (k+1) le_rfl ht
    rw [sub_zero] at hp
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hp
  exact (measureReal_iUnion_fintype_le _).trans
    ((Finset.sum_le_sum (fun r _ => h r)).trans_eq (by simp [moves_card,pathCost]))

theorem all_early (hd : 0 < d) (ht : 0 ≤ t) (z n k) :
    storm.real (⋃ i ∈ sites n, early z d t i k) ≤
      (2*(n:ℝ)+1)^2 * pathCost (d^2*t) (k+1) :=
  (measureReal_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum (fun i _ => early_le hd ht z i k)).trans_eq (by simp [sites_card]))

theorem survivors (S : Scene) (z d n X) :
    winnersAt S X ∪ winnersAt S (crop z d n X) ⊆ X :=
  union_subset (fun _ h => h.1) (fun _ h => h.1.1)

theorem finite_error (hd : 0 < d) (hr : enclosing S (d/2)) (ht : 0 ≤ t) (z n) :
    errorProb S z d n (ENNReal.ofReal t) ≤ pathCost (d^2*t) (n+2) := by
  refine le_trans (b := storm.real (early z d t 0 (n+1))) (real_mono_ae ?_)
    (early_le hd ht z 0 (n+1))
  filter_upwards [regular S MeasurableSet.univ,plane_support] with ω hw hs h
  obtain ⟨m,hm,x,hx,h₀,hT⟩ := disagree.trail hd hr hw.1 hs h
  have he : (x 0).2 < t := lt_of_not_ge fun hu => (ENNReal.ofReal_le_ofReal hu).not_gt hT
  simpa only [h₀] using hx.early (survivors _ _ _ _ _) hs hw.2.2 hd hm he

end Grid

end RsaFormal.ForceFront.Fluctuation
