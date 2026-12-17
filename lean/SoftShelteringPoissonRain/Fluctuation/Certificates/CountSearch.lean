import SoftShelteringPoissonRain.Fluctuation.Certificates.Procedure

/-! # The same certified exterior check for all centre-count window sizes -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

namespace Counts
open Grid Certified

variable {S : Scene} {d ε η : ℝ} {m : ℕ} {U : ℕ → ℕ → ℝ≥0∞}
  (D : Division S (poses 0 d))

def good (m : ℕ) (e : Site → D.ι → D.ι → ℕ → ℕ → Quotes) (η : ℝ) (n k : ℕ) :=
  ∀ i ∈ block m, ∀ a b, tight (e i a b n k) η

def finished (m : ℕ) (e : Site → D.ι → D.ι → ℕ → ℕ → Quotes) (η : ℝ) (j : ℕ) :=
  ∃ n ≤ j, ∃ k ≤ j, good D m e η n k

theorem stopping (hd : 0 < d) (hr : enclosing S (d/2))
    (hu : upperSums S d U) (he : 0 < ε) (hm : stopsAt U d D.pieces (ε/2) m) :
    ∃ η > 0, ∀ (T : ℝ≥0∞) (e : Site → D.ι → D.ι → ℕ → ℕ → Quotes),
      (∀ i ∈ block m, ∀ a b, quotes (e i a b) (fun n => readPrices D T n i a b)) →
      (∃ j, finished D m e η j ∧ ∀ i < j, ¬finished D m e η i) ∧
      ∀ n k, good D m e η n k → ∀ w, (∀ i, w i ∈ Icc (0:ℝ) 1) →
        |estimator D m w (fun i a b => (e i a b n k).mid) - weighted S T d w| < ε := by
  obtain ⟨h₁,_,h₃,i,_,k,_,_,hi,hk⟩ := hm
  have ha : start S d i m :=
    ⟨Nat.cast_nonneg _,budget_small hd hr (Nat.cast_nonneg _) (((hu i).1 k).trans hk.le),h₁,hi⟩
  have hn : Tendsto (nearBudget D m) (nhds 0) (nhds 0) := by
    have hc : Continuous (nearBudget D m) := by unfold nearBudget; fun_prop
    simpa [nearBudget] using hc.tendsto 0
  obtain ⟨η,hη,h₄⟩ := (eventually_mem_nhdsWithin.and ((hn.mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))).eventually (gt_mem_nhds (half_pos he)))).exists
  have hη' : 0 < η := hη
  refine ⟨η,hη',fun T e h => ⟨?_,?_⟩⟩
  · obtain ⟨n,hn⟩ := (price_valid D hd hr T m (half_pos hη')).exists
    have hg : ∀ᶠ k in atTop, good D m e η n k := by
      unfold good
      rw [eventually_all_finset]
      intro i hi
      exact eventually_all.mpr fun a => eventually_all.mpr fun b =>
        (refine_fixed (h i hi a b) (half_lt_self hη') (hn i hi a b)).mono fun _ h => h.1
    obtain ⟨k,hk⟩ := hg.exists
    have hh : ∃ j, finished D m e η j := ⟨n+k,n,by omega,k,by omega,hk⟩
    exact ⟨Nat.find hh,Nat.find_spec hh,fun _ => Nat.find_min hh⟩
  · intro n k hn w hw
    refine (lattice_cost D hd hr ha hw (fun i a b => e i a b n k) ?_).trans_lt
      ((add_lt_add h₄ h₃).trans_eq (add_halves ε))
    intro i hi a b
    have h₁ := cell_setup hd hr (D.meas a) (D.sub a)
    let E := D.moved (centre 0 d i)
    have h₂ := cell_setup hd hr (E.meas b) (E.sub b)
    have h₃ := dual_setup hd hr h₁ h₂
    let p := readPrices D T n i a b
    let r := max (max p.a.width p.b.width) p.u.width
    exact reliable (ε := r) (h i hi a b)
      ⟨void_valid h₁ T n,void_valid h₂ T n,void_valid h₃ T n,
        le_max_of_le_left (le_max_left _ _),le_max_of_le_left (le_max_right _ _),le_max_right _ _⟩
      (hn i hi a b)

end Counts

end RsaFormal.ForceFront.Fluctuation
