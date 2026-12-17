import SoftShelteringPoissonRain.Fluctuation.Certificates.Stage

/-! # End-to-end conditional stopping from quadratures of explicit local integrals -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

namespace Certified
open Grid

variable {S : Scene} {d ε P : ℝ} {m : ℕ} {U : ℕ → ℕ → ℝ≥0∞}

theorem mesh_search (hd : 0 < d) (hr : enclosing S (d/2)) (hp : PerimeterLE (interior S.K) P)
    (hu : upperSums S d U) (he : 0 < ε) (a : ℝ)
    (hm : stopsAt U d a (ε/2) m) :
    let b := radius d m
    let η := ε/(20*b^2)
    ∃ hu' : 0 < η/(slope S P + 1),
      let M := tiles b hu'
      ∀ (T : ℝ≥0∞) (e : M.ι → ℕ → ℕ → Quotes), (∀ i, quotes (e i) (prefixes S T d (M.tag i))) →
        (∃ j, done M e η j ∧ ∀ i < j, ¬done M e η i) ∧
        ∀ n k, accepted M e η n k → ∀ w, Weight w →
          |M.quad w (fun i => (e i n k).mid) - weighted S T w| < ε := by
  intro b η
  obtain ⟨h₁,h₂,_,i,_,k,_,_,hi,hk⟩ := hm
  have ha : start S d i m :=
    ⟨Nat.cast_nonneg _,budget_small hd hr (Nat.cast_nonneg _) (((hu i).1 k).trans hk.le),h₁,hi⟩
  have hb : 0 < b := by unfold b radius; positivity
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨hu',hv⟩ := price_width hp hη
  refine ⟨hu',?_⟩
  intro M T e h
  refine ⟨completes hr M h hη,fun n k he w hw => ?_⟩
  have hl (i : M.ι) (x) (hx : x ∈ M.tile i) : |kernel S T (M.tag i)-kernel S T x| ≤ η :=
    (sample_error hp T ((euclid_sym _ _).trans_le (tiles_fine b hu' _ _ hx))).trans hv
  refine (M.global hw (hw.near_le hb.le) (by positivity) hη.le (sound hr M h he) hl).trans_lt ?_
  rw [show (3/2*η+η)*(4*b^2) = ε/2 by unfold η; field_simp; ring]
  linarith only [(eq77 hd hr ha T).2,h₂]

theorem finite_stopping (hd : 0 < d) (hr : enclosing S (d/2)) (hp : PerimeterLE (interior S.K) P)
    (D : Division S (poses 0 d)) (hu : upperSums S d U) (he : 0 < ε) :
    ∃ m, stopsAt U d D.pieces (ε/2) m ∧ (∀ j < m, ¬stopsAt U d D.pieces (ε/2) j) ∧
      ∃ (u η : ℝ) (M : Mesh (near (radius d m))), 0 < η ∧ 0 < u ∧ M.fine u ∧
        ∀ (T : ℝ≥0∞) (e : M.ι → ℕ → ℕ → Quotes), (∀ i, quotes (e i) (prefixes S T d (M.tag i))) →
          (∃ j, done M e η j ∧ ∀ i < j, ¬done M e η i) ∧
          ∀ n k, accepted M e η n k →
            |M.quad (fun _ => 1) (fun i => (e i n k).mid) - fluct S T| < ε ∧
              ∀ W, MeasurableSet W → 0 < volume.real W →
                |M.quad (alpha W) (fun i => (e i n k).mid) - unitVariance S T W| < ε := by
  obtain ⟨m,hm,hfirst,_⟩ := certified_exterior hd hr D hu (half_pos he)
  obtain ⟨h,h'⟩ := mesh_search hd hr hp hu he D.pieces hm
  refine ⟨m,hm,hfirst,_,ε/(20*radius d m ^ 2),tiles (radius d m) h,
    by unfold radius; positivity,h,tiles_fine _ _,fun T e hg => ?_⟩
  obtain ⟨j,hj⟩ := h' T e hg
  refine ⟨j,fun n k hn => ⟨?_,fun W hw hv => ?_⟩⟩
  · rw [← one_eq]; exact hj n k hn _ one_weight
  · rw [unit_eq _ _ hw hv]; exact hj n k hn _ (alpha_weight hw hv)

end Certified

end RsaFormal.ForceFront.Fluctuation
