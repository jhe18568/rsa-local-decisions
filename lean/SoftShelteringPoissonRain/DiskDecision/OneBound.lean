import SoftShelteringPoissonRain.DiskDecision.VolumePrices

/-! # One-peak prices on the original rain, simultaneous over all observation times -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

def hasPeak (z : Point) (h : ℝ) (P : Point → Triple → Prop) :=
  {ω | ∃ t p r a w, Peak z (before t (raw ω)) p r a w ∧ r ≤ 1+h ∧ P p a}

def flatAt (p : Point) (a : Triple) (u : ℝ) :=
  ∃ i j, i ≠ j ∧ |altitude p (a i) (a j)| ≤ u

theorem hasPeak_mono {P Q : Point → Triple → Prop} (z h) (hp : ∀ p a, P p a → Q p a) :
    storm.real (hasPeak z h P) ≤ storm.real (hasPeak z h Q) := by
  refine measureReal_mono ?_
  rintro ω ⟨t,p,r,a,w,hh,hr,he⟩
  exact ⟨t,p,r,a,w,hh,hr,hp p a he⟩

theorem affordable {P : Point → Triple → Prop} {F : Query} {z : Point} {h : ℝ}
    (hf : ∀ X, RegularRain (arena z) plane (X ∩ space plane) →
      ∀ t p r a w, Peak z (before t X) p r a w → r ≤ 1+h → P p a → possibleReport F z X) :
    storm.real (hasPeak z h P) ≤ eventCost F z := by
  apply cost_mono
  filter_upwards [plane_regular z] with ω hr
  rintro ⟨t,p,r,a,w,hh,hu,he⟩
  exact hf _ hr t p r a w hh hu he

theorem single_price :
    ∃ C : ℝ, 0 < C ∧ ∀ z h, 0 ≤ h →
      storm.real (hasPeak z h (fun _ _ => True)) ≤ C*h := by
  obtain ⟨ε,C,hε,hC,h⟩ := one_ok.real costs_finite
  refine ⟨2*C+2/ε,by positivity,?_⟩
  intro z u hu
  by_cases he : 2*u ≤ ε
  · have hh := h (oneRow (2*u)) (fun _ => ⟨by dsimp [oneRow]; positivity,he⟩) z
    rw [costs_one,ENNReal.toReal_ofReal (by positivity)] at hh
    refine le_trans (affordable (F := onePeak (oneRow (2*u))) ?_) (hh.trans ?_)
    · exact fun X hr _ _ _ _ _ hp hu _ => hp.single_mark hr hu
    · linarith only [mul_nonneg (show 0 ≤ 2/ε by positivity) hu]
  · refine measureReal_le_one.trans ?_
    have ha : 1 ≤ (2/ε)*u := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hε]
      linarith
    linarith [mul_nonneg hC.le hu]

theorem near_price :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ z h u, h ∈ Icc 0 ε → 0 ≤ u →
      storm.real (hasPeak z h (fun p _ => offset z p ≤ u)) ≤ C*h*u := by
  obtain ⟨ε,C,hε,hC,h⟩ := near_ok.real costs_finite
  obtain ⟨D,hD,h'⟩ := single_price
  refine ⟨ε/2,4*C+2*D/ε,by positivity,by positivity,?_⟩
  intro z a u ha hu
  have ha' := ha.1
  by_cases he : 2*u ≤ ε
  · have hh := h _ (tiny_two ⟨by positivity,he⟩
      (show 2*a ∈ Icc 0 ε from ⟨by positivity,by linarith [ha.2]⟩)) z
    rw [costs_widths2 (by positivity) (by positivity)] at hh
    refine le_trans (affordable (F := nearGround (widths2 (2*u) (2*a))) ?_) (hh.trans ?_)
    · exact fun X hr _ _ _ _ _ hp ht hz => hp.ground_mark hr ht hz
    · linarith only [show 0 ≤ 2*D/ε*a*u by positivity]
  · refine (hasPeak_mono (Q := fun _ _ => True) _ _ (fun _ _ _ => trivial)).trans ((h' z a ha').trans ?_)
    have hh : D ≤ 2*D/ε*u := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hε]
      nlinarith
    linarith only [mul_le_mul_of_nonneg_right hh ha',show 0 ≤ 4*C*a*u by positivity]

theorem flat_price :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ z h u, h ∈ Icc 0 ε → 0 ≤ u →
      storm.real (hasPeak z h (fun p a => flatAt p a u)) ≤ C*h*u := by
  obtain ⟨ε,C,hε,hC,h⟩ := flat_ok.real costs_finite
  obtain ⟨D,hD,h'⟩ := single_price
  refine ⟨ε/2,2*C+D/ε,by positivity,by positivity,?_⟩
  intro z a u ha hu
  have ha' := ha.1
  by_cases he : u ≤ ε
  · have hh := h _ (tiny_two ⟨hu,he⟩
      (show 2*a ∈ Icc 0 ε from ⟨by positivity,by linarith [ha.2]⟩)) z
    rw [costs_widths2 hu (by positivity)] at hh
    refine le_trans (affordable (F := nearlyFlat (widths2 u (2*a))) ?_) (hh.trans ?_)
    · rintro X hr _ _ _ _ _ hp ht ⟨i,j,hij,hb⟩
      exact hp.flat_mark hr ht hij hb
    · linarith only [show 0 ≤ D/ε*a*u by positivity]
  · refine (hasPeak_mono (Q := fun _ _ => True) _ _ (fun _ _ _ => trivial)).trans ((h' z a ha').trans ?_)
    have hh : D ≤ D/ε*u := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hε]
      exact mul_le_mul_of_nonneg_left (le_of_not_ge he) hD.le
    linarith only [mul_le_mul_of_nonneg_right hh ha',show 0 ≤ 2*C*a*u by positivity]

end RsaFormal.ForceFront.DiskDecision
