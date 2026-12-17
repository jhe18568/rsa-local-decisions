import SoftShelteringPoissonRain.DiskDecision.OneBound

/-! # A joint product bound for ground distance, signed height and excess radius -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

def oneBand (z : Point) (h u b : ℝ) :=
  hasPeak z h (fun p a => offset z p ≤ u ∧ flatAt p a b)

theorem three_price :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ z h u b, h ∈ Icc 0 ε → 0 ≤ u → 0 ≤ b →
      storm.real (oneBand z h u b) ≤ C*h*u*b := by
  obtain ⟨ε,C,hε,hC,h⟩ := crossing_ok.real costs_finite
  obtain ⟨v,D,hv,hD,h₁⟩ := near_price
  obtain ⟨w,E,hw,hE,h₂⟩ := flat_price
  let K := 4*C+D/ε+2*E/ε
  refine ⟨min (ε/2) (min v w),K,by positivity,by unfold K; positivity,?_⟩
  intro z a u b ha hu hb
  have h₀ := ha.1
  obtain ⟨hh,hh'⟩ := le_min_iff.mp ha.2
  have hK₁ : D/ε ≤ K := by unfold K; linarith [show 0 ≤ 2*E/ε by positivity]
  have hK₂ : 2*E/ε ≤ K := by unfold K; linarith [show 0 ≤ D/ε by positivity]
  by_cases he : b ≤ ε
  · by_cases he' : 2*u ≤ ε
    · have ht := h _ (tiny_three (show 2*u ∈ Icc 0 ε from ⟨by positivity,he'⟩)
        ⟨hb,he⟩ (show 2*a ∈ Icc 0 ε from ⟨by positivity,by linarith⟩)) z
      rw [costs_widths3 (by positivity) hb (by positivity)] at ht
      refine le_trans (affordable (F := flatCross (widths3 (2*u) b (2*a))) ?_) (ht.trans ?_)
      · rintro X hr _ _ _ _ _ hp hr' ⟨hz,i,j,hij,hb'⟩
        exact hp.cross_mark hr hr' hz hij hb'
      · have hK : 4*C ≤ K := by
          unfold K
          linarith [show 0 ≤ 2*E/ε by positivity,show 0 ≤ D/ε by positivity]
        linarith only [mul_le_mul_of_nonneg_right hK (show 0 ≤ a*u*b by positivity)]
    · have ht := h₂ z a b ⟨h₀,hh'.trans (min_le_right _ _)⟩ hb
      refine (hasPeak_mono (P := fun p x => offset z p ≤ u ∧ flatAt p x b)
        (Q := fun p x => flatAt p x b) z a (fun _ _ => And.right)).trans (ht.trans ?_)
      have he : E ≤ 2*E/ε*u := by
        rw [div_mul_eq_mul_div,le_div_iff₀ hε]
        nlinarith
      exact le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (he.trans (mul_le_mul_of_nonneg_right hK₂ hu)) h₀) hb)
        (le_of_eq (by ring))
  · have ht := h₁ z a u ⟨h₀,hh'.trans (min_le_left _ _)⟩ hu
    refine (hasPeak_mono (P := fun p x => offset z p ≤ u ∧ flatAt p x b)
      (Q := fun p _ => offset z p ≤ u) z a (fun _ _ => And.left)).trans (ht.trans ?_)
    have he' : D ≤ D/ε*b := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hε]
      exact mul_le_mul_of_nonneg_left (le_of_not_ge he) hD.le
    exact le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (he'.trans (mul_le_mul_of_nonneg_right hK₁ hb)) h₀) hu)
      (le_of_eq (by ring))

def splitFactor := 1 / portion slope + reachCost

theorem reach_pos : 0 < reachCost := by unfold reachCost; positivity

theorem split_pos : 0 < splitFactor :=
  add_pos (one_div_pos.mpr (portion_pos _)) reach_pos

theorem split_factor :
    1 ≤ portion slope * splitFactor ∧ reachCost ≤ splitFactor := by
  have hp := portion_pos slope
  unfold splitFactor
  rw [mul_add,mul_one_div,div_self hp.ne']
  exact ⟨le_add_of_nonneg_right (mul_nonneg hp.le reach_pos.le),le_add_of_nonneg_left (by positivity)⟩

theorem thin_bin {d h r k : ℝ} (hh : 0 < h) (hr : r ∈ Ioc 1 (1+h)) (hk : 0 ≤ k)
    (ht : k*d ≤ reachCost*(r-1)) (ha : π/16 * portion slope * (r-1) * d ≤ π/16*h^2)
    (hd : splitFactor*h < d) :
    ∃ j : ℕ, r ≤ 1+h/2^j ∧ d ≤ 2*splitFactor*h*2^j ∧ k ≤ 1/2^j := by
  have hp := portion_pos slope
  have hs := split_pos
  have h₁ := mul_pos hs hh
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near (show 1 ≤ d/(splitFactor*h) from (le_div_iff₀ h₁).mpr (by simpa using hd.le))
    (by norm_num : (1:ℝ) < 2)
  have hl := (le_div_iff₀ h₁).mp hj
  have hu := (div_lt_iff₀ h₁).mp hj'
  rw [pow_succ] at hu
  have h₀ := hr.1
  have h₃ := hr.2
  have h₄ : (r-1)*(2:ℝ)^j ≤ h := by
    have hg := (mul_le_mul_iff_right₀ (show 0 < π/16 by positivity)).mp
      (show π/16 * (portion slope*(r-1)*d) ≤ π/16*h^2 by linarith only [ha])
    have hm := mul_le_mul_of_nonneg_left hl (mul_nonneg hp.le (sub_nonneg.mpr h₀.le))
    have hn := mul_le_mul_of_nonneg_right split_factor.1
      (show 0 ≤ (r-1)*h*2^j by have := sub_pos.mpr h₀; positivity)
    apply (mul_le_mul_iff_left₀ hh).mp
    linarith only [hg,hm,hn]
  refine ⟨j,by linarith [(le_div_iff₀ (by positivity : (0:ℝ)<2^j)).mpr h₄],
    by linarith only [hu],?_⟩
  rw [le_div_iff₀ (by positivity)]
  apply (mul_le_mul_iff_left₀ h₁).mp
  linarith only [mul_le_mul_of_nonneg_left hl hk,ht,
    mul_le_mul_of_nonneg_left (show r-1 ≤ h by linarith) reach_pos.le,
    mul_le_mul_of_nonneg_right split_factor.2 hh.le]

end RsaFormal.ForceFront.DiskDecision
