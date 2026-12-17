import SoftShelteringPoissonRain.Fluctuation.Modulus.Perimeter

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

open Real Grid

variable {S : Scene} {P d t u : ℝ} {m : ℕ} {T : ℝ≥0∞}

theorem euclid_origin (x y : Point) : euclid (y-x) 0 = euclid x y := by
  rw [← sq_eq_sq₀ (euclid_nn _ _) (euclid_nn _ _),euclid_sq,euclid_sq]
  simp only [Prod.fst_sub,Prod.snd_sub,Prod.fst_zero,Prod.snd_zero]; ring

theorem translate_perimeter (hp : PerimeterLE (interior S.K) P) (x y : Point) :
    shiftMass S x y ≤ 2/π * euclid x y * P := by
  let c := 2/π*euclid x y
  have hc : 0 ≤ c := mul_nonneg (by positivity) (euclid_nn _ _)
  change shiftMass S x y ≤ c*P
  by_contra! hn
  let ε := (shiftMass S x y - c*P)/(2*(2+c))
  have he : 0 < ε := div_pos (sub_pos.mpr hn) (by positivity)
  obtain ⟨f,hf,h₁,h₂⟩ := hp ε he
  have h := Variation.smooth_compare S hf x y
  rw [euclid_origin] at h
  have ht := h.trans (add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num))
    (mul_le_mul_of_nonneg_left h₂ hc))
  have hε : ε*(2*(2+c)) = shiftMass S x y - c*P := div_mul_cancel₀ _ (by positivity)
  change shiftMass S x y ≤ 2*ε+c*(P+ε) at ht
  linarith only [hn,hε,ht]

def slope (S : Scene) (P : ℝ) := P/(π*area S)

theorem slope_nonneg (hp : PerimeterLE (interior S.K) P) : 0 ≤ slope S P :=
  div_nonneg hp.nonneg (mul_pos pi_pos (area_pos S)).le

theorem eq74 (hp : PerimeterLE (interior S.K) P) (T x y) :
    |kernel S T x - kernel S T y| ≤ density S T / 2 * shiftMass S x y ∧
    density S T / 2 * shiftMass S x y ≤ P/(π*area S) * euclid x y := by
  refine ⟨shift_bound S T x y,?_⟩
  have hn := density_nonneg S T
  refine (mul_le_mul (div_le_div_of_nonneg_right (density_le S T) (by norm_num : (0:ℝ) ≤ 2))
    (translate_perimeter hp x y) measureReal_nonneg (by have := area_pos S; positivity)).trans_eq ?_
  ring

theorem sample_error (hp : PerimeterLE (interior S.K) P) (T)
    {x y} (he : euclid x y ≤ u) : |kernel S T x - kernel S T y| ≤ slope S P * u :=
  (eq74 hp T x y).1.trans ((eq74 hp T x y).2.trans
    (mul_le_mul_of_nonneg_left he (slope_nonneg hp)))

theorem price_near (hp : PerimeterLE (interior S.K) P) (hd : 0 < d)
    (M : Mesh (near (radius d m))) (hu : 0 ≤ u) (hf : M.fine u)
    {w : Point → ℝ} (hw : Weight w) {η : ℝ} (hη : 0 ≤ η)
    {L} (hL : (∫ h in near (radius d m), w h) ≤ L)
    {f : M.ι → ℝ} (he : ∀ i, |f i-kernel S T (M.tag i)| ≤ 3/2*η) :
    |M.quad w f - weighted S T w| ≤
      3/2*η*L + 4*(radius d m)^2*P*u/(π*area S) + tail S T d m := by
  have hδ := mul_nonneg (slope_nonneg hp) hu
  have hc (i) (x) (hx : x ∈ M.tile i) : |kernel S T (M.tag i) - kernel S T x| ≤ slope S P * u :=
    sample_error hp T ((euclid_sym _ _).trans_le (hf _ _ hx))
  refine (M.global hw le_rfl (by positivity) hδ he hc).trans ?_
  apply add_le_add_left
  rw [add_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left hL (by positivity))
    ((mul_le_mul_of_nonneg_left (hw.near_le (by unfold radius; positivity)) hδ).trans_eq ?_)
  unfold slope
  ring

end RsaFormal.ForceFront.Fluctuation
