import SoftShelteringPoissonRain.DiskDecision.Pole

/-! # Signed heights supply the missing gradient directions -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

variable {ι : Type} [Fintype ι] {x : Table ι} {p : Point}
  {l m : Face ι} {w v : Weights}

theorem grad_product_zero {f g : Table ι → ℝ} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (he : g x = 0) :
    grad (fun y => f y * g y) x = f x • grad g x := by
  rw [grad,(hf.hasFDerivAt.fun_mul hg.hasFDerivAt).fderiv,he,zero_smul,add_zero,map_smul,grad]

theorem height_grad (h : Support p 1 (x ∘ l) w) (hh : heightScore l x = 0) :
    ∃ c : ℝ, c ≠ 0 ∧ grad (heightScore l) x = c • arm x (l 0) (l 1) (l 2) := by
  let f := fun y : Table ι => contactScore (l 0,l 1) y / area2 l y
  let g := fun y : Table ι => contactScore (l 0,l 2) y + contactScore (l 1,l 2) y -
    contactScore (l 0,l 1) y
  have he : heightScore l = fun y => f y * g y := funext fun _ => altitude_formula _ _ _
  have ha := (support_chart h).1
  have hf : f x ≠ 0 := by
    apply div_ne_zero _ ha
    rw [contactScore,energy_sq]
    exact div_ne_zero (pow_ne_zero _ (mt zero_iff.mp (h.injective.ne
      (by decide : (0:Fin 3) ≠ 1)))) (by norm_num)
  have hg : g x = 0 := by
    rw [he] at hh
    exact (mul_eq_zero.mp hh).resolve_left hf
  have hd (e) : DifferentiableAt ℝ (contactScore e) x :=
    (contact_smooth e).contDiffAt.differentiableAt one_ne_zero
  have hd₁ : DifferentiableAt ℝ f x := by
    unfold f
    simp only [div_eq_mul_inv]
    exact (hd _).fun_mul (((area2_smooth _).contDiffAt.differentiableAt one_ne_zero).inv ha)
  have hd₂ : DifferentiableAt ℝ g x := ((hd _).fun_add (hd _)).fun_sub (hd _)
  refine ⟨f x,hf,?_⟩
  rw [he,grad_product_zero hd₁ hd₂ hg]
  have hi := support_inj h
  unfold g
  rw [grad_sub ((hd _).fun_add (hd _)) (hd _),grad_add (hd _) (hd _),
    contact_grad _ (hi.ne (by decide : (0:Fin 3) ≠ 2)),
    contact_grad _ (hi.ne (by decide : (1:Fin 3) ≠ 2)),
    contact_grad _ (hi.ne (by decide : (0:Fin 3) ≠ 1))]
  rfl

def sumScore (l m : Face ι) (x : Table ι) := heightScore l x + heightScore m x

theorem sum_smooth (hl : area2 l x ≠ 0) (hm : area2 m x ≠ 0) :
    ContDiffAt ℝ 1 (sumScore l m) x := (height_smooth hl).add (height_smooth hm)

variable [LinearOrder ι] {E : Edges ι}

theorem single_flat_rank (h : Contact x E) (hp : EmptyAt x p)
    (hl : Support p 1 (x ∘ l) w) (hh : heightScore l x = 0) :
    weight E + 2 + min (heads E).card 1 ≤
      rowRank (insert (grad (heightScore l) x) (insert (grad (radiusScore l) x) (rows x E))) := by
  obtain ⟨c,hc,hc'⟩ := height_grad hl hh
  rw [hc',flat_grad hl hh]
  exact flat_rank h (flat_of_zero hl hh) hp hc

theorem common_chord_rank (h : Contact x E) (hs : Spaced x) (hp : EmptyAt x p)
    (hl : Support p 1 (x ∘ l) w) (hm : Support p 1 (x ∘ m) v)
    (h₀ : m 0 = l 0) (h₁ : m 1 = l 1) (h₂ : l 2 ≠ m 2)
    (hf : heightScore l x = 0) (hg : heightScore m x = 0) :
    weight E + 2 + min (heads E).card 1 ≤
      rowRank (insert (grad (sumScore l m) x) (insert (grad (radiusScore l) x) (rows x E))) ∧
    3 ≤ rowRank (insert (grad (heightScore l) x)
      (insert (grad (sumScore l m) x) {grad (radiusScore l) x})) := by
  obtain ⟨c,hc,hc'⟩ := height_grad hl hf
  obtain ⟨d,hd,hd'⟩ := height_grad hm hg
  have ha := flat_of_zero hl hf
  have hb := flat_of_zero hm hg
  rw [h₀,h₁] at hb hd'
  unfold sumScore
  rw [grad_add ((height_smooth (support_chart hl).1).differentiableAt one_ne_zero)
    ((height_smooth (support_chart hm).1).differentiableAt one_ne_zero),hc',hd',flat_grad hl hf]
  exact ⟨merge_rank h ha hb h₂ hp hc hd,merge_three hs ha hb h₂ hp hc hd⟩

end RsaFormal.ForceFront.DiskDecision
