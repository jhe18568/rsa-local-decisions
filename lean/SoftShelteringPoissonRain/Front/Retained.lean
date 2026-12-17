import SoftShelteringPoissonRain.Front.Layers
import SoftShelteringPoissonRain.Front.Sweep

/-! # Retaining the crossing and right table, and composing thick moves -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical

namespace RsaFormal.ForceFront

variable {P : Type*} [MeasurableSpace P]

def ones (P : Type*) [MeasurableSpace P] : Mark P :=
  ⟨fun _ => 1,measurable_const,fun _ => ⟨zero_le_one,le_rfl⟩⟩

namespace Window
variable {W : Window P}

/-- A probe on the right cannot see any of the removed rows, even if some
of those rows arrived earlier in physical time. -/
theorem block_retain (b : W.Query) (x : ℝ) (a : Record P) {p : P} (hp : x ≤ W.left p) :
    b.block (W.retain x a) p = b.block a p := by
  apply eq_of_forall_le_iff
  intro t
  rw [Query.le_block, Query.le_block, retain,
    subrow_all (W.retainedIndices x a.2) a.2 (fun q => W.C.hit p q.1 → t ≤ max 0 q.2)]
  refine and_congr_right fun _ => ⟨fun h i hit => h i ?_ hit,fun h i _ => h i⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.trans (W.overlap hit).le⟩

theorem E_compose (x y z : ℝ) (b : W.Query) : E x y b * E y z b = E x z b := by
  rw [E,E,E, ← Real.exp_add]
  ring_nf

/-- The old table P₁ cannot affect V₂. Thus the first-seal field for
both disjoint charging strips can be taken to be the final minimum. -/
theorem layer_charges {x y z : ℝ} (h : y ≤ z) (b : W.Query) {p₁ : Record P}
    (p₂ : Record P) (h₁ : layerOK x y (b.block p₂) p₁) :
    E x y ((b.block p₂).block p₁) * E y z (b.block p₂) = E x z ((b.block p₂).block p₁) := by
  rw [← E_left h (b.block p₂) (a := p₁) (fun i => (h₁.2 i).2.2.1.le), E_compose]

theorem layer_disjoint {x y z : ℝ} (b : W.Query) {p₁ p₂ : Record P}
    (h₁ : layerOK x y (b.block p₂) p₁) (h₂ : layerOK y z b p₂) :
    ∀ i j, W.right (p₁.2 i).1 < W.right (p₂.2 j).1 ∧ ¬W.C.hit (p₁.2 i).1 (p₂.2 j).1 :=
  fun i j => ⟨(h₁.2 i).2.2.1.trans_le (h₂.2 j).1,
    ((b.block_full (a := p₂) (fun k => (h₂.2 k).2.1) _).mp (h₁.2 i).2.2.2).2 j⟩

/-- Two actual successive calls with their own integration variables.
This also covers layers thinner than the body and poses crossing both cuts. -/
theorem two_layers [Inhabited P] (g : Mark P) {x y z : ℝ} (h : x ≤ y) (k : y ≤ z)
    (b : W.Query) :
    (∫⁻ p₂, toll g y z b p₂ * ∫⁻ p₁, toll g x y (b.block p₂) p₁ *
      responseN g x ((b.block p₂).block p₁) ∂tables W.spacetime ∂tables W.spacetime) =
    ∫⁻ p, toll g x z b p * responseN g x (b.block p) ∂tables W.spacetime := by
  simp_rw [← thick_layer g h]
  rw [← thick_layer g k, ← thick_layer g (h.trans k)]

end Window
namespace Scene
open Window
variable (S : Scene)

theorem tables_support :
    ∀ᵐ a ∂tables S.window.spacetime, inside (S.F ×ˢ Ioo 0 S.T) a := by
  rw [tables_eq]
  exact Measure.ae_smul_measure S.raw_support _

theorem terminal_law (g : Mark Pose) {y : ℝ} (hy : ∀ p ∈ S.F, S.window.right p < y)
    {F : Record Pose → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ a, F (S.rsa a) * marks g (S.rsa a) ∂process S.window.spacetime) =
      ∫⁻ a, F a * weight g y S.window.full a ∂tables S.window.spacetime := by
  rw [← weighted_law _ _ _ hF]
  apply lintegral_congr_ae
  filter_upwards [S.raw_support] with a ha
  have he : inside (eligible y S.window.full) a := fun i =>
    ⟨(ha i).2,hy _ (ha i).1,rfl⟩
  have hd : inside (active y S.window.full) a := fun i => eligible_active _ _ (he i)
  rw [accepted_all S.window.C hd, score, ite_eq_left (accepted_inside S.window.C he univ)]
  rfl

def rightCharge (x : ℝ) (b : S.window.Query) :=
  ∫ p, if x ≤ S.window.left p then b p else 0 ∂S.window.μ

theorem survival_right {x y : ℝ} (h : x ≤ y) (hy : ∀ p ∈ S.F, S.window.right p < y)
    (b : S.window.Query) : E x y b = Real.exp (-S.rightCharge x b) := by
  rw [E_eq h,rightCharge]
  congr 2
  apply integral_congr_ae
  filter_upwards [show ∀ᵐ p ∂S.window.μ, p ∈ S.F from ae_restrict_mem S.borel] with p hp
  simp [(S.window.order p).trans_lt (hy p hp)]

/-- Z = H ∪ Y, with each mark retained once. -/
def kept (x : ℝ) (a : Record Pose) := S.window.retain x (S.rsa a)

theorem kept_meas (x : ℝ) : Measurable (S.kept x) := (S.window.retain_meas x).comp S.rsa_meas

def retainedWeight (x : ℝ) (a : Record Pose) :=
  let b := S.window.full.block a
  if compatible S.window.C a ∧ ∀ i, x ≤ S.window.right (a.2 i).1 then
    ENNReal.ofReal (Real.exp (-S.rightCharge x b)) * responseN (ones Pose) x b
  else 0

theorem retained_law (x : ℝ) {F : Record Pose → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ a, F (S.kept x a) ∂process S.window.spacetime) =
      ∫⁻ a, F a * S.retainedWeight x a ∂tables S.window.spacetime := by
  obtain ⟨_,z,_,hz⟩ := S.sweep_limits
  let y := max x z
  have h : x ≤ y := le_max_left _ _
  have hy (p) (hp : p ∈ S.F) : S.window.right p < y := (hz p hp).2.trans_le (le_max_right _ _)
  have he (a : Record Pose) : marks (ones Pose) a = 1 := by simp [marks,ones]
  have ht := S.terminal_law (ones Pose) hy (F := fun a => F (S.window.retain x a))
    (hF.comp (S.window.retain_meas x))
  simp only [he,mul_one] at ht
  unfold kept
  rw [ht,thick_test _ h _ hF]
  apply lintegral_congr_ae
  filter_upwards [S.tables_support] with a ha
  have hu : layerOK x y S.window.full a ↔
      compatible S.window.C a ∧ ∀ i, x ≤ S.window.right (a.2 i).1 := by
    refine and_congr_right fun _ => ⟨fun hi i => (hi i).1,fun hi i =>
      ⟨hi i,(ha i).2,hy _ (ha i).1,rfl⟩⟩
  simp only [toll,retainedWeight,hu,he,S.survival_right h hy,one_mul]
  split <;> simp

end Scene
end RsaFormal.ForceFront
