import Mathlib.MeasureTheory.MeasurableSpace.Prod

/-! # Measurable structure of ordered finite arrays -/

open Set MeasureTheory

namespace SoftShelteringPoissonRain

/-- Ordered finite arrays, stratified by their length. -/
abbrev Cloud (X : Type*) := Σ n : ℕ, Fin n → X

variable {X : Type*} [MeasurableSpace X]

theorem measurable_layer (n : ℕ) :
    Measurable (Sigma.mk (β := fun n => Fin n → X) n) :=
  measurable_iff_le_map.mpr (iInf_le _ n)

theorem measurable_on_layers {Y : Type*} [MeasurableSpace Y] {f : Cloud X → Y}
    (h : ∀ n, Measurable (fun x => f ⟨n,x⟩)) : Measurable f := by
  intro s hs
  exact MeasurableSpace.measurableSet_iInf.mpr fun n => h n hs

theorem measurable_cloud_count : Measurable (Sigma.fst : Cloud X → ℕ) :=
  measurable_on_layers fun _ => measurable_const

theorem layer_embedding (n : ℕ) :
    MeasurableEmbedding (Sigma.mk (β := fun n => Fin n → X) n) := by
  refine ⟨sigma_mk_injective,measurable_layer n,fun s hs => ?_⟩
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro k
  change MeasurableSet (Sigma.mk (β := fun k => Fin k → X) k ⁻¹' (Sigma.mk (β := fun k => Fin k → X) n '' s) : Set (Fin k → X))
  by_cases hk : n = k
  · subst k
    rwa [preimage_image_eq _ sigma_mk_injective]
  · have he : (Sigma.mk (β := fun k => Fin k → X) k ⁻¹' (Sigma.mk (β := fun k => Fin k → X) n '' s) : Set (Fin k → X)) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ ⟨_,_,h⟩ => hk (congrArg Sigma.fst h)
    rw [he]
    exact MeasurableSet.empty

/-- A parameterized event on enumerated clouds is measurable as soon as each
finite-array stratum is jointly measurable. -/
theorem measurable_cloud_sections {Y : Type*} [MeasurableSpace Y] {T : Set (Y × Cloud X)}
    (h : ∀ n : ℕ, MeasurableSet (Prod.map id (Sigma.mk (β := fun k => Fin k → X) n) ⁻¹' T : Set (Y × (Fin n → X)))) :
    MeasurableSet T := by
  let e (n : ℕ) := Prod.map (id : Y → Y) (Sigma.mk (β := fun k => Fin k → X) n)
  have he : T = ⋃ n : ℕ, e n '' (e n ⁻¹' T) := by
    ext z
    obtain ⟨y,n,x⟩ := z
    constructor
    · intro hz
      exact mem_iUnion.mpr ⟨n,(y,x),hz,rfl⟩
    · intro hz
      obtain ⟨_,_,hmem,heq⟩ := mem_iUnion.mp hz
      rw [← heq]
      exact hmem
  rw [he]
  exact MeasurableSet.iUnion fun n =>
    (MeasurableEmbedding.id.prodMap (layer_embedding n)).measurableSet_image.mpr (h n)

/-- Read a fixed slot, supplying a default only when that slot is absent. -/
theorem measurable_cloud_getD (n : ℕ) (x₀ : X) :
    Measurable (fun c : Cloud X => if h : n < c.1 then c.2 ⟨n,h⟩ else x₀) := by
  apply measurable_on_layers
  intro k
  by_cases h : n < k
  · simp only [dite_eq_left h]
    exact measurable_pi_apply (X := fun _ : Fin k => X) (⟨n,h⟩ : Fin k)
  · simp only [dite_eq_right h]
    exact measurable_const

/-- No proposal of the array belongs to D. -/
def voidEvent (D : Set X) : Set (Cloud X) := {a | ∀ i, a.2 i ∉ D}

theorem void_meas {D : Set X} (hD : MeasurableSet D) : MeasurableSet (voidEvent D) := by
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro n
  change MeasurableSet {x : Fin n → X | ∀ i, x i ∉ D}
  rw [← Set.iInter_ofPred]
  exact MeasurableSet.iInter
    (fun i : Fin n => hD.compl.preimage (measurable_pi_apply i))

end SoftShelteringPoissonRain
