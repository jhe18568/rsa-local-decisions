module

public import Mathlib.Topology.Maps.Proper.Basic

/-! # Closed contact for a continuous family of placements -/

open Set
namespace RsaFormal

variable {X P Q : Type*} [TopologicalSpace X] [TopologicalSpace P] [TopologicalSpace Q]

/-- The witness ranges over a compact set. Neither the parameter space nor
the target needs to be bounded, metrizable or Hausdorff. -/
public theorem isClosed_contact {act : X × P → Q} (ha : Continuous act)
    {S : Set P} (hS : IsCompact S) {T : Set Q} (hT : IsClosed T) :
    IsClosed {g : X | ∃ p ∈ S, act (g,p) ∈ T} := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let lift := fun z : X × S => act (z.1,z.2.1)
  have hc : Continuous lift :=
    ha.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  convert isClosedMap_fst_of_compactSpace _ (hT.preimage hc) using 1
  ext g
  exact ⟨fun ⟨p,hp,h⟩ => ⟨(g,⟨p,hp⟩),h,rfl⟩,
    fun ⟨⟨_,p⟩,hp,rfl⟩ => ⟨p,p.property,hp⟩⟩

public theorem isOpen_avoidance {act : X × P → Q} (ha : Continuous act)
    {S : Set P} (hS : IsCompact S) {T : Set Q} (hT : IsClosed T) :
    IsOpen {g : X | Disjoint ((fun z => act (g,z)) '' S) T} := by
  convert (isClosed_contact ha hS hT).isOpen_compl using 1
  ext g
  simp [Set.disjoint_left]

end RsaFormal
