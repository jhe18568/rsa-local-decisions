import SoftShelteringPoissonRain.Rods.GapIntensity
import SoftShelteringPoissonRain.Projected.Poisson

/-! # The joint Poisson count law and decisions of the unmarked unit-rod rain -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Rods
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real


open Pocket (information forget_info arrivals)

theorem unmark_injective (X) (h : Distinct X) : InjOn unmark X :=
  fun _ hp _ hq he => h hp hq (congrArg (fun u : ℝ × ℝ => u.2) he)

theorem line_counts : Projected.PoissonCounts storm intensityLine traceLine :=
  Projected.poisson_projection (lane_meas.preimage measurable_fst) unit_intensity unmark_injective

def lineRecord (t : ℝ) (ω : Sample) := traceLine ω ∩ {p | p.2 ≤ t}

def embed (p : ℝ × ℝ) : Atom := ((0,(p.1,0)),p.2)

theorem line_record (t ω) :
    observation t ω = embed '' lineRecord t ω ∧ lineRecord t ω = unmark '' observation t ω := by
  have he : observation t ω = embed '' lineRecord t ω := by
    rw [observation_cut]
    ext p
    constructor
    · rintro ⟨⟨q,hq,rfl⟩,ht⟩
      exact ⟨unmark q,⟨mem_image_of_mem _ hq,ht⟩,rfl⟩
    · rintro ⟨_,⟨⟨q,hq,rfl⟩,ht⟩,rfl⟩
      exact ⟨⟨q,hq,rfl⟩,ht⟩
  refine ⟨he,?_⟩
  rw [he,image_image,show (fun x => unmark (embed x)) = id from rfl,image_id]

theorem line_history (t) : history t = information (lineRecord t) := by
  apply le_antisymm
  · have he : observation t = (fun X => embed '' X) ∘ lineRecord t :=
      funext fun ω => (line_record t ω).1
    rw [history,he]
    exact forget_info _ _
  · have he : lineRecord t = (fun X => unmark '' X) ∘ observation t :=
      funext fun ω => (line_record t ω).2
    rw [he]
    exact forget_info _ _

def rodTable (ω : Sample) := unmark '' accepted (raw ω)

theorem unmarked_rule :
    ∀ᵐ ω ∂storm, ∀ p ∈ traceLine ω, p ∈ rodTable ω ↔
      ∀ q ∈ rodTable ω, q.2 < p.2 → 1 ≤ |p.1-q.1| := by
  filter_upwards [good] with ω h
  rintro _ ⟨a,⟨ha,hd⟩,rfl⟩
  constructor
  · rintro ⟨b,hb,he⟩ _ ⟨q,hq,rfl⟩ ht
    obtain rfl := unmark_injective _ h.2.1 hb.1 ha he
    exact (rule h hb.1 hb.2.1).mp hb.2 q hq ht
  · intro hu
    exact ⟨a,⟨ha,(rule h ha hd).mpr fun q hq => hu _ (mem_image_of_mem _ hq)⟩,rfl⟩

theorem unmarked_hit (z ω) :
    ω ∈ terminal z ↔ ∃ p ∈ rodTable ω, p.1 ∈ Ioo (z-1) z := by
  change (¬ ∀ p ∈ accepted (raw ω), coord p ∉ Ioo (z-1) z) ↔ _
  push Not
  exact ⟨fun ⟨p,hp,h⟩ => ⟨_,mem_image_of_mem _ hp,h⟩,
    by rintro ⟨_,⟨p,hp,rfl⟩,he⟩; exact ⟨p,hp,he⟩⟩

theorem line_posterior (z : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    {ω | ENNReal.ofReal t < decisionAt z ω} =ᵐ[storm]
      {ω | storm[(terminal z).indicator (1 : Sample → ℝ) | information (lineRecord t)] ω ∈
        Ioo (0:ℝ) 1} := by
  rw [← line_history]
  exact both_fates z ht

end RsaFormal.ForceFront.Rods
