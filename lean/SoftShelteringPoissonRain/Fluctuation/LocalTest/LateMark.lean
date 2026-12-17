import SoftShelteringPoissonRain.Fluctuation.LocalTest.PositiveVolume
import SoftShelteringPoissonRain.Pocket.Rain

/-! # Necessity for every ambient exterior sharing the nine cells -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

namespace Test

variable {S : Scene} {D B : Set Pose} {X Y : Sky} {t : ℝ} {ω : Sample} {p : Atom}

/-- All direct blockers of centre marks lie in B. The input X may be
cropped in any manner outside B, even as a function of the whole sample. -/
theorem late_mark (hb : Bornology.IsBounded B) (hd : D ⊆ B)
    (hr : ∀ x ∈ D, ∀ y ∈ Prod.fst '' raw ω, S.collide x y → y ∈ B)
    (ha : Aligned ω) (h : RegularRain S univ (raw ω)) (hc : clean S D t (raw ω))
    (hx : X ⊆ raw ω) (hi : raw ω ∩ space B ⊆ X)
    (hp : p ∈ winnersAt S X) (hd' : p.1 ∈ D) (ht : t ≤ p.2) : bad S B D t (raw ω) := by
  let Y := winnersAt S X ∩ (B ×ˢ Ioo 0 t)
  have hy : Y ⊆ raw ω := fun _ h => hx h.1.1
  have hf : Y.Finite := (ha.locally_finite (hb.prod
    (isCompact_Icc.isBounded.subset (Ioo_subset_Icc_self (a := 0) (b := t))))).subset
      (subset_inter hy inter_subset_right)
  have hw := h.sub hx
  refine ⟨Y,hy,hf,inter_subset_right,fun _ h₁ _ h₂ => winners_compatible hw.1 hw.2.1 h₁.1 h₂.1,?_,
    hc.positive hf hy (fun _ h => h.2.2.2) (hx hp.1) ht ⟨hd',?_⟩⟩
  · rintro q hq ⟨hq',hu,hv⟩
    have hh := hi (show q ∈ raw ω ∩ space B from ⟨hq,hd hq'⟩)
    by_cases he : chosen S X q
    · exact ⟨q,⟨⟨hh,he⟩,hd hq',hu,hv⟩,le_rfl,self_hit S _⟩
    rw [decision hw.1 hh] at he
    push Not at he
    obtain ⟨a,ha,he,hw'⟩ := he
    exact ⟨a,⟨⟨ha,hw'⟩,hr _ hq' _ ⟨a,hx ha,rfl⟩ he.2,(hw.2.2 ha).2,he.1.trans hv⟩,
      he.1.le,he.2⟩
  · exact fun q hq => winners_compatible hw.1 hw.2.1 hp hq.1 fun e =>
      ht.not_gt (e.symm ▸ (show q.2 < t from hq.2.2.2))

theorem test_uniform (hb' : Bornology.IsBounded B)
    (hd : MeasurableSet D) (hs : D ⊆ B)
    (hr : ∀ x ∈ D, ∀ y ∈ plane, S.collide x y → y ∈ B) (t : ℝ)
    :
    ∀ᵐ ω ∂storm, ∀ X ⊆ raw ω, raw ω ∩ space B ⊆ X →
      ∀ p ∈ winnersAt S X, p.1 ∈ D → t ≤ p.2 → bad S B D t (raw ω) := by
  have hplane : ∀ᵐ ω ∂storm, raw ω ⊆ space plane := by
    rw [← Pocket.plane_law]
    exact (raw_inside plane_meas).mono fun _ h _ hp => (h hp).1
  filter_upwards [aligned base,regular S MeasurableSet.univ,clean_ae S hd t,hplane]
    with ω ha hw hc hp X hx hi p hm hm' ht
  exact late_mark hb' hs (fun x h y hy => hr x h y
    (by obtain ⟨a,ha,rfl⟩ := hy; exact hp ha)) ha hw hc hx hi hm hm' ht

end Test

end RsaFormal.ForceFront.Fluctuation
