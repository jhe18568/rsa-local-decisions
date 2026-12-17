import SoftShelteringPoissonRain.Pocket.Protected

/-! # A centered pocket certifies a hit, with an explicit free volume -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Pocket
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

variable {a : Box} {z : Point} {Y : State}

theorem Valid.volume_bounds (h : Valid a) :
    π*gap a^2 ≤ size a ∧ size a ≤ 36*π*gap a^2 := by
  constructor
  · rw [← ball_real (origin a) h.small.1.le]
    exact measureReal_mono (fun _ hp => h.available hp) (hole_bounded a).measure_lt_top.ne
  · have hf := (ball_mass (origin a) (show 0 ≤ 6*gap a by linarith [h.small.1])).trans_ne
      ENNReal.ofReal_ne_top
    apply (measureReal_mono (show hole a ⊆ ball (origin a) (6*gap a) from inter_subset_left) hf).trans_eq
    rw [ball_real _ (by linarith [h.small.1])]
    ring

theorem Valid.pos (h : Valid a) : 0 < size a :=
  (mul_pos pi_pos (pow_pos h.small.1 2)).trans_le h.volume_bounds.1

theorem center_covers (h : Valid a) (hd : euclid (origin a) z < 1/8) :
    hole a ⊆ (query z).C := by
  rw [target_set]
  exact fun p hp => ⟨hp.1.1,(euclid_tri p.2 (origin a) z).trans_lt
    (by linarith [hp.1.2,h.small.2])⟩

theorem center_live (h : Fits z a) (hd : euclid (origin a) z < 1/8)
    (hl : Legal (arena z) Y) (hi : present a Y) (hw : waiting a Y) :
    (query z).V Y = hole a ∧ (query z).v Y = poseMeasure (hole a) := by
  have he := (available_cover h hl hi hw).trans
    (inter_eq_self_of_subset_left (center_covers h.1 hd))
  exact ⟨he,by rw [Zone.v,he,local_measure (fun _ hp => h.hole_in hp)]⟩

theorem no_rival (h : Fits z a) (hd : euclid (origin a) z < 1/8)
    (hi : present a Y) {p q} (hp : p ∈ hole a) (hq : q ∈ (query z).D Y) :
    ¬ (arena z).collide p q := by
  intro hc
  have h' := h.1.only_block hp hq.2.1.1 (avoids hq.2 hi) hc
  exact (query z).H_out hq.1 (center_covers h.1 hd h')

theorem all_zero (h : Fits z a) (hd : euclid (origin a) z < 1/8)
    (hl : Legal (arena z) Y) (hi : present a Y) (hw : waiting a Y) (n : ℕ) :
    (query z).J Y n = 0 := by
  let Z := query z
  obtain ⟨he,hv⟩ := center_live h hd hl hi hw
  have hp : 0 < Z.v Y := hv.symm ▸ ENNReal.toReal_pos_iff.mp h.1.pos |>.1
  have hx : Z.witness Y n = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x h'
    have he' : Z.V (Y ∪ cfg ⟨n,x⟩) = Z.V Y := by
      rw [Zone.V_join]
      refine Subset.antisymm (fun _ hp => hp.1) fun p h₁ => ⟨h₁,?_⟩
      intro q hq
      obtain ⟨i,rfl⟩ := (cfg_mem _ _).mp hq
      exact no_rival h hd hi (he.subset h₁) (h'.1 i)
    have hz : Z.v (Y ∪ cfg ⟨n,x⟩) = 0 := h'.2.2
    rw [Zone.v,he'] at hz
    exact hp.ne' hz
  change Z.J Y n = 0
  rw [Zone.J,hx,measure_empty]

theorem centered (h : Fits z a) (hd : euclid (origin a) z < 1/8)
    (hl : Legal (arena z) Y) (hi : present a Y) (hw : waiting a Y) : Y ∈ (query z).G := by
  obtain ⟨_,hv⟩ := center_live h hd hl hi hw
  refine ⟨?_,?_⟩
  · rw [hv]; exact (ENNReal.toReal_pos_iff.mp h.1.pos).1
  · rintro ⟨n,_,hj⟩
    exact hj.ne' (all_zero h hd hl hi hw n)

end RsaFormal.ForceFront.Pocket
