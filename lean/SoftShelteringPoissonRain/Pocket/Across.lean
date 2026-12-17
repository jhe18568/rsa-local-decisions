import SoftShelteringPoissonRain.Pocket.Certain

/-! # Two subdisks certifying opposite outcomes in a straddling opening -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Pocket
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

variable {a : Box} {z : Point} {Y : State}

def crosses (z : Point) (a : Box) := |euclid (origin a) z - 1/2| < gap a / 4

def patch (p : Point) (s : ℝ) := ball p (s/4)

theorem patches (ha : Valid a) (hd : crosses z a) :
    ∃ x y, patch x (gap a) ⊆ hole a ∩ (query z).C ∧
      patch y (gap a) ⊆ hole a \ (query z).C := by
  rw [target_set]
  let r := euclid z (origin a)
  have he : |r-1/2| < gap a/4 := by unfold r; rw [euclid_sym]; exact hd
  obtain ⟨h₁,h₂⟩ := abs_lt.mp he
  have hs := ha.small.1
  have hs' := ha.small.2
  have hr : gap a/2 < r := by linarith
  obtain ⟨u,hu⟩ := orbit_exists (origin a) z
  change z = orbit (origin a) r u at hu
  let x := orbit (origin a) (gap a/2) u
  let y := orbit (origin a) (gap a/2) (u+π)
  have hx : euclid x (origin a) = gap a/2 := orbit_dist _ (by positivity) _
  have hy : euclid y (origin a) = gap a/2 := orbit_dist _ (by positivity) _
  have ex : euclid x z = r-gap a/2 := by
    rw [← sq_eq_sq₀ (euclid_nn _ _) (sub_nonneg.mpr hr.le)]
    rw [hu]
    rw [law_cos,sub_self,cos_zero]; ring
  have ey : euclid y z = r+gap a/2 := by
    rw [← sq_eq_sq₀ (euclid_nn _ _) (by linarith : 0 ≤ r+gap a/2)]
    rw [hu]
    rw [law_cos,add_sub_cancel_left,cos_pi]; ring
  have hv (q) (hq : euclid q (origin a) = gap a/2) : patch q (gap a) ⊆ hole a :=
    fun p h => ha.available ⟨h.1,(euclid_tri p.2 q _).trans_lt (by linarith [h.2])⟩
  refine ⟨x,y,fun p h => ⟨hv x hx h,h.1,?_⟩,fun p h => ⟨hv y hy h,?_⟩⟩
  · linarith [euclid_tri p.2 x z,h.2]
  · intro hp
    have ht := euclid_tri y p.2 z
    rw [euclid_sym y p.2] at ht
    linarith [hp.2,h.2]

theorem patch_volume (x : Point) {s : ℝ} (hs : 0 < s) :
    poseMeasure (patch x s) = ENNReal.ofReal (π*s^2/16) := by
  rw [patch,ball_mass x (by positivity)]
  congr 1; ring

theorem subdisk (h : Fits z a) (hl : Legal (arena z) Y) (hi : present a Y) (hw : waiting a Y)
    {x y : Point} (hx : patch x (gap a) ⊆ hole a ∩ (query z).C)
    (hy : patch y (gap a) ⊆ hole a \ (query z).C) :
    ENNReal.ofReal (π*gap a^2/16) ≤ (query z).v Y ∧
    ENNReal.ofReal (π*gap a^2/16) ≤ (query z).J Y 1 := by
  have h₁ := available_cover h hl hi hw
  have hx' : patch x (gap a) ⊆ (query z).V Y := hx.trans h₁.symm.subset
  have hy' : patch y (gap a) ⊆ (arena z).F := fun _ hp => h.hole_in (hy hp).1
  have h₂ : 0 < poseMeasure (patch x (gap a)) := by
    rw [patch_volume x h.1.small.1]
    have := h.1.small.1
    positivity
  obtain ⟨p,hp⟩ := nonempty_of_measure_ne_zero h₂.ne'
  constructor
  · rw [← patch_volume x h.1.small.1,← local_measure (hx'.trans
      (inter_subset_left.trans (query z).sub))]
    exact measure_mono hx'
  · let A := univ.pi fun _ : Fin 1 => patch y (gap a)
    have hm : iidArray (arena z).window.μ 1 A = ENNReal.ofReal (π*gap a^2/16) := by
      simp [A,iidArray,Measure.pi_pi,local_measure hy',patch_volume _ h.1.small.1]
    rw [← hm]
    apply measure_mono
    intro f hf
    have hd i := hy (hf i trivial)
    refine ⟨fun i => ⟨⟨⟨hy' (hf i trivial),(hd i).2⟩,p,(hx hp).2,
      h.1.clique (hd i).1 (hx hp).1⟩,unblocked h hl hi hw (hd i).1⟩,
      fun _ _ he => (he (Subsingleton.elim _ _)).elim,?_⟩
    rw [Zone.v,Zone.V_join]
    exact measure_mono_null (t := ∅) (fun q hq => (hq.2 (f 0)
      ((cfg_mem _ _).mpr ⟨0,rfl⟩) (h.1.clique (h₁.subset hq.1).1 (hd 0).1)).elim) measure_empty

theorem undecided (h : Fits z a) (hd : crosses z a) (hl : Legal (arena z) Y)
    (hi : present a Y) (hw : waiting a Y) : Y ∈ (query z).A := by
  obtain ⟨x,y,hx,hy⟩ := patches h.1 hd
  obtain ⟨hv,hj⟩ := subdisk h hl hi hw hx hy
  have hp : 0 < ENNReal.ofReal (π*gap a^2/16) := by have := h.1.small.1; positivity
  exact ⟨hp.trans_le hv,1,by decide,hp.trans_le hj⟩

end RsaFormal.ForceFront.Pocket
