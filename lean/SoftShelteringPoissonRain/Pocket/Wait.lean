import SoftShelteringPoissonRain.Pocket.Guarantee

/-! # The waiting time for each fixed protected opening -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Pocket
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

variable {a : Box} {t u : ℝ} {Y : Sky}

def delayTo (a : Box) (t : ℝ) (Y : Sky) := sInf
  ((fun p : Atom => ENNReal.ofReal (p.2-t)) '' (Y ∩ space (hole a)))

def wait (a : Box) (t : ℝ) (y : Sample) := (delayTo a t (raw y)).toReal

def First (a : Box) (Y : Sky) (p : Atom) :=
  p ∈ Y ∧ p.1 ∈ hole a ∧ ∀ q ∈ Y, q.1 ∈ hole a → p.2 ≤ q.2

theorem delay_iff (a : Box) (Y : Sky) (t) (b : ℝ≥0∞) :
    delayTo a t Y < b ↔ ∃ p ∈ Y, p.1 ∈ hole a ∧ ENNReal.ofReal (p.2-t) < b := by
  rw [delayTo,sInf_lt_iff]
  exact ⟨by rintro ⟨_,⟨p,hp,rfl⟩,h⟩; exact ⟨p,hp.1,hp.2,h⟩,
    fun ⟨p,hp,ha,h⟩ => ⟨_,⟨p,⟨hp,ha⟩,rfl⟩,h⟩⟩

theorem delay_meas (a : Box) (t : ℝ) :
    Measurable (fun y => delayTo a t (raw y)) := by
  apply measurable_of_Iio
  intro b
  simp only [preimage,Iio,mem_ofPred_eq,delay_iff]
  exact (search measurable_id (P := fun _ p =>
    p.1 ∈ hole a ∧ ENNReal.ofReal (p.2-t) < b)
    (((hole_meas a).mem.comp measurable_snd.fst).and
      (measurableSet_lt (measurable_snd.snd.sub measurable_const).ennreal_ofReal measurable_const).mem)).setOf

theorem first_exists (h : Valid a) (ht : 0 ≤ t) :
    ∀ᵐ y ∂fresh plane t, ∃ p, First a (raw y) p := by
  have hp : 0 < poseMeasure (hole a) := (ENNReal.toReal_pos_iff.mp h.pos).1
  filter_upwards [future_hit (hole_meas a) (hole_bounded a) (fun _ h => h.1.1) ht hp,
    aligned ((intensity plane).restrict (earlier t)ᶜ),fresh_strict plane t] with y hy h₁ h₂
  obtain ⟨q,hq,hq'⟩ := hy
  obtain ⟨p,hp,hp',he⟩ := Positive.first_exists (D := hole a) (u := t) (v := q.2+1)
    (hole_bounded a) h₁ hq ⟨hq',h₂ _ hq,by linarith⟩
  exact ⟨p,hp,hp'.1.1,fun r hr hr' => le_of_not_gt fun h =>
    hp'.2 r hr ⟨hr',h₂ _ hr,h⟩⟩

theorem First.time {p : Atom} (hf : First a Y p) (t) :
    delayTo a t Y = ENNReal.ofReal (p.2-t) := by
  refine le_antisymm (sInf_le ⟨p,⟨hf.1,hf.2.1⟩,rfl⟩) (le_sInf ?_)
  rintro _ ⟨q,hq,rfl⟩
  exact ENNReal.ofReal_le_ofReal (sub_le_sub (hf.2.2 q hq.1 hq.2) le_rfl)

theorem First.quiet_iff {p : Atom} (hf : First a Y p) (u : ℝ) :
    quiet a u Y ↔ u ≤ p.2 :=
  ⟨fun h => le_of_not_gt fun he => h _ hf.1 he hf.2.1,
    fun h q hq he hc => he.not_ge (h.trans (hf.2.2 q hq hc))⟩

theorem First.wait_eq {y} {p : Atom} (hf : First a (raw y) p) (he : t < p.2) :
    wait a t y = p.2 - t := by
  rw [wait,hf.time,ENNReal.toReal_ofReal (sub_nonneg.mpr he.le)]

theorem wait_tail (h : Valid a) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    fresh plane t {y | u ≤ wait a t y} = noArrival (size a) u := by
  have he : {y | u ≤ wait a t y} =ᵐ[fresh plane t]
      {y | ∀ p ∈ raw y, p ∉ hole a ×ˢ Ioo t (t+u)} := by
    filter_upwards [first_exists h ht,fresh_strict plane t] with y hy hs
    obtain ⟨p,hp⟩ := hy
    apply propext
    rw [hp.wait_eq (hs _ hp.1)]
    exact ⟨fun he q hq hh => hh.2.2.not_ge ((by linarith : t+u ≤ p.2).trans (hp.2.2 q hq hh.1)),
      fun hh => le_sub_iff_add_le'.mpr (le_of_not_gt fun he =>
        hh p hp.1 ⟨hp.2.1,hs _ hp.1,he⟩)⟩
  rw [measure_congr he]
  exact future_void (hole_meas a) (hole_bounded _) (fun _ h => h.1.1) ht hu

theorem wait_mean (h : Valid a) (ht : 0 ≤ t) :
    (∫⁻ y, delayTo a t (raw y) ∂fresh plane t) = ENNReal.ofReal (1 / size a) := by
  have hm : Measurable (wait a t) := (delay_meas _ _).ennreal_toReal
  have he : ∀ᵐ y ∂fresh plane t, delayTo a t (raw y) = ENNReal.ofReal (wait a t y) := by
    filter_upwards [first_exists h ht] with y hy
    obtain ⟨p,hp⟩ := hy
    rw [wait,hp.time,ENNReal.ofReal_toReal ENNReal.ofReal_ne_top]
  rw [lintegral_congr_ae he,lintegral_eq_lintegral_meas_le (f := wait a t) _
    (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) hm.aemeasurable,← exponential h.pos]
  exact setLIntegral_congr_fun measurableSet_Ioi fun _ hu => wait_tail h ht (le_of_lt hu)

end RsaFormal.ForceFront.Pocket
