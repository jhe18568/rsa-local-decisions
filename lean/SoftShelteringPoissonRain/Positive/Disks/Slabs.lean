import SoftShelteringPoissonRain.Positive.Disks.Two

/-! # Pricing two ordered labels in a single space-time partition -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

open Real

def deadline (D : Set Pose) (s : ℝ) := space D ∩ earlier s
def phases (D E : Set Pose) (s t : ℝ) := deadline D s ∪ (E ×ˢ Ico s t)

variable {D E : Set Pose} {s t : ℝ} {S : Scene} {p q : Pose} {Q : Task}

theorem phases_price (hm : MeasurableSet E) (hd : poseMeasure D ≠ ⊤)
    (he : poseMeasure E ≠ ⊤) (hs : 0 < s) (ht : s < t) :
    base (phases D E s t) =
      ENNReal.ofReal (poseMeasure.real D * s + poseMeasure.real E * (t-s)) := by
  have hdis : Disjoint (deadline D s) (E ×ˢ Ico s t) :=
    Set.disjoint_left.mpr fun _ h h' => h'.2.1.not_gt h.2
  have hc : times (Ico s t) = ENNReal.ofReal (t-s) := by
    rw [measure_congr Ioo_ae_eq_Ico.symm,times,Measure.restrict_apply' measurableSet_Ioi,
      inter_eq_self_of_subset_left (show Ioo s t ⊆ Ioi 0 from fun _ h => hs.trans h.1),Real.volume_Ioo]
  rw [phases,measure_union hdis (hm.prod measurableSet_Ico),deadline,slab_volume,
    split_base,Measure.prod_prod,hc,ENNReal.ofReal_add (mul_nonneg measureReal_nonneg hs.le)
      (mul_nonneg measureReal_nonneg (sub_nonneg.mpr ht.le)),
    ENNReal.ofReal_mul measureReal_nonneg,ENNReal.ofReal_mul measureReal_nonneg,
    measureReal_def,measureReal_def,ENNReal.ofReal_toReal hd,ENNReal.ofReal_toReal he]

theorem phase_decay (hm : MeasurableSet E) (hd : poseMeasure D ≠ ⊤)
    (he : poseMeasure E ≠ ⊤) (hs : 0 < s) (ht : s < t) :
    decay (base (phases D E s t)) =
      noArrival (poseMeasure.real D) s * noArrival (poseMeasure.real E) (t-s) := by
  rw [phases_price hm hd he hs ht,decay_finite ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (add_nonneg (mul_nonneg measureReal_nonneg hs.le)
      (mul_nonneg measureReal_nonneg (sub_nonneg.mpr ht.le))),
    neg_add,exp_add,ENNReal.ofReal_mul (exp_pos _).le]
  rfl

theorem phase_gain (h : Q.A = deadline D t) (hp : Q.plain) (hf : poseMeasure D ≠ ⊤)
    (hm : MeasurableSet D) (S : Scene) (p : Pose) (hs : 0 < s) (ht : s < t) :
    Q.weight S {(p,s)} =
      noArrival (poseMeasure.real D) s * noArrival (poseMeasure.real (D \ ban S p)) (t-s) := by
  have he : Q.forbidden S {(p,s)} = phases D (D \ ban S p) s t := by
    ext y
    simp only [Task.forbidden,h,phases,deadline,mem_ofPred_eq,mem_union,
      mem_inter_iff,Saturation.earlier,mem_prod,space,mem_preimage,mem_Ico,Set.mem_sdiff,
      ban,stops,mem_singleton_iff,exists_eq_left]
    rcases lt_or_ge y.2 s with hh|hh
    · simp [hh,hh.not_ge,hh.trans ht]
    · simp [hh,hh.not_gt,and_assoc,and_comm]
  rw [Task.weight,ite_eq_left (show Q.asks {(p,s)} from .inl hp),Task.price,he]
  exact phase_decay (hm.diff (ban_meas _ _)) hf (measure_ne_top_of_subset sdiff_subset hf) hs ht

def spread (a b s t : ℝ) :=
  if s < t then noArrival a s * noArrival b (t-s) else 0

theorem spread_meas (a b : ℝ) :
    Measurable (fun z : ℝ × ℝ => spread a b z.1 z.2) :=
  Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
    (((noArrival_meas _).comp measurable_fst).mul
      ((noArrival_meas _).comp (measurable_snd.sub measurable_fst))) measurable_const

theorem spread_inner {a b : ℝ} (hb : 0 < b) (hs : 0 < s) :
    (∫⁻ t, spread a b s t ∂times) = noArrival a s * ENNReal.ofReal (1/b) := by
  have he : (fun t => spread a b s t) =
      (Ioi s).indicator (fun t => noArrival a s * noArrival b (t-s)) := by
    ext; simp [spread,indicator]
  have hm := (measurePreserving_add_right (volume : Measure ℝ) s).restrict_preimage
    (measurableSet_Ioi (a := s))
  rw [show (fun x => x+s) ⁻¹' Ioi s = Ioi 0 by ext; simp] at hm
  rw [he,lintegral_indicator measurableSet_Ioi,times,Measure.restrict_restrict_of_subset
    (Ioi_subset_Ioi hs.le),← hm.lintegral_comp (f := fun t => noArrival a s * noArrival b (t-s))
      (measurable_const.mul ((noArrival_meas b).comp (measurable_id.sub measurable_const)))]
  simp only [add_sub_cancel_right]
  rw [lintegral_const_mul _ (noArrival_meas _),← exponential hb]

theorem spread_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫⁻ s, ∫⁻ t, spread a b s t ∂times ∂times) = ENNReal.ofReal (1/a * (1/b)) := by
  have he : ∀ᵐ s ∂times, (∫⁻ t, spread a b s t ∂times) =
      noArrival a s * ENNReal.ofReal (1/b) :=
    (ae_restrict_mem (μ := volume) measurableSet_Ioi).mono fun _ h => spread_inner hb h
  rw [lintegral_congr_ae he,lintegral_mul_const _ (noArrival_meas _),exponential ha,
    ENNReal.ofReal_mul (by positivity : 0 ≤ 1/a)]

end RsaFormal.ForceFront.Positive
