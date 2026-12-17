import SoftShelteringPoissonRain.Rods.Rain

/-! # Hitting and missing a left-endpoint interval -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Rods
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

variable {X : Sky} {p q : Atom} {a b t : ℝ}

/-- Finite even at infinite time, by disjointness and the integer grid. -/
theorem local_finite (h : Good X) (a b : ℝ) :
    {p ∈ accepted X | coord p ∈ Icc a b}.Finite := by
  refine Set.Finite.of_injOn (f := fun p => ⌊coord p⌋) ?_ ?_
    (Set.finite_Icc ⌊a⌋ ⌊b⌋)
  · exact fun _ hp => ⟨Int.floor_mono hp.2.1,Int.floor_mono hp.2.2⟩
  · intro p hp q hq he
    by_contra hn
    have hh : |coord p-coord q| < 1 := by
      have he' : (⌊coord p⌋:ℝ) = (⌊coord q⌋:ℝ) := congrArg Int.cast he
      rw [abs_lt]
      constructor <;> linarith [Int.floor_le (coord p),Int.floor_le (coord q),
        Int.lt_floor_add_one (coord p),Int.lt_floor_add_one (coord q)]
    exact hh.not_ge (separated h hp.1 hq.1 hn)

def voidIn (a b : ℝ) (X : Sky) := ∀ p ∈ accepted X, coord p ∉ Ioo a b

def silent (a b t : ℝ) (X : Sky) := voidIn a b (past t X)

def emptyAt (a b t : ℝ) := {ω | silent a b t (raw ω)}

def Q (a b t : ℝ) := storm.real (emptyAt a b t)

theorem silent_iff (h : Good X) :
    silent a b t X ↔ ∀ p ∈ accepted X, p.2 < t → coord p ∉ Ioo a b := by
  rw [silent,voidIn,accepted_past h]
  exact ⟨fun h p hp ht => h p ⟨hp,ht⟩,fun h p hp => h p hp.1 hp.2⟩

theorem void_meas {E : Type} [MeasurableSpace E] {a b : E → ℝ} {f : E → Sample}
    (ha : Measurable a) (hb : Measurable b) (hf : Measurable f) :
    Measurable (fun x => voidIn (a x) (b x) (raw (f x))) := by
  have he (x : E) : voidIn (a x) (b x) (raw (f x)) ↔
      ∀ p ∈ raw (f x), won (raw (f x)) p → coord p ∉ Ioo (a x) (b x) :=
    ⟨fun h p hp hw => h p ⟨hp,hw⟩,fun h p hp => h p hp.1 hp.2⟩
  simp_rw [he]
  exact all_marks hf (P := fun x p => won (raw (f x)) p → coord p ∉ Ioo (a x) (b x))
    ((won_meas.comp ((hf.comp measurable_fst).prodMk measurable_snd)).imp
      (((measurableSet_lt (ha.comp measurable_fst) (coord_meas.comp measurable_snd)).mem.and
        (measurableSet_lt (coord_meas.comp measurable_snd) (hb.comp measurable_fst)).mem).not))

theorem cut_joint : Measurable (fun z : ℝ × Sample => cut (Saturation.earlier z.1) z.2) := by
  have hm := keep_joint (D := Saturation.earlier)
    (measurableSet_lt measurable_snd.snd measurable_fst)
  exact Measurable.of_eval fun k =>
    hm.comp (measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd))

theorem silent_meas {E : Type} [MeasurableSpace E] {a b t : E → ℝ} {f : E → Sample}
    (ha : Measurable a) (hb : Measurable b) (ht : Measurable t) (hf : Measurable f) :
    Measurable (fun x => silent (a x) (b x) (t x) (raw (f x))) := by
  simpa only [silent,past,Function.comp_apply,raw_cut] using
    void_meas ha hb (cut_joint.comp (ht.prodMk hf))

theorem empty_meas (a b t) : MeasurableSet (emptyAt a b t) :=
  (silent_meas measurable_const measurable_const measurable_const measurable_id).setOf

theorem Q_meas {E : Type} [MeasurableSpace E] {a b t : E → ℝ}
    (ha : Measurable a) (hb : Measurable b) (ht : Measurable t) :
    Measurable (fun x => Q (a x) (b x) (t x)) :=
  (measurable_measure_prodMk_left (ν := storm)
    (silent_meas (ha.comp measurable_fst) (hb.comp measurable_fst)
      (ht.comp measurable_fst) measurable_snd).setOf).ennreal_toReal

theorem Q_bounds (a b t) : Q a b t ∈ Icc (0:ℝ) 1 :=
  ⟨measureReal_nonneg,measureReal_le_one⟩

theorem Q_zero (a b : ℝ) : Q a b 0 = 1 := by
  have he : emptyAt a b 0 =ᵐ[storm] univ := by
    filter_upwards [good] with ω h
    exact propext (iff_true_intro ((silent_iff h).mpr fun p hp h₀ =>
      (h₀.not_ge (le_of_lt (h.2.2 hp.1).2)).elim))
  rw [Q,measureReal_congr he,probReal_univ]

theorem Q_anti (a b : ℝ) : Antitone (Q a b) := by
  intro s t hst
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [good] with ω h he
  exact (silent_iff h).mpr (fun p hp ht => (silent_iff h).mp he p hp (ht.trans_le hst))

end RsaFormal.ForceFront.Rods
