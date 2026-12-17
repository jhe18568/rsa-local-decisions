import SoftShelteringPoissonRain.Rods.Barriers

/-! # Zero, one and strictly intermediate continuation probabilities -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Rods
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

variable {X Y : Sky} {x : Sample} {z t : ℝ}

theorem no_new_endpoints (x : Sample) (t : ℝ) :
    ∀ᵐ y ∂fresh univ t, ∀ p ∈ raw x, ∀ q ∈ raw y, |coord q-coord p| ≠ 1 := by
  have h := avoid_pos (base.restrict (Saturation.earlier t)ᶜ)
    (Measure.restrict_le_self.trans Measure.restrict_le_self)
  refine (ae_ball_iff (raw_countable x)).mpr fun p _ => ?_
  filter_upwards [h (coord p-1),h (coord p+1)] with y ha hb
  intro q hq he
  rcases abs_eq (by norm_num : (0:ℝ) ≤ 1) |>.mp he with h|h
  · exact hb q hq (by linarith)
  · exact ha q hq (by linarith)

theorem new_hit (h : continues t X Y)
    (hn : ∀ p ∈ X, ∀ q ∈ Y, |coord q-coord p| ≠ 1) (hh : hit z (X ∪ Y)) :
    hit z X ∨ active z X := by
  obtain ⟨q,hq,hz⟩ := hit_iff.mp hh
  by_cases hp : q ∈ accepted X
  · exact .inl (hit_iff.mpr ⟨q,hp,hz⟩)
  have hy := hq.1.resolve_left (fun he => hp (h.persist.symm.subset ⟨hq,h.1.1 he⟩))
  exact .inr ⟨coord q,hz,fun p hp' => lt_of_le_of_ne
    (separated h.2.2 hq (h.keep hp') (by rintro rfl; contradiction)) (hn p hp'.1 q hy).symm⟩

theorem guaranteed (ht : 0 ≤ t) (hr : Good X) (hc : clean z X) (ha : active z X)
    (hd : ¬ undecided z X) (hf : ∀ᵐ y ∂fresh univ t, continues t X (raw y)) :
    ∀ᵐ y ∂fresh univ t, hit z (X ∪ raw y) := by
  obtain ⟨a,b,hl,hab,hu,hs⟩ := active_open hr ha
  have hp : 0 < poseMeasure (strip a b) := by
    rw [strip_mass]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  filter_upwards [hf,future_hit (strip_meas a b) (strip_bounded _ _) (subset_univ _) ht hp]
    with y h hh
  obtain ⟨p,hp,hp'⟩ := hh
  by_contra hn
  obtain ⟨hlane,hx⟩ := strip_iff.mp hp'
  have he : coord p ∈ Ioo (z-1) z := ⟨hl.trans_lt hx.1,hx.2.trans_le hu⟩
  have hv := protected_sides h.2.2 hc h.keep ha hd hn he (hs _ hx)
  exact hn (hit_iff.mpr ⟨p,⟨.inr hp,(rule h.2.2 (.inr hp) hlane).mpr
    fun q hq _ => (hv q hq).le⟩,he⟩)

def outcome (z : ℝ) (X : Sky) := {y | hit z (X ∪ raw y)}

def chance (z t : ℝ) (X : Sky) := (fresh univ t).real (outcome z X)

def lower (z : ℝ) (X : Sky) := hit z X ∨ (active z X ∧ ¬ undecided z X)

def upper (z : ℝ) (X : Sky) := hit z X ∨ active z X

theorem meet (hr : Good X) (hc : clean z X) :
    (lower z X ↔ upper z X) ↔ ¬ undecided z X := by
  constructor
  · intro he h
    have ha := undecided_active hr hc h
    exact (he.mpr (.inr ha)).elim (fun h => hit_closed h ha) (fun h' => h'.2 h)
  · exact fun hn => or_congr Iff.rfl (and_iff_left hn)

theorem hit_meas (z : ℝ) : MeasurableSet {ω | hit z (raw ω)} :=
  (void_meas measurable_const measurable_const measurable_id).not.setOf

theorem outcome_joint (z : ℝ) : MeasurableSet {v : Sample × Sample | v.2 ∈ outcome z (raw v.1)} :=
  (union_meas (P := hit z) (hit_meas z).mem).setOf

theorem outcome_meas (z : ℝ) (x : Sample) : MeasurableSet (outcome z (raw x)) :=
  (outcome_joint z).preimage (measurable_prodMk_left (x := x))

theorem chance_meas (z t) : Measurable (fun x => chance z t (raw x)) :=
  (measurable_measure_prodMk_left (ν := fresh univ t) (outcome_joint z)).ennreal_toReal

theorem classify (ht : 0 ≤ t) (hr : Good (raw x)) (hc : clean z (raw x))
    (hf : ∀ᵐ y ∂fresh univ t, continues t (raw x) (raw y)) :
    (0 < chance z t (raw x) ↔ upper z (raw x)) ∧
    (chance z t (raw x) = 1 ↔ lower z (raw x)) ∧
    (chance z t (raw x) ∈ Ioo (0:ℝ) 1 ↔ undecided z (raw x)) := by
  have hp : chance z t (raw x) ≤ 1 := measureReal_le_one
  obtain ⟨h₁,h₂⟩ := force_both ht hr hc hf
  have hu : 0 < chance z t (raw x) ↔ upper z (raw x) := by
    rw [chance,measureReal_def,ENNReal.toReal_pos_iff,and_iff_left (measure_lt_top _ _)]
    constructor
    · intro h
      by_contra hn
      apply h.ne'
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hf,no_new_endpoints x t] with y hy he
      exact fun hh => hn (new_hit hy he hh)
    · rintro (hh|ha)
      · obtain ⟨p,hp,he⟩ := hit_iff.mp hh
        refine lt_of_lt_of_le (show 0 < fresh univ t univ by simp) (measure_mono_ae ?_)
        filter_upwards [hf] with y h _
        exact hit_iff.mpr ⟨p,h.keep hp,he⟩
      · exact h₁ ha
  have hl : chance z t (raw x) = 1 ↔ lower z (raw x) := by
    constructor
    · intro he
      have hh := hu.mp (he.symm ▸ zero_lt_one)
      by_cases hd : undecided z (raw x)
      · have hh' : 0 < (fresh univ t).real (outcome z (raw x))ᶜ :=
          ENNReal.toReal_pos (h₂ hd).ne' (measure_ne_top _ _)
        rw [measureReal_compl (outcome_meas z x),probReal_univ,← show chance z t (raw x) =
          (fresh univ t).real (outcome z (raw x)) from rfl,he] at hh'
        linarith
      · exact ((meet hr hc).mpr hd).mpr hh
    · intro hh
      have hh' : ∀ᵐ y ∂fresh univ t, y ∈ outcome z (raw x) := by
        rcases hh with hh|⟨ha,hd⟩
        · obtain ⟨p,hp,he⟩ := hit_iff.mp hh
          exact hf.mono fun _ h => hit_iff.mpr ⟨p,h.keep hp,he⟩
        · exact guaranteed ht hr hc ha hd hf
      exact (measureReal_congr (show outcome z (raw x) =ᵐ[fresh univ t] univ from
        hh'.mono fun _ h => propext (iff_true_intro h))).trans probReal_univ
  refine ⟨hu,hl,?_⟩
  exact ⟨fun h => by_contra fun hn =>
    h.2.ne (hl.mpr (((meet hr hc).mpr hn).mpr (hu.mp h.1))),fun h =>
    ⟨hu.mpr (.inr (undecided_active hr hc h)),hp.lt_of_ne (fun he =>
      (hl.mp he).elim (fun hh => hit_closed hh (undecided_active hr hc h)) (fun hh => hh.2 h))⟩⟩

end RsaFormal.ForceFront.Rods
