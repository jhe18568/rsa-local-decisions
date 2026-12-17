import SoftShelteringPoissonRain.DiskDecision.GroundCover

/-! # A jointly measurable continuation test as both the raw prefix and the point vary -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


def nextRate (u : Point) (s : ℝ) (X : Sky) :=
  (query u).chance plane s (positions (arena u) X)

def byChance (p : ℝ) (d : Bool) := if d then 0 < p ∧ p < 1 else 0 < p

def checkAt (d : Bool) (s : ℝ) (u : Point) (X : Sky) := byChance (nextRate u s X) d

variable {u z : Point} {X : Sky} {s : ℝ}

theorem same_winners (u z : Point) (X) :
    positions (arena u) X = positions (arena z) X := by
  rw [positions,positions,winners_eq (S := arena u) (U := arena z) rfl]

theorem same_legal (u z : Point) (X) :
    legalFuture (arena u) (positions (arena u) X) =
      legalFuture (arena z) (positions (arena z) X) := by
  rw [same_winners u z]; rfl

theorem ground_struck :
    Measurable (fun v : Point × Sample => struck (arena 0) (ball v.1 (1/2)) (raw v.2)) := by
  have he (v : Point × Sample) :
      struck (arena 0) (ball v.1 (1/2)) (raw v.2) ↔ ∃ p ∈ raw v.2,
        chosen (arena 0) (raw v.2) p ∧ p.1 ∈ plane ∧ euclid p.1.2 v.1 < 1/2 :=
    ⟨fun ⟨p,⟨hp,hc⟩,h⟩ => ⟨p,hp,hc,h⟩,fun ⟨p,hp,hc,h⟩ => ⟨p,⟨hp,hc⟩,h⟩⟩
  simp_rw [he]
  exact search measurable_snd (P := fun v p =>
    chosen (arena 0) (raw v.2) p ∧ p.1 ∈ plane ∧ euclid p.1.2 v.1 < 1/2)
    (((chosen_meas _).comp (measurable_fst.snd.prodMk measurable_snd)).and
      ((plane_meas.mem.comp measurable_snd.fst).and (measurableSet_lt
        (euclid_meas measurable_snd.fst.snd measurable_fst.fst) measurable_const).mem))

theorem next_joint :
    MeasurableSet {v : (Point × Sample) × Sample |
      v.2 ∈ (query v.1.1).next (positions (arena v.1.1) (raw v.1.2))} := by
  let U := arena 0
  have hm := ground_struck.comp (measurable_fst.fst.prodMk
    ((replay_meas U).comp (measurable_fst.snd.prodMk measurable_snd)))
  have he (v : (Point × Sample) × Sample) :
      v.2 ∈ (query v.1.1).next (positions (arena v.1.1) (raw v.1.2)) ↔
      struck (arena 0) (ball v.1.1 (1/2))
        (raw (cut (legalFuture U (positions U (raw v.1.2))) v.2)) := by
    rw [Zone.next,mem_ofPred_eq,target_set,same_legal v.1.1 0,raw_cut,
      struck,struck,winners_eq (S := arena v.1.1) (U := arena 0) rfl]
  simp only [he]
  exact hm.setOf

theorem nextRate_joint (s : ℝ) :
    Measurable (fun v : Point × Sample => nextRate v.1 s (raw v.2)) :=
  (measurable_measure_prodMk_left (ν := fresh plane s) next_joint).ennreal_toReal

theorem checkAt_joint (d s) :
    MeasurableSet {v : Point × Sample | checkAt d s v.1 (raw v.2)} := by
  have h := nextRate_joint s
  cases d
  · exact measurableSet_lt measurable_const h
  · exact (measurableSet_lt measurable_const h).inter (measurableSet_lt h measurable_const)

theorem checkAt_eq (d) (u : Point) {x : Sample} (ht : 0 ≤ s)
    (hp : raw x ⊆ Saturation.earlier s) (hr : RegularRain (arena z) plane (raw x)) :
    checkAt d s u (raw x) ↔ test u d (raw x) := by
  have hf := (query u).fixed_fate plane_meas (enclosing_query u) ht hp (move_scene hr u)
  cases d
  · have hn := ((query u).chance_bounds plane s (positions (arena u) (raw x))).1
    change 0 < (query u).chance plane s _ ↔ 0 < (query u).v _
    rw [lt_iff_le_and_ne,and_iff_right hn,ne_comm,← not_iff_not,not_ne_iff,not_lt,
      nonpos_iff_eq_zero,hf.1]
  · exact hf.2.2.symm

theorem ground_set_meas (d) {x : Sample} (ht : 0 ≤ s)
    (hp : raw x ⊆ Saturation.earlier s) (hr : RegularRain (arena z) plane (raw x)) :
    MeasurableSet {u | test u d (raw x)} := by
  have he : {u | test u d (raw x)} =
      (fun u => (u,x)) ⁻¹' {v : Point × Sample | checkAt d s v.1 (raw v.2)} :=
    Set.ext fun u => (checkAt_eq d u ht hp hr).symm
  rw [he]
  exact (checkAt_joint _ _).preimage measurable_prodMk_right

theorem ground_set_integral (d) {x : Sample} (ht : 0 ≤ s)
    (hp : raw x ⊆ Saturation.earlier s) (hr : RegularRain (arena z) plane (raw x))
    (W : Set Point) :
    (∫⁻ u in W, {a | test a d (raw x)}.indicator 1 u) =
      volume ({a | test a d (raw x)} ∩ W) := by
  rw [lintegral_indicator_one (ground_set_meas d ht hp hr),
    Measure.restrict_apply (ground_set_meas d ht hp hr)]

end RsaFormal.ForceFront.DiskDecision
