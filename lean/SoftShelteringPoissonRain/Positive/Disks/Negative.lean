import SoftShelteringPoissonRain.Positive.Disks.Protrusion

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

namespace Round
open Disk Real Clocks
variable {S : Scene} {z : Point} {x : RowT 2} {a : vector 2}

theorem pair_meas (h : S.K = K) (z : Point) : Measurable (pair S z) := by
  have hb : (failQ z).Borel := ((setup h z).negative ⊤).borel
  exact Measurable.ite (hb.const.legal S measurable_id).setOf
    ((hb.const.delta S measurable_id).mul
      ((hb.const.next S measurable_id).weight_empty S)) measurable_const

theorem two_order (x : RowT 2) :
    (failQ z).legal S x ↔ (∀ i, (x i).1 ∈ (failQ z).V) ∧
      (x 0).2 < (x 1).2 ∧ Zone.compatiblePoses S (sites x) := by
  have he : StrictMono (Prod.snd ∘ x) ↔ (x 0).2 < (x 1).2 := by
    rw [Fin.strictMono_iff_lt_succ]
    exact ⟨fun h => h 0,fun i j => by fin_cases j; exact i⟩
  exact and_congr Iff.rfl (and_congr he Iff.rfl)

theorem delete_last (h : S.K = K) (ht : (x 0).2 < (x 1).2)
    (ha : 1/2 < euclid (x 0).1.2 z) :
    (failQ z).delta S x = (failQ z).weight S (range x) := by
  have he : Task.beforeLast x = range (singletonRow (x 0)) := by
    ext p
    rw [single_range,mem_singleton_iff]
    constructor
    · rintro ⟨⟨i,rfl⟩,hi⟩
      fin_cases i
      · rfl
      · exact ((lt_irrefl (x 1).2) hi).elim
    · rintro rfl
      exact ⟨⟨0,rfl⟩,ht⟩
  have hp := perpetual_price S (ball z (1/2)) (setup h z).bounded.measure_lt_top.ne (Q := failQ z)
    (by simp [failQ,miss]) trivial (singletonRow (x 0))
  rw [residual_sites] at hp
  have hz := nonpos_iff_eq_zero.mp (not_lt.mp (fun hh => (single_open h ha).ne' (hp.mp hh)))
  rw [Task.delta,he,hz,tsub_zero]

theorem pair_eq (h : S.K = K) (hs : 0 < (x 0).2) (hn : euclid (x 0).1.2 z ≠ 1/2) :
    pair S z x = if sites x ∈ killers S (ball z (1/2)) (failQ z).V 2 then
      spread (L z (sites x)) (L z (sites x)-π) (x 0).2 (x 1).2 else 0 := by
  by_cases ht : (x 0).2 < (x 1).2
  · by_cases hl : (failQ z).legal S x
    · have ha : 1/2 < euclid (x 0).1.2 z :=
        lt_of_le_of_ne (le_of_not_gt fun h => (hl.1 0).1.2 ⟨(hl.1 0).1.1,h⟩) hn.symm
      have hw := (setup h z).negative ⊤
      have hv : (failQ z).A = space (ball z (1/2)) := by simp [failQ,miss]
      rw [pair,ite_eq_left hl,delete_last h ht ha]
      split
      · rename_i hk
        have hz := (congrArg poseMeasure (residual_sites S (ball z (1/2)) x)).trans hk.2.2
        rw [miss_cost (Q := failQ z) hw.valid hv trivial (ball_meas _ _) (setup h z).bounded.measure_lt_top.ne
          hw.borel (hw.bounded plane_turns) hs ht hz,loss_rate h hz,loss_rate_after h hz]
      · rename_i hk
        have he := perpetual_price S (ball z (1/2)) (setup h z).bounded.measure_lt_top.ne hv trivial x
        rw [residual_sites] at he
        have hz := nonpos_iff_eq_zero.mp (not_lt.mp (fun hh => hk ⟨hl.1,hl.2.2,he.mp hh⟩))
        rw [hz,zero_mul]
    · have hh : sites x ∉ killers S (ball z (1/2)) (failQ z).V 2 :=
        fun hk => hl ((two_order x).mpr ⟨hk.1,ht,hk.2.1⟩)
      rw [pair,ite_eq_right hl,ite_eq_right hh]
  · have hl : ¬(failQ z).legal S x := fun h => ht ((two_order x).mp h).2.1
    simp [pair,hl,spread,ht]

theorem spread2 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫⁻ t : Vec 2, spread a b (t 0) (t 1) ∂iidArray times 2) = ENNReal.ofReal (1/a * (1/b)) := by
  have hm : Measurable (fun t : Vec (1+1) => spread a b (t 0) (t 1)) :=
    (spread_meas a b).comp (f := fun t : Vec (1+1) => (t 0,t 1))
      ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
  rw [← spread_integral ha hb,rows_integral times hm]
  apply lintegral_congr
  intro s
  exact (measurePreserving_funUnique times (Fin 1)).lintegral_comp
    (f := fun t => spread a b s t) ((spread_meas _ _).comp (f := Prod.mk s) measurable_prodMk_left)

def radialLoss (S : Scene) (z : Point) (a : vector 2) :=
  if a ∈ killers S (ball z (1/2)) (failQ z).V 2 then
    ENNReal.ofReal (1 / (L z a * (L z a - π))) else 0

theorem negative_cartesian (h : S.K = K) (z : Point) :
    (failQ z).mass S 2 = ∫⁻ a, radialLoss S z a ∂iidArray poseMeasure 2 := by
  rw [two_loss h,split_integral (pair_meas h _)]
  apply lintegral_congr_ae
  have hn : ∀ᵐ a ∂iidArray poseMeasure 2, euclid (a 0).2 z ≠ 1/2 := by
    rw [ae_iff]
    simp only [Ne,not_not]
    exact Measure.pi_eval_preimage_null (fun _ : Fin 2 => poseMeasure) (i := 0) (tangent_null z (1/2))
  filter_upwards [hn] with a ha
  have he : ∀ᵐ t ∂iidArray times 2, pair S z (join a t) =
      if a ∈ killers S (ball z (1/2)) (failQ z).V 2 then
        spread (L z a) (L z a-π) (t 0) (t 1) else 0 := by
    filter_upwards [positive_ae 2] with t ht
    exact pair_eq (x := join a t) h (ht 0) ha
  rw [lintegral_congr_ae he,radialLoss]
  split
  · rw [spread2 (pi_pos.trans (L_gt _ _)) (sub_pos.mpr (L_gt _ _)),one_div,one_div,
      one_div,mul_inv]
  · simp

end Round

end RsaFormal.ForceFront.Positive
