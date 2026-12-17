import SoftShelteringPoissonRain.Positive.Joint

/-! # Joint killing is positive exactly when an eventual miss has positive probability -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

variable {S : Scene} {C : Set Pose} {Q : Task} {k : ℕ}

theorem prefix_lower (hv : Q.Valid) (hb : Q.Borel) (S : Scene) (k : ℕ) :
    (∫⁻ x : RowT (k+1), if Q.legal S x then Q.weight S (range x) * (Q.next S x).H S
      else 0 ∂iidArray base (k+1)) ≤ Q.H S := by
  let B := fun x X => Q.enough S X (range (x : RowT (k+1)))
  have hm : Measurable (fun z : RowT (k+1) × Sample => B z.1 (raw z.2)) :=
    hb.const.row S measurable_fst measurable_snd
  have hs (x) (hl : Q.legal S x) X : B x (range x ∪ X) ↔ B x X := by
    apply Task.enough_dep
    have h : Disjoint (range x) Q.A := Set.disjoint_left.mpr fun _ hp ha =>
      hv.sep _ ha (hl.in_D hv hp)
    rw [union_inter_distrib_right,Set.disjoint_iff_inter_eq_empty.mp h,empty_union]
  have he := Task.insertion (B := B) hv hb (Task.pass_support S) (Task.sound_pass S)
    ((hb.const.next S measurable_fst).pass S measurable_snd) hm hs
  have hi (x : RowT (k+1)) :
      storm {ω | B x (raw ω) ∧ (Q.next S x).pass S (raw ω)} =
        Q.weight S (range x) * (Q.next S x).H S := by
    rw [← Task.enough_prob hb S (finite_range x).countable]
    refine parts (P := B x) (Q := (Q.next S x).pass S) hb.test
      (hm.comp (f := Prod.mk x) measurable_prodMk_left) ((hb.next S x).pass S)
      (fun X => Task.enough_dep (by rw [inter_assoc,inter_self])) ?_
    intro X
    apply Task.pass_support S (Task.next_valid Q S x)
    have hs' : (Q.next S x).region ⊆ Q.Aᶜ :=
      fun _ hp ha => hv.sep _ ha (Task.next_region hv S x hp)
    rw [inter_assoc,inter_eq_self_of_subset_right hs']
  simp_rw [hi] at he
  rw [← he]
  apply measure_mono_ae
  filter_upwards [regular S MeasurableSet.univ] with ω h
  rintro ⟨x,hx,hl,hw,hp⟩
  exact Task.enough_mono ((Task.first_iff hv h.1 h.2.1 hx hl).mpr hp).inside hw

theorem prefix_weight_meas (hb : Q.Borel) (S : Scene) (k : ℕ) :
    Measurable (fun x : RowT (k+1) => Q.weight S (range x)) := by
  simp_rw [fun x : RowT (k+1) => (Task.enough_prob hb S (finite_range x).countable).symm]
  exact measurable_measure_prodMk_left (ν := storm)
    ((hb.const (E := RowT (k+1) × Sample)).row S measurable_fst measurable_snd).setOf

theorem kill_suffices (hv : Q.Valid) (hb : Q.Borel) (hf : Bornology.IsBounded Q.V)
    (hc : MeasurableSet C) (hC : poseMeasure C ≠ ⊤) (ha : Q.A = space C) (hp : Q.plain)
    (ht : threat S C Q.V) : 0 < Q.H S := by
  obtain ⟨n,hn,ht⟩ := ht
  cases n with
  | zero => omega
  | succ k =>
    have hm : Measurable (fun x : RowT (k+1) => if Q.legal S x then
        Q.weight S (range x) * (Q.next S x).H S else 0) :=
      Measurable.ite (hb.const.legal S measurable_id).setOf
        ((prefix_weight_meas hb S k).mul ((hb.const.next S measurable_id).H S)) measurable_const
    refine lt_of_lt_of_le ((lintegral_pos_iff_support hm).mpr ?_) (prefix_lower hv hb S k)
    refine (joint_positive (killers_meas S hc hb.localSet _) ht).trans_le (measure_mono ?_)
    rintro x ⟨hx,ho⟩
    have hl : Q.legal S x := ⟨hx.1,ho,hx.2.1⟩
    have hs := (perpetual_price S C hC ha hp x).mpr ((congrArg poseMeasure
      (residual_sites S C x)).trans hx.2.2)
    rw [Function.mem_support,ite_eq_left hl]
    exact (ENNReal.mul_pos hs.ne' (child_pos hb hf S x).ne').ne'

theorem kill_necessary (hv : Q.Valid) (hb : Q.Borel) (hw : Q.Sees S)
    (hf : Bornology.IsBounded Q.V) (hc : MeasurableSet C)
    (hC : poseMeasure C ≠ ⊤) (hc' : 0 < poseMeasure C) (ha : Q.A = space C)
    (hp : Q.plain) (h : 0 < Q.H S) : threat S C Q.V := by
  by_contra hn
  apply h.ne'
  rw [Task.recursion hv hb hw hf]
  have he : Q.weight S ∅ = 0 := by
    have h' := perpetual_price S C hC ha hp (Fin.elim0 : RowT 0)
    simpa [residual,hc'.ne'] using h'
  rw [he,zero_add,ENNReal.tsum_eq_zero]
  intro k
  have hz : iidArray poseMeasure (k+1) (killers S C Q.V (k+1)) = 0 :=
    not_ne_iff.mp fun h => hn ⟨k+1,Nat.succ_pos _,pos_iff_ne_zero.mpr h⟩
  unfold Task.step
  refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans lintegral_zero
  filter_upwards [joint_zero (killers_meas S hc hb.localSet _) hz] with x hx
  split
  · rename_i hl
    have hq : Q.weight S (range x) = 0 := by
      by_contra h'
      have h₁ := (perpetual_price S C hC ha hp x).mp (pos_iff_ne_zero.mpr h')
      rw [residual_sites] at h₁
      exact hx ⟨hl.1,hl.2.2,h₁⟩
    rw [Task.delta,hq,zero_tsub,zero_mul]
  · rfl

end RsaFormal.ForceFront.Positive
