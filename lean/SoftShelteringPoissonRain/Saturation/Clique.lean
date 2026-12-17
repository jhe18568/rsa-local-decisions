import SoftShelteringPoissonRain.Saturation.Disk

/-! # The indecision probability for one competing clique -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Saturation
open Local Midpoint Window Late

open SoftSheltering Filter
variable {S : Scene} {X : Sky} {t : ℝ}

/-- For a bounded run started empty, seeing no winner is equivalent to
seeing no proposal. Rejections always need an earlier winner. -/
theorem empty_iff (h : RegularRain S S.F X) : seen S X = ∅ ↔ X = ∅ := by
  constructor
  · intro he
    have hn (p) (hp : p ∈ X) : ¬ chosen S X p := by
      intro hc
      have hh := (seen_mem h).mpr (show p.1 ∈ S.F ∧ ∃ t, (p.1,t) ∈ winnersAt S X from
        ⟨(h.2.2 hp).1,p.2,hp,hc⟩)
      rw [he] at hh
      exact Finset.notMem_empty _ hh
    exact eq_empty_iff_forall_notMem.mpr fun p hp => hn p hp
      ((decision h.1 hp).mpr fun q hq _ => hn q hq)
  · intro he
    ext p
    rw [seen_mem h]
    simp [he,winnersAt]

theorem empty_law (S : Scene) (ht : 0 ≤ t) :
    (old S.F t).real {x | raw x = ∅} = Real.exp (-(poseMeasure.real S.F*t)) := by
  let μ := (intensity S.F).restrict (earlier t)
  have hm : μ = S.window.μ.prod (volume.restrict (Ioo 0 t)) := by
    change (ambient.restrict (S.F ×ˢ Ioi 0)).restrict (earlier t) = _
    rw [Measure.restrict_restrict (earlier_meas _),
      show earlier t ∩ (S.F ×ˢ Ioi 0) = S.F ×ˢ Ioo 0 t by
        ext; simp [earlier,and_comm,and_left_comm],ambient,← Measure.prod_restrict]
    rfl
  have : IsFiniteMeasure μ := by rw [hm]; infer_instance
  have he : μ.real univ = poseMeasure.real S.F*t := by
    rw [hm,← univ_prod_univ,measureReal_prod_prod,measureReal_restrict_apply_univ,
      Real.volume_real_Ioo,sub_zero,max_eq_left ht]
    exact congrArg (· * t) (measureReal_restrict_apply_univ _)
  have h₀ : {x | raw x = ∅} = {x | ∀ p ∈ raw x, p ∉ (univ : Sky)} := by
    ext x; simp [Set.eq_empty_iff_forall_notMem]
  rw [h₀,measureReal_def,old,void_law μ MeasurableSet.univ,he,
    ENNReal.toReal_ofReal (Real.exp_pos _).le]

theorem Zone.clique_probability (Z : Zone S) (ha : ∅ ∈ Z.A)
    (hc : ∀ p ∈ S.F, ∀ q ∈ S.F, S.collide p q) (ht : 0 ≤ t) :
    Z.undecided S.F t = Real.exp (-(poseMeasure.real S.F*t)) := by
  rw [Zone.undecided,now,expect_event _ _ Z.A_meas,← empty_law S ht]
  apply measureReal_congr
  filter_upwards [old_regular S S.borel t] with x h
  apply propext
  rw [← empty_iff h]
  constructor
  · intro hA
    by_contra hn
    obtain ⟨p,hp⟩ := Finset.nonempty_iff_ne_empty.mpr hn
    have he : Z.V (seen S (raw x)) = ∅ := eq_empty_iff_forall_notMem.mpr
      fun q hq => hq.2.2 p hp (hc q hq.2.1 p ((seen_legal h).1 p hp))
    exact hA.1.ne' (by rw [Zone.v,he,measure_empty])
  · exact fun hh => hh.symm ▸ ha

end RsaFormal.ForceFront.Saturation
