import SoftShelteringPoissonRain.Saturation.Seed

/-! # Pointwise continuation after a prescribed compatible seed -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Saturation
open Local Midpoint Window Late

namespace Zone
variable {S : Scene} (Z : Zone S) {Y U : State} {n : ℕ}

open Filter
variable {Ω : Set Pose} {x : Sample} {t u : ℝ}

/-- The second argument is the probability of a *new* hit. -/
def Fate (Y : State) (p : ℝ) :=
  (p = 0 ↔ Z.v Y = 0) ∧ (Y ∈ Z.G ↔ p = 1) ∧
    (Y ∈ Z.A ↔ 0 < p ∧ p < 1)

theorem fixed_clear (hΩ : MeasurableSet Ω) (he : Z.Encloses Ω) (ht : 0 ≤ t)
    (hx : raw x ⊆ earlier t) (hr : ∀ᵐ y ∂fresh Ω t, RegularRain S Ω (raw x ∪ raw y)) :
    ∀ᵐ y ∂fresh Ω t, ¬ remains S Z.C (raw x ∪ raw y) := by
  have hh (n : ℕ) : ∀ᵐ y ∂fresh Ω t, remains S Z.C (raw x ∪ raw y) →
      after S (max t n) (raw x ∪ raw y) :=
    fixed_cut (P := fun X => remains S Z.C X → after S (max t n) X) hΩ
      ((remains_meas S Z.meas).mem.imp (after_meas S _)).setOf (le_max_left _ _)
      hx hr (after_restart he.1 (he.2.mono subset_union_left) Z.meas (ht.trans (le_max_left _ _)))
  filter_upwards [hr,ae_all_iff.mpr hh] with y hy hw
  have hg : Tendsto (fun n : ℕ => max t (n:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_max_right _ _) tendsto_natCast_atTop_atTop
  obtain ⟨n,hn⟩ := (hg.eventually (stabilizes hy)).exists
  exact fun h => no_after hy hn (hw n h)

theorem fixed_null (hΩ : MeasurableSet Ω) (he : Z.Encloses Ω)
    (hu : t ≤ u) (hx : raw x ⊆ earlier t)
    (hr : ∀ᵐ y ∂fresh Ω t, RegularRain S Ω (raw x ∪ raw y)) :
    ∀ᵐ y ∂fresh Ω t, Z.v (seen S (past u (raw x ∪ raw y))) = 0 →
      ¬ Z.laterHit u (raw x ∪ raw y) := by
  exact fixed_cut (P := fun X => Z.v (seen S (past u X)) = 0 → ¬ Z.laterHit u X)
    hΩ (Z.no_later_meas u) hu hx hr (Z.null_restart he u)

private theorem fixed_fate_aux (hΩ : MeasurableSet Ω) (he : Z.Encloses Ω) (ht : 0 ≤ t)
    (hx : raw x ⊆ earlier t) (h : RegularRain S Ω (raw x))
    (hr : ∀ᵐ y ∂fresh Ω t, RegularRain S Ω (raw x ∪ raw y)) :
    Z.Fate (seen S (raw x)) (Z.chance Ω t (positions S (raw x))) := by
  let Y := seen S (raw x)
  let p := Z.chance Ω t (positions S (raw x))
  have hp (hv : 0 < Z.v Y) : 0 < p := by
    refine ENNReal.toReal_pos (ne_of_gt ((Z.force_hit he ht hv).trans_le (measure_mono_ae ?_)))
      (measure_ne_top _ _)
    filter_upwards [hr,fresh_strict Ω t] with y hy hs
    exact Z.next_success he hs hy
  have ha (ha : Z.threat Y) : p < 1 := by
    unfold p
    rw [chance,← sub_pos,← probReal_univ (μ := fresh Ω t),
      ← measureReal_compl (Z.next_meas _)]
    refine ENNReal.toReal_pos (ne_of_gt ((Z.force_block he ht ha).trans_le (measure_mono_ae ?_)))
      (measure_ne_top _ _)
    filter_upwards [hr,Z.fixed_null hΩ he (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1))
      hx hr,fresh_strict Ω t] with y hy hn hs
    exact Z.next_block he hx hs hy hn
  have hg (hg : Y ∈ Z.G) : p = 1 := by
    have hm : ∀ᵐ y ∂fresh Ω t, y ∈ Z.next (positions S (raw x)) := by
      filter_upwards [hr,Z.fixed_clear hΩ he ht hx hr,fresh_support Ω t,
        Z.impossible he ht hg] with y h hy hs hn
      have ho : Ordered t (raw x) (raw y) := ⟨hx,hs⟩
      exact (Z.next_iff ho h.1).mpr (by_contra fun hh => hn (Z.miss_extract he ho h hy hh))
    exact (measureReal_congr (t := univ) (hm.mono fun _ hy => propext (iff_of_true hy trivial))).trans
      probReal_univ
  have hz : p = 0 ↔ Z.v Y = 0 := ⟨fun h => by_contra fun h' => (hp (pos_iff_ne_zero.mpr h')).ne' h,
    fun h₀ => Z.chance_zero he h h₀ t⟩
  refine ⟨hz,⟨hg,fun h => ⟨pos_iff_ne_zero.mpr fun hv => zero_ne_one ((hz.mpr hv).symm.trans h),
    fun h' => (ha h').ne h⟩⟩,⟨fun h => ⟨hp h.1,ha h.2⟩,?_⟩⟩
  intro h'
  have hv := pos_iff_ne_zero.mpr fun h₀ => h'.1.ne' (hz.mpr h₀)
  exact ⟨hv,by_contra fun hn => h'.2.ne (hg ⟨hv,hn⟩)⟩

/-- Every *fixed* causal, tie-free input prefix, not just almost every
prefix. The value here uses a separately sampled independent continuation,
not division by the probability of conditioning on a singleton. -/
theorem fixed_fate (hΩ : MeasurableSet Ω) (he : Z.Encloses Ω) (ht : 0 ≤ t)
    (hx : raw x ⊆ earlier t) (h : RegularRain S Ω (raw x)) :
    Z.Fate (seen S (raw x)) (Z.chance Ω t (positions S (raw x))) := by
  have hs : raw (seed S x) ⊆ raw x := by rw [raw_seed]; exact fun _ h => h.1
  have hp := Z.fixed_fate_aux hΩ he ht (hs.trans hx) (h.sub hs) (merged_regular hΩ hx h)
  have hv : winnersAt S (raw (seed S x)) = winnersAt S (raw x) := by
    rw [raw_seed,self_seed h]
  have hy : seen S (raw (seed S x)) = seen S (raw x) := by
    ext q
    rw [seen_mem (h.sub hs),seen_mem h,hv]
  rwa [hy,positions,hv] at hp

end Zone
end RsaFormal.ForceFront.Saturation
