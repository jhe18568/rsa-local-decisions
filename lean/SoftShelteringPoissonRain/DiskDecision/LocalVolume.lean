import SoftShelteringPoissonRain.DiskDecision.Chart

/-! # Local Haar volume bound for independent scalar tests -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

open scoped NNReal Topology

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
theorem local_inverse_bound {f : V → V} {e : V ≃L[ℝ] V} {x : V}
    (h : HasStrictFDerivAt f (e : V →L[ℝ] V) x) :
    ∃ (s : Set V) (L : ℝ≥0), s ∈ 𝓝 x ∧
      ∀ v ∈ s, ∀ w ∈ s, dist v w ≤ L * dist (f v) (f w) := by
  rcases subsingleton_or_nontrivial V with hs|hn
  · exact ⟨univ,1,univ_mem,fun v _ w _ => by rw [hs.elim v w]; simp⟩
  have he : 0 < ‖(e.symm : V →L[ℝ] V)‖₊⁻¹ := by
    apply inv_pos.mpr
    apply nnnorm_pos.mpr
    intro hz
    obtain ⟨v,hv⟩ := exists_ne (0:V)
    have he' : e.symm v = e.symm 0 := by
      change (e.symm : V →L[ℝ] V) v = (e.symm : V →L[ℝ] V) 0
      rw [hz]; rfl
    exact hv (e.symm.injective he')
  obtain ⟨c,hc,hc'⟩ := exists_between he
  obtain ⟨s,hs,hh⟩ := h.approximates_deriv_on_nhds (.inr hc)
  exact ⟨s,_,hs,fun v hv w hw =>
    (hh.antilipschitzWith (.inr hc')).le_mul_dist ⟨v,hv⟩ ⟨w,hw⟩⟩

variable [MeasurableSpace V] [BorelSpace V]

theorem inverse_volume (μ : Measure V) [μ.IsAddHaarMeasure] {f : V → V} {A : Set V}
    {L : ℝ≥0} (h : ∀ v ∈ A, ∀ w ∈ A, dist v w ≤ L * dist (f v) (f w)) :
    μ A ≤ (L:ℝ≥0∞)^Module.finrank ℝ V * μ (f '' A) := by
  let ν : Measure V := Measure.hausdorffMeasure (Module.finrank ℝ V : ℝ)
  let c := ν.addHaarScalarFactor μ
  have hc : 0 < c := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  have he : ν = c • μ := Measure.isAddLeftInvariant_eq_smul _ _
  have hi : InjOn f A := by
    intro v hv w hw he
    have hd := h v hv w hw
    rw [he,dist_self,mul_zero] at hd
    exact dist_le_zero.mp hd
  let g := Function.invFunOn f A
  have hleft : LeftInvOn g f A := hi.leftInvOn_invFunOn
  have hl : LipschitzOnWith L g (f '' A) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨v,hv,rfl⟩ _ ⟨w,hw,rfl⟩
    rw [hleft hv,hleft hw]
    exact h v hv w hw
  have hg : g '' (f '' A) = A := by
    rw [image_image]
    exact (image_congr (show EqOn (fun x => g (f x)) id A from hleft)).trans (image_id _)
  have hm : ν (g '' (f '' A)) ≤ (L:ℝ≥0∞)^(Module.finrank ℝ V : ℝ) * ν (f '' A) :=
    hl.hausdorffMeasure_image_le (by positivity)
  rw [hg,he,Measure.smul_apply,Measure.smul_apply,ENNReal.rpow_natCast] at hm
  change (c:ℝ≥0∞) * μ A ≤ _ * ((c:ℝ≥0∞) * μ (f '' A)) at hm
  rw [mul_left_comm] at hm
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.coe_ne_zero.mpr hc.ne') ENNReal.coe_ne_top).mp hm

variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [FiniteDimensional ℝ U] [MeasurableSpace U] [BorelSpace U]

theorem submersion_volume (μ : Measure V) (ν : Measure U) [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    {f : V → U} {x : V} {D : V →L[ℝ] U}
    (hf : HasStrictFDerivAt f D x) (hd : Function.Surjective D) :
    ∃ s ∈ 𝓝 x, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ A ⊆ s, ∀ B : Set U, MapsTo f A B → μ A ≤ C * ν B := by
  obtain ⟨L,e,he⟩ := enlarged_chart hf hd
  obtain ⟨s,K,hs,hk⟩ := local_inverse_bound he
  let g := fun v : V × U => v.1 + L v.2
  have hg : Continuous g := by unfold g; fun_prop
  let W := Metric.ball (g (x,0)) 1
  have hw : W ∈ 𝓝 (g (x,0)) := Metric.ball_mem_nhds _ zero_lt_one
  obtain ⟨a,ha,b,hb,hab⟩ := mem_nhds_prod_iff.mp (inter_mem hs (hg.continuousAt hw))
  obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhds_iff.mp hb
  let B₀ := Metric.ball (0:U) δ
  have hb' : 0 < ν B₀ := Metric.isOpen_ball.measure_pos ν ⟨0,Metric.mem_ball_self hδ⟩
  have hw' : μ W ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
  refine ⟨a,ha,(K:ℝ≥0∞)^Module.finrank ℝ (V × U) * μ W / ν B₀,
    ENNReal.div_ne_top (ENNReal.mul_ne_top (by finiteness) hw') hb'.ne',?_⟩
  intro A hA B hB
  have hp : A ×ˢ B₀ ⊆ s ∩ g ⁻¹' W := (prod_mono hA hδ').trans hab
  have hm := inverse_volume (μ.prod ν) (f := enlarged L f) (A := A ×ˢ B₀) (L := K)
    (fun v hv w hw => hk v (hp hv).1 w (hp hw).1)
  have hu : enlarged L f '' (A ×ˢ B₀) ⊆ W ×ˢ B := by
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨(hp hv).2,hB hv.1⟩
  have ht : ν B₀ ≠ ⊤ := by
    exact (Metric.isBounded_ball.measure_lt_top (μ := ν)).ne
  rw [ENNReal.div_eq_inv_mul,mul_assoc,← ENNReal.div_eq_inv_mul,
    ENNReal.le_div_iff_mul_le (.inl hb'.ne') (.inl ht),mul_assoc,
    ← Measure.prod_prod,← Measure.prod_prod]
  exact hm.trans (mul_le_mul_right (measure_mono hu) _)

end RsaFormal.ForceFront.DiskDecision
