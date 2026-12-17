import SoftShelteringPoissonRain.Saturation.Time

/-! # Fixed-time avoidance of a positive or null volume of future poses -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Saturation
open Local Midpoint Window Late

open SoftSheltering Filter
variable {Ω B : Set Pose} {t u : ℝ}

theorem void_law (μ : Measure Atom) [IsFiniteMeasureOnCompacts μ] {D : Sky}
    (hd : MeasurableSet D) [IsFiniteMeasure (μ.restrict D)] :
    spray μ {ω | ∀ p ∈ raw ω, p ∉ D} = ENNReal.ofReal (Real.exp (-μ.real D)) := by
  have he : {ω | ∀ p ∈ raw ω, p ∉ D} = cut D ⁻¹' {ω | raw ω ⊆ ∅} := by
    ext ω
    change (∀ p ∈ raw ω, p ∉ D) ↔ raw (cut D ω) ⊆ ∅
    rw [raw_cut]
    exact ⟨fun h _ hp => h _ hp.1 hp.2,fun h p hp hd => h (show p ∈ _ from ⟨hp,hd⟩)⟩
  have he' : tag ⁻¹' {ω | raw ω ⊆ ∅} = voidEvent (univ : Sky) := by
    ext a
    change raw (tag a) ⊆ ∅ ↔ ∀ i, a.2 i ∉ univ
    rw [raw_tag]
    exact ⟨fun h i _ => h (show a.2 i ∈ pts a from ⟨i,rfl⟩),
      by rintro h _ ⟨i,rfl⟩; exact h i trivial⟩
  rw [he,window_law μ hd (support_meas MeasurableSet.empty),he',
    process_void _ MeasurableSet.univ,measureReal_restrict_apply_univ]

theorem future_void (hB : MeasurableSet B) (hb : Bornology.IsBounded B)
    (hs : B ⊆ Ω) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    fresh Ω t {ω | ∀ p ∈ raw ω, p ∉ B ×ˢ Ioo t (t+u)} =
      ENNReal.ofReal (Real.exp (-(poseMeasure.real B * u))) := by
  have he := slab hs ht (t+u)
  have : IsFiniteMeasure (((intensity Ω).restrict (earlier t)ᶜ).restrict (B ×ˢ Ioo t (t+u))) :=
    he.symm ▸ slab_finite hb (t+u) t
  rw [fresh,void_law _ (hB.prod measurableSet_Ioo),← measureReal_restrict_apply_univ,he,
    measureReal_restrict_apply_univ,ambient,measureReal_prod_prod,Real.volume_real_Ioo,
    add_sub_cancel_left,max_eq_left hu]

theorem future_hit (hB : MeasurableSet B) (hb : Bornology.IsBounded B)
    (hs : B ⊆ Ω) (ht : 0 ≤ t) (hp : 0 < poseMeasure B) :
    ∀ᵐ ω ∂fresh Ω t, ∃ q ∈ raw ω, q.1 ∈ B := by
  have hr := ENNReal.toReal_pos hp.ne' (hb.measure_lt_top (μ := poseMeasure)).ne
  have he : Tendsto (fun u : ℝ => ENNReal.ofReal (Real.exp (-(poseMeasure.real B * u))))
      atTop (nhds 0) := by
    simpa only [Function.comp_def,id_eq,ENNReal.ofReal_zero,measureReal_def] using
      ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hr)))
  rw [ae_iff]
  refine le_bot_iff.mp (ge_of_tendsto he ?_)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu
  rw [← future_void hB hb hs ht hu]
  exact measure_mono fun _ h q hq hq' => h ⟨q,hq,hq'.1⟩

theorem fresh_null (Ω : Set Pose) (t : ℝ) (hb : MeasurableSet B) (h : poseMeasure B = 0) :
    ∀ᵐ y ∂fresh Ω t, ∀ q ∈ raw y, q.1 ∉ B :=
  no_hits_null _ (Measure.restrict_le_self.trans Measure.restrict_le_self) hb h

end RsaFormal.ForceFront.Saturation
