import SoftShelteringPoissonRain.Rods.GapWeight

/-! # A prescribed uncovered point really lies between adjacent accepted rods -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Rods
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

open Pocket (arrivals)
open scoped Topology
variable {z t : ℝ} {X : Sky}

theorem wide_decay (ht : 0 < t) :
    Tendsto (fun u : ℝ => exp (-(u*t))*F t) atTop (𝓝 0) := by
  have he := tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const ht)
  simpa only [zero_mul,Function.comp_def,id_eq] using (Real.tendsto_exp_atBot.comp he).mul_const (F t)

theorem left_exists (a : ℝ) (ht : 0 < t) :
    ∀ᵐ ω ∂storm, ∃ p ∈ accepted (past t (raw ω)), coord p < a := by
  rw [ae_iff,← measureReal_eq_zero_iff]
  apply le_antisymm _ measureReal_nonneg
  apply ge_of_tendsto (wide_decay ht)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu
  have he : Q (a-2-u) a t = exp (-(u*t))*F t := by
    rw [void_law (by linarith) ht.le,show a-(a-2-u)-2 = u by ring]
  rw [← he]
  exact measureReal_mono (μ := storm) (s₂ := emptyAt _ _ t)
    fun ω h p hp hx => h ⟨p,hp,hx.2⟩

theorem right_exists (a : ℝ) (ht : 0 < t) :
    ∀ᵐ ω ∂storm, ∃ p ∈ accepted (past t (raw ω)), a < coord p := by
  rw [ae_iff,← measureReal_eq_zero_iff]
  apply le_antisymm _ measureReal_nonneg
  apply ge_of_tendsto (wide_decay ht)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu
  have he : Q a (a+2+u) t = exp (-(u*t))*F t := by
    rw [void_law (by linarith) ht.le,show a+2+u-a-2 = u by ring]
  rw [← he]
  exact measureReal_mono (μ := storm) (s₂ := emptyAt _ _ t)
    fun ω h p hp hx => h ⟨p,hp,hx.1⟩

theorem bracket (hr : Good X) (hc : clean z X) (hh : ¬ hit z X)
    {p q : Atom} (hp : p ∈ accepted X) (hq : q ∈ accepted X)
    (hl : coord p < z-1) (hu : z < coord q) :
    ∃ a s, Gap X a s ∧ z-a ∈ Ioo 0 (1+s) := by
  have hf := local_finite hr (coord p) (z-1)
  have hg := local_finite hr z (coord q)
  obtain ⟨u,h₁,hmax⟩ := hf.toFinset.exists_max_image coord
    ⟨p,hf.mem_toFinset.mpr ⟨hp,le_rfl,hl.le⟩⟩
  obtain ⟨v,h₂,hmin⟩ := hg.toFinset.exists_min_image coord
    ⟨q,hg.mem_toFinset.mpr ⟨hq,hu.le,le_rfl⟩⟩
  obtain ⟨hu,hu₁,hu₂⟩ := hf.mem_toFinset.mp h₁
  obtain ⟨hv,hv₁,hv₂⟩ := hg.mem_toFinset.mp h₂
  have h₃ := hu₂.lt_of_ne (hc u hu.1).2.1
  have h₄ := hv₁.lt_of_ne (hc v hv.1).2.2.1.symm
  refine ⟨coord u+1,coord v-coord u-2,
    ⟨⟨u,hu,by ring⟩,⟨v,hv,by ring⟩,?_⟩,by constructor <;> linarith⟩
  intro r hr'
  by_contra! hn
  apply hh
  refine hit_iff.mpr ⟨r,hr',lt_of_not_ge ?_,lt_of_not_ge ?_⟩
  · intro he
    have hm := hmax r (hf.mem_toFinset.mpr ⟨hr',by linarith [hn.1],he⟩)
    linarith [hn.1]
  · intro he
    have hm := hmin r (hg.mem_toFinset.mpr ⟨hr',he,by linarith [hn.2]⟩)
    linarith [hn.2]

/-- For each deterministic positive time and query point. Endpoints
are excluded by the nullity of four fixed marks before any gap is selected. -/
theorem actual_gap (z : ℝ) (ht : 0 < t) :
    ∀ᵐ ω ∂storm, ¬ hit z (raw (arrivals t ω)) →
      ∃ a s, Gap (raw (arrivals t ω)) a s ∧ z-a ∈ Ioo 0 (1+s) ∧ z-a ≠ 1 ∧ z-a ≠ s ∧
      (ENNReal.ofReal t < oldClock z ω ↔ 0 < s) ∧
      (ENNReal.ofReal t < decisionAt z ω ↔ z-a > 1 ∨ z-a < s) := by
  filter_upwards [left_exists (z-1) ht,right_exists z ht,good,clean_ae z,
    observed_cut t,decision_rule z] with ω hl hu hr hc he hd hh
  obtain ⟨p,hp,hp'⟩ := hl
  obtain ⟨q,hq,hq'⟩ := hu
  have hs : raw (arrivals t ω) ⊆ raw ω := (raw_cut _ _).subset.trans inter_subset_left
  have hv : raw (arrivals t ω) = past t (raw ω) := he.trans (raw_cut _ _)
  obtain ⟨a,s,hg,hx⟩ := bracket (hr.sub hs) (hc.sub hs) hh
    (p := p) (q := q) (by rwa [hv]) (by rwa [hv]) hp' hq'
  have hz : a+(z-a) = z := by ring
  obtain ⟨hn,hm⟩ := hg.endpoints (x := z-a) (by rw [hz]; exact hc.sub hs)
  have h₁ := hg.live_iff hx
  have h₂ := hg.window_test hx
  rw [hz] at h₁ h₂
  refine ⟨a,s,hg,hx,hn,hm,(old_path hr _ ht.le).trans h₁,
    (hd _ ht.le).1.trans (h₂.trans ?_)⟩
  exact or_congr ⟨fun h => h.lt_of_ne hn.symm,le_of_lt⟩ ⟨fun h => h.lt_of_ne hm,le_of_lt⟩

end RsaFormal.ForceFront.Rods
