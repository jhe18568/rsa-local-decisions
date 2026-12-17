import SoftShelteringPoissonRain.Rods.Main

/-! # Joint law of the two accepted left endpoints flanking the query point -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Rods
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real


/-- All positive values of a real coordinate function on accepted proposals. -/
def values (f : Atom → ℝ) (X : Sky) :=
  {u | ∃ p ∈ accepted X, 0 < f p ∧ f p = u}

def flanks (z : ℝ) (X : Sky) :=
  (sInf (values (fun p => z-coord p) X),sInf (values (fun p => coord p-z) X))

def distances (z t : ℝ) (ω : Sample) := flanks z (past t (raw ω))

variable {z t a b : ℝ} {X : Sky}

theorem values_meas {f : Atom → ℝ} (hf : Measurable f) :
    Measurable (fun ω => sInf (values f (raw ω))) := by
  have hb (Y : Sky) : BddBelow (values f Y) := by
    refine ⟨0,?_⟩
    rintro _ ⟨_,_,hp,rfl⟩
    exact hp.le
  have hm (g : Atom → Prop) (hg : Measurable g) :
      Measurable (fun ω => ∃ p ∈ accepted (raw ω), 0 < f p ∧ g p) := by
    have he (Y) : (∃ p ∈ accepted Y, 0 < f p ∧ g p) ↔
        ∃ p ∈ Y, won Y p ∧ 0 < f p ∧ g p := by simp [accepted,and_assoc]
    simp_rw [he]
    exact search measurable_id (P := fun x p => won (raw x) p ∧ 0 < f p ∧ g p)
      (won_meas.and (((measurableSet_lt measurable_const hf).mem.and hg).comp measurable_snd))
  have hu : Measurable (fun ω => (values f (raw ω)).Nonempty) := by
    have he (Y) : (values f Y).Nonempty ↔ ∃ p ∈ accepted Y, 0 < f p ∧ True :=
      ⟨fun ⟨_,p,hp,h,_⟩ => ⟨p,hp,h,trivial⟩,fun ⟨p,hp,h,_⟩ => ⟨_,p,hp,h,rfl⟩⟩
    simp_rw [he]
    exact hm _ measurable_const
  apply measurable_of_Iio
  intro u
  have he (Y) : sInf (values f Y) < u ↔
      (¬ (values f Y).Nonempty ∧ 0 < u) ∨ ∃ p ∈ accepted Y, 0 < f p ∧ f p < u := by
    rcases (values f Y).eq_empty_or_nonempty with h|h
    · have hn : ¬ ∃ p ∈ accepted Y, 0 < f p ∧ f p < u :=
        fun ⟨p,hp,hf,_⟩ => (notMem_empty _ (h.subset ⟨p,hp,hf,rfl⟩))
      simp [h,hn]
    · rw [csInf_lt_iff (hb Y) h]
      exact ⟨fun ⟨_,⟨p,hp,h₁,rfl⟩,h₂⟩ => .inr ⟨p,hp,h₁,h₂⟩,
        fun he => he.elim (fun h' => (h'.1 h).elim) fun ⟨p,hp,h₁,h₂⟩ =>
          ⟨_,⟨p,hp,h₁,rfl⟩,h₂⟩⟩
  simp only [preimage,Iio,mem_ofPred_eq,he]
  exact ((hu.not.and measurable_const).or (hm _ (measurableSet_lt hf measurable_const).mem)).setOf

theorem flanks_meas (z) : Measurable (fun ω => flanks z (raw ω)) :=
  (values_meas (measurable_const.sub coord_meas)).prodMk
    (values_meas (coord_meas.sub measurable_const))

theorem distances_meas (z t) : Measurable (distances z t) := by
  unfold distances past
  simpa only [Function.comp_def,raw_cut] using
    (flanks_meas z).comp (cut_meas (earlier_meas t))

/-- Distances to accepted left endpoints, one on each side of z. -/
structure Nearest (z : ℝ) (X : Sky) (l r : ℝ) : Prop where
  left_pos : 0 < l
  right_pos : 0 < r
  left : ∃ p ∈ accepted X, coord p = z-l
  right : ∃ p ∈ accepted X, coord p = z+r
  outside : ∀ p ∈ accepted X, coord p ≤ z-l ∨ z+r ≤ coord p

theorem nearest_of_two (h : Good X) (hc : clean z X)
    {p q : Atom} (hp : p ∈ accepted X) (hq : q ∈ accepted X)
    (hl : coord p < z) (hr : z < coord q) :
    ∃ l r, Nearest z X l r := by
  have hf := local_finite h (coord p) z
  have hg := local_finite h z (coord q)
  obtain ⟨a,ha,he⟩ := hf.toFinset.exists_max_image coord
    ⟨p,hf.mem_toFinset.mpr ⟨hp,le_rfl,hl.le⟩⟩
  obtain ⟨b,hb,hb'⟩ := hg.toFinset.exists_min_image coord
    ⟨q,hg.mem_toFinset.mpr ⟨hq,hr.le,le_rfl⟩⟩
  obtain ⟨hu,hu₁,hu₂⟩ := hf.mem_toFinset.mp ha
  obtain ⟨hv,hv₁,hv₂⟩ := hg.mem_toFinset.mp hb
  refine ⟨z-coord a,coord b-z,sub_pos.mpr (hu₂.lt_of_ne (hc a hu.1).2.2.1),
    sub_pos.mpr (hv₁.lt_of_ne (hc b hv.1).2.2.1.symm),⟨a,hu,by ring⟩,
    ⟨b,hv,by ring⟩,?_⟩
  intro c hq'
  rcases le_total (coord c) z with h'|h'
  · left
    by_contra! hn
    have hh := he c (hf.mem_toFinset.mpr ⟨hq',by linarith,h'⟩)
    linarith
  · right
    by_contra! hn
    have hh := hb' c (hg.mem_toFinset.mpr ⟨hq',h',by linarith⟩)
    linarith

variable {l r : ℝ}

theorem Nearest.values_eq (h : Nearest z X l r) : flanks z X = (l,r) := by
  obtain ⟨p,hp,h₁⟩ := h.left
  obtain ⟨q,hq,h₂⟩ := h.right
  apply Prod.ext
  · have hh : IsLeast (values (fun p => z-coord p) X) l := by
      refine ⟨⟨p,hp,by linarith [h.left_pos],by linarith⟩,?_⟩
      rintro _ ⟨w,hw,hw',rfl⟩
      rcases h.outside _ hw with he | he <;> linarith [h.right_pos]
    exact hh.csInf_eq
  · have hh : IsLeast (values (fun p => coord p-z) X) r := by
      refine ⟨⟨q,hq,by linarith [h.right_pos],by linarith⟩,?_⟩
      rintro _ ⟨w,hw,hw',rfl⟩
      rcases h.outside _ hw with he | he <;> linarith [h.left_pos]
    exact hh.csInf_eq

theorem nearest_ae (z : ℝ) (ht : 0 < t) :
    ∀ᵐ ω ∂storm, Nearest z (past t (raw ω)) (distances z t ω).1 (distances z t ω).2 := by
  filter_upwards [good,clean_ae z,left_exists z ht,right_exists z ht] with ω h hc hl hr
  obtain ⟨p,hp,hp'⟩ := hl
  obtain ⟨q,hq,hq'⟩ := hr
  obtain ⟨l,r,he⟩ := nearest_of_two (h.sub inter_subset_left) (hc.sub inter_subset_left)
    hp hq hp' hq'
  rw [distances,past,he.values_eq]
  exact he

theorem Nearest.window (h : Nearest z X l r) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    voidIn (z-a) (z+b) X ↔ a ≤ l ∧ b ≤ r := by
  constructor
  · intro hu
    obtain ⟨p,hp,h₁⟩ := h.left
    obtain ⟨q,hq,h₂⟩ := h.right
    constructor
    · by_contra! hn
      exact hu _ hp ⟨by linarith,by linarith [h.left_pos]⟩
    · by_contra! hn
      exact hu _ hq ⟨by linarith [h.right_pos],by linarith⟩
  · intro he p hp hv
    rcases h.outside p hp with hl|hl <;> linarith [hv.1,hv.2,he.1,he.2]

def jointLaw (z t : ℝ) := storm.map (distances z t)

instance joint_probability (z t) : IsProbabilityMeasure (jointLaw z t) :=
  ⟨by rw [jointLaw,Measure.map_apply (distances_meas z t) MeasurableSet.univ,preimage_univ,measure_univ]⟩

theorem joint_tail (z : ℝ) (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : 2 ≤ a+b) :
    jointLaw z t (Ici a ×ˢ Ici b) = ENNReal.ofReal (exp (-((a+b-2)*t)) * F t) := by
  have he : distances z t ⁻¹' (Ici a ×ˢ Ici b) =ᵐ[storm] emptyAt (z-a) (z+b) t :=
    (nearest_ae z ht).mono fun _ h => propext (h.window ha hb).symm
  rw [jointLaw,Measure.map_apply (distances_meas z t) (measurableSet_Ici.prod measurableSet_Ici),
    measure_congr he,← ENNReal.ofReal_toReal (measure_ne_top storm _)]
  change ENNReal.ofReal (Q _ _ _) = _
  rw [void_law (by linarith) ht.le,show z+b-(z-a)-2 = a+b-2 by ring]

end RsaFormal.ForceFront.Rods
