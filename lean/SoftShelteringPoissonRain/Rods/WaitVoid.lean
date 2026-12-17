import SoftShelteringPoissonRain.Rods.Sure

/-! # The future void cost on an early guaranteed gap, with both endpoint conventions -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Rods
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real


def between (closed : Bool) (a b : ℝ) := if closed then Icc a b else Ioo a b

def spanPos (closed : Bool) (a b : ℝ) :=
  Icc 0 (2*π) ×ˢ (between closed a b ×ˢ Ioo (0:ℝ) 1)

def landing (closed : Bool) (z t T : ℝ) (d : ℝ × ℝ) :=
  spanPos closed (z-d.1+1) (z+d.2-1) ×ˢ Icc t T

theorem landing_iff {c z t T d} {p : Atom} :
    p ∈ landing c z t T d ↔ p.1 ∈ lane ∧
      coord p ∈ between c (z-d.1+1) (z+d.2-1) ∧ p.2 ∈ Icc t T :=
  ⟨fun h => ⟨⟨h.1.1,trivial,h.1.2.2⟩,h.1.2.1,h.2⟩,
    fun h => ⟨⟨h.1.1,h.2.1,h.1.2.2⟩,h.2.2⟩⟩

theorem landing_meas (c z t T d) : MeasurableSet (landing c z t T d) := by
  cases c
  · exact (strip_meas _ _).prod measurableSet_Icc
  · exact (measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Ioo)).prod
      measurableSet_Icc

theorem spanPos_mass (c a b) : poseMeasure (spanPos c a b) = ENNReal.ofReal (b-a) := by
  have h : volume (between c a b) = ENNReal.ofReal (b-a) := by
    cases c
    · exact Real.volume_Ioo
    · exact Real.volume_Icc
  rw [poseMeasure,spanPos,Measure.prod_prod,Disk.angle_mass,one_mul,Measure.volume_eq_prod,
    Measure.prod_prod,h,Real.volume_Ioo]
  simp

variable {t T : ℝ} {d : ℝ × ℝ}

theorem landing_mass (c z T d) (ht : 0 < t) :
    (base.restrict (Saturation.earlier t)ᶜ) (landing c z t T d) =
      ENNReal.ofReal (slack d) * ENNReal.ofReal (T-t) := by
  have hh := landing_meas c z t T d
  have h₁ : landing c z t T d ⊆ (Saturation.earlier t)ᶜ :=
    fun _ h => not_lt_of_ge h.2.1
  have h₂ : landing c z t T d ⊆ univ ×ˢ Ioi (0:ℝ) :=
    fun _ h => ⟨trivial,ht.trans_le h.2.1⟩
  rw [Measure.restrict_apply hh,inter_eq_self_of_subset_left h₁,base,intensity,
    Measure.restrict_apply hh,inter_eq_self_of_subset_left h₂,ambient,landing,
    Measure.prod_prod,spanPos_mass,Real.volume_Icc,slack]
  congr 2
  ring

def quietWeight (t T u : ℝ) := ENNReal.ofReal (exp (-(u*(T-t))))

theorem quietWeight_meas (t T) : Measurable (quietWeight t T) := by
  unfold quietWeight
  fun_prop

theorem quiet_cost (c z) (ht : 0 < t) (hT : t ≤ T) (hd : d ∈ sureDomain) :
    fresh univ t {y | ∀ p ∈ raw y, p ∉ landing c z t T d} = quietWeight t T (slack d) := by
  have hm := landing_mass c z T d ht
  have hf : IsFiniteMeasure
      ((base.restrict (Saturation.earlier t)ᶜ).restrict (landing c z t T d)) :=
    isFiniteMeasure_restrict.mpr (by rw [hm]; finiteness)
  rw [show fresh univ t = spray (base.restrict (Saturation.earlier t)ᶜ) from rfl,
    Saturation.void_law _ (landing_meas _ _ _ _ _),measureReal_def,hm,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (show 0 ≤ slack d from sub_nonneg.mpr hd.1.2.2.le),
    ENNReal.toReal_ofReal (sub_nonneg.mpr hT)]
  rfl

def keptOpen (c : Bool) (z t T : ℝ) := {u : Sample × Sample |
  flanks z (raw u.1) ∈ sureDomain ∧
    ∀ p ∈ raw u.2, p ∉ landing c z t T (flanks z (raw u.1))}

theorem keptOpen_meas (c z t T) : MeasurableSet (keptOpen c z t T) := by
  have hm : Measurable (fun u : Sample × Sample => flanks z (raw u.1)) :=
    (flanks_meas z).comp measurable_fst
  refine (sureDomain_meas.preimage hm).inter (all_marks measurable_snd
    (P := fun u p => p ∉ landing c z t T (flanks z (raw u.1))) ?_).setOf
  simp_rw [landing_iff]
  have ha : Measurable (fun u : (Sample × Sample) × Atom => z-(flanks z (raw u.1.1)).1+1) :=
    (measurable_const.sub (hm.fst.comp measurable_fst)).add measurable_const
  have hb : Measurable (fun u : (Sample × Sample) × Atom => z+(flanks z (raw u.1.1)).2-1) :=
    (measurable_const.add (hm.snd.comp measurable_fst)).sub measurable_const
  have hp : Measurable (fun u : (Sample × Sample) × Atom => coord u.2) :=
    coord_meas.comp measurable_snd
  refine Measurable.not ((lane_meas.mem.comp measurable_snd.fst).and
    (Measurable.and ?_ (measurableSet_Icc.mem.comp measurable_snd.snd)))
  cases c
  · exact (measurableSet_lt ha hp).mem.and (measurableSet_lt hp hb).mem
  · exact (measurableSet_le ha hp).mem.and (measurableSet_le hp hb).mem

def still (c : Bool) (z t T : ℝ) :=
  separate (Saturation.earlier t) ⁻¹' keptOpen c z t T

theorem still_iff (c z t T ω) :
    ω ∈ still c z t T ↔ distances z t ω ∈ sureDomain ∧
      ∀ p ∈ raw ω, p ∉ landing c z t T (distances z t ω) := by
  unfold still separate keptOpen
  simp only [mem_preimage,mem_ofPred_eq,raw_cut]
  refine and_congr_right fun _ => ⟨fun h p hp he =>
    h p ⟨hp,not_lt_of_ge he.2.1⟩ he,fun h p hp => h _ hp.1⟩

theorem still_price (c z) (ht : 0 < t) (hT : t ≤ T) :
    storm (still c z t T) =
      ∫⁻ ω in distances z t ⁻¹' sureDomain, quietWeight t T (slack (distances z t ω)) ∂storm := by
  let A := {x | flanks z (raw x) ∈ sureDomain}
  let f := fun x => quietWeight t T (slack (flanks z (raw x)))
  have hm : Measurable (A.indicator f) := ((quietWeight_meas _ _).comp
    (slack_meas.comp (flanks_meas z))).indicator (sureDomain_meas.preimage (flanks_meas z))
  have he (x : Sample) : fresh univ t (Prod.mk x ⁻¹' keptOpen c z t T) = A.indicator f x := by
    by_cases hx : flanks z (raw x) ∈ sureDomain
    · rw [indicator_of_mem (show x ∈ A from hx)]
      have hh : Prod.mk x ⁻¹' keptOpen c z t T =
          {y | ∀ p ∈ raw y, p ∉ landing c z t T (flanks z (raw x))} := by
        ext; simp [keptOpen,hx]
      rw [hh,quiet_cost c z ht hT hx]
    · simp [A,indicator,keptOpen,preimage,hx]
  have hu := (separate_law base (earlier_meas t)).measure_preimage
    (keptOpen_meas c z t T).nullMeasurableSet
  refine hu.trans ?_
  change ((old univ t).prod (fresh univ t)) (keptOpen c z t T) = _
  rw [Measure.prod_apply (keptOpen_meas _ _ _ _)]
  simp_rw [he]
  rw [← (cut_law_raw base (earlier_meas t)).lintegral_comp hm,
    ← lintegral_indicator (sureDomain_meas.preimage (distances_meas z t))]
  apply lintegral_congr
  intro ω
  simp only [indicator,A,f,mem_ofPred_eq,distances,past,raw_cut,mem_preimage]

end RsaFormal.ForceFront.Rods
