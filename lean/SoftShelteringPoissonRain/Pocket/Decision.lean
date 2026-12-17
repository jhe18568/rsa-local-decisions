import SoftShelteringPoissonRain.Pocket.First

/-! # Strict-past snapshots and the first meeting time with jumps included -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Pocket
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

variable {z : Point} {t u : ℝ} {X : Sky} {E : Set State}

def through (z : Point) (t : ℝ) (X : Sky) :=
  (seen (arena z) X).filter fun p => ∃ s ≤ t, (p,s) ∈ winnersAt (arena z) X

theorem through_mem (h : RegularRain (arena z) plane X) {p : Pose} :
    p ∈ through z t X ↔ p ∈ (arena z).F ∧ ∃ s ≤ t, (p,s) ∈ winnersAt (arena z) X := by
  rw [through,Finset.mem_filter,seen_mem h]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun ⟨hp,s,hs,h⟩ => ⟨⟨hp,s,h⟩,s,hs,h⟩⟩

theorem right_constant (h : RegularRain (arena z) plane X) (t : ℝ) :
    ∃ v > t, ∀ s ∈ Ioc t v, snapshot z s X = through z t X := by
  let B := {p ∈ winnersAt (arena z) X | p.1 ∈ (arena z).F ∧ t < p.2}
  have hf : B.Finite := (finitely_many h).subset fun _ h => ⟨h.1,h.2.1⟩
  obtain ⟨v,hv,hv'⟩ : ∃ v > t, ∀ p ∈ B, v ≤ p.2 := by
    rcases B.eq_empty_or_nonempty with he|⟨p,hp⟩
    · exact ⟨t+1,by linarith,by simp [he]⟩
    obtain ⟨q,hq,hq'⟩ := hf.toFinset.exists_min_image Prod.snd ⟨p,hf.mem_toFinset.mpr hp⟩
    exact ⟨q.2,(hf.mem_toFinset.mp hq).2.2,fun w hw => hq' w (hf.mem_toFinset.mpr hw)⟩
  refine ⟨v,hv,fun s hs => ?_⟩
  ext p
  rw [snapshot,before_mem h,through_mem h]
  refine and_congr_right fun hp => ?_
  exact ⟨fun ⟨u,hu,hu'⟩ => ⟨u,le_of_not_gt fun he =>
    (hu'.trans_le hs.2).not_ge (hv' _ ⟨hu,hp,he⟩),hu⟩,
    fun ⟨u,hu,hu'⟩ => ⟨u,hu',hu.trans_lt hs.1⟩⟩

theorem through_ae (z : Point) (t : ℝ) :
    ∀ᵐ ω ∂law plane, through z t (raw ω) = snapshot z t (raw ω) := by
  filter_upwards [regular (arena z) plane_meas,Saturation.cutoff plane t] with ω h ht
  ext p
  rw [snapshot,before_mem h,through_mem h]
  refine and_congr_right fun hp => ?_
  exact ⟨fun ⟨u,hu,hu'⟩ => ⟨u,hu',(ht.symm.subset ⟨hu'.1,hu⟩).2⟩,
    fun ⟨u,hu,hu'⟩ => ⟨u,hu'.le,hu⟩⟩

def firstTime (z : Point) (E : Set State) (X : Sky) :=
  ⨅ q : ℚ, if 0 ≤ q ∧ snapshot z q X ∈ E then ENNReal.ofReal (q : ℝ) else ⊤

def persists (z : Point) (E : Set State) (X : Sky) :=
  ∀ t u : ℝ, 0 ≤ t → t ≤ u → snapshot z t X ∈ E → snapshot z u X ∈ E

theorem snapshot_meas (z : Point) (t : ℝ) (hm : MeasurableSet (cfg ⁻¹' E)) :
    MeasurableSet {ω | snapshot z t (raw ω) ∈ E} := by
  simpa only [snapshot,past,raw_cut,preimage_ofPred_eq] using
    (seen_meas (arena z) hm).preimage (cut_meas (earlier_meas t))

theorem firstTime_meas (z : Point) (hm : MeasurableSet (cfg ⁻¹' E)) :
    Measurable (fun ω => firstTime z E (raw ω)) :=
  Measurable.iInf fun _q : ℚ => Measurable.ite
    (measurable_const.and (snapshot_meas z _ hm).mem).setOf measurable_const measurable_const

theorem firstTime_gt (h : RegularRain (arena z) plane X) (he : persists z E X) (ht : 0 ≤ t) :
    ENNReal.ofReal t < firstTime z E X ↔ through z t X ∉ E := by
  obtain ⟨v,hv,hc⟩ := right_constant h t
  constructor
  · intro hi hm
    obtain ⟨s,_,hs,hs'⟩ := ENNReal.lt_iff_exists_real_btwn.mp hi
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn
      (lt_min hv ((ENNReal.ofReal_lt_ofReal_iff'.mp hs).1))
    have hq₀ : 0 ≤ q := by exact_mod_cast (ht.trans hq.le : 0 ≤ (q:ℝ))
    have hh : snapshot z q X ∈ E := (hc q ⟨hq,(lt_min_iff.mp hq').1.le⟩).symm ▸ hm
    have hl : firstTime z E X ≤ ENNReal.ofReal (q:ℝ) := by
      unfold firstTime
      exact iInf_le_of_le q (by rw [ite_eq_left ⟨hq₀,hh⟩])
    exact hs'.not_ge (hl.trans (ENNReal.ofReal_le_ofReal (lt_min_iff.mp hq').2.le))
  · intro hn
    have ho : snapshot z v X ∉ E := by rw [hc v ⟨hv,le_rfl⟩]; exact hn
    rw [firstTime,lt_iInf_iff]
    refine ⟨ENNReal.ofReal v,(ENNReal.ofReal_lt_ofReal_iff (ht.trans_lt hv)).mpr hv,?_⟩
    intro q
    split
    · rename_i hh
      exact ENNReal.ofReal_le_ofReal (le_of_not_gt fun h' =>
        ho (he q v (by exact_mod_cast hh.1) h'.le hh.2))
    · exact le_top

end RsaFormal.ForceFront.Pocket
