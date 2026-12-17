import SoftShelteringPoissonRain.Pocket.Versions

/-! # Observable rates and survival tests on the past sigma algebra -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Pocket
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

variable {t T : ℝ} {B : Set Sample}

def protection (z : Point) (cross : Bool) (t : ℝ) :=
  cut (earlier t) ⁻¹' realized z cross t

def openingRate (z : Point) (t : ℝ) (ω : Sample) := openRate z (cut (earlier t) ω)

theorem strict_cut_adapted (t : ℝ) (B : Set Sky) (hb : MeasurableSet (raw ⁻¹' B)) :
    MeasurableSet[rainHistory t] ((fun ω => raw (cut (earlier t) ω)) ⁻¹' B) := by
  let f := fun X : Sky => X ∩ earlier t
  have hs : earlier t ⊆ byTime t := fun p hp => (show p.2 < t from hp).le
  have he : (fun ω => raw (arrivals t ω)) ⁻¹' (f ⁻¹' B) = (fun ω => raw (cut (earlier t) ω)) ⁻¹' B := by
    ext ω
    simp only [mem_preimage,arrivals,raw_cut,f,inter_assoc,inter_eq_self_of_subset_right hs]
  refine ⟨_,?_,he⟩
  change MeasurableSet ((fun ω => raw (arrivals t ω)) ⁻¹' (f ⁻¹' B))
  rw [he]
  exact (show MeasurableSet (raw ⁻¹' B) from hb).preimage (cut_meas (earlier_meas _))

theorem protection_meas (z cross t) : MeasurableSet[rainHistory t] (protection z cross t) :=
  strict_cut_adapted t ({X | sixOnly (layout '' chart z cross (1/48)) z t X})
    (realized_meas z cross t)

theorem openingRate_adapted (z t) : Measurable[rainHistory t] (openingRate z t) := by
  intro B hb
  exact strict_cut_adapted t
    ((fun X => poseMeasure.real (freeNear z (seen (arena z) X))) ⁻¹' B)
    (hb.preimage (openRate_meas z))

theorem openingRate_pos (z cross t) :
    ∀ᵐ ω ∂law plane, ω ∈ protection z cross t → 0 < openingRate z t ω := by
  filter_upwards [regular (arena z) plane_meas] with ω hr
  intro hh
  obtain ⟨a,ha,_,_,_,he⟩ := openRate_eq (x := cut (earlier t) ω) (cross := cross) hh
    (hr.sub ((raw_cut _ _).subset.trans inter_subset_left))
    ((raw_cut _ _).subset.trans inter_subset_right)
  rw [openingRate,he]
  exact ha.1.pos

theorem history_clock (z : Point) (cross : Bool) (ht : 0 < t) (hT : t ≤ T)
    (hb : MeasurableSet[rainHistory t] B) :
    law plane ((B ∩ protection z cross t) ∩ {ω | ENNReal.ofReal T < clock z cross ω}) =
      ∫⁻ ω in B ∩ protection z cross t, noArrival (openingRate z t ω) (T-t) ∂law plane := by
  have hb' := (information_order z t).2.2 B hb
  have hm : MeasurePreserving (cut (earlier t)) (law plane) (old plane t) :=
    cut_law_raw _ (earlier_meas t)
  have hf : Measurable (fun x => noArrival (openRate z x) (T-t)) :=
    (((openRate_meas z).mul_const _).neg.exp).ennreal_ofReal
  have hu : B ∩ protection z cross t =ᵐ[law plane] cut (earlier t) ⁻¹' (B ∩ realized z cross t) :=
    (history_test hb).inter EventuallyEq.rfl
  have h := prefix_clock z cross ht hT hb'
  rw [← hm.map_eq,setLIntegral_map (hb'.inter (realized_meas _ _ _)) hf hm.measurable] at h
  rw [measure_congr (hu.inter EventuallyEq.rfl),Measure.restrict_congr_set hu]
  exact h

end RsaFormal.ForceFront.Pocket
