import SoftShelteringPoissonRain.Saturation.Translate

/-! # Stationarity and unit-area mean for planar saturation -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Saturation
open Local Midpoint Window Late

open SoftSheltering Filter
open RsaFormal.ForceFront.Late.Frame
variable {S U : Scene} {F : Late.Frame} {Ω : Set Pose} {t : ℝ}

def square (S : Scene) (z : Point) (k : ℕ) (ht : 0 < t) : Scene :=
  ⟨S.K,S.compact,S.solid,Icc (0:ℝ) (2*Real.pi) ×ˢ Metric.closedBall z (k:ℝ),
    measurableSet_Icc.prod measurableSet_closedBall,
    isCompact_Icc.isBounded.prod Metric.isBounded_closedBall,t,ht⟩

theorem square_translate (S : Scene) (z : Point) (k : ℕ) (ht : 0 < t) :
    translate z ⁻¹' (square S z k ht).F = (square S 0 k ht).F := by
  ext p
  simp only [square,mem_preimage,translate,mem_prod,Metric.mem_closedBall]
  simp

theorem point_local (Ω B : Set Pose) (K : Set Point) (z : Point)
    (hb : Ω ∩ fiber K z ⊆ B) : LocalOn Ω B (atPoint K z) := by
  intro Y Y' hy hy' hm
  have he : z ∈ covered K Y ↔ z ∈ covered K Y' := by
    constructor
    · intro h
      obtain ⟨p,hp,hc⟩ := mem_iUnion₂.mp h
      exact mem_iUnion₂.mpr ⟨p,(hm p (hb ⟨hy p hp,hc⟩)).mp hp,hc⟩
    · intro h
      obtain ⟨p,hp,hc⟩ := mem_iUnion₂.mp h
      exact mem_iUnion₂.mpr ⟨p,(hm p (hb ⟨hy' p hp,hc⟩)).mpr hp,hc⟩
  exact if_congr he rfl rfl

theorem atPoint_event (U : Scene) (z : Point) (Y : State) (hy : Legal U Y) :
    atPoint (interior U.K) z Y = Zone.event (covers U z).I Y := by
  have he : z ∈ covered (interior U.K) Y ↔ Y ∈ (covers U z).I := by
    constructor
    · intro h
      obtain ⟨p,hp,hc⟩ := mem_iUnion₂.mp h
      exact ⟨p,hp,hy.1 _ hp,hc⟩
    · rintro ⟨p,hp,_,hc⟩
      exact mem_iUnion₂.mpr ⟨p,hp,hc⟩
  exact if_congr he rfl rfl

theorem square_limit (S : Scene) (z : Point) (ht : 0 < t) :
    Tendsto (fun k => P (square S z k ht) (atPoint (interior S.K) z)) atTop
      (nhds (pointProbability S (old plane t) z)) := by
  obtain ⟨F,hf⟩ := Late.Frame.exists_fit S.compact S.solid
  let U := observer S F plane_meas plane_turns z
  have hb : plane ∩ fiber (interior S.K) z ⊆ U.F :=
    (target_C hf plane_meas plane_turns z).symm.subset.trans (target S F plane_meas plane_turns z).sub
  have he : pointProbability S (old plane t) z =
      now U plane t (atPoint (interior S.K) z) := by
    rw [← target_prefix hf plane_meas plane_turns]
    apply integral_congr_ae
    filter_upwards [old_regular U plane_meas t] with x hx
    exact (atPoint_event U z _ (seen_legal hx)).symm
  rw [he]
  refine prefix_limit (L := fun k => square S z k ht) plane_meas plane_turns (fun _ => rfl)
    (fun _ _ hp => ⟨hp.1,trivial⟩) (fun _ => rfl) ?_ hb
    (point_unit isOpen_interior.measurableSet z) (point_local _ _ _ z Subset.rfl)
  intro p hp
  obtain ⟨n,hn⟩ := exists_nat_ge (dist p.2 z)
  filter_upwards [eventually_ge_atTop n] with k hk
  exact ⟨hp.1,Metric.mem_closedBall.mpr (hn.trans (Nat.cast_le.mpr hk))⟩

theorem stationary_prefix (S : Scene) (z : Point) (ht : 0 < t) :
    pointProbability S (old plane t) z = pointProbability S (old plane t) 0 := by
  refine tendsto_nhds_unique_of_eventuallyEq (square_limit S z ht) (square_limit S 0 ht)
    (Eventually.of_forall fun k => ?_)
  exact translated_P (S := square S 0 k ht) (U := square S z k ht) rfl rfl z
    (square_translate S z k ht) isOpen_interior.measurableSet

theorem stationary_terminal (S : Scene) (z : Point) :
    pointProbability S (law plane) z = pointProbability S (law plane) 0 :=
  tendsto_nhds_unique_of_eventuallyEq (point_limit S plane_meas plane_turns z)
    (point_limit S plane_meas plane_turns 0)
    ((eventually_gt_atTop (0:ℝ)).mono (fun _ => stationary_prefix S z))

theorem stationary_area (S : Scene) (z : Point) (μ : Measure Sample) [IsProbabilityMeasure μ]
    {D : Set Point} (hd : 0 < volume.real D)
    (hs : ∀ w, pointProbability S μ w = pointProbability S μ 0) :
    areaMean S μ D = pointProbability S μ z := by
  rw [area_identity S μ hd,hs z,show pointProbability S μ =
    fun _ => pointProbability S μ 0 from funext hs,setIntegral_const,smul_eq_mul,
    mul_div_cancel_left₀ _ hd.ne']

theorem plane_readouts (hf : F.Fits S.K) (z : Point) {D : Set Point}
    (hd : 0 < volume.real D) (ht : 0 < t) :
    let Z := target S F plane_meas plane_turns z
    Z.terminal plane = areaMean S (law plane) D ∧
    Z.θ plane t = areaMean S (old plane t) D := by
  exact ⟨(target_final hf _ _ z).trans
    (stationary_area S z _ hd (stationary_terminal S)).symm,
    (target_prefix hf _ _ t z).trans
      (stationary_area S z _ hd (fun w => stationary_prefix S w ht)).symm⟩

end RsaFormal.ForceFront.Saturation
