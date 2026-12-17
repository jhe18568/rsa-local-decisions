import SoftShelteringPoissonRain.Positive.Disks.Single

/-! # Exact single-disk terms and a geometric test for positive uncovered area -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

namespace Round
open Real Disk

def ball (z : Point) (r : ℝ) := {p ∈ plane | euclid p.2 z < r}

variable {S : Scene} {z x y : Point} {p q : Pose} {r : ℝ}

theorem ball_meas (z : Point) (r : ℝ) : MeasurableSet (ball z r) :=
  plane_meas.inter (measurableSet_lt ((euclid_cont z).comp continuous_snd).measurable measurable_const)

theorem ball_sub (z : Point) (r : ℝ) : ball z r ⊆ win z r :=
  fun _ h => ⟨h.1.1,h.2.le⟩

theorem ball_mass (z : Point) (hr : 0 ≤ r) : poseMeasure (ball z r) = ENNReal.ofReal (π*r^2) := by
  refine (measure_congr ?_).trans (win_mass z hr)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (tangent_null z r)] with p hp
  apply propext
  exact ⟨fun h => ball_sub _ _ h,fun h => ⟨⟨h.1,trivial⟩,lt_of_le_of_ne h.2 hp⟩⟩

theorem ball_real (z : Point) (hr : 0 ≤ r) : poseMeasure.real (ball z r) = π*r^2 := by
  rw [measureReal_def,ball_mass z hr,ENNReal.toReal_ofReal (by positivity)]

theorem inside (h : S.K = K) : enclosing S (1/2) := by
  intro x hx
  rw [h,K,disk_int _ (by norm_num)] at hx
  exact le_of_lt hx

theorem ground_eq (h : S.K = K) (z : Point) : ground S plane z = ball z (1/2) := by
  ext p
  exact and_congr_right fun _ => (covers_iff h p z).trans (by rw [euclid_sym])

theorem ban_eq (h : S.K = K) (p : Pose) : plane ∩ ban S p = ball p.2 1 :=
  Set.ext fun q => and_congr_right fun _ => collision h q p

theorem setup (h : S.K = K) (z : Point) :
    Setup S plane (ball z (1/2)) z (1/2) 1 := by
  have hh := ground_setup (inside h) plane_meas plane_turns z
  rwa [ground_eq h,show (2:ℝ)*(1/2) = 1 by norm_num] at hh

theorem first_competitors (h : S.K = K) (hp : p ∈ ball z (1/2)) :
    ball z (1/2) ∪ plane ∩ ban S p = ball p.2 1 := by
  rw [ban_eq h,union_eq_self_of_subset_left]
  intro q hq
  exact ⟨hq.1,(euclid_tri q.2 z _).trans_lt
    (by rw [euclid_sym z]; linarith [hp.2,hq.2])⟩

theorem single_hit (h : S.K = K) (z : Point) :
    plus S plane (ball z (1/2)) ⊤ z (1/2) 1 1 = 1/4 := by
  have he (p) (hp : p ∈ ball z (1/2)) :
      poseMeasure.real (ball z (1/2) ∪ plane ∩ ban S p) = π := by
    rw [first_competitors h hp,ball_real _ zero_le_one,one_pow,mul_one]
  rw [single (setup h z) ⊤ he,ball_real _ (by norm_num),times_top,
    exponential pi_pos,ENNReal.toReal_ofReal (by positivity)]
  field_simp
  ring

/-- A point of the closed target strictly missed by a finite family of
closed exclusion disks implies positive free area in the open target. -/
theorem uncovered {n} (h : S.K = K) {a : vector n} (hx : euclid x z ≤ 1/2)
    (hf : ∀ i, 1 < euclid x (a i).2) :
    0 < poseMeasure (residue S (ball z (1/2)) a) := by
  let U := ⋂ i, {q | 1 < euclid q (a i).2}
  have ho : IsOpen U := isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const (euclid_cont _)
  have hu : x ∈ U := mem_iInter.mpr hf
  have hm : x ∈ closure {q | euclid q z < 1/2} := by
    have hd : closure {q | euclid q z < 1/2} = roundDisk z (1/2) := by
      let f := Complex.equivRealProdCLM.toHomeomorph.symm
      have he : {q | euclid q z < 1/2} = f ⁻¹' Metric.ball (f z) (1/2) := rfl
      rw [he,← f.preimage_closure,closure_ball _ (by norm_num)]
      rfl
    exact hd.symm ▸ hx
  have hne := mem_closure_iff.mp hm U ho hu
  have hp := (ho.inter (isOpen_lt (euclid_cont z) continuous_const)).measure_pos volume hne
  refine lt_of_lt_of_le (a := 0) (b := poseMeasure (Icc 0 (2*π) ×ˢ
    (U ∩ {q | euclid q z < 1/2}))) ?_ (measure_mono ?_)
  · rw [poseMeasure,Measure.prod_prod,angle_mass,one_mul]; exact hp
  · intro p hp
    exact ⟨⟨⟨hp.1,trivial⟩,hp.2.2⟩,fun i hc =>
      ((show 1 < euclid p.2 (a i).2 from mem_iInter.mp hp.2.1 i).not_ge
        ((collision h _ _).mp hc).le)⟩

end Round

end RsaFormal.ForceFront.Positive
