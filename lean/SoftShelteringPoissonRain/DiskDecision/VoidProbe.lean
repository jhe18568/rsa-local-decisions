import SoftShelteringPoissonRain.DiskDecision.ExtraCost

/-! # A measurable local certificate for a large surviving opening -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

variable {z p : Point} {X : Sky} {h u v : ℝ}

def probeSet (z : Point) (h u v : ℝ) (X : Sky) :=
  {q ∈ ball z 5 | vacant (ball q.2 (h/2)) u v X}

def voidArea (h : ℝ) := π*(h/2)^2

def wide (z : Point) (h u v : ℝ) (X : Sky) :=
  ENNReal.ofReal (voidArea h) ≤ poseMeasure (probeSet z h u v X)

theorem probe_joint (z h u v) :
    MeasurableSet {w : Sample × Pose | w.2 ∈ probeSet z h u v (raw w.1)} := by
  have hm : Measurable (fun w : (Sample × Pose) × Atom => euclid w.2.1.2 w.1.2.2) :=
    (dist_cont (X := Point × Point) continuous_fst continuous_snd).measurable.comp
      (measurable_snd.fst.snd.prodMk measurable_fst.snd.snd)
  have hu : Measurable (fun w : (Sample × Pose) × Atom => w.2.1 ∈ ball w.1.2.2 (h/2)) :=
    (plane_meas.mem.comp measurable_snd.fst).and (measurableSet_lt hm measurable_const).mem
  have hv : Measurable (fun w : (Sample × Pose) × Atom =>
      w.2 ∉ ball w.1.2.2 (h/2) ×ˢ Ioo u v) :=
    (hu.and (measurableSet_Ioo.mem.comp measurable_snd.snd)).not
  have hc := all_marks (E := Sample × Pose) measurable_fst
    (P := fun w p => p ∉ ball w.2.2 (h/2) ×ˢ Ioo u v) hv
  exact ((ball_meas z 5).preimage measurable_snd).inter hc.setOf

theorem wide_meas (z h u v) : Measurable (fun ω => wide z h u v (raw ω)) :=
  (measurableSet_le measurable_const (measurable_measure_prodMk_left (probe_joint z h u v))).mem

theorem wide_reads (z : Point) (hh : h ≤ 1/4) (u v) :
    ReadsPart (space (ball z 7)) (wide z h u v) := by
  intro X
  have he : probeSet z h u v X = probeSet z h u v (X ∩ space (ball z 7)) := by
    ext q
    refine and_congr_right fun hq => ?_
    apply (vacant_part _ _ _).mono
    rintro a ha
    exact ⟨ha.1.1,(euclid_tri _ q.2 _).trans_lt (by linarith [ha.1.2,hq.2])⟩
  rw [wide,wide,he]

theorem wide_of_ball (hh : h ∈ Ioc (0:ℝ) (1/4)) (hp : euclid p z ≤ 3)
    (hv : vacant (ball p h) u v X) : wide z h u v X := by
  unfold wide voidArea
  rw [← ball_mass p (by linarith [hh.1] : 0 ≤ h/2)]
  apply measure_mono
  intro q hq
  refine ⟨⟨hq.1,(euclid_tri _ p _).trans_lt (by linarith [hq.2,hh.2])⟩,?_⟩
  rintro a ha ⟨hx,ht⟩
  exact hv a ha ⟨⟨hx.1,(euclid_tri _ q.2 _).trans_lt (by linarith [hx.2,hq.2])⟩,ht⟩

theorem probe_integral (z : Point) (hh : 0 < h) (hu : 0 ≤ u) (hv : u ≤ v) :
    (∫⁻ ω, poseMeasure (probeSet z h u v (raw ω)) ∂storm) =
      ENNReal.ofReal (π*5^2) * ENNReal.ofReal (exp (-(voidArea h * (v-u)))) := by
  let B := {w : Sample × Pose | w.2 ∈ probeSet z h u v (raw w.1)}
  have hm := probe_joint z h u v
  have he (q) : storm ((fun ω => (ω,q)) ⁻¹' B) =
      (ball z 5).indicator (fun _ => ENNReal.ofReal (exp (-(voidArea h*(v-u))))) q := by
    by_cases hq : q ∈ ball z 5
    · rw [indicator_of_mem hq,show (fun ω => (ω,q)) ⁻¹' B =
        {ω | vacant (ball q.2 (h/2)) u v (raw ω)} by ext; exact and_iff_right hq]
      rw [vacant_prob (ball_meas _ _) ((Disk.win_compact _ _).isBounded.subset (ball_sub _ _))
        hu hv,ball_real _ (by positivity),voidArea]
    · simp [B,probeSet,preimage,indicator,hq]
  have ht : (storm.prod poseMeasure) B = _ := Measure.prod_apply hm
  rw [Measure.prod_apply_symm hm] at ht
  refine ht.symm.trans ?_
  change (∫⁻ q, storm ((fun ω => (ω,q)) ⁻¹' B) ∂poseMeasure) = _
  simp_rw [he]
  rw [lintegral_indicator (ball_meas _ _),setLIntegral_const,
    ball_mass _ (by norm_num),mul_comm]

end RsaFormal.ForceFront.DiskDecision
