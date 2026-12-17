import SoftShelteringPoissonRain.DiskDecision.StationaryTests

/-! # The precise unit-square probe and its six and seven unit enlargements -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


def padded (r : ℝ) := Icc (-r) (1+r) ×ˢ Icc (-r) (1+r)

def available (X : Sky) := {p ∈ padded 6 | strict 0 X p}

def squareField (X : Sky) := Icc 0 (2*π) ×ˢ available X

def squareMass (X : Sky) := volume.real (available X)

theorem padded_meas (r) : MeasurableSet (padded r) := measurableSet_Icc.prod measurableSet_Icc

theorem padded_unit : volume (padded 0) = 1 := by
  rw [padded,Measure.volume_eq_prod,Measure.prod_prod,volume_Icc]
  simp

theorem unit_in : padded 0 ⊆ roundDisk (1/2,1/2) 1 := by
  rintro x ⟨⟨ha,hb⟩,⟨hc,hd⟩⟩
  change euclid _ _ ≤ _
  rw [← sq_le_sq₀ (euclid_nn _ _) zero_le_one,euclid_sq]
  dsimp
  nlinarith

theorem field_in {a : Point} (ha : a ∈ padded 6) : euclid a 0 ≤ 12 := by
  obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := ha
  rw [← sq_le_sq₀ (euclid_nn _ _) (by norm_num),euclid_sq]
  simp only [Prod.fst_zero,Prod.snd_zero]
  nlinarith

theorem within_seven {x y : Point} (h : x ∈ padded 6) (hv : euclid x y < 1) :
    y ∈ padded 7 := by
  obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := h
  have he := (sq_lt_sq₀ (euclid_nn _ _) zero_le_one).mpr hv
  rw [euclid_sq] at he
  have hu : |x.1-y.1| < 1 := by
    rw [← sq_lt_sq₀ (abs_nonneg _) zero_le_one,sq_abs]
    linarith [sq_nonneg (x.2-y.2)]
  have hw : |x.2-y.2| < 1 := by
    rw [← sq_lt_sq₀ (abs_nonneg _) zero_le_one,sq_abs]
    linarith [sq_nonneg (x.1-y.1)]
  exact ⟨by constructor <;> linarith [abs_lt.mp hu],by constructor <;> linarith [abs_lt.mp hw]⟩

theorem seven_in {p : Pose} (hp : p ∈ plane) (ha : p.2 ∈ padded 7) :
    p ∈ halo 0 (radius 0) := by
  obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := ha
  refine ⟨hp,lt_of_le_of_lt (b := 12) ?_ (by linarith [radius_ge 0])⟩
  rw [← sq_le_sq₀ (euclid_nn _ _) (by norm_num),euclid_sq]
  simp only [Prod.fst_zero,Prod.snd_zero]
  nlinarith

theorem strict_joint :
    Measurable (fun u : Sample × Point => strict 0 (raw u.1) u.2) := by
  have he (u : Sample × Point) : strict 0 (raw u.1) u.2 ↔
      ∀ p ∈ raw u.1, chosen (arena 0) (raw u.1) p → 1 < euclid u.2 p.1.2 :=
    ⟨fun h p hp hc => h _ ⟨p,⟨hp,hc⟩,rfl⟩,by rintro h _ ⟨p,hp,rfl⟩; exact h p hp.1 hp.2⟩
  simp_rw [he]
  exact all_marks measurable_fst (P := fun u p =>
    chosen (arena 0) (raw u.1) p → 1 < euclid u.2 p.1.2)
    (((chosen_meas _).comp (measurable_fst.fst.prodMk measurable_snd)).imp
      (measurableSet_lt measurable_const (euclid_meas measurable_fst.snd measurable_snd.fst.snd)).mem)

theorem available_joint : MeasurableSet {u : Sample × Point | u.2 ∈ available (raw u.1)} :=
  ((padded_meas 6).preimage measurable_snd).inter strict_joint.setOf

theorem squareField_joint :
    MeasurableSet {u : Sample × Pose | u.2 ∈ squareField (raw u.1)} :=
  (measurableSet_Icc.preimage measurable_snd.fst).inter
    (available_joint.preimage (measurable_fst.prodMk measurable_snd.snd))

theorem squareField_bounded (X) : Bornology.IsBounded (squareField X) :=
  isCompact_Icc.isBounded.prod ((Saturation.disk_compact (0:Point) 12).isBounded.subset
    (fun _ h => field_in h.1))

theorem squareField_mass (X) : poseMeasure.real (squareField X) = squareMass X := by
  rw [measureReal_def,poseMeasure,squareField,Measure.prod_prod,Disk.angle_mass,one_mul]
  rfl

theorem squareMass_meas : Measurable (fun x => squareMass (raw x)) :=
  (measurable_measure_prodMk_left (ν := volume) available_joint).ennreal_toReal

end RsaFormal.ForceFront.DiskDecision
