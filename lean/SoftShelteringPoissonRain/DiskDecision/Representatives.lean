import SoftShelteringPoissonRain.DiskDecision.HoleBounds

/-! # Finitely many actual holes and one representative peak for each -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


variable {z p x y : Point} {X : Sky} {h r b : ℝ} {D : Set Point} {a : Triple} {w : Weights}

theorem hole_self (hd : D ∈ holes z X) (hp : p ∈ D) : hole z X p = D := by
  obtain ⟨x,_,_,rfl⟩ := hd
  exact (connectedComponentIn_eq hp).symm

theorem holes_finite (hr : RegularRain (arena z) plane X)
    (hh : Small h) (hl : lowField z X h) : (holes z X).Finite := by
  obtain ⟨S,hS,_,_⟩ := finite_sites hr
  let A := {a : Triple | ∀ i, a i ∈ S}
  have hf : A.Finite := Set.Finite.pi' fun _ => Finset.finite_toSet S
  refine ((hf.image centerOf).image (hole z X)).subset ?_
  intro U hU
  obtain ⟨_,_,_,p,_,a,_,hp,_⟩ := hole_summit hr hh hl hU
  refine ⟨p,⟨a,?_,hp.toSupport.centerOf_eq⟩,hole_self hU hp.member⟩
  intro i
  exact (hS _).mpr ⟨hp.old i,(hp.toPeak.bounded i).trans_lt (by norm_num)⟩

def Represents (z : Point) (X : Sky) (h : ℝ) (P : ↥(holes z X) → Point) :=
  ∀ D, ∃ r a w, Summit z X D.val (P D) r a w ∧ r ≤ 1+h

theorem representatives (hr : RegularRain (arena z) plane X)
    (hh : Small h) (hl : lowField z X h) : ∃ P, Represents z X h P := by
  have he (D : ↥(holes z X)) := (hole_summit hr hh hl D.property).2.2.2
  choose P hp using he
  exact ⟨P,hp⟩

variable {P : ↥(holes z X) → Point}

theorem Represents.injective (hp : Represents z X h P) : Function.Injective P := by
  intro U V hu
  obtain ⟨_,_,_,h₁,_⟩ := hp U
  obtain ⟨_,_,_,h₂,_⟩ := hp V
  exact Subtype.ext ((hole_self U.property h₁.member).symm.trans
    (hu.symm ▸ hole_self V.property h₂.member))

theorem Represents.span (hp : Represents z X h P) (hh : Small h) (U : ↥(holes z X)) :
    holeDiam U.val ∈ Icc 0 (1:ℝ) := by
  obtain ⟨r,_,_,h₁,h₂⟩ := hp U
  have hu := (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (show r-1 ≤ h by linarith))
    slope_nn).trans hh.2
  exact ⟨h₁.width.1,by linarith only [hu,h₁.width.2]⟩

theorem Represents.sep (hp : Represents z X h P) (U V : ↥(holes z X)) :
    euclid (P U) (P V) ∈ Icc 0 6 := by
  obtain ⟨_,_,_,h₁,_⟩ := hp U
  obtain ⟨_,_,_,h₂,_⟩ := hp V
  refine ⟨euclid_nn _ _,(euclid_tri _ z _).trans ?_⟩
  rw [euclid_sym z]
  linarith [h₁.loc,h₂.loc]

def groundBand (p : Point) (b : ℝ) := {z | offset z p ≤ b}

theorem band_shell (p : Point) (b : ℝ) :
    groundBand p b =ᵐ[volume] roundDisk p (1/2+b) \ roundDisk p (1/2-b) := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (disk_boundary p (1/2-b))] with z hz
  have he : euclid z p ≠ 1/2-b := hz
  apply propext
  change |euclid p z-1/2| ≤ b ↔ euclid z p ≤ 1/2+b ∧ ¬ euclid z p ≤ 1/2-b
  rw [euclid_sym,abs_le]
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨by linarith,not_le.mpr (lt_of_le_of_ne (by linarith) he.symm)⟩
  · rintro ⟨h₁,h₂⟩
    constructor <;> linarith

theorem band_volume (p : Point) (hb : b ∈ Icc (0:ℝ) 6) :
    volume (groundBand p b) ≤ ENNReal.ofReal (8*π*b) := by
  rcases le_total b (1/2) with hu|hu
  · have hl := hb.1
    have h₁ : roundDisk p (1/2-b) ⊆ roundDisk p (1/2+b) := fun x h =>
      (show euclid x p ≤ 1/2-b from h).trans (by linarith)
    have h₂ : 0 ≤ 1/2-b := by linarith
    have hh := disk_mass p h₂
    rw [measure_congr (band_shell p b),measure_sdiff h₁
      (disk_compact _ _).isClosed.measurableSet.nullMeasurableSet
      (hh.trans_ne ENNReal.ofReal_ne_top),hh,disk_mass _ (by positivity),
      ← ENNReal.ofReal_sub _ (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith only [mul_nonneg pi_pos.le hl])
  · have hf : groundBand p b ⊆ roundDisk p (1/2+b) := by
      intro x hx
      change euclid x p ≤ _
      rw [euclid_sym]
      exact le_trans (sub_le_iff_le_add'.mp (abs_le.mp hx).2) le_rfl
    refine (measure_mono hf).trans ?_
    rw [disk_mass _ (by linarith),mul_comm 8,mul_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by nlinarith [hb.2]) pi_pos.le)

end RsaFormal.ForceFront.DiskDecision
