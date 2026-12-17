import SoftShelteringPoissonRain.Fluctuation.LocalTest.Relocate

/-! # Half-open square grids and their exact intensity at every translation -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

namespace Grid

abbrev Site := ℤ × ℤ

def rad (i : Site) := max i.1.natAbs i.2.natAbs

def sites (n : ℕ) := (Finset.Icc (-(n:ℤ)) n) ×ˢ (Finset.Icc (-(n:ℤ)) n)

def moves := (sites 1).erase 0

abbrev Step := {i : Site // i ∈ moves}

variable {i j k : Site} {n : ℕ}

@[simp] theorem rad_zero : rad 0 = 0 := rfl

theorem rad_neg (i) : rad (-i) = rad i := by simp [rad]

theorem rad_sub (i j) : rad (i-j) = rad (j-i) := by rw [← neg_sub,rad_neg]

theorem rad_add (i j) : rad (i+j) ≤ rad i + rad j := by
  simp only [rad,Prod.fst_add,Prod.snd_add]; omega

theorem rad_tri (i j k) : rad (i-k) ≤ rad (i-j) + rad (j-k) := by
  simpa only [sub_add_sub_cancel] using rad_add (i-j) (j-k)

@[simp] theorem mem_sites : i ∈ sites n ↔ rad i ≤ n := by
  simp only [sites,Finset.mem_product,Finset.mem_Icc,rad]
  omega

theorem sites_card (n) : (sites n).card = (2*n+1)^2 := by
  simp only [sites,Finset.card_product,Int.card_Icc,sq]
  congr 1 <;> omega

theorem moves_card : moves.card = 8 := by
  rw [moves,Finset.card_erase_of_mem (by simp),sites_card]
  rfl

@[simp] theorem step_count : Fintype.card Step = 8 := by
  rw [Fintype.card_coe,moves_card]

def axis (a d : ℝ) := Ico (a-d/2) (a+d/2)

def square (z : Point) (d : ℝ) := axis z.1 d ×ˢ axis z.2 d

def poses (z : Point) (d : ℝ) := Icc (0:ℝ) (2*Real.pi) ×ˢ square z d

def centre (z : Point) (d : ℝ) (i : Site) : Point :=
  (z.1+i.1*d,z.2+i.2*d)

def cell (z : Point) (d : ℝ) (i : Site) := poses (centre z d i) d

def width (d : ℝ) (n : ℕ) := (2*(n:ℝ)+1)*d

def patch (z : Point) (d : ℝ) (n : ℕ) := poses z (width d n)

variable {d : ℝ} {z x y : Point} {p q : Pose}

@[simp] theorem centre_zero (z d) : centre z d 0 = z := by simp [centre]

theorem centre_add (z d i j) :
    centre (centre z d i) d j = centre z d (i+j) := by
  ext <;> simp [centre] <;> ring

@[simp] theorem patch_zero (z d) : patch z d 0 = poses z d := by simp [patch,width]

theorem patch_meas (z d n) : MeasurableSet (patch z d n) :=
  measurableSet_Icc.prod (measurableSet_Ico.prod measurableSet_Ico)

theorem poses_meas (z d) : MeasurableSet (poses z d) := by
  simpa using patch_meas z d 0

theorem poses_sub (z d) : poses z d ⊆ plane := fun _ h => ⟨h.1,trivial⟩

theorem poses_bounded (z d) : Bornology.IsBounded (poses z d) :=
  isCompact_Icc.isBounded.prod
    ((isCompact_Icc.isBounded.subset Ico_subset_Icc_self).prod
      (isCompact_Icc.isBounded.subset Ico_subset_Icc_self))

theorem square_mass (z : Point) (hd : 0 ≤ d) :
    volume (square z d) = ENNReal.ofReal (d^2) := by
  rw [square,Measure.volume_eq_prod,Measure.prod_prod,axis,axis,Real.volume_Ico,Real.volume_Ico,
    ← ENNReal.ofReal_mul (by linarith)]
  congr 1; ring

theorem cell_mass (z i) (hd : 0 ≤ d) : poseMeasure (cell z d i) = ENNReal.ofReal (d^2) := by
  rw [cell,poses,poseMeasure,Measure.prod_prod,Disk.angle_mass,one_mul,square_mass _ hd]

theorem shift_poses (y z : Point) (d : ℝ) (p : Pose) :
    translate (z-y) p ∈ poses z d ↔ p ∈ poses y d := by
  simp only [translate,poses,square,axis,mem_prod,mem_Ico,Prod.fst_add,Prod.snd_add,
    Prod.fst_sub,Prod.snd_sub]
  exact and_congr_right fun _ => and_congr (and_congr (by constructor <;> intro <;> linarith)
    (by constructor <;> intro <;> linarith)) (and_congr (by constructor <;> intro <;> linarith)
      (by constructor <;> intro <;> linarith))

end Grid

end RsaFormal.ForceFront.Fluctuation
