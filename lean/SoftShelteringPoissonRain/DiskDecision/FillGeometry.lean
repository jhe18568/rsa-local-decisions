import SoftShelteringPoissonRain.DiskDecision.Filled
import SoftShelteringPoissonRain.DiskDecision.MeasuredCircle

/-! # A strict open family of five positions realizing an intervening filling -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


namespace Filled
open scoped Topology

def face : Face (Fin 5) := fun j => j.castSucc.castSucc

def share (p a b : Point) := det (a-p) (b-p)

def strictSupport (p : Point) (a : Triple) :=
  0 < share p (a 1) (a 2) ∧ 0 < share p (a 2) (a 0) ∧ 0 < share p (a 0) (a 1)

theorem barycenter (p a b c : Point) :
    share p b c • a + share p c a • b + share p a b • c =
    (share p b c + share p c a + share p a b) • p := by
  ext <;> simp [share,det] <;> ring

theorem positive_weights {p : Point} {a : Triple} {r : ℝ} (hs : strictSupport p a)
    (hr : ∀ i, euclid p (a i) = r) (hd : Spaced a) :
    ∃ w, Support p r a w ∧ ∀ i, 0 < w i := by
  let A := share p (a 1) (a 2)
  let B := share p (a 2) (a 0)
  let C := share p (a 0) (a 1)
  let d := A+B+C
  have ha : 0 < A := hs.1
  have hb : 0 < B := hs.2.1
  have hc : 0 < C := hs.2.2
  have h₀ : 0 < d := by unfold d; positivity
  let w : Weights := ![A/d,B/d,C/d]
  have hw (i : Fin 3) : 0 < w i := by fin_cases i <;> simp [w] <;> positivity
  refine ⟨w,⟨hr,hd,fun _ => (hw _).le,?_,?_⟩,hw⟩
  · simp [w,Fin.sum_univ_succ]
    rw [← add_div,← add_div,← add_assoc]
    exact div_self h₀.ne'
  · apply smul_right_injective _ h₀.ne'
    simp only [w,Fin.sum_univ_succ,Matrix.cons_val_zero,
      Matrix.cons_val_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,smul_add,smul_smul,
      mul_div_cancel₀ _ h₀.ne']
    rw [← add_assoc]
    exact barycenter p (a 0) (a 1) (a 2)

def shellRadius (x : Table (Fin 5)) := euclid (pole face x) (x 0)

structure Fills (v : ℝ) (x : Table (Fin 5)) : Prop where
  locations : ∀ i, euclid (x i) 0 < 5
  clear : separatedTable x
  triangle : area2 face x ≠ 0
  weights : strictSupport (pole face x) (x ∘ face)
  center : euclid (pole face x) 0 < 1
  large : 1 < shellRadius x
  band : shellRadius x < min (1+v) (5/4)
  enters : euclid (pole face x) (x 3) < 1
  leaves : euclid (pole face x) (x 4) ∈ Ioo (shellRadius x) 5

variable {v : ℝ} {x : Table (Fin 5)}

theorem Fills.anchors (h : Fills v x) :
    ∃ w, Support (pole face x) (shellRadius x) (x ∘ face) w ∧ ∀ i, 0 < w i := by
  refine positive_weights h.weights ?_ ?_
  · intro i
    have he := circum_radii h.triangle
    fin_cases i
    · rfl
    · exact he.1.symm
    · exact he.2.symm
  · intro i j hn
    exact (h.clear _ _ (fun e => hn (Fin.castSucc_injective _
      (Fin.castSucc_injective _ e)))).le

def scaled (r : ℝ) (i : Fin 5) := r • sites i

theorem scaled_distance (i j : Fin 5) {r : ℝ} (hr : 0 < r) :
    euclid (scaled r i) (scaled r j) = r * euclid (sites i) (sites j) := by
  rw [← len_sub,scaled,scaled,← smul_sub,len_smul,abs_of_pos hr,len_sub]

theorem scaled_radius {r : ℝ} (hr : 0 < r) (i : Fin 3) :
    euclid 0 (scaled r (face i)) = r := by
  rw [euclid_sym,show (0:Point) = scaled r 3 by simp [scaled,sites]; rfl,
    scaled_distance _ _ hr,show sites 3 = 0 from rfl,euclid_sym]
  rw [radial.unit (face i) (by fin_cases i <;> norm_num [face,fractions]),mul_one]

theorem scaled_fills {r : ℝ} (hr : 1 < r) (hh : r < min (1+v) (5/4)) : Fills v (scaled r) := by
  have h₀ : 0 < r := by linarith
  have hu := (lt_min_iff.mp hh).2
  have hf (i : Fin 5) : euclid (sites i) 0 ≤ 4 := by
    rw [← sq_le_sq₀ (euclid_nn _ _) (by norm_num),euclid_sq]
    fin_cases i <;> norm_num [sites]
  have hl (i) : euclid (scaled r i) 0 < 5 := by
    have he : euclid (scaled r i) 0 = r*euclid (sites i) 0 := by
      rw [← len_sub,sub_zero,scaled,len_smul,abs_of_pos h₀]; rfl
    rw [he]
    nlinarith [hf i]
  have hs : separatedTable (scaled r) := by
    intro i j hn
    rw [scaled_distance _ _ h₀]
    nlinarith [spaced i j hn]
  have ha : area2 face (scaled r) ≠ 0 := by
    have he : area2 face (scaled r) = 64/25*r^2 := by
      simp [area2,face,orient,det,scaled,sites]; ring
    rw [he]; positivity
  have hp : pole face (scaled r) = 0 :=
    circum_eq ha ((scaled_radius h₀ 0).trans (scaled_radius h₀ 1).symm)
      ((scaled_radius h₀ 0).trans (scaled_radius h₀ 2).symm)
  have hs' : shellRadius (scaled r) = r := by rw [shellRadius,hp]; exact scaled_radius h₀ 0
  refine ⟨hl,hs,ha,?_,?_,by rwa [hs'],by rwa [hs'],?_,?_⟩
  · rw [hp]
    simp [strictSupport,share,face,scaled,sites,det]
    constructor
    · nlinarith
    · constructor <;> nlinarith
  · rw [hp,zero_dist]; norm_num
  · rw [hp,show scaled r 3 = 0 by simp [scaled,sites],zero_dist]; norm_num
  · have he : euclid 0 (scaled r 4) = 4*r := by
      rw [← sq_eq_sq₀ (euclid_nn _ _) (by positivity),euclid_sq]
      simp [scaled,sites]; ring
    rw [hp,hs',he]
    constructor <;> linarith

end Filled

end RsaFormal.ForceFront.DiskDecision
