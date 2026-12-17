import SoftShelteringPoissonRain.Positive.Rank

/-! # Constructing one pending requirement per nonzero deletion gain -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

namespace Clocks
open Real

structure Form (m : ℕ) where
  live : Prop
  p : Vec m
  d : ℕ → Vec m
  J : Finset ℕ

namespace Form

variable {m : ℕ}

def dead (m : ℕ) : Form m := ⟨False,0,0,∅⟩

def start (p : Vec m) : Form m := ⟨True,p,0,∅⟩

def run (F : Form m) (u : Vec m) := if F.live then ENNReal.ofReal (val F.p F.d F.J u) else 0

def answer (F : Form m) := if F.live then guarded F.p F.d F.J else 0

def Nonneg (F : Form m) :=
  (∀ i, 0 ≤ F.p i) ∧ ∀ j ∈ F.J, ∀ i, 0 ≤ F.d j i

def charge (F : Form m) (p : Vec m) : Form m := {F with p := p + F.p}

def freshId (F : Form m) := F.J.sup id + 1

def require (F : Form m) (d : Vec m) : Form m :=
  {F with d := Function.update F.d F.freshId d, J := insert F.freshId F.J}

variable {F : Form m} {u p d : Vec m}

theorem fresh (F : Form m) : F.freshId ∉ F.J := by
  intro h
  have he : F.freshId ≤ F.J.sup id := Finset.le_sup (f := id) h
  exact Nat.not_succ_le_self _ he

theorem dead_nn (m) : (dead m).Nonneg :=
  ⟨fun _ => le_rfl,by simp [dead]⟩

theorem start_nn (hp : ∀ i, 0 ≤ p i) : (start p).Nonneg :=
  ⟨hp,by simp [start]⟩

theorem Nonneg.charge_nn (hf : F.Nonneg) (hp : ∀ i, 0 ≤ p i) : (F.charge p).Nonneg :=
  ⟨fun i => add_nonneg (hp i) (hf.1 i),hf.2⟩

theorem Nonneg.require_nn (hf : F.Nonneg) (hd : ∀ i, 0 ≤ d i) : (F.require d).Nonneg := by
  refine ⟨hf.1,?_⟩
  intro j hj
  rcases Finset.mem_insert.mp hj with rfl|h
  · simpa [require]
  · have hn : j ≠ F.freshId := by rintro rfl; exact F.fresh h
    simpa only [require,Function.update_of_ne hn] using hf.2 j h

theorem run_dead (u : Vec m) : (dead m).run u = 0 := ite_eq_right id

theorem run_start (p u : Vec m) : (start p).run u = ENNReal.ofReal (exp (-cost p u)) := by
  simp [start,run,val]

theorem run_charge (F : Form m) (p u : Vec m) :
    (F.charge p).run u = ENNReal.ofReal (exp (-cost p u)) * F.run u := by
  have hc : cost (p+F.p) u = cost p u + cost F.p u := by
    simp only [cost,Pi.add_apply,add_mul,Finset.sum_add_distrib]
  by_cases h : F.live
  · simp only [run,charge,h,ite_true,val,hc,neg_add,exp_add,mul_assoc,ENNReal.ofReal_mul (exp_pos _).le]
  · simp [run,charge,h]

theorem run_require (F : Form m) (hd : ∀ i, 0 ≤ d i) (hu : positive u) :
    (F.require d).run u = ENNReal.ofReal (1 - exp (-cost d u)) * F.run u := by
  have he : 0 ≤ 1 - exp (-cost d u) :=
    sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (cost_nn hd hu)))
  have hp : ∏ j ∈ F.J, (1 - exp (-cost ((F.require d).d j) u)) =
      ∏ j ∈ F.J, (1 - exp (-cost (F.d j) u)) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    have hn : j ≠ F.freshId := fun hn => F.fresh (hn ▸ hj)
    simp [require,hn]
  by_cases h : F.live
  · rw [run,ite_eq_left (show (F.require d).live from h),val,show (F.require d).J = insert F.freshId F.J from rfl,
      Finset.prod_insert F.fresh,hp,run,ite_eq_left h,val,← ENNReal.ofReal_mul he]
    simp only [require,Function.update_self,mul_left_comm]
  · simp [run,require,h]

theorem output (hf : F.Nonneg) (hi : (∫⁻ u, F.run u ∂iidArray times m) ≠ ⊤) :
    (∫⁻ u, F.run u ∂iidArray times m) = F.answer := by
  by_cases h : F.live
  · simp only [run,h,ite_true,answer] at hi ⊢
    exact safe hf.1 hf.2 hi
  · simp [run,answer,h]

end Form
end Clocks

end RsaFormal.ForceFront.Positive
