import SoftShelteringPoissonRain.Positive.Factors

/-! # The full and deleted prefix prices yield the exponential product -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

namespace Clocks
open Real
variable {m n k : ℕ} {Q : Vec m → Task} {u : Vec m}

def zone (Q : Vec m → Task) (S : Scene) (a : vector n) (r : Fin n → Fin m) (I : Set (Fin n)) :=
  fun u => (Q u).forbidden S (group a r I u)

def valid (Q : Vec m → Task) (S : Scene) (a : vector n) (r : Fin n → Fin m) (I : Set (Fin n)) :=
  (Q 1).asks (group a r I 1) ∧ payable (zone Q S a r I)

theorem ordered_weight (h : OrderedTask Q) (S : Scene) (a : vector n)
    (r : Fin n → Fin m) (I : Set (Fin n)) (hu : positive u) :
    (Q u).weight S (group a r I u) =
      if valid Q S a r I then ENNReal.ofReal (exp (-cost (coefficients (zone Q S a r I)) u)) else 0 := by
  have he := (h.forbids S a r I).decay_formula
    (Task.forbidden_meas h.borel S (group_count a r I _)) hu
  rw [Task.weight,Task.price,h.ask hu,he]
  unfold valid zone
  split_ifs <;> tauto

def leaf (Q : Vec m → Task) := if (Q 1).plain ∧ payable (fun u => (Q u).A)
  then Form.start (coefficients fun u => (Q u).A) else Form.dead m

theorem leaf_nn (Q : Vec m → Task) : (leaf Q).Nonneg := by
  unfold leaf
  split
  · exact Form.start_nn (coef_nn _)
  · exact Form.dead_nn _

theorem leaf_eval (h : OrderedTask Q) (S : Scene) (hu : positive u) :
    (Q u).weight S ∅ = (leaf Q).run u := by
  have he : (Q u).forbidden S ∅ = (Q u).A := by ext; simp [Task.forbidden,stops]
  have hv : (Q u).asks ∅ ↔ (Q 1).plain := by simp [Task.asks,h.plain hu]
  rw [Task.weight,Task.price,hv,he,h.test.decay_formula h.borel.test hu,leaf]
  split_ifs <;> simp only [Form.run_dead,Form.run_start] <;> tauto

theorem sub_cost (p b u : Vec m) :
    ENNReal.ofReal (exp (-cost p u)) - ENNReal.ofReal (exp (-cost b u)) =
      ENNReal.ofReal (exp (-cost p u)) * ENNReal.ofReal (1 - exp (-cost (b-p) u)) := by
  have he : cost (b-p) u = cost b u - cost p u := by
    simp only [cost,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
  rw [← ENNReal.ofReal_sub _ (exp_pos _).le,← ENNReal.ofReal_mul (exp_pos _).le,
    mul_sub,mul_one,← exp_add,he,show -cost p u + -(cost b u - cost p u) = -cost b u by ring]

def saved (Q : Vec m → Task) (S : Scene) (a : vector (k+1)) (r : Fin (k+1) → Fin m) :=
  coefficients (zone Q S a r (initial r)) - coefficients (zone Q S a r univ)

theorem saved_nn (S : Scene) (a : vector (k+1)) (r : Fin (k+1) → Fin m)
    (h : valid Q S a r (initial r)) : ∀ i, 0 ≤ saved Q S a r i := by
  intro i
  apply sub_nonneg.mpr
  apply coef_le _ h.2 i
  exact fun _ hp => ⟨hp.1,fun h => hp.2 (stops_mono (image_mono (subset_univ _)) h)⟩

def applyGain (Q : Vec m → Task) (S : Scene) (a : vector (k+1)) (r : Fin (k+1) → Fin m)
    (F : Form m) : Form m :=
  if valid Q S a r univ then
    let G := if valid Q S a r (initial r) then F.require (saved Q S a r) else F
    G.charge (coefficients (zone Q S a r univ))
  else Form.dead m

theorem gain_nn (Q : Vec m → Task) (S : Scene) (a : vector (k+1)) (r : Fin (k+1) → Fin m)
    {F : Form m} (hf : F.Nonneg) : (applyGain Q S a r F).Nonneg := by
  unfold applyGain
  split_ifs
  · exact (hf.require_nn (saved_nn _ _ _ (by assumption))).charge_nn (coef_nn _)
  · exact hf.charge_nn (coef_nn _)
  · exact Form.dead_nn _

theorem gain_eval (h : OrderedTask Q) (S : Scene) (a : vector (k+1))
    (r : Fin (k+1) → Fin m) (F : Form m) (hu : positive u) :
    (Q u).delta S (stamped a r u) * F.run u = (applyGain Q S a r F).run u := by
  rw [Task.delta,← group_all,← group_before _ _ hu,ordered_weight h S a r univ hu,
    ordered_weight h S a r (initial r) hu,applyGain]
  split_ifs with h₁ h₂
  · rw [sub_cost,mul_assoc,Form.run_charge,Form.run_require _ (saved_nn S a r h₂) hu]
    rfl
  · rw [tsub_zero,Form.run_charge]
  all_goals simp [Form.run_dead]

end Clocks

end RsaFormal.ForceFront.Positive
