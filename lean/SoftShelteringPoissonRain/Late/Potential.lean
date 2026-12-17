import SoftShelteringPoissonRain.Late.Compensator

/-! # Potential for a prescribed set of completed successes -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Late
open Window Midpoint

open Local
namespace Targets
variable {S : Scene} {α : Type} [Fintype α] (L : Targets S α) {u t v : ℝ} {n : ℕ}

open Real (exp)

/-- Pending labels contribute their actual remaining legal masses. -/
def rate (K : Finset α) (t : ℝ) (a : Rain) := ∑ i ∈ Kᶜ, L.m i t a

def exactly (K : Finset α) (t : ℝ) (a : Rain) :=
  ∀ i, L.found i t a ↔ i ∈ K

def event (K : Finset α) (A : Set (α → ℝ)) (t : ℝ) (a : Rain) :=
  L.exactly K t a ∧ L.stamp t a ∈ A

/-- s is the exponential clock, t cuts the input at the strict past. -/
def potential (K : Finset α) (A : Set (α → ℝ)) (s t : ℝ) (a : Rain) :=
  if L.event K A t a then exp (s * L.rate K t a) else 0

def V (K : Finset α) (A : Set (α → ℝ)) (t : ℝ) (a : Rain) := L.potential K A t t a

/-- New success of i at t inserts t in the requested time vector. -/
def slice (A : Set (α → ℝ)) (i : α) (t : ℝ) := {x | Function.update x i t ∈ A}

def gain (K : Finset α) (A : Set (α → ℝ)) (i : α) (t : ℝ) (a : Rain) :=
  exp (-(t * L.m i t a)) * L.V (K.erase i) (slice A i t) t a

def ceiling := ∑ i, S.window.μ.real (L.cell i)

def cap := exp (S.T * L.ceiling)

variable {K : Finset α} {A : Set (α → ℝ)} {i : α}

theorem rate_nn (K : Finset α) (t : ℝ) (a : Rain) : 0 ≤ L.rate K t a :=
  Finset.sum_nonneg fun _ _ => L.m_nn _ _ _

theorem rate_anti (K : Finset α) (a : Rain) : Antitone fun t => L.rate K t a :=
  fun _ _ ht => Finset.sum_le_sum fun i _ => L.m_anti i a ht

theorem rate_le (K : Finset α) (t : ℝ) (a : Rain) : L.rate K t a ≤ L.ceiling :=
  (Finset.sum_le_sum fun i _ => L.m_le i t a).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Kᶜ)
      fun _ _ _ => measureReal_nonneg)

theorem rate_erase (hi : i ∈ K) (t : ℝ) (a : Rain) :
    L.rate (K.erase i) t a = L.m i t a + L.rate K t a := by
  have he : (K.erase i)ᶜ = insert i Kᶜ := by
    ext j
    simp
  rw [rate,he,Finset.sum_insert (by simpa using hi),rate]

theorem rate_meas (K : Finset α) :
    Measurable (fun z : ℝ × Rain => L.rate K z.1 z.2) :=
  Finset.measurable_fun_sum _ fun i _ => L.m_meas i

theorem exactly_meas (K : Finset α) :
    MeasurableSet {z : ℝ × Rain | L.exactly K z.1 z.2} :=
  (Measurable.forall fun i => (L.found_meas i).mem.iff measurable_const).setOf

theorem V_meas (K : Finset α) (hA : MeasurableSet A) :
    Measurable (fun z : ℝ × Rain => L.V K A z.1 z.2) :=
  Measurable.ite ((L.exactly_meas K).inter (hA.preimage L.stamp_meas))
    (measurable_fst.mul (L.rate_meas K)).exp measurable_const

theorem V_slice_meas (K : Finset α) (i : α) (hA : MeasurableSet A) :
    Measurable (fun z : ℝ × Rain => L.V K (slice A i z.1) z.1 z.2) :=
  Measurable.ite ((L.exactly_meas K).inter (hA.preimage
    (measurable_update'.comp (L.stamp_meas.prodMk measurable_fst))))
      (measurable_fst.mul (L.rate_meas K)).exp measurable_const

omit [Fintype α] in
theorem slice_meas (i : α) (t : ℝ) (hA : MeasurableSet A) : MeasurableSet (slice A i t) :=
  hA.preimage (measurable_update'.comp (measurable_id.prodMk measurable_const))

theorem pot_nn (K : Finset α) (A : Set (α → ℝ)) (s t : ℝ) (a : Rain) :
    0 ≤ L.potential K A s t a := ite_nonneg (Real.exp_pos _).le le_rfl

theorem V_nn (K : Finset α) (A : Set (α → ℝ)) (t : ℝ) (a : Rain) :
    0 ≤ L.V K A t a := L.pot_nn K A t t a

theorem V_le (K : Finset α) (A : Set (α → ℝ)) (ht : t ≤ S.T) (a : Rain) :
    L.V K A t a ≤ L.cap := by
  rw [V,potential]
  split
  · exact Real.exp_le_exp.mpr (mul_le_mul ht (L.rate_le _ _ _) (L.rate_nn _ _ _) S.pos.le)
  · exact (Real.exp_pos _).le

theorem gain_nn (K : Finset α) (A : Set (α → ℝ)) (i : α) (t : ℝ) (a : Rain) :
    0 ≤ L.gain K A i t a := mul_nonneg (Real.exp_pos _).le (L.V_nn _ _ _ _)

theorem V_delete (K : Finset α) (A : Set (α → ℝ)) (x : Row Pose (n+1)) (k : Fin (n+1)) :
    L.V K A (x k).2 ⟨_,x⟩ = L.V K A (x k).2 (rest x k) := by
  simp only [V,potential,event,exactly,L.found_delete,L.stamp_delete,rate,L.m_delete]
  split
  · rename_i h; exact (ite_eq_left h).symm
  · rename_i h; exact (ite_eq_right h).symm

theorem V_past (K : Finset α) (hA : MeasurableSet A) : Past S (L.V K A) :=
  ⟨L.V_meas _ hA,L.V_nn _ _,⟨L.cap,(Real.exp_pos _).le,fun _ ht => L.V_le _ _ ht.2⟩,
    fun _ _ => L.V_delete _ _ _ _⟩

theorem gain_past (K : Finset α) (hA : MeasurableSet A) (i : α) :
    Past S (L.gain K A i) := by
  refine ⟨(measurable_fst.mul (L.m_meas i)).neg.exp.mul (L.V_slice_meas _ i hA),L.gain_nn _ _ _,
    ⟨L.cap,(Real.exp_pos _).le,?_⟩,?_⟩
  · intro t ht a
    exact (mul_le_of_le_one_left (L.V_nn _ _ _ _) (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg ht.1 (L.m_nn _ _ _))))).trans (L.V_le _ _ ht.2 a)
  · intro n x k
    rw [gain,gain,L.m_delete,L.V_delete]

theorem V_int (K : Finset α) (hA : MeasurableSet A) (ht : t ≤ S.T) :
    Integrable (L.V K A t) (law S) :=
  bounded_integrable ((L.V_meas K hA).comp (measurable_prodMk_left (x := t)))
    (fun a => ⟨L.V_nn _ _ _ _, L.V_le _ _ ht a⟩)

end Targets
end RsaFormal.ForceFront.Late
