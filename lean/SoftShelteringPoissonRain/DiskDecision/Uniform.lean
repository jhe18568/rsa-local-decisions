import SoftShelteringPoissonRain.DiskDecision.Reports

/-! # Choosing constants before locations, times and band widths -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

open scoped Topology

/-- The same positive maximum width and the same finite constant for a
finite collection. The collection may be empty. -/
theorem finite_constants {A : Type} [Fintype A] {P : A → ℝ → ℝ≥0∞ → Prop}
    (h : ∀ i, ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ P i ε C)
    (hm : ∀ i ε C, P i ε C → ∀ e B, e ≤ ε → C ≤ B → P i e B) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ i, P i ε C := by
  choose ε he C hc hp using h
  have he' : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ i, e ≤ ε i :=
    eventually_all.mpr fun i => (eventually_lt_nhds (he i)).filter_mono nhdsWithin_le_nhds |>.mono fun _ h => h.le
  obtain ⟨e,h'',h'⟩ := (he'.and self_mem_nhdsWithin).exists
  refine ⟨e,h',∑ i, C i,ENNReal.sum_ne_top.mpr (fun i _ => hc i),fun i =>
    hm i _ _ (hp i) _ _ (h'' i) ?_⟩
  exact Finset.single_le_sum (f := C) (fun _ _ => bot_le) (Finset.mem_univ i)

variable {α : Type} {n : ℕ} {R : ℝ} {y : Fin n}
  {B : (α → ℝ) → ℝ≥0∞}

def Tiny (w : α → ℝ) (ε : ℝ) := ∀ i, w i ∈ Icc 0 ε

theorem Tiny.mono {w : α → ℝ} {ε e : ℝ} (h : Tiny w e) (he : e ≤ ε) : Tiny w ε :=
  fun i => ⟨(h i).1,(h i).2.trans he⟩

theorem Tiny.cons {w : α → ℝ} {ε s : ℝ} (h : Tiny w ε) (hs : s ∈ Icc 0 ε) :
    Tiny (prepend s w) ε := by
  rintro (_|i)
  · exact hs
  · exact h i

def Estimate (R : ℝ) (y : Fin n) (F : (α → ℝ) → Set (Table (Fin n)))
    (B : (α → ℝ) → ℝ≥0∞) :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ w, Tiny w ε → Tested R y (F w) (C*B w)

theorem Estimate.iUnion {A : Type} [Fintype A] {F : A → (α → ℝ) → Set (Table (Fin n))}
    (h : ∀ i, Estimate R y (F i) B) :
    Estimate R y (fun w => ⋃ i, F i w) B := by
  obtain ⟨ε,hε,C,hC,hh⟩ := finite_constants
    (P := fun i ε C => ∀ w, Tiny w ε → Tested R y (F i w) (C*B w)) h (by
      intro i e c hp δ b he hc w hw
      exact (hp w (hw.mono he)).mono (fun _ h _ _ => h) (mul_le_mul_left hc _))
  refine ⟨ε,hε,Fintype.card A*C,ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hC,?_⟩
  intro w hw
  have he := Tested.iUnion (fun i => hh i w hw)
  rw [tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc] at he
  exact he

def Estimable (F : (α → ℝ) → Query) (B : (α → ℝ) → ℝ≥0∞) :=
  ∀ (R : ℝ) (n : ℕ) (y : Fin n), Estimate R y (fun w => F w n y) B

variable {F : (α → ℝ) → Query}

theorem Estimable.uniform (h : Estimable F B) (I : Finset ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ w, Tiny w ε → ∀ i ∈ I, TestAt i (F w) (C*B w) := by
  let D := (i : ↥I) × (k : Fin (capacityAt i.val+1)) × Fin k.val
  let P := fun (a : D) (e : ℝ) (c : ℝ≥0∞) =>
    ∀ w, Tiny w e → Tested (radius a.1.val) a.2.2 (F w a.2.1 a.2.2) (c*B w)
  have hh (d : D) : ∃ e : ℝ, 0 < e ∧ ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ P d e c := h _ _ _
  obtain ⟨ε,hε,C,hC,hc⟩ := finite_constants hh (by
    intro d e c h δ b he hb w hw
    exact (h w (hw.mono he)).mono (fun _ h _ _ => h) (mul_le_mul_left hb _))
  exact ⟨ε,hε,C,hC,fun w hw i hi n hn y =>
    hc ⟨⟨i,hi⟩,⟨n,Nat.lt_succ_of_le hn⟩,y⟩ w hw⟩

/-- The comparison plan's size is independent of the requested widths.
The constants do not depend on the chosen location, on clock time or
on a horizon used to examine the empty circles. -/
theorem Estimable.all_bins (h : Estimable F B) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ w, Tiny w ε → ∀ z : Point,
      storm {ω | possibleReport (F w) z (raw ω)} ≤ C * B w ∧
      (∀ m, storm {ω | reported (F w) z m (raw ω)} * 2^m ≤ C * B w) ∧
      (∀ k, storm {ω | laterReport (F w) z (epoch k) (raw ω)} * 2^k ≤ C * B w) := by
  obtain ⟨I,hI⟩ := plan_exists
  obtain ⟨a,D,ha⟩ := risk_bound
  obtain ⟨ε,hε,C,hC,hh⟩ := h.uniform (insert 0 I)
  have hd := ENNReal.mul_ne_top (factor_finite I ha.finite) hC
  refine ⟨ε,hε,factor I D * C * 2,ENNReal.mul_ne_top hd (by finiteness),?_⟩
  intro w hw z
  have he := hh w hw
  have h₁ := hI.global ha he z
  have h₂ := hI.report_bound ha he z
  have h₃ := hI.late ha he z
  have eq : factor I D * (C * B w) * 2 = factor I D * C * 2 * B w := by ac_rfl
  exact ⟨h₁.trans_eq eq,fun m => ((h₂ m).trans
    (le_mul_of_one_le_right' (by norm_num : (1:ℝ≥0∞) ≤ 2))).trans_eq eq,
    fun k => (h₃ k).trans_eq eq⟩

end RsaFormal.ForceFront.DiskDecision
