import SoftShelteringPoissonRain.Rods.Mean

/-! # Counting all sliding unit queries by inclusion and exclusion on a finite grid -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Rods
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

variable {z t h : ℝ} {n : ℕ}

def scan (z t h : ℝ) (k : ℕ) := emptyAt (z-2+k*h) (z+k*h) t

def visited (z t h : ℝ) (n : ℕ) := ⋃ k ≤ n, scan z t h k

theorem scan_meas (z t h k) : MeasurableSet (scan z t h k) := empty_meas _ _ _

theorem visited_meas (z t h n) : MeasurableSet (visited z t h n) :=
  MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => scan_meas _ _ _ _

theorem visited_succ (z t h n) :
    visited z t h (n+1) = visited z t h n ∪ scan z t h (n+1) := by
  ext ω
  simp only [visited,mem_iUnion,mem_union,exists_prop]
  refine ⟨?_,?_⟩
  · rintro ⟨k,hk,hh⟩
    rcases Nat.eq_or_lt_of_le hk with rfl|he
    · exact .inr hh
    · exact .inl ⟨k,by omega,hh⟩
  · rintro (⟨k,hk,hh⟩|hh)
    · exact ⟨k,by omega,hh⟩
    · exact ⟨n+1,le_rfl,hh⟩

theorem visited_inter (hh : 0 ≤ h) (hn : ((n:ℝ)+1)*h ≤ 1) (z t) :
    visited z t h n ∩ scan z t h (n+1) = emptyAt (z-2+n*h) (z+(n+1:ℕ)*h) t := by
  have hs (k) (hk : k ≤ n) :
      scan z t h k ∩ scan z t h (n+1) =
        emptyAt (z-2+k*h) (z+(n+1:ℕ)*h) t := by
    have hl := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hh
    unfold scan
    apply overlap <;> push_cast <;> linarith [mul_nonneg (Nat.cast_nonneg k) hh]
  ext ω
  constructor
  · rintro ⟨h₁,h₂⟩
    obtain ⟨k,hk,h₃⟩ := mem_iUnion₂.mp h₁
    have he := (hs k hk).subset (show ω ∈ _ from ⟨h₃,h₂⟩)
    have hl := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hh
    exact fun p hp h => he p hp ⟨lt_of_le_of_lt (by linarith) h.1,h.2⟩
  · intro he
    obtain ⟨h₁,h₂⟩ := (hs n le_rfl).symm.subset he
    exact ⟨mem_iUnion₂.mpr ⟨n,le_rfl,h₁⟩,h₂⟩

theorem scan_price (z h) (ht : 0 ≤ t) (k) : storm.real (scan z t h k) = F t := by
  change Q (z-2+k*h) (z+k*h) t = _
  rw [void_law (by linarith) ht,show z+k*h-(z-2+k*h)-2 = 0 by ring]
  simp

theorem visited_price (z : ℝ) (ht : 0 ≤ t) (hh : 0 ≤ h) (hn : (n:ℝ)*h ≤ 1) :
    storm.real (visited z t h n) = (1+n*(1-exp (-(h*t))))*F t := by
  induction n with
  | zero =>
    have hz : visited z t h 0 = scan z t h 0 := by ext; simp [visited]
    rw [hz,scan_price z h ht]
    simp
  | succ n ih =>
    push_cast at hn
    have he := measureReal_union_add_inter (μ := storm) (s := visited z t h n)
      (scan_meas z t h (n+1))
    rw [← visited_succ,visited_inter hh hn,ih (by linarith),scan_price z h ht] at he
    have hf : storm.real (emptyAt (z-2+n*h) (z+(n+1:ℕ)*h) t) = exp (-(h*t))*F t := by
      change Q _ _ _ = _
      rw [void_law (by push_cast; linarith) ht]
      push_cast
      rw [show z+((n:ℝ)+1)*h-(z-2+n*h)-2 = h by ring]
    push_cast
    linarith only [he,hf]

end RsaFormal.ForceFront.Rods
