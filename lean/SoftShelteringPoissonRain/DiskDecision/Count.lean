import SoftShelteringPoissonRain.DiskDecision.Trade

/-! # There are only polynomially many depth assignments in each block -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

variable {n q : ℕ}

abbrev Code (n q : ℕ) := (Fin n × Fin n) → Fin (blockSize n*(q+1))

def decode (v : Code n q) : Depth (Fin n) := fun e => (v e).val

def blockPrice (n : ℕ) : ℝ≥0∞ :=
  ∑' q : ℕ, (Fintype.card (Code n q) : ℝ≥0∞) * (2^q)⁻¹

theorem encode (d : Depth (Fin n)) :
    ∃ q, ∃ v : Code n q, decode v = d ∧ blockSize n*q ≤ maxLevel d := by
  let q := maxLevel d / blockSize n
  have hh := Nat.lt_mul_div_succ (maxLevel d) (block_pos n)
  exact ⟨q,fun e => ⟨d e,(max_bound d e).trans_lt hh⟩,rfl,Nat.mul_div_le _ _⟩

theorem code_count (n q) :
    Fintype.card (Code n q) = (blockSize n*(q+1))^(n*n) := by
  simp [Code]

theorem block_finite (n : ℕ) : blockPrice n ≠ ⊤ := by
  let k := n*n
  have hs := (summable_nat_add_iff 1).mpr
    (summable_pow_mul_geometric_of_norm_lt_one k (r := (2:ℝ)⁻¹) (by norm_num))
  let f := fun q => (Fintype.card (Code n q):ℝ) * (2^q)⁻¹
  have hf : Summable f := by
    refine (hs.mul_left (2*(blockSize n:ℝ)^k)).congr fun q => ?_
    unfold f k
    rw [code_count,pow_succ]
    push_cast
    rw [mul_pow,inv_pow]
    ring
  have he (q) : ENNReal.ofReal (f q) = (Fintype.card (Code n q):ℝ≥0∞) * (2^q)⁻¹ := by
    unfold f
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,
      ENNReal.ofReal_inv_of_pos (by positivity),ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_ofNat]
  have hh := ENNReal.ofReal_tsum_of_nonneg (f := f) (fun _ => by unfold f; positivity) hf
  simp_rw [he] at hh
  exact hh.symm.trans_ne ENNReal.ofReal_ne_top

theorem reduce_blocks {A : Set Sample} {U : Depth (Fin n) → Set Sample}
    {P : Depth (Fin n) → Prop} {C : ℝ≥0∞}
    (ha : ∀ ω ∈ A, ∃ d, P d ∧ ω ∈ U d)
    (hu : ∀ d, P d → ∀ q, blockSize n*q ≤ maxLevel d → storm (U d)*2^q ≤ C) :
    storm A ≤ C * blockPrice n := by
  let B := fun q (v : Code n q) =>
    {ω | P (decode v) ∧ blockSize n*q ≤ maxLevel (decode v) ∧ ω ∈ U (decode v)}
  have hs : A ⊆ ⋃ q, ⋃ v : Code n q, B q v := by
    intro ω h
    obtain ⟨d,hp,hh⟩ := ha ω h
    obtain ⟨q,v,rfl,hv⟩ := encode d
    exact mem_iUnion.mpr ⟨q,mem_iUnion.mpr ⟨v,hp,hv,hh⟩⟩
  refine (measure_mono hs).trans ((measure_iUnion_le _).trans ?_)
  rw [blockPrice,← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro q
  have hh (v : Code n q) : storm (B q v) ≤ C*(2^q)⁻¹ := by
    rcases (B q v).eq_empty_or_nonempty with he|⟨ω,hp,hle,_⟩
    · simp [he]
    rw [mul_comm C,← ENNReal.div_eq_inv_mul,ENNReal.le_div_iff_mul_le
      (.inl (by positivity)) (.inl (by finiteness))]
    exact (mul_le_mul_left (measure_mono (show B q v ⊆ U (decode v) from
      fun _ h => h.2.2)) _).trans (hu _ hp q hle)
  refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum hh).trans_eq ?_)
  rw [tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ac_rfl

end RsaFormal.ForceFront.DiskDecision
