import SoftShelteringPoissonRain.DiskDecision.PairBound

/-! # Summing the shared-chord bins and the fixed-separation contribution -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

def dyad (δ : ℝ) (j : ℕ) := δ/4^j

theorem dyad_pos {δ : ℝ} (h : 0 < δ) (j) : dyad δ j ∈ Ioc 0 δ :=
  ⟨div_pos h (by positivity),div_le_self h.le (one_le_pow₀ (by norm_num))⟩

theorem dyad_sum {δ : ℝ} (h : 0 < δ) (j) : √(dyad δ j) * 2^j = √δ := by
  have hp := (dyad_pos h j).1
  rw [← sq_eq_sq₀ (by positivity) (by positivity),mul_pow,sq_sqrt hp.le,sq_sqrt h.le,
    ← pow_mul,mul_comm j 2,pow_mul,show (2:ℝ)^2 = 4 by norm_num,dyad,
    div_mul_cancel₀ _ (by positivity)]

theorem separation_bin {δ d : ℝ} (hd : 0 < d) (hh : d ≤ δ) :
    ∃ j, d ∈ Ioc (dyad δ j / 4) (dyad δ j) := by
  obtain ⟨j,h₁,h₂⟩ := exists_nat_pow_near (show 1 ≤ δ/d from
    (le_div_iff₀ hd).mpr (by simpa)) (by norm_num : (1:ℝ) < 4)
  rw [le_div_iff₀ hd] at h₁
  rw [div_lt_iff₀ hd,pow_succ] at h₂
  unfold dyad
  exact ⟨j,(div_lt_iff₀ (by norm_num)).mpr
    ((div_lt_iff₀ (by positivity)).mpr (by linarith only [h₂])),
    (le_div_iff₀ (by positivity)).mpr (by linarith only [h₁])⟩

def crossesPair (z : Point) (h : ℝ) :=
  {ω | ∃ t, competing z (before t (raw ω)) h}

theorem pair_split (z h δ) : crossesPair z h ⊆
    farEvent z h δ ∪ ⋃ j, groundEvent z h (dyad δ j) := by
  rintro ω ⟨t,p,r,a,w,q,s,b,v,hp,hq,hn,hh,hs,hz⟩
  rcases le_total δ (euclid p q) with hd|hd
  · exact .inl ⟨t,p,r,a,w,q,s,b,v,hp,hq,hn,hh,hs,hd⟩
  obtain ⟨j,hj⟩ := separation_bin
    ((euclid_nn p q).lt_of_ne (Ne.symm (mt zero_iff.mp hn))) hd
  exact .inr (mem_iUnion.mpr ⟨j,t,p,r,a,w,q,s,b,v,hp,hq,hn,hh,hs,hj,hz⟩)

theorem competing_price :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ z h, h ∈ Ioc 0 ε →
      storm.real (crossesPair z h) ≤ C*h^2 := by
  obtain ⟨δ,C,hδ,hC,hg⟩ := ground_price
  obtain ⟨ε,D,hε,hD,hf⟩ := far_price hδ
  refine ⟨min δ ε,D+2*C*√δ,lt_min hδ hε,by positivity,?_⟩
  intro z h hh
  have ha := hf z h ⟨hh.1.le,(le_min_iff.mp hh.2).2⟩
  have hb (j) : storm.real (groundEvent z h (dyad δ j))*2^j ≤ C*h^2*√δ := by
    have ht := hg z h _ ⟨hh.1.le,(le_min_iff.mp hh.2).1⟩ (dyad_pos hδ j)
    exact (mul_le_mul_of_nonneg_right ht (by positivity : (0:ℝ) ≤ 2^j)).trans_eq
      (by rw [mul_assoc (C*h^2),dyad_sum hδ])
  refine (measureReal_mono (pair_split z h δ)).trans ((measureReal_union_le _ _).trans
    ((add_le_add ha (union_halves (by positivity) hb)).trans_eq ?_))
  ring

end RsaFormal.ForceFront.DiskDecision
