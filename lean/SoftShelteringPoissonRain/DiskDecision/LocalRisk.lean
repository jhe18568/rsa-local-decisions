import SoftShelteringPoissonRain.DiskDecision.Alternative

/-! # A raw local event necessary for late winners in any compatible exterior -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

def horizon (i m : ℕ) := (2:ℝ)^(20^i*m)

theorem horizon_mono (m : ℕ) : Monotone (fun i => horizon i m) :=
  fun _ _ h => pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h))

theorem horizon_next (i m) : horizon (i+1) m = horizon i m ^ 20 := by
  unfold horizon
  rw [← pow_mul,pow_succ,mul_right_comm (20^i : ℕ) 20 m]

theorem horizon_lower (i m) : (2:ℝ)^m ≤ horizon i m := by
  simpa [horizon] using horizon_mono m (Nat.zero_le i)

theorem horizon_large {m : ℕ} (hm : 0 < m) (i) : 2 ≤ horizon i m :=
  (show (2:ℝ) ≤ 2^m by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hm).trans (horizon_lower _ _)

def weakExponent := (20:ℕ)^257

def cutoffTime (m : ℕ) := (2:ℝ)^(weakExponent*m)

theorem cutoff_eq (m) : cutoffTime m = horizon 257 m := rfl

variable {m : ℕ} {z : Point} {a : ℝ} {X : Sky}

theorem geometric_slot (hr : RegularRain (arena z) plane X) (m) :
    ∃ i : Fin 257, ∀ p ∈ winnersAt (arena z) X, p.1 ∈ ball z 7 →
      p.2 ∉ Ico (horizon i.val m) (horizon (i.val+1) m) := by
  by_contra! he
  choose f hf hd ht using he
  have hs : StrictMono fun i => (f i).2 := by
    intro i j hij
    exact (ht i).2.trans_le ((horizon_mono m (show i.val+1 ≤ j.val from hij)).trans (ht j).1)
  have hi : Function.Injective f := fun _ _ e => hs.injective (congrArg Prod.snd e)
  exact (by decide : ¬257 ≤ (256:ℕ)) (pack f hi hr hf hd)

def riskAt (a : ℝ) (z : Point) (m : ℕ) (i : Fin 257) (X : Sky) :=
  let u := horizon i.val m
  let h := a/u^4
  wide z h u (u^20) X ∨ early z h u X

def risk (a : ℝ) (z : Point) (m : ℕ) (X : Sky) :=
  m = 0 ∨ ∃ i, riskAt a z m i X

theorem shrink (ha : Small a) {u : ℝ} (hu : 2 ≤ u) : Small (a/u^4) := by
  have hl : a/u^4 ≤ a := div_le_self ha.1.1.le (one_le_pow₀ (by linarith : 1 ≤ u))
  exact ⟨⟨div_pos ha.1.1 (pow_pos (by linarith) _),hl.trans ha.1.2⟩,
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hl) slope_nn).trans ha.2⟩

theorem risk_meas (a z m) : Measurable (fun ω => risk a z m (raw ω)) :=
  measurable_const.or (Measurable.exists fun _ =>
    (wide_meas _ _ _ _).or (early_meas _ _ _))

theorem risk_reads (ha : Small a) (z m) : ReadsPart (space (ball z 7)) (risk a z m) := by
  intro X
  rcases Nat.eq_zero_or_pos m with h|h
  · simp [risk,h]
  refine or_congr Iff.rfl (exists_congr fun i => ?_)
  exact or_congr (wide_reads _ (shrink ha (horizon_large h i.val)).1.2 _ _ X)
    (early_reads _ _ _ X)

/-- A winner after the cutoff forces a test of the original local rain.
Only the early triple or the void need exist, with no conditioning on
the point which witnesses late acceptance. -/
theorem late_implies (ha : Small a) (hr : RegularRain (arena z) plane (X ∩ space plane))
    (hg : genericTable X) {p : Atom} (hp : p ∈ winnersAt (arena z) (X ∩ space plane))
    (hz : euclid p.1.2 z ≤ 1) (ht : cutoffTime m ≤ p.2) : risk a z m X := by
  rcases Nat.eq_zero_or_pos m with h|hm
  · exact .inl h
  obtain ⟨i,hi⟩ := geometric_slot hr m
  let u := horizon i.val m
  let b := a/u^4
  have hs : Small b := shrink ha (horizon_large hm _)
  have hu : u ≤ p.2 := (horizon_mono m i.isLt.le).trans ht
  have hx : strict z (past u (X ∩ space plane)) p.1.2 := by
    rintro q ⟨r,hw,rfl⟩
    rw [winners_past hr.1] at hw
    have hd : p ≠ r := fun e => (show r.2 < u from hw.2).not_ge (e ▸ hu)
    exact lt_of_le_of_ne (le_of_not_gt fun he => winners_compatible hr.1 hr.2.1 hp hw.1 hd
      ((Disk.collision rfl _ _).mpr he)) (hg _ hp.1.1 _ hw.1.1.1).symm
  refine .inr ⟨i,?_⟩
  rcases local_alternative (hr.sub inter_subset_left) hs hx hz with
    ⟨p,hp,hc⟩|⟨p,r,f,w,hp,hh⟩
  · left
    have he : u+(u^20-u) = horizon (i.val+1) m := by rw [horizon_next]; unfold u; ring
    have hf := no_newcomer (s := u) (b := u^20-u) hr (by rw [he]; exact hi)
    rw [add_sub_cancel] at hf
    apply wide_of_ball hs.1 hp
    rintro q hq ⟨hl,ht⟩
    exact hf q ⟨hq,hl.1⟩ ⟨clearance_ball hs.1 hp hc hl,ht⟩
  · exact .inr (hp.early_witness hr hh)

end RsaFormal.ForceFront.DiskDecision
