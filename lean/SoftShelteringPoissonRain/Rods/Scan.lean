import SoftShelteringPoissonRain.Rods.GridLaw

/-! # Taking the sliding-window limit gives the old live-volume probability -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Rods
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

open scoped Topology
variable {X : Sky} {z t : ℝ}

def possible (z : ℝ) (X : Sky) :=
  ∃ q : ℚ, (q:ℝ) ∈ Ioo (z-1) z ∧ slot X q

def live (z t : ℝ) := {ω | possible z (past t (raw ω))}

theorem possible_iff (h : Good X) : possible z X ↔ active z X := by
  refine ⟨fun ⟨q,ha,hq⟩ => ⟨q,ha,hq⟩,fun ha => ?_⟩
  obtain ⟨a,b,hl,hab,hr,hs⟩ := active_open h ha
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hab
  exact ⟨q,⟨hl.trans_lt hq,hq'.trans_le hr⟩,hs _ ⟨hq,hq'⟩⟩

theorem slot_meas (y : ℝ) : Measurable (fun ω => slot (raw ω) y) := by
  have he (X : Sky) : slot X y ↔ ∀ p ∈ X, won X p → 1 < |y-coord p| :=
    ⟨fun h p hp hw => h p ⟨hp,hw⟩,fun h p hp => h p hp.1 hp.2⟩
  simp_rw [he]
  exact all_marks measurable_id (P := fun ω p => won (raw ω) p → 1 < |y-coord p|)
    (won_meas.imp (measurableSet_lt measurable_const
      (continuous_abs.measurable.comp (measurable_const.sub (coord_meas.comp measurable_snd)))).mem)

theorem possible_meas (z : ℝ) : MeasurableSet {ω | possible z (raw ω)} :=
  (Measurable.exists fun q : ℚ => measurable_const.and (slot_meas q)).setOf

theorem live_meas (z t) : MeasurableSet (live z t) := by
  simpa only [live,past,raw_cut,preimage_ofPred_eq] using
    (possible_meas z).preimage (cut_meas (earlier_meas t))

theorem scan_sound (z t h : ℝ) (i : ℕ) (hi : (i:ℝ)*h ∈ Icc (0:ℝ) 1) :
    scan z t h i ≤ᵐ[storm] live z t := by
  let u := z-1+i*h
  let a := z-2+i*h
  let b := z+i*h
  have hn := avoid_pos base Measure.restrict_le_self
  filter_upwards [good,hn a,hn b,clean_ae z] with ω hw ha hb hc he
  have h : Good (past t (raw ω)) := hw.sub inter_subset_left
  apply (possible_iff h).mpr
  have he' : voidIn a b (past t (raw ω)) := he
  rcases hi.1.eq_or_lt with h₁|h₁
  · unfold a b at he'
    rw [← h₁,add_zero,add_zero] at he'
    exact undecided_active h (hc.sub inter_subset_left) (.inl he')
  rcases hi.2.eq_or_lt with h₂|h₂
  · unfold a b at he'
    rw [h₂,show z-2+1 = z-1 by ring] at he'
    exact undecided_active h (hc.sub inter_subset_left) (.inr he')
  refine ⟨u,⟨by unfold u; linarith,by unfold u; linarith⟩,endpoint_slot ?_ ?_ ?_⟩
  · rwa [show u-1 = a by unfold u a; ring,show u+1 = b by unfold u b; ring]
  · intro p hp; rw [show u-1 = a by unfold u a; ring]; exact ha p hp.1
  · intro p hp; rw [show u+1 = b by unfold u b; ring]; exact hb p hp.1

def mesh (n : ℕ) := (n:ℝ)⁻¹

theorem visited_sound (z t : ℝ) (n : ℕ) :
    visited z t (mesh n) n ≤ᵐ[storm] live z t := by
  have hs (k : ℕ) (h : k ≤ n) : (k:ℝ)*mesh n ∈ Icc (0:ℝ) 1 := by
    unfold mesh
    refine ⟨by positivity,?_⟩
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)).trans mul_inv_le_one
  filter_upwards [ae_all_iff.mpr (fun k : ℕ => ae_all_iff.mpr
    (fun h : k ≤ n => scan_sound z t _ k (hs k h)))] with ω h h'
  obtain ⟨k,hk,he⟩ := mem_iUnion₂.mp h'
  exact h k hk he

theorem mesh_dense {a b z : ℝ} (hl : z-1 ≤ a) (hu : b ≤ z) (h : a < b) :
    ∀ᶠ n : ℕ in atTop, ∃ k ≤ n, z-1+k*mesh n ∈ Ioo a b := by
  let y := (a+b)/2-(z-1)
  have hy : 0 < y := by unfold y; linarith
  have hy' : y < 1 := by unfold y; linarith
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gt_atTop (2/(b-a)))] with n hn
  have hf : 0 < (n:ℝ) := (div_pos (by norm_num) (sub_pos.mpr h)).trans hn
  have h₁ : 2 < (n:ℝ)*(b-a) := (div_lt_iff₀ (sub_pos.mpr h)).mp hn
  let k := ⌊n*y⌋₊
  have hk : k < n := (Nat.floor_lt (by positivity : 0 ≤ (n:ℝ)*y)).mpr
    (by nlinarith)
  have h₂ : (k:ℝ) ≤ (n:ℝ)*y := Nat.floor_le (by positivity)
  have h₃ : (n:ℝ)*y < k+1 := Nat.lt_floor_add_one _
  refine ⟨k,hk.le,?_⟩
  unfold mesh
  rw [← div_eq_mul_inv,mem_Ioo,← sub_lt_iff_lt_add',lt_div_iff₀ hf,← lt_sub_iff_add_lt',div_lt_iff₀ hf]
  unfold y at h₂ h₃
  constructor <;> nlinarith

theorem scan_complete {ω : Sample} (h : Good (raw ω)) (ha : ω ∈ live z t) :
    ∀ᶠ n in atTop, ω ∈ visited z t (mesh n) n := by
  have hs : Good (past t (raw ω)) := h.sub inter_subset_left
  obtain ⟨a,b,hl,hab,hr,hu⟩ := active_open hs ((possible_iff hs).mp ha)
  filter_upwards [mesh_dense hl hr hab] with n hn
  obtain ⟨k,hk,hk'⟩ := hn
  apply mem_iUnion₂.mpr
  refine ⟨k,hk,?_⟩
  intro p hp he
  exact (hu _ hk' p hp).not_ge (abs_le.mpr (by
    constructor <;> linarith [he.1,he.2]))

end RsaFormal.ForceFront.Rods
