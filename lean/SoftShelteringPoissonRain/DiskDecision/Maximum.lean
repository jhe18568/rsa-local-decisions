import SoftShelteringPoissonRain.DiskDecision.Component

/-! # Attained clearance and supporting directions without a general-position assumption -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

open scoped Topology

variable {S : Finset Point} {x p v : Point} {r h c : ℝ} {N : ℕ}

theorem safe_closed (S : Finset Point) (c : ℝ) : IsClosed (safe S c) := by
  have he : safe S c = ⋂ a ∈ S, {y | c ≤ euclid y a} := by ext; simp [safe]
  rw [he]
  exact isClosed_biInter fun a _ => isClosed_le continuous_const (euclid_cont a)

theorem piece_closed (hx : x ∈ safe S c) : IsClosed (piece S c x) := by
  apply isClosed_of_closure_subset
  exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
    (subset_closure (mem_connectedComponentIn hx))
    (closure_minimal (connectedComponentIn_subset _ _) (safe_closed _ _))

/-- Every nonzero direction has a strictly positive support value. -/
def Surround (S : Finset Point) (p : Point) (r : ℝ) :=
  ∀ v : Point, v ≠ 0 → ∃ a ∈ S, euclid p a = r ∧ 0 < dot (a-p) v

theorem maximizer_surrounded (hp : p ∈ piece S c x) (hs : p ∈ safe S r)
    (hm : ∀ y ∈ piece S c x, ∃ a ∈ S, euclid y a ≤ r) : Surround S p r := by
  intro v hv
  by_contra! hn
  have hi (a) (ha : a ∈ S) :
      ∀ᶠ u : ℝ in 𝓝[>] 0, r < euclid (p+u • v) a := by
    rcases (hs a ha).eq_or_lt with h|h
    · have hz : 0 ≤ dot (p-a) v := by
        rw [dot_sub]
        have h' := hn a ha h.symm
        rw [dot_sub] at h'
        linarith
      filter_upwards [self_mem_nhdsWithin] with u hu
      have ht : 0 < u := hu
      rw [h,← sq_lt_sq₀ (euclid_nn _ _) (euclid_nn _ _),move_sq]
      exact lt_add_of_le_of_pos (le_add_of_nonneg_right (by positivity)) (by
        have := len_pos hv
        positivity)
    · have hc : Continuous (fun u : ℝ => euclid (p+u • v) a) :=
        (euclid_cont a).comp (by fun_prop : Continuous (fun u : ℝ => p+u • v))
      exact (hc.continuousAt.continuousWithinAt.tendsto).eventually
        (Ioi_mem_nhds (by simpa using h))
  have hh := (Filter.eventually_all_finset S).mpr hi
  obtain ⟨δ,hδ,hδ'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hh
  have hf (u : ℝ) (hu : u ∈ Ioc (0:ℝ) δ) (a) (ha : a ∈ S) :
      r < euclid (p+u • v) a :=
    hδ' hu a ha
  have hs' : p+ δ • v ∈ piece S c x := by
    apply extend hp (le_of_lt hδ)
    intro u hu a ha
    rcases hu.1.eq_or_lt with h|h
    · subst u; simpa using in_safe hp a ha
    · obtain ⟨b,hb,hb'⟩ := hm p hp
      exact ((in_safe hp b hb).trans hb').trans (hf u ⟨h,hu.2⟩ a ha).le
  obtain ⟨a,ha,he⟩ := hm _ hs'
  exact (hf _ ⟨hδ,le_rfl⟩ _ ha).not_ge he

theorem peak_exists (hc : 1 < c) (hx : x ∈ safe S c) (hd : hard S)
    (hn : S.card ≤ N) (hh : h ∈ Ioc (0:ℝ) (1/4))
    (hu : ceilingAt S c x h) (hs : spanBound N * √h ≤ 1/2) :
    ∃ p r, 1 < r ∧ r ≤ 1+h ∧ p ∈ safe S r ∧ Surround S p r ∧
      euclid p x ≤ spanBound N * √(r-1) := by
  have hx' : x ∈ piece S c x := mem_connectedComponentIn hx
  have hB := fun y (hy : y ∈ piece S c x) => (piece_radius hc hx hd hn hh hu hs hy).trans hs
  have hk : IsCompact (piece S c x) :=
    (disk_compact x (1/2)).of_isClosed_subset (piece_closed hx) (fun y hy => hB y hy)
  obtain ⟨a,ha,_⟩ := hu x hx' (by simp)
  have hS : S.Nonempty := ⟨a,ha⟩
  let R := S.inf' hS (fun a y => euclid y a)
  have hf : Continuous R := Continuous.finset_inf' hS fun a _ => euclid_cont a
  obtain ⟨p,hp,hm⟩ := hk.exists_isMaxOn ⟨x,hx'⟩ hf.continuousOn
  have hle (y) : y ∈ safe S (R y) := by
    intro a ha
    rw [show R y = _ from Finset.inf'_apply hS (fun a y => euclid y a) y]
    exact Finset.inf'_le _ ha
  have hg (y) (hy : y ∈ piece S c x) : ∃ a ∈ S, euclid y a ≤ R p := by
    obtain ⟨a,ha,he⟩ := Finset.exists_mem_eq_inf' hS (fun a => euclid y a)
    refine ⟨a,ha,le_trans ?_ (hm hy)⟩
    rw [← he,show R y = _ from Finset.inf'_apply hS (fun a y => euclid y a) y]
  have hr : 1 < R p := by
    obtain ⟨a,ha,he⟩ := hg p hp
    exact hc.trans_le ((in_safe hp a ha).trans he)
  have hr' : R p ≤ 1+h := by
    obtain ⟨a,ha,he⟩ := hu p hp ((hB p hp).trans (by norm_num))
    exact (hle p a ha).trans he
  refine ⟨p,R p,hr,hr',hle p,maximizer_surrounded hp (hle p) hg,?_⟩
  apply piece_radius hc hx hd hn ⟨by linarith,by linarith [hh.2]⟩ _ _ hp
  · intro y hy _
    rw [add_sub_cancel]
    exact hg y hy
  · exact le_trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by linarith))
      (by unfold spanBound; positivity)) hs

end RsaFormal.ForceFront.DiskDecision
