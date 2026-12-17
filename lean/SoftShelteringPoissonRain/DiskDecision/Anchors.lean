import SoftShelteringPoissonRain.DiskDecision.Maximum

/-! # Three supporting sites suffice even at a cocircular degeneracy -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

variable {S : Finset Point} {p : Point} {r : ℝ}

def rim (S : Finset Point) (p : Point) (r : ℝ) := S.filter fun a => euclid p a = r

theorem Surround.twice (h : Surround S p r) (v : Point) (hv : v ≠ 0) :
    ∃ a ∈ rim S p r, ∃ b ∈ rim S p r, 0 < dot (a-p) v ∧ dot (b-p) v < 0 := by
  obtain ⟨a,ha,he,hh⟩ := h v hv
  obtain ⟨b,hb,hb',hh'⟩ := h (-v) (neg_ne_zero.mpr hv)
  have eq : dot (b-p) (-v) = -dot (b-p) v := by simp [dot]; ring
  exact ⟨a,Finset.mem_filter.mpr ⟨ha,he⟩,b,Finset.mem_filter.mpr ⟨hb,hb'⟩,hh,by linarith⟩

theorem Surround.three (h : Surround S p r) : 3 ≤ (rim S p r).card := by
  obtain ⟨a,ha,b,hb,h₁,h₂⟩ := h.twice (1,0) (by simp)
  have hab : a ≠ b := by rintro rfl; linarith
  have hav : turn (a-b) ≠ 0 := by
    simp [turn,Prod.ext_iff] at hab ⊢
    grind
  obtain ⟨c,hc,d,hd,h₃,h₄⟩ := h.twice _ hav
  have he : dot (a-p) (turn (a-b)) = dot (b-p) (turn (a-b)) := by
    simp [dot,turn]; ring
  have aux (u) (hu : u ∈ rim S p r) (hn : u ∉ ({a,b} : Finset Point)) :
      3 ≤ (rim S p r).card := by
    have hs : insert u ({a,b} : Finset Point) ⊆ rim S p r := by
      intro w hw
      simp only [Finset.mem_insert,Finset.mem_singleton] at hw
      rcases hw with rfl|rfl|rfl <;> assumption
    simpa [Finset.card_insert_of_notMem hn,Finset.card_pair hab] using Finset.card_le_card hs
  by_cases h' : c ∈ ({a,b} : Finset Point)
  · apply aux d hd
    intro hd'
    simp only [Finset.mem_insert,Finset.mem_singleton] at h' hd'
    rcases h' with rfl|rfl <;> rcases hd' with h'|h' <;> subst d <;> linarith
  · exact aux c hc h'

theorem dual_repr (f : Point →L[ℝ] ℝ) (v : Point) :
    dot v (f (1,0),f (0,1)) = f v := by
  have hv : v = v.1 • ((1,0) : Point) + v.2 • ((0,1) : Point) := by ext <;> simp
  conv => rhs; rw [hv,map_add,map_smul,map_smul]
  rfl

theorem Surround.hull (h : Surround S p r) : p ∈ convexHull ℝ (↑(rim S p r) : Set Point) := by
  by_contra hn
  obtain ⟨f,u,hp,hf⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
    ((rim S p r).finite_toSet.isCompact_convexHull ℝ).isClosed hn
  have hl (a) (ha : a ∈ rim S p r) : 0 < dot (a-p) (f (1,0),f (0,1)) := by
    rw [dual_repr,map_sub]
    exact sub_pos.mpr (hp.trans (hf a (subset_convexHull ℝ _ ha)))
  have hv : (f (1,0),f (0,1)) ≠ (0:Point) := by
    intro he
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by norm_num : 0 < 3) h.three)
    have ht := hl _ ha
    rw [he] at ht
    simp [dot] at ht
  obtain ⟨_,_,b,hb,_,h'⟩ := h.twice _ hv
  exact h'.not_ge (hl _ hb).le

abbrev Triple := Fin 3 → Point
abbrev Weights := Fin 3 → ℝ

structure Support (p : Point) (r : ℝ) (a : Triple) (w : Weights) : Prop where
  radial : ∀ i, euclid p (a i) = r
  sep : ∀ i j, i ≠ j → 1 ≤ euclid (a i) (a j)
  nn : ∀ i, 0 ≤ w i
  mass : ∑ i, w i = 1
  center : ∑ i, w i • a i = p

theorem Surround.triple (h : Surround S p r) (hd : hard S) :
    ∃ a w, (∀ i, a i ∈ S) ∧ Support p r a w := by
  let A := rim S p r
  have hh := h.hull
  rw [convexHull_eq_union] at hh
  simp only [mem_iUnion,exists_prop] at hh
  obtain ⟨s,hs,hi,hm⟩ := hh
  have hn : s.card ≤ 3 := by
    have ht := hi.card_le_finrank_succ.trans (Nat.add_le_add_right
      (Submodule.finrank_le _) 1)
    simpa [Point,Module.finrank_prod] using ht
  obtain ⟨u,hsu,hu,hc⟩ := Finset.exists_subsuperset_card_eq
    (show s ⊆ A from hs) hn h.three
  have he : p ∈ convexHull ℝ (↑u : Set Point) := convexHull_mono (𝕜 := ℝ) hsu hm
  rw [Finset.convexHull_eq] at he
  obtain ⟨w,hw,h₁,h₂⟩ := he
  rw [Finset.centerMass_eq_of_sum_1 _ _ h₁] at h₂
  let e := (u.equivFinOfCardEq hc).symm
  let a := fun i => (e i).val
  have hm' (i) : a i ∈ S ∧ euclid p (a i) = r := Finset.mem_filter.mp (hu (e i).property)
  refine ⟨a,fun i => w (a i),fun i => (hm' i).1,fun i => (hm' i).2,?_,
    fun i => hw _ (e i).property,?_,?_⟩
  · exact fun i j hij => hd _ (hm' i).1 _ (hm' j).1 (fun he => hij (e.injective (Subtype.ext he)))
  · rw [Fintype.sum_equiv e _ (fun x => w x.val) (fun _ => rfl),Finset.univ_eq_attach,
      Finset.sum_attach,h₁]
  · rw [Fintype.sum_equiv e (fun i => w (a i) • a i) (fun x => w x.val • id x.val) (fun _ => rfl),
      Finset.univ_eq_attach,Finset.sum_attach u (fun x => w x • id x)]
    exact h₂

end RsaFormal.ForceFront.DiskDecision
