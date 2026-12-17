import SoftShelteringPoissonRain.DiskDecision.Reduction

/-! # From the closed-superlevel estimate to an entire open component -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


def openings (S : Finset Point) := {y | ∀ a ∈ S, 1 < euclid y a}
def openPiece (S : Finset Point) (x : Point) := connectedComponentIn (openings S) x

def heightAt {S : Finset Point} (hS : S.Nonempty) :=
  S.inf' hS (fun a y => euclid y a)

variable {S : Finset Point} {x p y : Point} {h c : ℝ}

theorem height_cont (hS : S.Nonempty) : Continuous (heightAt hS) :=
  Continuous.finset_inf' hS fun a _ => euclid_cont a

theorem height_le (hS : S.Nonempty) (y : Point) : y ∈ safe S (heightAt hS y) := by
  unfold heightAt
  rw [Finset.inf'_apply]
  exact fun _ ha => Finset.inf'_le _ ha

theorem height_old (hS : S.Nonempty) (y : Point) :
    ∃ a ∈ S, euclid y a = heightAt hS y := by
  unfold heightAt
  rw [Finset.inf'_apply]
  obtain ⟨a,ha,he⟩ := Finset.exists_mem_eq_inf' hS (fun a => euclid y a)
  exact ⟨a,ha,he.symm⟩

theorem height_gt (hS : S.Nonempty) : 1 < heightAt hS y ↔ y ∈ openings S := by
  unfold heightAt
  rw [Finset.inf'_apply,Finset.lt_inf'_iff]; rfl

theorem openings_open (S : Finset Point) : IsOpen (openings S) := by
  have he : openings S = ⋂ a ∈ S, {x | 1 < euclid x a} := by ext; simp [openings]
  rw [he]
  exact isOpen_biInter_finset fun a _ => isOpen_lt continuous_const (euclid_cont a)

theorem piece_open (hc : 1 < c) (x) : piece S c x ⊆ openPiece S x :=
  connectedComponentIn_mono _ (show safe S c ⊆ openings S from
    fun _ h a ha => hc.trans_le (h a ha))

/-- The threshold c can depend on both points. No uniform clearance
margin on a whole open component is asserted. -/
theorem common_piece (hS : S.Nonempty) (hx : x ∈ openings S) (hy : y ∈ openPiece S x) :
    ∃ c, 1 < c ∧ x ∈ safe S c ∧ y ∈ piece S c x := by
  have hx' : x ∈ openPiece S x := mem_connectedComponentIn hx
  have hc : IsConnected (openPiece S x) := ⟨⟨x,hx'⟩,isPreconnected_connectedComponentIn⟩
  have hp := ((openings_open S).connectedComponentIn.isConnected_iff_isPathConnected.mp hc)
  obtain ⟨γ,hγ⟩ := hp.joinedIn _ hx' _ hy
  have h₁ : x ∈ range γ := ⟨0,γ.source⟩
  have h₂ : y ∈ range γ := ⟨1,γ.target⟩
  obtain ⟨u,⟨i,rfl⟩,hm⟩ := (isCompact_range γ.continuous).exists_isMinOn
    ⟨x,h₁⟩ (height_cont hS).continuousOn
  have hh : range γ ⊆ safe S (heightAt hS (γ i)) :=
    fun a ha b hb => (hm ha).trans (height_le hS a b hb)
  exact ⟨_,(height_gt hS).mpr (connectedComponentIn_subset _ _ (hγ i)),hh h₁,
    (isPreconnected_range γ.continuous).subset_connectedComponentIn h₁ hh h₂⟩

theorem closure_member (hx : x ∈ openings S) (hp : p ∈ closure (openPiece S x))
    (hh : p ∈ openings S) : p ∈ openPiece S x := by
  let U := insert p (openPiece S x)
  have hg : IsPreconnected U := isPreconnected_connectedComponentIn.subset_closure
    (subset_insert _ _) (insert_subset hp subset_closure)
  have hs : U ⊆ openings S := insert_subset hh (connectedComponentIn_subset _ _)
  exact hg.subset_connectedComponentIn (.inr (mem_connectedComponentIn hx)) hs
    (mem_insert _ _)

theorem low_open_radius (hS : S.Nonempty) (hx : x ∈ openings S) (hd : hard S)
    (hn : S.card ≤ 256) (hh : Small h)
    (hl : ∀ y, euclid y x ≤ 1 → ∃ a ∈ S, euclid y a ≤ 1+h)
    (hy : y ∈ openPiece S x) : euclid y x ≤ slope*√h := by
  obtain ⟨c,hc,h₁,h₂⟩ := common_piece hS hx hy
  exact piece_radius hc h₁ hd hn hh.1 (fun y _ => hl y) hh.2 h₂

theorem open_maximum (hx : x ∈ openings S) (hd : hard S)
    (hn : S.card ≤ 256) (hh : Small h)
    (hl : ∀ y, euclid y x ≤ 1 → ∃ a ∈ S, euclid y a ≤ 1+h) :
    IsCompact (closure (openPiece S x)) ∧
    ∃ p r, p ∈ openPiece S x ∧ r ∈ Ioc 1 (1+h) ∧ p ∈ safe S r ∧ Surround S p r ∧
      (∀ y ∈ openPiece S x, ∃ a ∈ S, euclid y a ≤ r) ∧
      (∀ y ∈ openPiece S x, euclid y p ≤ slope*√(r-1)) := by
  obtain ⟨a,ha,_⟩ := hl x (by simp)
  have hS : S.Nonempty := ⟨a,ha⟩
  have hb (y) (hy : y ∈ openPiece S x) : euclid y x ≤ 1/2 :=
    (low_open_radius hS hx hd hn hh hl hy).trans hh.2
  have hk : IsCompact (closure (openPiece S x)) :=
    (disk_compact x (1/2)).of_isClosed_subset isClosed_closure
      (closure_minimal (fun _ hy => hb _ hy) (disk_compact _ _).isClosed)
  have hx' : x ∈ openPiece S x := mem_connectedComponentIn hx
  obtain ⟨p,hp,hm⟩ := hk.exists_isMaxOn ⟨x,subset_closure hx'⟩ (height_cont hS).continuousOn
  have h₁ : 1 < heightAt hS p := ((height_gt hS).mpr hx).trans_le (hm (subset_closure hx'))
  have hp' := closure_member hx hp ((height_gt hS).mp h₁)
  obtain ⟨b,hb',hb''⟩ := hl p ((hb _ hp').trans (by norm_num))
  have h₂ := (height_le hS p b hb').trans hb''
  have h₃ (y) (hy : y ∈ openPiece S x) : ∃ a ∈ S, euclid y a ≤ heightAt hS p := by
    obtain ⟨a,ha,he⟩ := height_old hS y
    exact ⟨a,ha,he.trans_le (hm (subset_closure hy))⟩
  obtain ⟨c,hc,_,hc'⟩ := common_piece hS hx hp'
  refine ⟨hk,p,_,hp',⟨h₁,h₂⟩,height_le hS p,maximizer_surrounded hc' (height_le hS p)
    (fun _ h => h₃ _ (piece_open hc _ h)),h₃,?_⟩
  have he : openPiece S x = openPiece S p := connectedComponentIn_eq hp'
  rw [he] at h₃ ⊢
  intro y hy
  obtain ⟨c,hc,h₄,h₅⟩ := common_piece hS ((height_gt hS).mp h₁) hy
  refine piece_radius hc h₄ hd hn ⟨by linarith,by linarith [hh.1.2]⟩ ?_ ?_ h₅
  · intro w hw _
    rw [add_sub_cancel]
    exact h₃ _ (piece_open hc _ hw)
  · exact (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by linarith)) slope_nn).trans hh.2

end RsaFormal.ForceFront.DiskDecision
