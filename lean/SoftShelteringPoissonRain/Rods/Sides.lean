import SoftShelteringPoissonRain.Rods.Eligibility

/-! # Open witnesses for a terminal miss and the guaranteed central region -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Rods
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

variable {X Y : Sky} {z a b : ℝ}

def present (X : Sky) (a b : ℝ) := ∃ p ∈ accepted X, coord p ∈ Ioo a b

def ready (X : Sky) (a b : ℝ) := present X a b ∨ ∀ y ∈ Ioo a b, slot X y

theorem left_present (hc : clean z X) (hh : ¬ hit z X) (hn : ¬ voidIn (z-2) z X) :
    present X (z-2) (z-1) := by
  unfold voidIn at hn
  push Not at hn
  obtain ⟨p,hp,ha,hb⟩ := hn
  refine ⟨p,hp,ha,lt_of_le_of_ne ?_ (hc p hp.1).2.1⟩
  exact le_of_not_gt fun he => hh (hit_iff.mpr ⟨p,hp,he,hb⟩)

theorem right_present (hc : clean z X) (hh : ¬ hit z X) (hn : ¬ voidIn (z-1) (z+1) X) :
    present X z (z+1) := by
  unfold voidIn at hn
  push Not at hn
  obtain ⟨p,hp,ha,hb⟩ := hn
  refine ⟨p,hp,lt_of_le_of_ne ?_ (hc p hp.1).2.2.1.symm,hb⟩
  exact le_of_not_gt fun he => hh (hit_iff.mpr ⟨p,hp,ha,he⟩)

theorem left_near (h : Good X) (hc : clean z X) (hl : voidIn (z-2) z X)
    (ha : a < z-1) : ∃ x, a ≤ x ∧ x < z-1 ∧ ready X x (z-1) := by
  obtain ⟨u,v,hu,hv⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((slot_open h).mem_nhds (left_slot hc hl))
  exact ⟨max a u,le_max_left _ _,max_lt ha hu.1,
    .inr fun _ he => hv ⟨(le_max_right _ _).trans_lt he.1,he.2.trans hu.2⟩⟩

theorem right_near (h : Good X) (hc : clean z X) (hr : voidIn (z-1) (z+1) X)
    (hb : z < b) : ∃ y, z < y ∧ y ≤ b ∧ ready X z y := by
  obtain ⟨u,v,hu,hv⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((slot_open h).mem_nhds (right_slot hc hr))
  exact ⟨min b v,lt_min hb hu.2,min_le_left _ _,
    .inr fun _ he => hv ⟨hu.1.trans he.1,he.2.trans_le (min_le_right _ _)⟩⟩

/-- If one or both sides are vacant, choose two intervals outside the
covering window. Each already contains a winner or can receive one.
Their total span is at most two. -/
theorem sides (h : Good X) (hc : clean z X) (hu : undecided z X) :
    ∃ a b, z-2 ≤ a ∧ a < z-1 ∧ z < b ∧ b ≤ z+1 ∧ b ≤ a+2 ∧
      ready X a (z-1) ∧ ready X z b := by
  have hh : ¬ hit z X := fun he => hit_closed he (undecided_active h hc hu)
  by_cases hl : voidIn (z-2) z X
  · by_cases hr : voidIn (z-1) (z+1) X
    · obtain ⟨a,ha,ha',h₁⟩ := left_near h hc hl (show z-3/2 < z-1 by linarith)
      obtain ⟨b,hb,hb',h₂⟩ := right_near h hc hr (show z < z+1/2 by linarith)
      exact ⟨a,b,by linarith,ha',hb,by linarith,by linarith,h₁,h₂⟩
    · obtain ⟨p,hp,hp₁,hp₂⟩ := right_present hc hh hr
      obtain ⟨a,ha,ha',h₁⟩ := left_near h hc hl (show (coord p+z+1)/2-2 < z-1 by linarith)
      exact ⟨a,(coord p+z+1)/2,by linarith,ha',by linarith,by linarith,by linarith,h₁,
        .inl ⟨p,hp,hp₁,by linarith⟩⟩
  · obtain ⟨p,hp,hp₁,hp₂⟩ := left_present hc hh hl
    obtain ⟨b,hb,hb',h₂⟩ := right_near h hc (hu.resolve_left hl)
      (show z < (coord p+z-2)/2+2 by linarith)
    exact ⟨(coord p+z-2)/2,b,by linarith,by linarith,hb,by linarith,hb',
      .inl ⟨p,hp,by linarith,hp₂⟩,h₂⟩

theorem missed_between (h : Good X) (hx : present X a (z-1)) (hy : present X z b)
    (he : b ≤ a+2) : ¬ hit z X := by
  obtain ⟨p,hp,h₁,h₂⟩ := hx
  obtain ⟨q,hq,h₃,h₄⟩ := hy
  intro hh
  obtain ⟨u,hu,h₅,h₆⟩ := hit_iff.mp hh
  have hl := separated h hu hp (by rintro rfl; linarith)
  have hr := separated h hq hu (by rintro rfl; linarith)
  rw [abs_of_pos (by linarith : 0 < coord u-coord p)] at hl
  rw [abs_of_pos (by linarith : 0 < coord q-coord u)] at hr
  linarith

theorem protected_sides (h : Good Y) (hc : clean z X) (hp : accepted X ⊆ accepted Y)
    (ha : active z X) (hd : ¬ undecided z X) (hm : ¬ hit z Y)
    {u : ℝ} (hu : u ∈ Ioo (z-1) z) (hs : slot X u) : slot Y u := by
  have hn := fun he => hit_closed he ha
  obtain ⟨p,hp',h₁,h₂⟩ := left_present hc hn (fun he => hd (.inl he))
  obtain ⟨q,hq',h₃,h₄⟩ := right_present hc hn (fun he => hd (.inr he))
  intro r hr
  by_cases he : r ∈ accepted X
  · exact hs _ he
  have hl := separated h hr (hp hp') (by rintro rfl; contradiction)
  have hu' := separated h hr (hp hq') (by rintro rfl; contradiction)
  have hm' : coord r ∉ Ioo (z-1) z := fun he => hm (hit_iff.mpr ⟨r,hr,he⟩)
  simp only [le_abs,mem_Ioo,lt_abs] at hl hu' hm' ⊢
  grind

end RsaFormal.ForceFront.Rods
