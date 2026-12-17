import SoftShelteringPoissonRain.Rods.Unique

/-! # Strictly available left endpoints and the exceptional endpoints of a fixed query -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Rods
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

open scoped Topology

variable {X Y : Sky} {z x y t : ℝ}

def slot (X : Sky) (y : ℝ) := ∀ p ∈ accepted X, 1 < |y-coord p|

def active (z : ℝ) (X : Sky) :=
  ∃ y : ℝ, y ∈ Ioo (z-1) z ∧ slot X y

def hit (z : ℝ) (X : Sky) := ¬ voidIn (z-1) z X

def undecided (z : ℝ) (X : Sky) := voidIn (z-2) z X ∨ voidIn (z-1) (z+1) X

def clean (z : ℝ) (X : Sky) :=
  ∀ p ∈ X, coord p ≠ z-2 ∧ coord p ≠ z-1 ∧ coord p ≠ z ∧ coord p ≠ z+1

theorem avoid_pos (μ : Measure Atom) [IsFiniteMeasureOnCompacts μ] (hm : μ ≤ ambient)
    (x : ℝ) : ∀ᵐ ω ∂spray μ, ∀ p ∈ raw ω, coord p ≠ x := by
  have he : poseMeasure ((univ : Set ℝ) ×ˢ ({x} ×ˢ (univ : Set ℝ))) = 0 := by
    rw [poseMeasure,Measure.prod_prod,Measure.volume_eq_prod,Measure.prod_prod,
      measure_singleton,zero_mul,mul_zero]
  filter_upwards [no_hits_null μ hm (MeasurableSet.univ.prod
    ((measurableSet_singleton x).prod MeasurableSet.univ)) he] with ω h
  exact fun p hp e => h _ hp ⟨trivial,e,trivial⟩

theorem clean_ae (z : ℝ) : ∀ᵐ ω ∂storm, clean z (raw ω) := by
  have h := avoid_pos base Measure.restrict_le_self
  filter_upwards [h (z-2),h (z-1),h z,h (z+1)] with ω h₁ h₂ h₃ h₄
  exact fun p hp => ⟨h₁ p hp,h₂ p hp,h₃ p hp,h₄ p hp⟩

theorem clean.sub (h : clean z X) (hs : Y ⊆ X) : clean z Y :=
  fun p hp => h p (hs hp)

theorem slot_open (h : Good X) : IsOpen {y | slot X y} := by
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  have hf := local_finite h (y-2) (y+2)
  have hh : ∀ᶠ u in 𝓝 y, ∀ p ∈ {p ∈ accepted X | coord p ∈ Icc (y-2) (y+2)},
      1 < |u-coord p| := by
    rw [hf.eventually_all]
    exact fun p hp => (continuousAt_id.sub continuousAt_const).abs.eventually (lt_mem_nhds (hy p hp.1))
  filter_upwards [hh,Ioo_mem_nhds (sub_one_lt y) (lt_add_one y)] with u hu hn
  intro p hp
  by_contra! ht
  have he := abs_le.mp ht
  exact (hu p ⟨hp,by constructor <;> linarith [hn.1,hn.2]⟩).not_ge ht

theorem active_open (h : Good X) (ha : active z X) :
    ∃ a b : ℝ, z-1 ≤ a ∧ a < b ∧ b ≤ z ∧ ∀ u ∈ Ioo a b, slot X u := by
  obtain ⟨y,hy,hs⟩ := ha
  obtain ⟨a,b,hab,he⟩ := mem_nhds_iff_exists_Ioo_subset.mp ((slot_open h).mem_nhds hs)
  have hl := max_lt hy.1 hab.1
  have hr := lt_min hy.2 hab.2
  exact ⟨max (z-1) a,min z b,le_max_left _ _,hl.trans hr,min_le_left _ _,
    fun u hu => he ⟨(le_max_right _ _).trans_lt hu.1,hu.2.trans_le (min_le_right _ _)⟩⟩

theorem hit_iff : hit z X ↔ ∃ p ∈ accepted X, coord p ∈ Ioo (z-1) z := by
  simp [hit,voidIn]

theorem hit_closed (h : hit z X) : ¬ active z X := by
  obtain ⟨p,hp,hx⟩ := hit_iff.mp h
  rintro ⟨y,hy,hs⟩
  exact (hs p hp).not_ge (abs_le.mpr (by constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]))

theorem endpoint_slot {a : ℝ} (hv : voidIn (a-1) (a+1) X)
    (h₁ : ∀ p ∈ X, coord p ≠ a-1) (h₂ : ∀ p ∈ X, coord p ≠ a+1) : slot X a := by
  intro p hp
  by_contra! hn
  obtain ⟨hl,hr⟩ := abs_le.mp hn
  exact hv p hp ⟨lt_of_le_of_ne (by linarith) (h₁ p hp.1).symm,
    lt_of_le_of_ne (by linarith) (h₂ p hp.1)⟩

theorem left_slot (hc : clean z X) (he : voidIn (z-2) z X) : slot X (z-1) := by
  apply endpoint_slot
  · rwa [sub_add_cancel,show z-1-1 = z-2 by ring]
  · intro p hp; rw [show z-1-1 = z-2 by ring]; exact (hc p hp).1
  · intro p hp; rw [sub_add_cancel]; exact (hc p hp).2.2.1

theorem right_slot (hc : clean z X) (he : voidIn (z-1) (z+1) X) : slot X z :=
  endpoint_slot he (fun p hp => (hc p hp).2.1) (fun p hp => (hc p hp).2.2.2)

theorem undecided_active (h : Good X) (hc : clean z X) (hu : undecided z X) : active z X := by
  rcases hu with hu|hu
  · obtain ⟨a,b,hab,he⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      ((slot_open h).mem_nhds (left_slot hc hu))
    obtain ⟨y,hy,h'⟩ := exists_between (lt_min hab.2 (sub_one_lt z))
    exact ⟨y,⟨hy,(lt_min_iff.mp h').2⟩,he ⟨hab.1.trans hy,(lt_min_iff.mp h').1⟩⟩
  · obtain ⟨a,b,hab,he⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      ((slot_open h).mem_nhds (right_slot hc hu))
    obtain ⟨y,h',hy⟩ := exists_between (max_lt hab.1 (sub_one_lt z))
    exact ⟨y,⟨(max_lt_iff.mp h').2,hy⟩,he ⟨(max_lt_iff.mp h').1,hy.trans hab.2⟩⟩

end RsaFormal.ForceFront.Rods
