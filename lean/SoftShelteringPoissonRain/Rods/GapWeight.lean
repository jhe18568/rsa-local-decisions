import SoftShelteringPoissonRain.Rods.Old

/-! # Length weighting in an actual uncovered gap, including zero-width placement sets -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Rods
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

variable {X : Sky} {a s x y : ℝ}

/-- The neighbouring accepted rods have left endpoints a−1 and a+1+s. -/
structure Gap (X : Sky) (a s : ℝ) : Prop where
  left : ∃ p ∈ accepted X, coord p = a-1
  right : ∃ p ∈ accepted X, coord p = a+1+s
  adjacent : ∀ p ∈ accepted X, coord p ≤ a-1 ∨ a+1+s ≤ coord p

theorem Gap.interior (h : Gap X a s) (hx : x ∈ Ioo 0 (1+s)) :
    ¬ hit (a+x) X := by
  intro hh
  obtain ⟨p,hp,hl,hr⟩ := hit_iff.mp hh
  rcases h.adjacent p hp with he|he <;> linarith [hx.1,hx.2]

theorem Gap.slot_iff (h : Gap X a s) (hx : x ∈ Ioo 0 (1+s))
    (hy : y ∈ Ioo (a+x-1) (a+x)) :
    slot X y ↔ y ∈ Ioo a (a+s) := by
  obtain ⟨p,hp,hp'⟩ := h.left
  obtain ⟨q,hq,hq'⟩ := h.right
  constructor
  · intro hv
    have h₁ := hv _ hp
    have h₂ := hv _ hq
    rw [hp',abs_of_pos (by linarith [hx.1,hy.1] : 0 < y-(a-1))] at h₁
    rw [hq',abs_of_neg (by linarith [hx.2,hy.2] : y-(a+1+s) < 0)] at h₂
    constructor <;> linarith
  · intro he p hp
    rcases h.adjacent p hp with hm|hm
    · linarith [he.1,le_abs_self (y-coord p)]
    · linarith [he.2,neg_le_abs (y-coord p)]

theorem Gap.live_iff (h : Gap X a s) (hx : x ∈ Ioo 0 (1+s)) :
    active (a+x) X ↔ 0 < s := by
  constructor
  · rintro ⟨y,hy,hv⟩
    have he := (h.slot_iff hx hy).mp hv
    linarith [he.1,he.2]
  · intro hs
    have hh : max a (a+x-1) < min (a+s) (a+x) := by
      rw [max_lt_iff,lt_min_iff,lt_min_iff]
      exact ⟨⟨by linarith,by linarith [hx.1]⟩,by linarith [hx.2],by linarith⟩
    obtain ⟨y,h₁,h₂⟩ := exists_between hh
    have he : y ∈ Ioo (a+x-1) (a+x) :=
      ⟨(max_lt_iff.mp h₁).2,(lt_min_iff.mp h₂).2⟩
    exact ⟨y,he,(h.slot_iff hx he).mpr ⟨(max_lt_iff.mp h₁).1,(lt_min_iff.mp h₂).1⟩⟩

theorem Gap.window_test (h : Gap X a s) (hx : x ∈ Ioo 0 (1+s)) :
    undecided (a+x) X ↔ 1 ≤ x ∨ x ≤ s := by
  constructor
  · rintro (hl|hr)
    · obtain ⟨p,hp,hp'⟩ := h.left
      exact .inl (le_of_not_gt fun h => hl p hp ⟨by linarith,by linarith [hx.1]⟩)
    · obtain ⟨p,hp,hp'⟩ := h.right
      exact .inr (le_of_not_gt fun h => hr p hp ⟨by linarith [hx.2],by linarith⟩)
  · rintro (h₁|h₂)
    · left
      intro p hp hu
      rcases h.adjacent p hp with he|he <;> linarith [hx.2,hu.1,hu.2]
    · right
      intro p hp hu
      rcases h.adjacent p hp with he|he <;> linarith [hx.1,hu.1,hu.2]

theorem Gap.endpoints (h : Gap X a s) (hc : clean (a+x) X) :
    x ≠ 1 ∧ x ≠ s := by
  obtain ⟨p,hp,hl⟩ := h.left
  obtain ⟨q,hq,hr⟩ := h.right
  exact ⟨fun he => (hc p hp.1).1 (by linarith),fun he => (hc q hq.1).2.2.2 (by linarith)⟩

def gapPending (X : Sky) (a s : ℝ) :=
  {x ∈ Ioo (0:ℝ) (1+s) | active (a+x) X ∧ undecided (a+x) X}

def gapWeight (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else if s ≤ 1 then 2*s else 1+s

theorem Gap.length (h : Gap X a s) :
    volume.real (gapPending X a s) = gapWeight s := by
  have he : gapPending X a s = {x ∈ Ioo (0:ℝ) (1+s) | 0 < s ∧ (1 ≤ x ∨ x ≤ s)} :=
    Set.ext fun x => and_congr_right fun hx => and_congr (h.live_iff hx) (h.window_test hx)
  rw [he,gapWeight]
  split
  · rename_i hs
    simp [not_lt.mpr hs]
  rename_i hs
  have hh := lt_of_not_ge hs
  let A := {x ∈ Ioo (0:ℝ) (1+s) | 0 < s ∧ (1 ≤ x ∨ x ≤ s)}
  change volume.real A = _
  split
  · rename_i hu
    have ha : A =ᵐ[volume] (Ioo 0 s ∪ Ioo 1 (1+s)) := by
      filter_upwards [volume.ae_ne s,volume.ae_ne (1:ℝ)] with x hx hx'
      apply propext
      simp only [A,mem_ofPred_eq,mem_Ioo,mem_union]
      grind
    have hd : Disjoint (Ioo 0 s) (Ioo 1 (1+s)) :=
      disjoint_left.mpr fun _ h h' => h.2.not_ge (hu.trans h'.1.le)
    rw [measureReal_congr ha,measureReal_union hd measurableSet_Ioo
      (by rw [Real.volume_Ioo]; finiteness) (by rw [Real.volume_Ioo]; finiteness),
      volume_real_Ioo,volume_real_Ioo,max_eq_left (by linarith),max_eq_left (by linarith)]
    ring
  · rename_i hu
    have ha : A = Ioo (0:ℝ) (1+s) := by
      ext x; simp only [A,mem_ofPred_eq,mem_Ioo]; grind
    rw [ha,volume_real_Ioo,max_eq_left (by linarith),sub_zero]

end RsaFormal.ForceFront.Rods
