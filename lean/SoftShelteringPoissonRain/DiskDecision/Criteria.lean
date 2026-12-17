import SoftShelteringPoissonRain.DiskDecision.Locus

/-! # Differential criteria for ordinary, merged and late tests -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

variable {ι α : Type}

/-- One scalar measurement followed by the previously chosen ones. -/
def prepend {V : Type} (u : V) (f : α → V) : Option α → V
  | none => u
  | some i => f i

def oneRow {V : Type} (u : V) : Unit → V := fun _ => u

theorem range_prepend {V : Type} (u : V) (f : α → V) :
    range (prepend u f) = insert u (range f) := by
  ext y
  constructor
  · rintro ⟨_|i,rfl⟩
    · exact .inl rfl
    · exact .inr ⟨i,rfl⟩
  · rintro (h|⟨i,rfl⟩)
    · exact ⟨none,h.symm⟩
    · exact ⟨some i,rfl⟩

variable [Fintype ι]

omit [Fintype ι] in
theorem prepend_grad (g : Table ι → ℝ) (f : α → Table ι → ℝ) (x : Table ι) :
    range (fun i => grad (prepend g f i) x) =
      insert (grad g x) (range (fun i => grad (f i) x)) := by
  rw [← range_prepend]
  congr 1
  funext i; cases i <;> rfl

omit [Fintype ι] in
theorem one_grad (g : Table ι → ℝ) (x : Table ι) :
    range (fun i => grad (oneRow g i) x) = {grad g x} :=
  by simp [oneRow]

theorem costs_prepend [Fintype α] (s : ℝ) (w : α → ℝ) :
    costs (prepend s w) = ENNReal.ofReal s * costs w := by
  rw [costs,Fintype.prod_option]
  rfl

theorem costs_one (s : ℝ) : costs (oneRow s) = ENNReal.ofReal s := by simp [costs,oneRow]

omit [Fintype ι] in
theorem fits_prepend {g : Table ι → ℝ} {f : α → Table ι → ℝ}
    {s u : ℝ} {c w : α → ℝ} {x : Table ι} :
    fitsBox (prepend g f) (prepend s c) (prepend u w) x ↔
      |g x-s| ≤ u ∧ fitsBox f c w x := by
  refine ⟨fun h => ⟨h none,fun i => h (some i)⟩,?_⟩
  rintro ⟨h₁,h₂⟩ (_|i)
  · exact h₁
  · exact h₂ i

omit [Fintype ι] in
theorem locus_area {R : ℝ} {l : Face ι} {J : Set ι} {x : Table ι} (h : x ∈ locus R l J) :
    area2 l x ≠ 0 := by
  obtain ⟨_,_,p,r,w,_,hh,_⟩ := locus_iff.mp h
  exact (support_chart hh).1

omit [Fintype ι] in
theorem unit_locus {R : ℝ} {l : Face ι} {J : Set ι} {x : Table ι} (h : x ∈ locus R l J)
    (he : radiusScore l x = 1/2) :
    (∃ w, Support (pole l x) 1 (x ∘ l) w) ∧
      ∀ i ∈ J, 1 ≤ euclid (pole l x) (x i) := by
  obtain ⟨_,_,p,r,w,hr,hh,hc⟩ := locus_iff.mp h
  obtain ⟨_,hp,hs⟩ := support_chart hh
  have ht : r = 1 := by nlinarith [hr.1]
  subst r
  rw [hp]
  exact ⟨⟨w,hh⟩,hc⟩

variable [LinearOrder ι]

def bonus (E : Edges ι) := min (heads E).card 1
def standard (E : Edges ι) := weight E + bonus E
def specific (y : ι) (E : Edges ι) := weight E + if y ∈ heads E then 1 else 0

omit [Fintype ι] in
theorem bonus_pos {E : Edges ι} (h : E.Nonempty) : bonus E = 1 := by
  obtain ⟨e,he⟩ := h
  exact min_eq_right (Finset.card_pos.mpr ⟨_,head_mem he⟩)

variable [Fintype α]

structure Criterion (K : Set (Table ι)) (f : α → Table ι → ℝ) (c : α → ℝ)
    (need : Edges ι → ℕ) : Prop where
  compact : IsCompact K
  smooth : ∀ x ∈ K, ∀ i, ContDiffAt ℝ 1 (f i) x
  limit : ∀ x ∈ K, (∀ i, f i x = c i) → Function.Injective x ∧ rankBudget f need x

variable {K : Set (Table ι)} {f : α → Table ι → ℝ} {c : α → ℝ}
  {need : Edges ι → ℕ} {l : Face ι}

theorem Criterion.priced (h : Criterion K f c need) {D : ℝ} (hd : 0 ≤ D) :
    Priced K f c need D := compact_rank_volume h.compact hd h.smooth h.limit

theorem Criterion.ground (h : Criterion K f c need) (ha : ∀ x ∈ K, area2 l x ≠ 0)
    (hi : ∀ i, Invariant (f i)) :
    Criterion K (prepend (groundScore l) f) (prepend (1/8) c) need := by
  refine ⟨h.compact,?_,?_⟩
  · rintro x hx (_|i)
    · exact ground_smooth (ha x hx)
    · exact h.smooth x hx i
  · intro x hx he
    obtain ⟨hs,hr⟩ := h.limit x hx (fun i => he (some i))
    refine ⟨hs,fun E hE => ?_⟩
    have ht : stationary (range (fun i => grad (f i) x) ∪ rows x E) := by
      rintro a (⟨i,rfl⟩|h)
      · exact (hi i).vanish ((h.smooth x hx i).differentiableAt one_ne_zero)
      · exact rows_stationary hE _ h
    have hh := ground_rank (ha x hx) (he none) ht
    rw [prepend_grad,insert_union,Fintype.card_option]
    have hb := hr _ hE
    omega

end RsaFormal.ForceFront.DiskDecision
