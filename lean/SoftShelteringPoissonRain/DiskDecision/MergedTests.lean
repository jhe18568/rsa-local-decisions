import SoftShelteringPoissonRain.DiskDecision.Auxiliary

/-! # The two volume comparisons for the same coalescing pair -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

variable {ι α : Type} [Fintype ι] [Fintype α] [LinearOrder ι]

structure WithExtra (K : Set (Table ι)) (f : α → Table ι → ℝ) (c : α → ℝ)
    (g : Table ι → ℝ) : Prop where
  compact : IsCompact K
  smooth : ∀ x ∈ K, ∀ i, ContDiffAt ℝ 1 (f i) x
  extra : ∀ x ∈ K, ContDiffAt ℝ 1 g x
  limit : ∀ x ∈ K, g x = 0 → (∀ i, f i x = c i) →
    Function.Injective x ∧ rankBudget f standard x ∧ rankBudget (prepend g f) weight x

variable {K : Set (Table ι)} {f : α → Table ι → ℝ} {c : α → ℝ}
  {g : Table ι → ℝ} {l m : Face ι}

theorem WithExtra.strong (h : WithExtra K f c g) {D : ℝ} (hd : 0 ≤ D) :
    ∃ u : ℝ, 0 < u ∧ Priced (extraBand K g u) f c standard D :=
  under_extra h.compact hd h.smooth (fun x hx => (h.extra x hx).continuousAt)
    (fun x hx he hh => (h.limit x hx he hh).imp_right And.left)

theorem WithExtra.full (h : WithExtra K f c g) :
    Criterion K (prepend g f) (prepend 0 c) weight := by
  refine ⟨h.compact,?_,fun x hx he => (h.limit x hx (he none)
    (fun i => he (some i))).imp_right And.right⟩
  rintro x hx (_|i)
  · exact h.extra x hx
  · exact h.smooth x hx i

theorem WithExtra.ground (h : WithExtra K f c g) (ha : ∀ x ∈ K, area2 l x ≠ 0)
    (hi : ∀ i, Invariant (f i)) (hg : Invariant g) :
    WithExtra K (prepend (groundScore l) f) (prepend (1/8) c) g := by
  refine ⟨h.compact,?_,h.extra,?_⟩
  · rintro x hx (_|i)
    · exact ground_smooth (ha _ hx)
    · exact h.smooth _ hx i
  · intro x hx h₀ he
    obtain ⟨hs,hr,hb⟩ := h.limit x hx h₀ (fun i => he (some i))
    have ht (E) (hE : Contact x E) :
        stationary (range (fun i => grad (f i) x) ∪ rows x E) := by
      rintro a (⟨i,rfl⟩|hh)
      · exact (hi i).vanish ((h.smooth x hx i).differentiableAt one_ne_zero)
      · exact rows_stationary hE _ hh
    refine ⟨hs,fun E hE => ?_,fun E hE => ?_⟩
    · have hh := ground_rank (ha x hx) (he none) (ht E hE)
      rw [prepend_grad,insert_union,Fintype.card_option]
      have hl := hr _ hE
      omega
    · have hh := ground_rank (ha x hx) (he none) ((ht E hE).insert hg (h.extra _ hx))
      rw [prepend_grad,prepend_grad,insert_union,insert_union,insert_comm,
        Fintype.card_option,Fintype.card_option]
      have hl := hb _ hE
      rw [prepend_grad,insert_union,Fintype.card_option] at hl
      omega

def mergeTests (l m : Face ι) :=
  prepend (sumScore l m) (oneRow (radiusScore l))

def mergeAim := prepend (0:ℝ) (oneRow (1/2))

theorem shared_tests (R : ℝ) (h : Shared l m) :
    WithExtra (locus R l univ ∩ locus R m univ) (mergeTests l m) mergeAim (heightScore l) := by
  refine ⟨(locus_compact _ _ _).inter (locus_compact _ _ _),?_,
    fun _ hx => height_smooth (locus_area hx.1),?_⟩
  · rintro x hx (_|_)
    · exact sum_smooth (locus_area hx.1) (locus_area hx.2)
    · exact radius_smooth (locus_area hx.1)
  · intro x hx hh he
    have hs := (locus_iff.mp hx.1).2.1
    obtain ⟨w,v,hw,hv,hp,hg⟩ := h.limit hx (he (some ())) (he none) hh
    have hu := fun E (hE : Contact x E) =>
      common_chord_rank hE hs hp hw hv h.first h.second h.third hh hg
    unfold mergeTests
    refine ⟨hs.injective,fun E hE => ?_,fun E hE => ?_⟩
    · rw [prepend_grad,one_grad,insert_union,singleton_union,Fintype.card_option,
        Fintype.card_unit,standard,bonus]
      have ht := (hu E hE).1
      omega
    · rw [prepend_grad,prepend_grad,one_grad,insert_union,insert_union,singleton_union,
        Fintype.card_option,Fintype.card_option,Fintype.card_unit]
      rcases E.eq_empty_or_nonempty with h₀|hne
      · subst E
        have hz : rows x ∅ = ∅ := by ext; simp [rows]
        rw [hz,insert_empty_eq]
        simpa [weight,heads] using (hu _ hE).2
      · have ht := (hu E hE).1
        have ho := bonus_pos hne
        unfold bonus at ho
        refine le_trans ?_ (rank_mono (subset_insert _ _))
        omega

theorem shared_ground (R : ℝ) (h : Shared l m) :
    WithExtra (locus R l univ ∩ locus R m univ)
      (prepend (groundScore l) (mergeTests l m)) (prepend (1/8) mergeAim) (heightScore l) := by
  apply (shared_tests R h).ground (fun _ hx => locus_area hx.1) _ (height_invariant l)
  rintro (_|_)
  · exact sum_invariant l m
  · exact radius_invariant l

end RsaFormal.ForceFront.DiskDecision
