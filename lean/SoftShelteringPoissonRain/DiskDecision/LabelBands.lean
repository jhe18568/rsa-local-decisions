import SoftShelteringPoissonRain.DiskDecision.SingleCount

/-! # From a rank test on completions of a selected tuple to its true arrival moment -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


variable {k n : ℕ} {α : Type}

abbrev Loci (k : ℕ) := (n : ℕ) → (Fin k → Fin n) → Set (Table (Fin n))

def onLabels (l : Fin k → Fin n) (f : α → Table (Fin k) → ℝ) (a : α) (x : Table (Fin n)) :=
  f a (x ∘ l)

def completed (K : Loci k) (l : Fin k → Fin n) (R : ℝ) :=
  configs R ∩ ({x | Spaced x} ∩ K n l)

def testLabels (K : Loci k) (f : α → Table (Fin k) → ℝ) (c w : α → ℝ) : Query :=
  fun n _ => ⋃ l : Fin k → Fin n, request (completed K l) (onLabels l f) c w

variable {K : Loci k} {f : α → Table (Fin k) → ℝ} {c w : α → ℝ} {z : Point} {R : Rule k}

/-- A rule selecting k real winners in the observation window. Every
entry of a completion must have won no later than the selected last
time. In particular an empty-circle restriction need not look ahead. -/
def Rule.Band [NeZero k] (R : Rule k) (z : Point) (K : Loci k)
    (f : α → Table (Fin k) → ℝ) (c w : α → ℝ) :=
  R.Borel ∧ R.Local z ∧ ∀ X, RegularRain (arena z) plane X → ∀ q, R q X →
    fitsBox f c w (coords z q) ∧
    ∀ (n : ℕ) (u : RowT n) (l : Fin k → Fin n), u ∘ l = q →
      (∀ j, u j ∈ winnersAt (arena z) X ∧ (u j).2 ≤ finish q) →
      Spaced (coords z u) → coords z u ∈ K n l

theorem Rule.Band.report [NeZero k] (h : R.Band z K f c w) :
    R.Records z finish (testLabels K f c w) := by
  intro X hr q hq
  obtain ⟨j,hj⟩ := finish_attained q
  have hl := h.2.1 q _ hq
  obtain ⟨hw,hg⟩ := h.2.2 _ hr q hq
  refine ⟨q j,⟨(hl j).1,(hl j).2,?_⟩,hj⟩
  intro n u y _ hu he
  choose l hℓ using fun i => he (q i) (hl i).1 (hl i).2 ((before_finish q i).trans_eq hj)
  have ht (a) : u a ∈ winnersAt (arena z) (X ∩ space plane) ∧ (u a).2 ≤ finish q :=
    ⟨(hu a).1,(hu a).2.trans_eq hj.symm⟩
  have hx : coords z u ∘ l = coords z q := funext fun i => by
    rw [Function.comp_apply,coords,hℓ]; rfl
  refine mem_iUnion.mpr ⟨l,fun _ hc hs => ⟨⟨hc,hs,hg n u l (funext hℓ) ht hs⟩,?_⟩⟩
  intro a
  rw [onLabels,hx]
  exact hw a

theorem moment_eq_sum [NeZero k] (R : Rule k) :
    moment R finish =
      ∫⁻ ω, ∑' q : ↥{q | range q ⊆ raw ω ∧ R q (raw ω)},
        ENNReal.ofReal ((1+finish q.val) ^ timePower) ∂law plane := by
  apply lintegral_congr
  intro ω
  rw [tally,keys_id]; rfl

variable [Fintype α]

theorem width_product {ε} (hw : Tiny w ε) : (costs w).toReal = ∏ a, w a := by
  rw [costs,ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun a _ => ENNReal.toReal_ofReal (hw a).1

theorem completed_compact (hc : ∀ n l, IsClosed (K n l)) (l : Fin k → Fin n) (s) :
    IsCompact (completed K l s) :=
  (configs_compact _).inter_right (spaced_closed.inter (hc n l))

theorem rank_moment [NeZero k] (hc : ∀ n l, IsClosed (K n l))
    (hs : ∀ n l, ∀ x ∈ K n l, Spaced x → ∀ a, ContDiffAt ℝ 1 (onLabels l f a) x)
    (hr : ∀ n l, ∀ x ∈ K n l, Spaced x → (∀ i, f i (x ∘ l) = c i) →
      rankBudget (onLabels l f) standard x) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ w, Tiny w ε → ∀ z (R : Rule k),
      R.Band z K f c w → moment R finish ≤ ENNReal.ofReal (C * ∏ i, w i) := by
  have h : SummableBelts (testLabels K f c) costs := by
    intro d n y
    apply BeltEstimate.iUnion (ι := Fin k → Fin n)
    intro l
    exact ordinary_belt ⟨completed_compact hc l _,fun _ hx => hs _ l _ hx.2.2 hx.2.1,
      fun x hx h' => ⟨(show Spaced x from hx.2.1).injective,hr _ _ x hx.2.2 hx.2.1 h'⟩⟩ y
  obtain ⟨ε,C,hε,hC,hb⟩ := h.real_moment costs_finite k
  refine ⟨ε,C,hε,hC,fun w hw z R hR => ?_⟩
  rw [← width_product hw]
  exact hb _ hw _ _ hR.1 hR.2.1 hR.report

end RsaFormal.ForceFront.DiskDecision
