import SoftShelteringPoissonRain.DiskDecision.PrefixEvent

/-! # Joining compact positional costs to the actual clock bounds on one depth assignment -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

variable {ι α : Type} [Fintype ι] [LinearOrder ι] [Fintype α]

def slice (K : Set (Table ι)) (f : α → Table ι → ℝ) (c w : α → ℝ) :=
  {x ∈ K | fitsBox f c w x}

omit [LinearOrder ι] [Fintype α] in
theorem slice_compact {K : Set (Table ι)} {f : α → Table ι → ℝ}
    (hk : IsCompact K) (hf : ∀ x ∈ K, ∀ i, ContDiffAt ℝ 1 (f i) x)
    (c w : α → ℝ) : IsCompact (slice K f c w) := by
  have he : slice K f c w =
      K ∩ (fun x i => f i x) ⁻¹' {u | ∀ i, |u i-c i| ≤ w i} := rfl
  have hs : IsClosed {u : α → ℝ | ∀ i, |u i-c i| ≤ w i} :=
    closed_all fun i => isClosed_le (((continuous_apply i).sub continuous_const).abs)
      continuous_const
  have hc : ContinuousOn (fun x i => f i x) K :=
    continuousOn_pi.mpr fun i x hx => (hf x hx i).continuousAt.continuousWithinAt
  rw [he]
  exact hk.of_isClosed_subset (hc.preimage_isClosed_of_isClosed hk.isClosed hs) inter_subset_left

theorem Criterion.borel {K : Set (Table ι)} {f : α → Table ι → ℝ}
    {c : α → ℝ} {need} (h : Criterion K f c need) (w) :
    MeasurableSet (slice K f c w) :=
  (slice_compact h.compact h.smooth c w).measurableSet

def tile (R : ℝ) (J : Finset ι) (S : Set (Table ι)) (d : Depth ι) :=
  {x ∈ S | x ∈ configs (R+4) ∧ Matches J d x}

omit [Fintype ι] in
theorem matches_closed (J : Finset ι) (d : Depth ι) :
    IsClosed {x | Matches J d x} := by
  apply closed_all
  intro j
  apply closed_imp
  apply closed_all
  intro i
  apply closed_imp
  exact (isClosed_le continuous_const (dist_cont (continuous_apply i)
    (continuous_apply j))).inter (closed_imp (isClosed_le
      (dist_cont (continuous_apply i) (continuous_apply j)) continuous_const))

theorem tile_meas {S : Set (Table ι)} (hs : MeasurableSet S) (R J d) :
    MeasurableSet (tile R J S d) := hs.inter
  ((configs_compact _).measurableSet.inter (matches_closed J d).measurableSet)

def Rated (R : ℝ) (J : Finset ι) (S : Set (Table ι)) (need : Edges ι → ℕ) (C : ℝ≥0∞) :=
  ∀ d : Depth ι, balancedDepth J d → volume (tile R J S d) *
    16^(demand need d (maxLevel d)) ≤ C

theorem Rated.mono {R : ℝ} {J : Finset ι} {S U : Set (Table ι)} {need C}
    (h : Rated R J S need C) (hs : U ⊆ S) : Rated R J U need C :=
  fun d hd => (mul_le_mul_left (measure_mono (show tile R J U d ⊆ tile R J S d from
    fun _ hu => ⟨hs hu.1,hu.2⟩)) _).trans (h d hd)

theorem BudgetOn.rated {K : Set (Table ι)} {f : α → Table ι → ℝ} {c w : α → ℝ}
    {R : ℝ} {need C} (h : BudgetOn f need (widthFactor (R+4)) K C c w) (J : Finset ι) :
    Rated R J (slice K f c w) need (C*costs w) := by
  intro d hd
  exact h d hd.causal (maxLevel d) _ (fun _ hy => hy.1.1)
    (fun _ hy => ⟨hy.1.2,fits_bands hy.2.1 hd hy.2.2⟩)

variable {n m : ℕ} {J : Finset (Fin n)} {y : Fin n} {z : Point} {R T : ℝ}
  {S : Set (Table (Fin n))} {d : Depth (Fin n)}

def localMass (z : Point) (R : ℝ) (J : Finset (Fin n)) (y : Fin n) (m : ℕ) (T : ℝ)
    (S : Set (Table (Fin n))) :=
  storm {ω | eventAtBin z R J y m T S (raw ω)}

theorem fine_cost (hs : MeasurableSet S) (hy : y ∈ J) (hd : balancedDepth J d)
    (z : Point) (R T : ℝ) (m : ℕ) :
    localMass z R J y m T (tile R J S d) ≤
      volume (tile R J S d) * (binCost J T m * 2^levelAt d (maxLevel d) y *
        16^(demand weight d (maxLevel d))) := by
  have he : (∑ j ∈ J, clockCost d (maxLevel d) j) = demand weight d (maxLevel d) := by
    rw [cost_split]
    exact Finset.sum_subset (Finset.subset_univ _) (fun _ _ hj => depth_zero_outside hd hj _)
  rw [← he]
  refine event_bound (tile_meas hs _ _ _) hy ?_ ?_
  · exact fun q h j hj => stage_rate hd h.places.2.2 rfl hj (h.core j hj) z
  · exact fun q h => last_rate hd h.places.2.2 rfl hy (h.core y hy) z le_rfl

theorem coarse_cost (hs : MeasurableSet S) (hy : y ∈ J) (hy' : ∀ i ∈ J, i ≤ y)
    (hd : balancedDepth J d) (z : Point) (R T : ℝ) (m : ℕ) :
    localMass z R J y m T (tile R J S d) ≤
      volume (tile R J S d) * (binCost J T m * 2^levelAt d (maxLevel d) y *
        16^(2*J.card*levelAt d (maxLevel d) y)) := by
  have he : (∑ _j ∈ J, 2*levelAt d (maxLevel d) y) = 2*J.card*levelAt d (maxLevel d) y := by
    rw [Finset.sum_const,smul_eq_mul]; ring
  rw [← he]
  refine event_bound (tile_meas hs _ _ _) hy ?_ ?_
  · exact fun q h j hj => last_rate hd h.places.2.2 rfl hy (h.core y hy) z (hy' j hj)
  · exact fun q h => last_rate hd h.places.2.2 rfl hy (h.core y hy) z le_rfl

end RsaFormal.ForceFront.DiskDecision
