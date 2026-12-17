import SoftShelteringPoissonRain.Late.Disagreement

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Late
open Window Midpoint

open Local Targets

/-- D−1 is truncated at zero. The extra D makes every D=0 bound zero. -/
def spatial (J D r : ℕ) (v T : ℝ) :=
  min 1 (((J * D * (D-1)^r : ℕ) : ℝ) * ((2 * H v T)^(r+2) / ((r+2).factorial : ℝ)))

namespace Tiling
variable {S : Scene} {ι : Type} (G : Tiling S ι)
variable {R A : Finset ι} {r J D : ℕ} {v : ℝ}

/-- Disagreement on at least one original input label, in the roots. -/
def disagreement (R A : Finset ι) : Set Rain :=
  {a | ∃ l, differs S (G.patch A) a l ∧ (a.2 l).1 ∈ G.patch R}

theorem disagreement_meas (R A : Finset ι) : MeasurableSet (G.disagreement R A) := by
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro n
  change MeasurableSet {x : Row Pose n |
    ∃ l, differs S (G.patch A) ⟨n,x⟩ l ∧ (x l).1 ∈ G.patch R}
  simp only [differs_iff]
  exact (Measurable.exists fun l =>
    (((takes_meas (S := S) (G.patch_meas A) l false).mem.iff
      (takes_meas (S := S) (G.patch_meas A) l true).mem).not.and
      ((G.patch_meas R).mem.comp (measurable_pi_apply l).fst))).setOf

variable [Fintype ι]

def monitors (A : Finset ι) (x : ↥(G.paths R (r+1))) (s : Fin (r+2) → Bool) :
    Targets S (Fin (r+2)) where
  cell k := G.cell (x.val k)
  side k := side (G.patch A) (s k)
  borel _ := G.borel _
  side_meas k := by unfold side; split; exact G.patch_meas A; exact MeasurableSet.univ
  separate := fun h h' => (G.path_iff.mp x.property).2.2 (G.separate h h')
  clique _ := G.clique _

theorem discrepancy_path (hA : G.ball R r ⊆ A) :
    G.disagreement R A ≤ᵐ[law S]
    ⋃ x : ↥(G.paths R (r+1)), ⋃ s, (G.monitors A x s).ordered S.T := by
  filter_upwards [S.distinct_arrivals,S.raw_support] with a ht hs
  rintro ⟨l,hl,hp⟩
  obtain ⟨i,hi,hc⟩ := mem_iUnion₂.mp hp
  obtain ⟨j,hj⟩ := G.first_exists hl hc
  have he : G.patch (G.ball R r) ⊆ G.patch A :=
    iUnion₂_subset fun k hk => subset_iUnion₂_of_subset k (hA hk) Subset.rfl
  obtain ⟨x,y,hx,_,hw,hf,ha⟩ := G.trace (d := 0) (n := r+1) hs he hi hj (by omega)
  let p : ↥(G.paths R (r+1)) :=
    ⟨x,G.path_iff.mpr ⟨hx.symm ▸ hi,hw,G.trace_injective hf ha⟩⟩
  choose s hb _ using fun k => (hf k).1
  let L := G.monitors A p s
  have hm (k) : L.mark k a (y k) := ⟨hb k,(hf k).2.1⟩
  have hstamp : L.stamp S.T a = fun k => (a.2 (y k)).2 :=
    funext fun k => L.stamp_of_mark ht (hm k) (hs _).2.2
  exact mem_iUnion.mpr ⟨p,mem_iUnion.mpr ⟨s,⟨show L.stamp S.T a ∈ decreasing (r+2) by
    rw [hstamp]; exact ha, fun k => ⟨y k,hm k,(hs _).2.2⟩⟩⟩⟩

theorem path_union (A : Finset ι) (x : ↥(G.paths R (r+1))) (hv : 0 ≤ v)
    (hc : ∀ i, S.window.μ.real (G.cell i) ≤ v) :
    (law S).real (⋃ s, (G.monitors A x s).ordered S.T) ≤
      (2 * H v S.T)^(r+2) / ((r+2).factorial : ℝ) := by
  refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum
    (fun s _ => (G.monitors A x s).ordered_bound hv (fun _ => hc _) S.pos.le le_rfl)).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_pow,mul_div_assoc]

/-- Shared-input error on a union of whole cells. The retained set may
contain more cells than the closed ball. The flag in each cell is free. -/
theorem propagation (hA : G.ball R r ⊆ A) (hv : 0 ≤ v)
    (hc : ∀ i, S.window.μ.real (G.cell i) ≤ v) (hJ : R.card ≤ J)
    (hd : ∀ i, (G.neighbors i).card ≤ D) :
    (law S).real (G.disagreement R A) ≤ spatial J D r v S.T := by
  refine le_min measureReal_le_one ?_
  have he := ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono_ae (G.discrepancy_path hA))
  refine he.trans ((measureReal_iUnion_fintype_le _).trans
    ((Finset.sum_le_sum (fun x _ => G.path_union A x hv hc)).trans ?_))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right
  · exact Nat.cast_le.mpr ((G.paths_card R hd r).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hJ)))
  · have hh := H_nn hv S.pos.le
    positivity

end Tiling
end RsaFormal.ForceFront.Late
