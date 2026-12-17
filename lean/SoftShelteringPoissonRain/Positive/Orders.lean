import SoftShelteringPoissonRain.Positive.Spacing

/-! # Partitioning every finite tensor by its actual chronological permutation -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

namespace Clocks
abbrev Order (m : ℕ) := Equiv.Perm (Fin m)

variable {m : ℕ}

theorem inj_ae (m : ℕ) : ∀ᵐ x ∂iidArray times m, Function.Injective x := by
  cases m with
  | zero => exact Eventually.of_forall fun _ => Function.injective_of_subsingleton _
  | succ m =>
    have h (i j : Fin (m+1)) : ∀ᵐ x ∂iidArray times (m+1), x i = x j → i = j := by
      by_cases he : j = i
      · exact Eventually.of_forall fun _ _ => he.symm
      obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq he
      have hm : MeasurableSet {z : ℝ × Vec m | z.1 ≠ z.2 k} :=
        (measurableSet_eq_fun (g := fun z : ℝ × Vec m => z.2 k) measurable_fst
          ((measurable_pi_apply k).comp measurable_snd)).compl
      have ha : ∀ᵐ z ∂times.prod (iidArray times m), z.1 ≠ z.2 k := by
        rw [Measure.ae_prod_iff_ae_ae hm]
        refine Eventually.of_forall fun s => ?_
        rw [ae_iff]
        simpa only [Ne,not_not,eq_comm,preimage,Function.eval,mem_singleton_iff] using
          Measure.pi_eval_preimage_null (fun _ : Fin m => times) (i := k)
            (measure_singleton (μ := times) s)
      filter_upwards [(measurePreserving_piFinSuccAbove (fun _ => times) i).quasiMeasurePreserving.ae ha]
        with x hx
      exact fun h => (hx h).elim
    filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (h i)] with x hx
    exact fun _ _ => hx _ _

def simplex (σ : Order m) := {x : Vec m | StrictMono (x ∘ σ)}

theorem simplex_meas (σ : Order m) : MeasurableSet (simplex σ) := by
  have he (x : Vec m) : x ∈ simplex σ ↔ ∀ i j, i < j → x (σ i) < x (σ j) :=
    ⟨fun h _ _ e => h e,fun h _ _ => h _ _⟩
  rw [show simplex σ = {x : Vec m | ∀ i j, i < j → x (σ i) < x (σ j)} from Set.ext he]
  exact (Measurable.forall fun i => Measurable.forall fun j =>
    measurable_const.imp (measurableSet_lt (measurable_pi_apply (σ i)) (measurable_pi_apply (σ j))).mem).setOf

theorem sorted_time {x : Vec m} (hx : Function.Injective x) : ∃! σ, x ∈ simplex σ := by
  let F := finite_range x
  have hk : F.toFinset.card = m := by
    rw [← ncard_eq_toFinset_card _ F,ncard_range_of_injective hx,Nat.card_fin]
  let e := F.toFinset.orderEmbOfFin hk
  have hi (i) : ∃ j, x j = e i := F.mem_toFinset.mp (Finset.orderEmbOfFin_mem _ hk i)
  choose f hf using hi
  have hfi : Function.Injective f := fun i j h => e.injective
    ((hf i).symm.trans ((congrArg x h).trans (hf j)))
  let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfi)
  refine ⟨σ,?_,?_⟩
  · change StrictMono (x ∘ f)
    rw [show x ∘ f = e from funext hf]
    exact e.strictMono
  · intro τ hτ
    have he := Finset.orderEmbOfFin_unique hk (f := x ∘ τ)
      (fun i => F.mem_toFinset.mpr ⟨_,rfl⟩) hτ
    exact Equiv.Perm.ext fun i => hx ((congrFun he i).trans (hf i).symm)

theorem partition_times {f : Vec m → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂iidArray times m) =
      ∑ σ : Order m, ∫⁻ x in simplex σ, f x ∂iidArray times m := by
  simp_rw [← lintegral_indicator (simplex_meas _)]
  rw [← lintegral_finsetSum _ (fun i _ => hf.indicator (simplex_meas i))]
  apply lintegral_congr_ae
  filter_upwards [inj_ae m] with x hx
  obtain ⟨σ,hs,hu⟩ := sorted_time hx
  rw [Finset.sum_eq_single_of_mem σ (Finset.mem_univ _)
    (fun τ _ hn => indicator_of_notMem (fun h => hn (hu τ h)) f),indicator_of_mem hs]

theorem reindex (σ : Order m) :
    MeasurePreserving (fun u : Vec m => u ∘ σ.symm) (iidArray times m) (iidArray times m) := by
  have h := measurePreserving_piCongrLeft (fun _ => times) σ
  have he : (MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ) = (fun u : Vec m => u ∘ σ.symm) := by
    funext u i
    simp [MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply]
  rw [he] at h
  exact h

theorem unit_order (m) :
    MeasurePreserving (clock (m := m)) (iidArray times m)
      ((iidArray times m).restrict (simplex (Equiv.refl _))) := by
  let A : Set (Vec m) := univ.pi fun _ => Ioi 0
  have he : iidArray times m = (iidArray volume m).restrict A := (Measure.restrict_pi_pi _ _).symm
  have he' : clock ⁻¹' (simplex (Equiv.refl _) ∩ A) = A := by
    have hh (x : Vec m) : x ∈ A ↔ positive x := by simp [A,positive]
    ext x
    rw [mem_preimage,mem_inter_iff,hh,hh,positive_iff_clock x,and_comm]
    rfl
  have hm := (clock_preserves m).restrict_preimage ((simplex_meas (Equiv.refl _)).inter
    (show MeasurableSet A from MeasurableSet.univ_pi fun _ => measurableSet_Ioi))
  rw [he'] at hm
  rw [he,Measure.restrict_restrict (simplex_meas _)]
  exact hm

theorem order_preserving (σ : Order m) :
    MeasurePreserving (fun u => clock u ∘ σ.symm) (iidArray times m)
      ((iidArray times m).restrict (simplex σ)) := by
  have h := (reindex σ).restrict_preimage (simplex_meas σ)
  have he : (fun u : Vec m => u ∘ σ.symm) ⁻¹' simplex σ = simplex (Equiv.refl _) := by
    ext; simp [simplex,Function.comp_def]
  rw [he] at h
  exact h.comp (unit_order m)

end Clocks

end RsaFormal.ForceFront.Positive
