import SoftShelteringPoissonRain.Saturation.Pattern

/-! # Exact projection of a finite future slab onto poses -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Saturation
open Local Midpoint Window Late

namespace Zone
variable {S : Scene} (Z : Zone S) {Y U : State} {n : ℕ}

variable {Ω : Set Pose} {t u : ℝ} {A : Set (Fin n → Pose)} {Q : Sky → Prop}

def slabSet (t u : ℝ) := Z.W ×ˢ Ioo t (t+u)

def slabLaw (t u : ℝ) := ambient.restrict (Z.slabSet t u)

theorem slabSet_meas (t u : ℝ) : MeasurableSet (Z.slabSet t u) :=
  Z.W_meas.prod measurableSet_Ioo

instance slabLaw_finite (t u : ℝ) : IsFiniteMeasure (Z.slabLaw t u) :=
  slab_finite (S.bounded.subset Z.W_sub) _ _

theorem slab_eq (t u : ℝ) :
    Z.slabLaw t u = (S.window.μ.restrict Z.W).prod (volume.restrict (Ioo t (t+u))) := by
  have h : S.window.μ.restrict Z.W = SoftSheltering.poseMeasure.restrict Z.W :=
    Measure.restrict_restrict_of_subset Z.W_sub
  rw [h,Measure.prod_restrict]
  rfl

theorem slab_projection (t u : ℝ) (ha : MeasurableSet A)
    (hs : ∀ x ∈ A, ∀ i, x i ∈ Z.W) :
    iidArray (Z.slabLaw t u) n {x | (fun i => (x i).1) ∈ A} =
      iidArray S.window.μ n A * (ENNReal.ofReal u)^n := by
  let ξ := S.window.μ.restrict Z.W
  let ν := volume.restrict (Ioo t (t+u))
  have he := measurePreserving_arrowProdEquivProdArrow Pose ℝ (Fin n) (fun _ => ξ) (fun _ => ν)
  have hf : {x : Row Pose n | (fun i => (x i).1) ∈ A} =
      (MeasurableEquiv.arrowProdEquivProdArrow Pose ℝ (Fin n)) ⁻¹' (A ×ˢ univ) := by
    ext x
    exact ⟨fun h => ⟨h,trivial⟩,fun h => h.1⟩
  have hp : iidArray ξ n A = iidArray S.window.μ n A := by
    have eq : iidArray ξ n = (iidArray S.window.μ n).restrict (univ.pi fun _ => Z.W) :=
      (Measure.restrict_pi_pi _ _).symm
    rw [eq,Measure.restrict_apply ha,inter_eq_self_of_subset_left]
    exact fun x hx i _ => hs _ hx i
  have hu : ν univ = ENNReal.ofReal u := by
    rw [show ν = volume.restrict (Ioo t (t+u)) from rfl,Measure.restrict_apply_univ,
      Real.volume_Ioo,add_sub_cancel_left]
  rw [slab_eq,hf]
  refine (he.measure_preimage (ha.prod MeasurableSet.univ).nullMeasurableSet).trans ?_
  rw [Measure.prod_prod,Measure.pi_univ (fun _ : Fin n => ν)]
  simp only [hu,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact congrArg (· * _) hp

theorem slab_transfer (he : Z.Encloses Ω) (ht : 0 ≤ t) (u : ℝ)
    (hq : MeasurableSet {ω | Q (raw ω)}) :
    fresh Ω t {y | Q (raw y ∩ Z.slabSet t u)} =
      process (Z.slabLaw t u) {a | Q (pts a)} := by
  have hh : ((intensity Ω).restrict (earlier t)ᶜ).restrict (Z.slabSet t u) = Z.slabLaw t u :=
    slab (Z.W_sub.trans he.1) ht _
  have : IsFiniteMeasure (((intensity Ω).restrict (earlier t)ᶜ).restrict (Z.slabSet t u)) :=
    hh.symm ▸ Z.slabLaw_finite t u
  have h := window_law ((intensity Ω).restrict (earlier t)ᶜ) (Z.slabSet_meas t u) hq
  simpa only [preimage_ofPred_eq,raw_cut,raw_tag,hh] using h

/-- Exactly n proposals inside the protected slab, with a prescribed
set of pose tuples. There is no constraint on rain outside the slab. -/
theorem force_slab (he : Z.Encloses Ω) (ht : 0 ≤ t)
    (ha : MeasurableSet A) (hs : ∀ x ∈ A, ∀ i, x i ∈ Z.W)
    (hp : 0 < iidArray S.window.μ n A) (hq : MeasurableSet {ω | Q (raw ω)})
    (hw : ∀ x : Row Pose n, (fun i => (x i).1) ∈ A → Q (range x)) :
    0 < fresh Ω t {y | Q (raw y ∩ Z.slabSet t 1)} := by
  rw [Z.slab_transfer he ht _ hq,process_eq,Measure.smul_apply,smul_eq_mul]
  refine ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' ?_
  rw [tables,Measure.sum_apply _ (on_row hq)]
  apply ne_of_gt
  refine lt_of_lt_of_le ?_ (ENNReal.le_tsum n)
  rw [Measure.smul_apply,Measure.map_apply (measurable_layer n) (on_row hq),smul_eq_mul]
  refine ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' (ne_of_gt ?_)
  have hpos : 0 < iidArray (Z.slabLaw t 1) n {x | (fun i => (x i).1) ∈ A} := by
    rw [Z.slab_projection _ _ ha hs]
    simpa using hp
  exact hpos.trans_le (measure_mono (fun x h => hw x h))

end Zone
end RsaFormal.ForceFront.Saturation
