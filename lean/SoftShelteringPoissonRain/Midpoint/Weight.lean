import SoftShelteringPoissonRain.Midpoint.Tensor
import SoftShelteringPoissonRain.Front.Layers
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # Shape of the exact RSA density as a function of the physical clocks -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Midpoint
open Window

variable {P : Type*} [MeasurableSpace P] (W : Window P) {n : ℕ}

def poses (a : Record P) : Cloud P := ⟨a.1,fun i => (a.2 i).1⟩

theorem poses_meas : Measurable (poses (P := P)) :=
  measurable_on_layers fun k => (measurable_layer k).comp
    (Measurable.of_eval fun i => (measurable_pi_apply i).fst)

/-- Integral of the first seal capped at T. The empty set of blockers
gives T. On nonnegative arrays this is exactly the minimum including T. -/
def exposure (a : Record P) := ∫ q, W.full.block a q ∂W.μ

theorem first_seal (a : Record P) (ha : ∀ i, 0 ≤ (a.2 i).2) (q : P) (t : ℝ) :
    t ≤ W.full.block a q ↔ t ≤ W.T ∧ ∀ i, W.C.hit q (a.2 i).1 → t ≤ (a.2 i).2 := by
  simp only [Query.le_block,full, max_eq_right (ha _)]

theorem exposure_meas : Measurable (exposure W) :=
  (block_param W.full).stronglyMeasurable.integral_prod_right'.measurable

theorem exposure_nonneg (a : Record P) : 0 ≤ exposure W a :=
  integral_nonneg fun p => ((W.full.block a).bounds p).1

/-- A position-only event is tested on labelled arrays. Symmetric events
give unordered configuration events. The proof works for either class. -/
def densityAt (A : Set (Cloud P)) (a : Record P) :=
  if compatible W.C a ∧ poses a ∈ A then Real.exp (-exposure W a) else 0

theorem densityAt_meas {A : Set (Cloud P)} (hA : MeasurableSet A) :
    Measurable (densityAt W A) :=
  Measurable.ite ((compatible_meas W.C).inter (hA.preimage poses_meas))
    (exposure_meas W).neg.exp measurable_const

theorem densityAt_bounds (A : Set (Cloud P)) (a : Record P) : densityAt W A a ∈ Icc 0 1 := by
  unfold densityAt
  split
  · exact ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (exposure_nonneg W a))⟩
  · exact ⟨le_rfl,zero_le_one⟩

/-- The mass of poses conflicting with p inside the actual domain. -/
def excluded (p : P) := W.μ.real {q | W.C.hit q p}

theorem excluded_meas : Measurable (excluded W) :=
  (measurable_measure_prodMk_left (ν := W.μ) (W.C.meas.preimage measurable_swap)).ennreal_toReal

theorem excluded_bounds (p : P) : excluded W p ∈ Icc 0 (W.μ.real univ) :=
  ⟨measureReal_nonneg,measureReal_mono (subset_univ _)⟩

def changeTime (v : Row P n) (i : Fin n) (p : P) (t : ℝ) : Record P :=
  ⟨n,Function.update v i (p,t)⟩

omit [MeasurableSpace P] in
theorem change_pose (v : Row P n) (i : Fin n) (p : P) (t u : ℝ) (j : Fin n) :
    ((changeTime v i p t).2 j).1 = ((changeTime v i p u).2 j).1 := by
  by_cases h : j = i <;> simp [changeTime,h]

/-- A single time enters the minimum even when there are several other
marks at precisely the same time. -/
theorem seal_change (v : Row P n) (i : Fin n) (p q : P) {t : ℝ} (ht : 0 ≤ t) :
    W.full.block (changeTime v i p t) q =
      if W.C.hit q p then min t (W.full.block (changeTime v i p W.T) q)
      else W.full.block (changeTime v i p W.T) q := by
  have aux (u z : ℝ) (hu : 0 ≤ u) :
      z ≤ W.full.block (changeTime v i p u) q ↔
      z ≤ W.T ∧ (W.C.hit q p → z ≤ u) ∧
        ∀ j, j ≠ i → W.C.hit q (v j).1 → z ≤ max 0 (v j).2 := by
    rw [Query.le_block]
    refine and_congr_right fun _ => ⟨fun h => ⟨?_,?_⟩,fun h (j : Fin n) => ?_⟩
    · simpa [changeTime,max_eq_right hu] using h i
    · intro j hj
      simpa [changeTime,hj] using h j
    · by_cases hj : j = i
      · simpa [changeTime,hj,max_eq_right hu] using h.1
      · change W.C.hit q (Function.update v i (p,u) j).1 → z ≤ max 0 (Function.update v i (p,u) j).2
        rw [Function.update_of_ne hj]
        exact h.2 j hj
  apply eq_of_forall_le_iff
  intro z
  split <;> simp only [le_min_iff,aux t z ht,aux W.T z W.pos.le] <;> tauto

theorem exposure_concave (v : Row P n) (i : Fin n) (p : P) :
    ConcaveOn ℝ (Ici 0) (fun t => exposure W (changeTime v i p t)) := by
  let F (t : ℝ) := W.full.block (changeTime v i p t)
  have hc (q) : ConcaveOn ℝ (Ici 0) (fun t => F t q) := by
    by_cases h : W.C.hit q p
    · apply ((concaveOn_id (𝕜 := ℝ) (convex_Ici 0)).inf
        (concaveOn_const (F W.T q) (convex_Ici _))).congr
      intro t ht
      simpa only [h,↓reduceIte,Pi.inf_apply,id_eq,F] using (seal_change W v i p q ht).symm
    · apply (concaveOn_const (F W.T q) (convex_Ici _)).congr
      intro t ht
      simpa only [h,↓reduceIte,Pi.inf_apply,id_eq,F] using (seal_change W v i p q ht).symm
  refine ⟨convex_Ici _,?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul,exposure]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((F x).integrable.const_mul a) ((F y).integrable.const_mul b)]
  exact integral_mono (((F x).integrable.const_mul a).add ((F y).integrable.const_mul b))
    (F _).integrable fun q => (hc q).2 hx hy ha hb hab

theorem exposure_mono (v : Row P n) (i : Fin n) (p : P) :
    MonotoneOn (fun t => exposure W (changeTime v i p t)) (Ici 0) := by
  intro s hs t ht h
  refine integral_mono (W.full.block _).integrable (W.full.block _).integrable fun q => ?_
  rw [seal_change W v i p q hs,seal_change W v i p q ht]
  split
  · exact min_le_min_right _ h
  · exact le_rfl

/-- At the lower boundary no derivative of the minimum is taken. Only
conflicting poses can incur an extra exposure, and each incurs at most t. -/
theorem exposure_zero (v : Row P n) (i : Fin n) (p : P) {t : ℝ} (ht : 0 ≤ t) :
    exposure W (changeTime v i p t) - exposure W (changeTime v i p 0) ≤ excluded W p * t := by
  let D := {q | W.C.hit q p}
  have hd : MeasurableSet D := W.C.meas.preimage measurable_prodMk_right
  have he : excluded W p * t = ∫ q, D.indicator (fun _ => t) q ∂W.μ :=
    (integral_indicator_const t hd).symm
  rw [exposure, exposure, ← integral_sub (W.full.block _).integrable (W.full.block _).integrable, he]
  apply integral_mono ((W.full.block _).integrable.sub (W.full.block _).integrable)
    ((integrable_const t).indicator hd)
  intro q
  simp only [Pi.sub_apply,seal_change W v i p q ht,seal_change W v i p q (le_refl 0)]
  by_cases h : W.C.hit q p
  · rw [indicator_of_mem (show q ∈ D from h),ite_eq_left h,ite_eq_left h,
      min_eq_left ((W.full.block _).bounds q).1,sub_zero]
    exact min_le_left _ _
  · simp [h,D,indicator]

def layer (A : Set (Cloud P)) (v : Row P n) := densityAt W A ⟨n,v⟩

theorem layer_meas {A : Set (Cloud P)} (hA : MeasurableSet A) :
    Measurable (layer W (n := n) A) := (densityAt_meas W hA).comp (measurable_layer n)

theorem layer_bounds (A : Set (Cloud P)) (v : Row P n) :
    layer W A v ∈ Icc 0 1 := densityAt_bounds W A _

private theorem uniform_gate (A : Set (Cloud P)) (v : Row P n) (i : Fin n) (p : P) (t : ℝ) :
    layer W A (Function.update v i (p,t)) =
      if compatible W.C (changeTime v i p 0) ∧ poses (changeTime v i p 0) ∈ A then
        Real.exp (-exposure W (changeTime v i p t)) else 0 := by
  have hc : compatible W.C (changeTime v i p t) ↔ compatible W.C (changeTime v i p 0) := by
    refine forall_congr' fun j : Fin n => forall_congr' fun k : Fin n => ?_
    rw [change_pose v i p t 0 j,change_pose v i p t 0 k]
    rfl
  have hp : poses (changeTime v i p t) = poses (changeTime v i p 0) := by
    unfold poses
    exact congrArg (Sigma.mk n) (funext (change_pose v i p t 0))
  change densityAt _ _ (changeTime v i p t) = _
  simp only [densityAt,hc,hp]

theorem layer_convex (A : Set (Cloud P)) : Separate (layer W (n := n) A) := by
  intro i v p
  simp_rw [uniform_gate]
  split
  · have he := (exposure_concave W v i p).neg
    refine ⟨convex_Ici _,?_⟩
    intro s hs t ht a b ha hb hab
    exact (Real.exp_le_exp.mpr (he.2 hs ht ha hb hab)).trans
      (convexOn_exp.2 (mem_univ _) (mem_univ _) ha hb hab)
  · exact convexOn_const _ (convex_Ici _)

theorem layer_antitone (A : Set (Cloud P)) (i : Fin n) (v : Row P n) (p : P) :
    AntitoneOn (fun t => layer W A (Function.update v i (p,t))) (Ici 0) := by
  intro s hs t ht h
  simp only [uniform_gate]
  split
  · exact Real.exp_le_exp.mpr (neg_le_neg (exposure_mono W v i p hs ht h))
  · exact le_rfl

theorem supporting_line (A : Set (Cloud P)) (i : Fin n) (v : Row P n) (p : P)
    (t : ℝ) (ht : 0 < t) :
    layer W A (Function.update v i (p,0)) -
        excluded W p * layer W A (Function.update v i (p,0)) * t ≤
      layer W A (Function.update v i (p,t)) := by
  simp only [uniform_gate]
  split
  · let a := exposure W (changeTime v i p 0)
    let b := exposure W (changeTime v i p t)
    have h : b - a ≤ excluded W p * t := exposure_zero W v i p ht.le
    calc
      _ = Real.exp (-a) * (1 - excluded W p * t) := by unfold a; ring
      _ ≤ Real.exp (-a) * Real.exp (a-b) :=
        mul_le_mul_of_nonneg_left (by linarith only [h,Real.add_one_le_exp (a-b)]) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add,show -a + (a-b) = -b by ring]
  · simp

/-- The complete error estimate on a single n-label stratum, including
n = 0. No packing or prescribed maximum n occurs in this bound. -/
theorem layer_error [Inhabited P] {A : Set (Cloud P)} (hA : MeasurableSet A)
    {h : ℝ} {l : Cells} (hl : Mesh h 0 W.T l) (k : ℕ) :
    (∫ v, layer W A v ∂iidArray W.spacetime k) -
      (∫ v, layer W A v ∂iidArray (W.μ.prod (nodes l)) k) ∈
      Icc 0 (h^2/8 * ∫ v, ∑ i, cost W (excluded W) (layer W A) i v ∂iidArray W.spacetime k) :=
  tensor_error hl (excluded_meas W) (excluded_bounds W) (layer_meas W hA)
    (layer_bounds W A) (layer_convex W A) (layer_antitone W A) (supporting_line W A)

/-- Joint continuity of the actual table density in all clocks, in
particular on every time diagonal that the quadrature charges. It is not
permissible to replace the value there by an arbitrary a.e. version. -/
theorem layer_continuous (A : Set (Cloud P)) (p : Fin n → P) :
    Continuous (fun t : Fin n → ℝ => layer W A (fun i => (p i,t i))) := by
  let a (t : Fin n → ℝ) : Record P := ⟨n,fun i => (p i,t i)⟩
  let f (t : Fin n → ℝ) := W.full.block (a t)
  have step (q : P) (t u : Fin n → ℝ) : f t q - dist t u ≤ f u q := by
    have ht := (W.full.le_block (a t) q _).mp le_rfl
    apply (W.full.le_block (a u) q _).mpr
    refine ⟨(sub_le_self _ dist_nonneg).trans ht.1,fun i hi => ?_⟩
    have hi' : f t q ≤ max 0 (t i) := ht.2 i hi
    have hm : |max 0 (t i) - max 0 (u i)| ≤ dist t u := by
      rw [max_comm 0 (t i),max_comm 0 (u i)]
      exact (abs_max_sub_max_le_abs _ _ _).trans ((Real.dist_eq _ _).symm.trans_le
        (dist_le_pi_dist t u i))
    change f t q - dist t u ≤ max 0 (u i)
    linarith only [hi',(abs_le.mp hm).2]
  have hc (q) : LipschitzWith 1 (fun t => f t q) := by
    apply LipschitzWith.of_dist_le_mul
    intro t u
    rw [Real.dist_eq,NNReal.coe_one,one_mul]
    have h' := step q u t
    rw [dist_comm u t] at h'
    exact abs_le.mpr ⟨by linarith only [h'],by linarith only [step q t u]⟩
  have he : Continuous (fun t => exposure W (a t)) :=
    continuous_of_dominated (F := fun t q => f t q)
      (fun t => (f t).meas.aestronglyMeasurable)
      (fun t => Filter.Eventually.of_forall fun q =>
        (Real.norm_of_nonneg ((f t).bounds q).1).trans_le ((f t).bounds q).2)
      (integrable_const W.T) (Filter.Eventually.of_forall fun q => (hc q).continuous)
  change Continuous (fun t => if compatible W.C (a 0) ∧ poses (a 0) ∈ A then
    Real.exp (-exposure W (a t)) else 0)
  split
  · exact Real.continuous_exp.comp he.neg
  · exact continuous_const

end RsaFormal.ForceFront.Midpoint
