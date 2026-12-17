import SoftShelteringPoissonRain.Late.Coverage

/-! # Area averaging of separate local computations -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Late
open Window Midpoint

open Local SoftSheltering

namespace Frame
variable {F : Frame} {K : Set Point} {S : Scene}

variable {B D : Set Point} {E : ℝ} {b : ℕ}

theorem tile_sum (h : 0 < F.ℓ) (hD : MeasurableSet D) (hd : volume D ≠ ∞) :
    HasSum (fun i => volume.real (D ∩ F.tile i)) (volume.real D) := by
  have hu : ⋃ i, D ∩ F.tile i = D := by
    ext x
    exact ⟨fun hx => (mem_iUnion.mp hx).elim fun _ hi => hi.1,
      fun hx => mem_iUnion.mpr ⟨F.key x,hx,rfl⟩⟩
  have ha : Pairwise (Function.onFun Disjoint (fun i => D ∩ F.tile i)) := by
    intro i j hn
    exact Set.disjoint_left.mpr fun _ hi hj => hn (Eq.trans (Eq.symm hi.2) hj.2)
  have he := measure_iUnion (μ := volume) ha (fun i => hD.inter (tile_borel h i))
  rw [hu] at he
  have hs := ENNReal.hasSum_toReal (he.symm ▸ hd :
    ∑' i, volume (D ∩ F.tile i) ≠ ∞)
  rw [← ENNReal.tsum_toReal_eq (fun _ => measure_ne_top_of_subset inter_subset_left hd),← he] at hs
  exact hs

def weight (F : Frame) (D : Set Point) (i : Index) :=
  volume.real (D ∩ F.tile i) / volume.real D

theorem weight_nn (F : Frame) (D : Set Point) (i : Index) : 0 ≤ F.weight D i :=
  div_nonneg measureReal_nonneg measureReal_nonneg

theorem weight_sum (h : 0 < F.ℓ) (hD : MeasurableSet D) (hd : 0 < volume.real D) :
    HasSum (F.weight D) 1 := by
  have he := (tile_sum h hD (finite_ground hd)).div_const (volume.real D)
  rwa [div_self hd.ne'] at he

theorem fraction_sum_tiles (h : 0 < F.ℓ) (hB : MeasurableSet B)
    (hD : MeasurableSet D) (hd : 0 < volume.real D) (Y : State) :
    HasSum (fun i => F.weight D i * fraction B (D ∩ F.tile i) Y) (fraction B D Y) := by
  have he := (tile_sum h (hD.inter (covered_meas hB Y))
    (measure_ne_top_of_subset inter_subset_left (finite_ground hd))).div_const (volume.real D)
  apply he.congr_fun
  intro i
  have e : D ∩ covered B Y ∩ F.tile i = D ∩ F.tile i ∩ covered B Y := by
    rw [inter_assoc,inter_comm (covered _ _),← inter_assoc]
  rw [e,weight,fraction]
  by_cases hi : volume.real (D ∩ F.tile i) = 0
  · have hx : volume.real (D ∩ F.tile i ∩ covered B Y) = 0 :=
      le_antisymm ((measureReal_mono inter_subset_left
        (measure_ne_top_of_subset inter_subset_left (finite_ground hd))).trans_eq hi)
        measureReal_nonneg
    simp [hi,hx]
  · field_simp

theorem expected_tiles (S : Scene) (h : 0 < F.ℓ) (hB : MeasurableSet B)
    (hD : MeasurableSet D) (hd : 0 < volume.real D) :
    HasSum (fun i => F.weight D i * P S (fraction B (D ∩ F.tile i))) (P S (fraction B D)) := by
  let f (i : Index) (a : Rain) := F.weight D i * fraction B (D ∩ F.tile i) (out (S.rsa a))
  have hw := weight_sum h hD hd
  have hm (i) : Measurable (f i) := measurable_const.mul (P_meas S (fraction_unit hB _).1)
  have hb (i) (a) : ‖f i a‖ ≤ F.weight D i := by
    have he := (fraction_unit hB (D ∩ F.tile i)).2 (out (S.rsa a))
    rw [Real.norm_of_nonneg (show 0 ≤ f i a from mul_nonneg (F.weight_nn _ _) he.1)]
    exact mul_le_of_le_one_right (F.weight_nn _ _) he.2
  have he := hasSum_integral_of_dominated_convergence (μ := Targets.law S)
    (F := f) (f := fun a => fraction B D (out (S.rsa a))) (fun i _ => F.weight D i)
    (fun i => (hm i).aestronglyMeasurable) (fun i => Filter.Eventually.of_forall (hb i))
    (Filter.Eventually.of_forall fun _ => hw.summable) (integrable_const _)
    (Filter.Eventually.of_forall fun _ => fraction_sum_tiles h hB hD hd _)
  simpa only [f,integral_const_mul,P] using he

/-- Each tile has its own cut and its own normalisation. Empty pieces
have weight zero. For a bounded D only finitely many pieces have area. -/
def average (S : Scene) (hf : F.Fits S.K) (E : ℝ) (r b : ℕ) (B D : Set Point) :=
  ∑' i, F.weight D i * estimate S hf E r b i (fraction B (D ∩ F.tile i))

theorem average_bound (hf : F.Fits S.K) (hE : Ceiling S E) (r : ℕ) (hb : 0 < b)
    (hB : MeasurableSet B) (hk : B ⊆ S.K) (hD : MeasurableSet D) (hd : 0 < volume.real D) :
    |average S hf E r b B D - P S (fraction B D)| ≤ F.error E S.T r b := by
  let g (i : Index) := estimate S hf E r b i (fraction B (D ∩ F.tile i))
  have hbnd (i) : g i ∈ Icc 0 1 := estimate_bounds _ _ _ _ _ _ (fraction_unit hB _)
  have hw := weight_sum hf.step hD hd
  have hs : HasSum (fun i => F.weight D i * g i) (average S hf E r b B D) :=
    (Summable.of_nonneg_of_le (fun i => mul_nonneg (F.weight_nn _ _) (hbnd i).1)
      (fun i => mul_le_of_le_one_right (F.weight_nn _ _) (hbnd i).2) hw.summable).hasSum
  have he := hs.sub (expected_tiles S hf.step hB hD hd)
  have hh := hw.mul_right (F.error E S.T r b)
  rw [one_mul] at hh
  have hl (i : Index) :
      |F.weight D i * g i - F.weight D i * P S (fraction B (D ∩ F.tile i))| ≤
      F.weight D i * F.error E S.T r b := by
    rw [← mul_sub,abs_mul,abs_of_nonneg (F.weight_nn D i)]
    exact mul_le_mul_of_nonneg_left (square_bound hf hE r hb hB hk D i) (F.weight_nn _ _)
  exact abs_le.mpr ⟨hasSum_le (fun i => (abs_le.mp (hl i)).1) hh.neg he,
    hasSum_le (fun i => (abs_le.mp (hl i)).2) he hh⟩

/-- A finite superset of all ground tiles that any legal pose could touch. -/
def ground (F : Frame) (S : Scene) :=
  (F.indices S).biUnion (fun i => box i ⌈F.d/F.ℓ⌉₊)

theorem ground_mem (hf : F.Fits S.K) {x : Point} {z : Index} (hx : x ∈ F.tile z)
    {p : Pose} (hp : p ∈ S.F) (hc : x ∈ (poseMotion p).apply '' S.K) : z ∈ F.ground S := by
  have he := root_cover hf (tile_close hf hx) hp hc
  obtain ⟨i,hi,_⟩ := mem_iUnion₂.mp he
  have hh := (Finset.mem_filter.mp hi).2
  exact Finset.mem_biUnion.mpr ⟨i.val,i.property,
    box_mem hf.step ((euclid_sym (F.mid z) _).trans_le hh)⟩

/-- Even if the observation set is unbounded, boundedness of the pose
domain and compactness of the material make the computational sum finite. -/
theorem average_finite (hf : F.Fits S.K) (hk : B ⊆ S.K) (D : Set Point) (E : ℝ) (r b : ℕ) :
    average S hf E r b B D =
      ∑ i ∈ F.ground S, F.weight D i * estimate S hf E r b i (fraction B (D ∩ F.tile i)) := by
  apply tsum_eq_sum
  intro i hi
  let U := cropped S hf r i
  have hs : U.F ⊆ S.F := (grid S hf).patch_sub _
  have he (Y : State) (hy : Legal U Y) : fraction B (D ∩ F.tile i) Y = 0 := by
    have hem : (D ∩ F.tile i) ∩ covered B Y = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro x ⟨⟨_,hx⟩,hc⟩
      obtain ⟨p,hp,h⟩ := mem_iUnion₂.mp hc
      exact hi (ground_mem hf hx (hs (hy.1 _ hp)) (image_mono hk h))
    simp [fraction,hem]
  have hq := Qf_congr (S := U) (g := fun _ => 0) (dyadic b E⁻¹ S.T) he
  unfold estimate approx
  rw [hq]
  simp [Qf,value]

end Frame
end RsaFormal.ForceFront.Late
