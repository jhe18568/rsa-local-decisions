import SoftShelteringPoissonRain.Late.Counts

/-! # Unit-interval local readouts for a ground point and a ground square -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Late
open Window Midpoint

open Local SoftSheltering

namespace Frame
variable {F : Frame} {K : Set Point} {S : Scene}

variable {B D : Set Point} {z : Index} {E : ℝ} {b r : ℕ}

theorem point_unit (hB : MeasurableSet B) (x : Point) : UnitTest (atPoint B x) :=
  ⟨(point_regular hB x).1,point_bounds _ _⟩

theorem fraction_unit (hB : MeasurableSet B) (D : Set Point) : UnitTest (fraction B D) := by
  rcases measureReal_nonneg (μ := volume) (s := D) |>.eq_or_lt with h | h
  · have he : fraction B D = fun _ => 0 := by funext; simp [fraction,← h]
    rw [he]
    exact ⟨Reads.const _,fun _ => ⟨le_rfl,zero_le_one⟩⟩
  · exact ⟨(fraction_reg hB h).1,fun _ => ⟨div_nonneg measureReal_nonneg h.le,
      (div_le_one h).mpr (measureReal_mono inter_subset_left (finite_ground h))⟩⟩

theorem covered_agree (hf : F.Fits S.K) (hB : B ⊆ S.K) {Y Z : State}
    (hy : Legal S Y) (hz : Legal S Z)
    (he : ∀ p ∈ (grid S hf).patch (F.roots S z), p ∈ Y ↔ p ∈ Z)
    {x : Point} (hx : F.close z x) : x ∈ covered B Y ↔ x ∈ covered B Z := by
  constructor
  · intro h
    obtain ⟨p,hp,hc⟩ := mem_iUnion₂.mp h
    exact mem_iUnion₂.mpr ⟨p,(he p (root_cover hf hx (hy.1 _ hp)
      (image_mono hB hc))).mp hp,hc⟩
  · intro h
    obtain ⟨p,hp,hc⟩ := mem_iUnion₂.mp h
    exact mem_iUnion₂.mpr ⟨p,(he p (root_cover hf hx (hz.1 _ hp)
      (image_mono hB hc))).mpr hp,hc⟩

theorem point_root (hf : F.Fits S.K) (hB : B ⊆ S.K) {x : Point} (hx : x ∈ F.tile z) :
    Rooted S ((grid S hf).patch (F.roots S z)) (atPoint B x) := by
  intro Y Z hy hz he
  unfold atPoint indicator
  exact if_congr (covered_agree hf hB hy hz he (tile_close hf hx)) rfl rfl

theorem fraction_root (hf : F.Fits S.K) (hB : B ⊆ S.K) (ht : ∀ x ∈ D, F.close z x) :
    Rooted S ((grid S hf).patch (F.roots S z)) (fraction B D) := by
  intro Y Z hy hz he
  have hs : D ∩ covered B Y = D ∩ covered B Z := by
    ext x
    exact and_congr_right fun hx => covered_agree hf hB hy hz he (ht x hx)
  rw [fraction,fraction,hs]

def cropped (S : Scene) (hf : F.Fits S.K) (r : ℕ) (z : Index) :=
  (grid S hf).crop ((grid S hf).ball (F.roots S z) r)

/-- The algorithm uses only this cropped ordinary window's table law. -/
def estimate (S : Scene) (hf : F.Fits S.K) (E : ℝ) (r b : ℕ) (z : Index) (f : Test) :=
  approx (cropped S hf r z) (dyadic b E⁻¹ S.T) f

def v (F : Frame) (E : ℝ) := min (F.ℓ^2) E

def error (F : Frame) (E T : ℝ) (r b : ℕ) :=
  3 * F.C ((r+1:ℝ) * F.d) / (8 * (b:ℝ)^2) +
    spatial (F.C F.d) (F.C F.d - 1) r (F.v E) T

theorem estimate_bounds (S : Scene) (hf : F.Fits S.K) (E : ℝ) (r b : ℕ) (z : Index)
    {f : Test} (ht : UnitTest f) : estimate S hf E r b z f ∈ Icc 0 1 := by
  let U := cropped S hf r z
  let l := dyadic b E⁻¹ S.T
  have hz := positive_total U.window l
  have he := value_add U (nodes l) ht.regular ht.compl.regular
  simp only [add_sub_cancel] at he
  change Qf U l (fun _ => 1) = Qf U l f + Qf U l (fun Y => 1 - f Y) at he
  rw [Qf_one] at he
  exact ⟨div_nonneg (ht.Q_nn U l) hz.le,(div_le_one hz).mpr
    ((le_add_of_nonneg_right (ht.compl.Q_nn U l)).trans_eq he.symm)⟩

theorem local_bound (hf : F.Fits S.K) (hE : Ceiling S E) (r : ℕ) (hb : 0 < b)
    {f : Test} (ht : UnitTest f) (hr : Rooted S ((grid S hf).patch (F.roots S z)) f) :
    |estimate S hf E r b z f - P S f| ≤ F.error E S.T r b := by
  have hp := hE.1
  have he := (grid S hf).late_midpoint (F.roots S z) r
    (le_min (sq_nonneg _) hp.le) (grid_mass hf hE) (root_count hf z)
    (degree hf) ht hr hE (inv_pos.mpr hp) (mul_inv_cancel₀ hp.ne').le hb
  exact he.trans (add_le_add (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (crop_count hf z r)) (by norm_num))
      (by positivity)) le_rfl)

theorem point_bound (hf : F.Fits S.K) (hE : Ceiling S E) (r : ℕ) (hb : 0 < b)
    (hB : MeasurableSet B) (hk : B ⊆ S.K) (x : Point) :
    |estimate S hf E r b (F.key x) (atPoint B x) - P S (atPoint B x)| ≤
      F.error E S.T r b :=
  local_bound hf hE r hb (point_unit hB x) (point_root hf hk rfl)

theorem square_bound (hf : F.Fits S.K) (hE : Ceiling S E) (r : ℕ) (hb : 0 < b)
    (hB : MeasurableSet B) (hk : B ⊆ S.K) (D : Set Point) (z : Index) :
    |estimate S hf E r b z (fraction B (D ∩ F.tile z)) - P S (fraction B (D ∩ F.tile z))| ≤
      F.error E S.T r b :=
  local_bound hf hE r hb (fraction_unit hB _) (fraction_root hf hk fun _ hx => tile_close hf hx.2)

/-- An entire small observation square may straddle grid lines. Only
containment in a disk of the given half-diagonal is needed. -/
theorem piece_bound (hf : F.Fits S.K) (hE : Ceiling S E) (r : ℕ) (hb : 0 < b)
    (hB : MeasurableSet B) (hk : B ⊆ S.K) (y : Point)
    (hd : ∀ x ∈ D, euclid x y ≤ Real.sqrt 2 * F.ℓ / 2) :
    |estimate S hf E r b (F.key y) (fraction B D) - P S (fraction B D)| ≤ F.error E S.T r b :=
  local_bound hf hE r hb (fraction_unit hB _) (fraction_root hf hk
    fun x hx => piece_close hf (hd x hx))

end Frame
end RsaFormal.ForceFront.Late
