import SoftShelteringPoissonRain.Local.Transport

/-! # How many ordered conflict pairs disappear under one or two insertions? -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Local
open Window

variable {S : Scene}

variable {E : ℝ}

theorem split_free (S : Scene) (Y : State) (x : Pose) {f : Pose → ℝ}
    (hi : IntegrableOn f (free S Y) S.window.μ) :
    (∫ p in free S Y, f p ∂S.window.μ) =
    (∫ p in free S (insert x Y), f p ∂S.window.μ) +
    (∫ p in removed S Y x, f p ∂S.window.μ) := by
  have hd : Disjoint (free S (insert x Y)) (removed S Y x) := by
    rw [free_add]
    exact disjoint_left.mpr fun _ hx hy => hx.2 hy.2
  rw [← setIntegral_union hd (removed_meas S Y x) (hi.mono_set (free_subset S Y x))
    (hi.mono_set inter_subset_left),free_add,removed,sdiff_union_inter]

theorem set_upper {D : Set Pose} {g : Pose → ℝ} (hm : MeasurableSet D)
    (hi : IntegrableOn g D S.window.μ) {C : ℝ} (hb : ∀ p ∈ D, g p ≤ C) :
    (∫ p in D, g p ∂S.window.μ) ≤ S.window.μ.real D * C := by
  have h := setIntegral_mono_on hi (integrable_const C) hm hb
  rwa [setIntegral_const,smul_eq_mul] at h

def pairs (S : Scene) (Y : State) :=
  ∫ p in free S Y, degree S Y p ∂S.window.μ

def loss (S : Scene) (Y : State) (x : Pose) := pairs S Y - pairs S (insert x Y)

def joint (S : Scene) (Y : State) (x p : Pose) :=
  loss S Y p - loss S (insert x Y) p

theorem pairs_reads (S : Scene) : Reads (pairs S) := by
  have hm := (degree_joint S).indicator (free_joint S)
  have he (a : CloudP) : pairs S (cfg a) =
      ∫ p, {z : CloudP × Pose | z.2 ∈ free S (cfg z.1)}.indicator
        (fun z => degree S (cfg z.1) z.2) (a,p) ∂S.window.μ :=
    (integral_indicator (free_meas S (cfg a))).symm
  unfold Reads
  simp_rw [he]
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem pairs_bdd (S : Scene) : Bdd (pairs S) (total S ^ 2) := by
  intro Y
  refine (int_set_bound (free_meas S Y) (fun p _ =>
    (abs_of_nonneg (degree_nn S Y p)).trans_le (degree_total S Y p))).trans ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left (vol_bounds S Y).2 (total_nn S)

theorem loss_meas (S : Scene) (Y : State) : Measurable (loss S Y) :=
  measurable_const.sub ((pairs_reads S).insert_at Y)

theorem joint_meas (S : Scene) (Y : State) (x : Pose) : Measurable (joint S Y x) :=
  (loss_meas S Y).sub (loss_meas S (insert x Y))

/-- Count lost pairs by their first endpoint in the removed region,
then their second endpoint when the first endpoint was kept. -/
theorem loss_formula (S : Scene) (Y : State) (x : Pose) :
    loss S Y x = ∫ q in removed S Y x,
      degree S Y q + degree S (insert x Y) q ∂S.window.μ := by
  have hi := (degree_env S Y).integrable S
  have hj := (degree_env S (insert x Y)).integrable S
  have he : (∫ p in free S (insert x Y), common S Y x p ∂S.window.μ) =
      ∫ q in removed S Y x, degree S (insert x Y) q ∂S.window.μ := by
    simpa only [common,degree,removed,setIntegral_const,smul_eq_mul,mul_one] using
      double_hit S (A := free S (insert x Y)) (B := removed S Y x) (Envelope.const zero_le_one)
  simp_rw [common_eq] at he
  rw [integral_sub hi.integrableOn hj.integrableOn] at he
  rw [loss,pairs,pairs,split_free S Y x hi.integrableOn,
    integral_add hi.integrableOn hj.integrableOn]
  linarith only [he]

theorem loss_bounds (hE : Ceiling S E) (Y : State) {x : Pose} (hx : x ∈ S.F) :
    loss S Y x ∈ Icc 0 (2*E^2) := by
  rw [loss_formula]
  refine ⟨integral_nonneg fun p => add_nonneg (degree_nn S _ _) (degree_nn S _ _),?_⟩
  have hi := ((degree_env S Y).add (degree_env S (insert x Y))).integrable S
  apply le_trans (set_upper (removed_meas S Y x) hi.integrableOn
    (fun q hq => add_le_add (degree_le S hE Y hq.1.1) (degree_le S hE (insert x Y) hq.1.1)))
  exact (mul_le_mul_of_nonneg_right (degree_le S hE Y hx)
    (add_nonneg hE.1.le hE.1.le)).trans_eq (by ring)

theorem common_decrease (S : Scene) (Y : State) (x p q) :
    common S (insert p Y) x q ≤ common S Y x q := by
  exact measureReal_mono (fun _ h => ⟨⟨free_subset S Y p h.1.1,h.1.2⟩,h.2⟩)

/-- The two removed sets may overlap. The first term pays for q hit by
both. The second term pays for the other endpoint of a lost pair. -/
theorem joint_point (hE : Ceiling S E) (Y : State) (x p : Pose) :
    joint S Y x p ∈ Icc 0 (common S Y x p * (E+E) + 2 * transport S (common S Y x) p) := by
  let X := insert x Y
  let A := removed S Y p
  let A' := removed S X p
  let H := A ∩ ban S x
  let d := fun q => degree S Y q + degree S (insert p Y) q
  let d' := fun q => degree S X q + degree S (insert p X) q
  have hm : MeasurableSet H := (removed_meas S _ _).inter (ban_meas S _)
  have hi : Envelope d := (degree_env S _).add (degree_env S _)
  have hj : Envelope d' := (degree_env S _).add (degree_env S _)
  have hh : A' = A \ H := by
    unfold A' X A H
    rw [removed,free_add]
    ext q
    simp [A,removed]
    tauto
  have hvol : S.window.μ.real H = common S Y x p := common_sym S Y p x
  have ed (q) : d q - d' q = common S Y x q + common S (insert p Y) x q := by
    unfold d d' X
    rw [common_eq,common_eq,Finset.insert_comm p x]
    ring
  have l : joint S Y x p =
      (∫ q in H, d q ∂S.window.μ) + (∫ q in A', d q - d' q ∂S.window.μ) := by
    rw [joint,loss_formula,loss_formula]
    change (∫ q in A, d q ∂S.window.μ) - (∫ q in A', d' q ∂S.window.μ) = _
    rw [integral_sub (hi.integrable S).integrableOn (hj.integrable S).integrableOn,
      hh, setIntegral_sdiff hm (hi.integrable S).integrableOn inter_subset_left]
    ring
  rw [l]
  refine ⟨add_nonneg (integral_nonneg hi.nonneg) (integral_nonneg fun q => ?_),
    add_le_add ?_ ?_⟩
  · rw [ed]; exact add_nonneg measureReal_nonneg measureReal_nonneg
  · rw [← hvol]
    exact set_upper hm (hi.integrable S).integrableOn (fun q hq =>
      add_le_add (degree_le S hE _ hq.1.1.1) (degree_le S hE _ hq.1.1.1))
  · have hk := common_env S Y x
    have he : (∫ q in A', d q - d' q ∂S.window.μ) ≤
        ∫ q in A', 2 * common S Y x q ∂S.window.μ := by
      refine setIntegral_mono_on (f := fun q => d q - d' q)
        (((hi.integrable S).sub (hj.integrable S)).integrableOn)
        (((hk.integrable S).const_mul _).integrableOn) (removed_meas S X p) ?_
      intro q _
      rw [ed,two_mul]
      exact add_le_add le_rfl (common_decrease S Y x p q)
    rw [integral_const_mul] at he
    exact he.trans (mul_le_mul_of_nonneg_left
      (hk.restrict_le S (A := ban S p) inter_subset_right) (by norm_num))

theorem joint_int (S : Scene) (Y : State) (x : Pose) :
    Integrable (joint S Y x) S.window.μ := by
  have h (U) (p) : |loss S U p| ≤ 2 * total S ^ 2 := by
    rw [loss]
    exact (abs_sub _ _).trans ((add_le_add (pairs_bdd S _) (pairs_bdd S _)).trans_eq (two_mul _).symm)
  exact int_abs (joint_meas S Y x) (C := 2*total S^2+2*total S^2)
    fun _ => (abs_sub _ _).trans (add_le_add (h _ _) (h _ _))

theorem joint_mass (hE : Ceiling S E) (Y : State) {x : Pose} (hx : x ∈ S.F) (D : Set Pose) :
    (∫ p in D, joint S Y x p ∂S.window.μ) ≤ 4 * E^3 := by
  have hc := common_env S Y x
  have ht := transport_env S hc
  have hi := (hc.integrable S).mul_const (E+E)
  have hj := (ht.integrable S).const_mul 2
  have hpos : 0 ≤ᵐ[S.window.μ] joint S Y x :=
    Filter.Eventually.of_forall fun p => (joint_point hE Y x p).1
  refine (setIntegral_le_integral (joint_int S Y x) hpos).trans ?_
  refine (integral_mono (joint_int S Y x)
    (show Integrable (fun p => common S Y x p * (E+E) + 2 * transport S (common S Y x) p)
      S.window.μ from hi.add hj) (fun p => (joint_point hE Y x p).2)).trans ?_
  rw [integral_add hi hj,integral_mul_const,integral_const_mul]
  have hu := common_mass hE Y hx
  exact (add_le_add (mul_le_mul_of_nonneg_right hu (add_nonneg hE.1.le hE.1.le))
    (mul_le_mul_of_nonneg_left ((transport_mass hE hc).trans
      (mul_le_mul_of_nonneg_left hu hE.1.le)) (show (0:ℝ) ≤ 2 by norm_num))).trans_eq (by ring)

end RsaFormal.ForceFront.Local
