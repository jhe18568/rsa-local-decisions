import SoftShelteringPoissonRain.Local.Comparison

/-! # Auxiliary finite-window bounds and the unrounded rate -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Local
open Window

variable {S : Scene}

variable {h : ℝ} (c : Clock S.T h) {s : ℝ} {f : Test} {C : ℝ}

theorem size_pos (S : Scene) : 0 < tableSize S := by
  rw [tableSize,Measure.real,tables_eq,Measure.smul_apply,smul_eq_mul,measure_univ,mul_one,
    ENNReal.toReal_ofReal (Real.exp_pos _).le]
  exact Real.exp_pos _

/-- Constants in this file need only be finite for each individual domain. -/
def floorZ (S : Scene) := Real.exp (-(S.T * total S))
def rough (S : Scene) := tableSize S / floorZ S

theorem floor_pos (S : Scene) : 0 < floorZ S := Real.exp_pos _
theorem rough_pos (S : Scene) : 0 < rough S := div_pos (size_pos S) (floor_pos S)

theorem raw_bounds (s Y) : raw c s Y ∈ Icc (floorZ S) (tableSize S) := by
  have hb : Bdd (fun _ => 1) 1 := fun _ => abs_one.le
  exact ⟨future_positive S c.meas _ _,(le_abs_self _).trans
    ((future_bound S c.slot hb (timeLeft S s) Y).trans_eq (one_mul _))⟩

theorem rate_rough (Y p) (hs : interiorTime c s) : rateAt c s Y p ≤ rough S := by
  have hb : Bdd (fun _ => 1) 1 := fun _ => abs_one.le
  rw [rate_ratio]
  exact div_le_div₀ (size_pos S).le ((le_abs_self _).trans
    ((gainAt_bound c Y hb hs.mem p).trans_eq (one_mul _)))
    (floor_pos S) (raw_bounds c s Y).1

theorem read_bound (hb : Bdd f C) (s) : Bdd (read c f s) (C * rough S) := by
  intro Y
  rw [read,abs_div,abs_of_pos (raw_pos c _ _),rough,← mul_div_assoc]
  exact div_le_div₀ (mul_nonneg hb.nonneg (size_pos S).le) (future_bound S c.slot hb (timeLeft S s) Y)
    (floor_pos S) (raw_bounds c s Y).1

theorem read_regular (hf : Regular f) (s) : Regular (read c f s) := by
  obtain ⟨C,hb⟩ := hf.2
  refine ⟨?_,_,read_bound c hb s⟩
  exact Measurable.div (future_reads S c.meas hf.1 (timeLeft S s))
    (future_reads S c.meas (Reads.const 1) (timeLeft S s))

def logCap (S : Scene) := |Real.log (floorZ S)| + |Real.log (tableSize S)| + S.T * total S

theorem logZ_bound (hs : s ∈ Icc 0 S.T) : Bdd (logZ c s) (logCap S) := by
  intro Y
  have hb := raw_bounds c s Y
  have hl := Real.log_le_log (floor_pos S) hb.1
  have hu := Real.log_le_log (raw_pos c _ _) hb.2
  have ht := reversed hs
  have hv := vol_bounds S Y
  unfold logZ logCap
  rw [abs_le]
  constructor
  · linarith only [hl,abs_nonneg (Real.log (tableSize S)), neg_le_abs (Real.log (floorZ S)),
      mul_nonneg S.pos.le hv.1, mul_nonneg ht.1 hv.1,
      mul_nonneg S.pos.le (total_nn S)]
  · linarith only [hu,abs_nonneg (Real.log (floorZ S)),le_abs_self (Real.log (tableSize S)),
      mul_le_mul ht.2 hv.2 hv.1 S.pos.le]

/-- Sign-sensitive maximum principle for one positive jump row. -/
theorem row_upper {D : Set Pose} (hm : MeasurableSet D) {v : Pose → ℝ}
    (hi : IntegrableOn v D S.window.μ) {r K : ℝ} (hK : 0 ≤ K)
    (hu : ∀ p ∈ D, r * v p ≤ K) :
    r * (∫ p in D, v p ∂S.window.μ) ≤ total S * K := by
  rw [← integral_const_mul]
  have h := setIntegral_mono_on (hi.const_mul r) (integrable_const K) hm hu
  rw [setIntegral_const,smul_eq_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right (measureReal_mono (subset_univ _)) hK)

/-- In unrounded time, exp(logZ) solves the ordinary jump equation with
initial value one. This proves exact normalisation at every intermediate
time and every finite state, not just at the empty starting state. -/
theorem original_normal (S : Scene) (s) (hs : s ∈ Icc 0 S.T) (Y : State) :
    Real.exp (logZ (S := S) (original S.T) s Y) = 1 := by
  let a := original S.T
  let F (s : ℝ) (Y : State) := Real.exp (logZ (S := S) a s Y) - 1
  let d (s : ℝ) (Y : State) := ∫ p in free S Y, inc (F s) Y p ∂S.window.μ
  have hrep (t) (X : State) (p : Pose) :
      inc (F t) X p = Real.exp (logZ (S := S) a t X) *
        (rateAt (S := S) a t X p - 1) := by
    have ha : shift (S := S) a t = 0 := sub_self _
    rw [rateAt,argument,ha,zero_mul,zero_add,inc,inc,Real.exp_sub]
    simp only [F]
    have hx := Real.exp_pos (logZ (S := S) a t X)
    field_simp
    ring
  have hder (t) (ht : t ∈ Ioo 0 S.T) (hn : t ∉ exceptions (S := S) a) (X) :
      HasDerivAt (fun r => F r X) (d t X) t := by
    unfold d
    simp_rw [hrep]
    rw [integral_const_mul]
    exact ((logZ_deriv (S := S) a X ⟨ht,hn⟩).exp).sub_const _
  have hbd (t) (ht : t ∈ Icc 0 S.T) (X) : |F t X| ≤ Real.exp (logCap S) + 1 := by
    have he := Real.exp_le_exp.mpr ((le_abs_self _).trans (logZ_bound (S := S) a ht X))
    exact (abs_sub _ _).trans (by rw [abs_of_pos (Real.exp_pos _),abs_one]; exact add_le_add he le_rfl)
  have hres := compare_abs S.pos.le (exceptions (S := S) a) (g := F) (d := d)
    (b := fun _ => 0) (b' := fun _ => 0)
    (fun X => (logZ_cont (S := S) a X).rexp.sub continuousOn_const)
    continuousOn_const hder (fun t _ _ => hasDerivAt_const t _)
    (fun X => by simp [F,logZ_start])
    ⟨_,fun t ht X => by rw [add_zero]; exact hbd t ht X⟩
    (total_nn S) (le_refl (0:ℝ)) (by
      intro t ht hn M _ hm X r hr
      rw [zero_mul,add_zero,zero_add,zero_add]
      have hmx : r * F t X ≤ M := by
        have h := le_abs_self (r * F t X)
        rw [abs_mul,hr,one_mul] at h
        simpa using h.trans (hm X)
      have hi : IntegrableOn (inc (F t) X) (free S X) S.window.μ := by
        rw [show inc (F t) X = _ from funext (hrep t X)]
        exact ((rate_int (S := S) a X ⟨ht,hn⟩).sub (integrable_const 1)).const_mul _
      apply row_upper (free_meas S X) hi (sub_nonneg.mpr hmx)
      intro p _
      rw [inc,mul_sub]
      have hp := le_abs_self (r * F t (insert p X))
      rw [abs_mul,hr,one_mul] at hp
      exact sub_le_sub (by simpa using hp.trans (hm _)) le_rfl)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (hres s hs Y))

theorem original_rate (S : Scene) (s) (hs : s ∈ Icc 0 S.T) (Y) (p) :
    rateAt (S := S) (original S.T) s Y p = 1 := by
  have hz (X) := (Real.exp_eq_one_iff _).mp (original_normal S s hs X)
  simp only [rateAt,argument,inc,hz,sub_self,add_zero]
  have he : shift (S := S) (original S.T) s = 0 := sub_self _
  rw [he,zero_mul,Real.exp_zero]

end RsaFormal.ForceFront.Local
