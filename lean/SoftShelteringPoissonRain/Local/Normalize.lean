import SoftShelteringPoissonRain.Local.Arrival

/-! # Normalisation and the exact backward rates from the two future integrals -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Local
open Window

variable {S : Scene}

open Midpoint

variable {h : ℝ} (c : Clock S.T h) {s : ℝ} {f : Test}

/-- s is the remaining duration. The actual physical instant is T-s. -/
def timeLeft (S : Scene) (s : ℝ) := S.T - s

def exceptions := c.knots.image fun t => S.T - t

def interiorTime (s : ℝ) := s ∈ Ioo 0 S.T ∧ s ∉ exceptions c

theorem reversed {S : Scene} {s : ℝ} (hs : s ∈ Icc 0 S.T) : timeLeft S s ∈ Icc 0 S.T :=
  ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩

theorem interiorTime.mem {c : Clock S.T h} (hs : interiorTime c s) :
    timeLeft S s ∈ Ioo 0 S.T := ⟨sub_pos.mpr hs.1.2,sub_lt_self _ hs.1.1⟩

theorem interiorTime.smooth {c : Clock S.T h} (hs : interiorTime c s) :
    ContinuousAt c.slot (timeLeft S s) ∧
      HasDerivAt c.R (c.slot (timeLeft S s) - timeLeft S s) (timeLeft S s) :=
  c.smooth _ hs.mem fun hh => hs.2 (Finset.mem_image.mpr ⟨_,hh,sub_sub_cancel _ _⟩)

def shift (s : ℝ) := timeLeft S s - c.slot (timeLeft S s)
def primitive (s : ℝ) := c.R (timeLeft S s)

theorem primitive_mem (hs : s ∈ Icc 0 S.T) :
    primitive c s ∈ Icc 0 (h^2/8) := c.Rmem _ (reversed hs)

theorem primitive_cont : ContinuousOn (primitive c) (Icc 0 S.T) :=
  c.Rcont.comp' (continuousOn_const.sub continuousOn_id) fun _ => reversed

theorem primitive_deriv (hs : interiorTime c s) :
    HasDerivAt (primitive c) (shift c s) s := by
  have hd : HasDerivAt (timeLeft S) (-1) s := (hasDerivAt_id' s).const_sub _
  convert hs.smooth.2.comp s hd using 1
  · rfl
  unfold shift
  ring

def back (f : Test) (s : ℝ) := future S c.slot f (timeLeft S s)
def raw := back c (fun _ => 1)
def logZ (s : ℝ) (Y : State) := Real.log (raw c s Y) + timeLeft S s * vol S Y
def read (f : Test) (s : ℝ) (Y : State) := back c f s Y / raw c s Y

theorem raw_pos (s Y) : 0 < raw c s Y :=
  (Real.exp_pos _).trans_le (future_positive S c.meas _ _)

theorem back_cont (hf : Regular f) (hn : ∀ Y, 0 ≤ f Y) (Y : State) :
    ContinuousOn (fun s => back c f s Y) (Icc 0 S.T) :=
  (future_cont c hf hn Y).comp' (continuousOn_const.sub continuousOn_id) fun _ => reversed

theorem raw_cont (Y) : ContinuousOn (fun s => raw c s Y) (Icc 0 S.T) :=
  back_cont c (Regular.const 1) (fun _ => zero_le_one) Y

theorem logZ_cont (Y) : ContinuousOn (fun s => logZ c s Y) (Icc 0 S.T) :=
  ((raw_cont c Y).log fun _ _ => (raw_pos c _ _).ne').add
    ((continuousOn_const.sub continuousOn_id).mul continuousOn_const)

theorem read_cont (hf : Regular f) (hn : ∀ Y, 0 ≤ f Y) (Y : State) :
    ContinuousOn (fun s => read c f s Y) (Icc 0 S.T) :=
  (back_cont c hf hn Y).div (raw_cont c Y) fun _ _ => (raw_pos c _ _).ne'

theorem logZ_start (Y : State) : logZ c 0 Y = 0 := by
  simp [logZ,raw,back,timeLeft,future_constT,mul_comm]

theorem read_start (f : Test) (Y : State) : read c f 0 Y = f Y := by
  simp [read,raw,back,timeLeft,future_constT,(Real.exp_pos _).ne']

theorem read_rounded {l} (hl : Mesh h 0 S.T l) (hf : Reads f) :
    read (S := S) (rounded hl) f S.T ∅ = approx S l f := by
  simp only [read,raw,back,timeLeft,sub_self]
  rw [future_rounded hl hf,future_rounded hl (Reads.const 1),Qf_one]
  rfl

theorem read_exact (S : Scene) (hf : Reads f) (hn : ∀ Y, 0 ≤ f Y) :
    read (S := S) (original S.T) f S.T ∅ = P S f := by
  simp only [read,raw,back,timeLeft,sub_self,original]
  rw [future_exact S hf hn,future_exact S (Reads.const 1) (fun _ => zero_le_one)]
  simp [P]

theorem back_deriv (hf : Regular f) (hn : ∀ Y, 0 ≤ f Y) (Y) (hs : interiorTime c s) :
    HasDerivAt (fun s => back c f s Y) (birth c Y f (timeLeft S s)) s := by
  have hd : HasDerivAt (timeLeft S) (-1) s := (hasDerivAt_id' s).const_sub _
  convert (future_deriv c hf hn Y hs.mem hs.smooth.1).comp s hd using 1
  · rfl
  ring

theorem raw_deriv (Y) (hs : interiorTime c s) :
    HasDerivAt (fun s => raw c s Y) (birth c Y (fun _ => 1) (timeLeft S s)) s :=
  back_deriv c (Regular.const 1) (fun _ => zero_le_one) Y hs

def argument (s : ℝ) (Y : State) (p : Pose) :=
  shift c s * degree S Y p + inc (logZ c s) Y p

def rateAt (s : ℝ) (Y : State) (p : Pose) := Real.exp (argument c s Y p)

/-- This ratio is computed from the positive unnormalised mass. -/
theorem rate_ratio (s Y p) :
    rateAt c s Y p = gainAt c Y (fun _ => 1) (timeLeft S s) p / raw c s Y := by
  have he : argument c s Y p =
      -c.slot (timeLeft S s) * degree S Y p +
      (Real.log (raw c s (insert p Y)) - Real.log (raw c s Y)) := by
    unfold argument shift inc logZ
    rw [← vol_drop S Y p]
    ring
  rw [rateAt,he,Real.exp_add,Real.exp_sub,Real.exp_log (raw_pos _ _ _),
    Real.exp_log (raw_pos _ _ _),← mul_div_assoc]
  rfl

theorem rate_pos (s Y p) : 0 < rateAt c s Y p := Real.exp_pos _

theorem rate_meas (s Y) : Measurable (rateAt c s Y) := by
  simp_rw [show rateAt c s Y = fun p =>
    gainAt c Y (fun _ => 1) (timeLeft S s) p / raw c s Y from funext (rate_ratio c s Y)]
  have hm := (gainAt_meas c Y (Reads.const 1)).comp (measurable_prodMk_left (x := timeLeft S s))
  exact hm.div_const _

theorem gainAt_int (hf : Regular f) (Y) (hs : interiorTime c s) :
    IntegrableOn (gainAt c Y f (timeLeft S s)) (free S Y) S.window.μ := by
  have hm := (gainAt_meas c Y hf.1).comp (measurable_prodMk_left (x := timeLeft S s))
  exact int_abs hm (gainAt_bound c Y hf.2.choose_spec hs.mem)

theorem rate_int (Y) (hs : interiorTime c s) :
    IntegrableOn (rateAt c s Y) (free S Y) S.window.μ := by
  rw [show rateAt c s Y = _ from funext (rate_ratio c s Y)]
  exact (gainAt_int c (Regular.const 1) Y hs).div_const _

theorem logZ_deriv (Y : State) (hs : interiorTime c s) :
    HasDerivAt (fun s => logZ c s Y)
      (∫ p in free S Y, rateAt c s Y p - 1 ∂S.window.μ) s := by
  have hd : HasDerivAt (timeLeft S) (-1) s := (hasDerivAt_id' s).const_sub _
  rw [integral_sub (rate_int c Y hs) (integrable_const _),setIntegral_const,smul_eq_mul,mul_one,
    show rateAt c s Y = _ from funext (rate_ratio c s Y),integral_div]
  convert ((raw_deriv c Y hs).log (raw_pos c s Y).ne').add (hd.mul_const (vol S Y)) using 1
  · rfl
  rw [neg_one_mul,← sub_eq_add_neg]
  rfl

/-- The law divided by its own normaliser evolves by a positive jump
operator. The area-dependent diagonal term cancels algebraically. -/
theorem read_deriv (hf : Regular f) (hn : ∀ Y, 0 ≤ f Y) (Y : State) (hs : interiorTime c s) :
    HasDerivAt (fun s => read c f s Y)
      (∫ p in free S Y, rateAt c s Y p * inc (read c f s) Y p ∂S.window.μ) s := by
  have hd := (back_deriv c hf hn Y hs).fun_div (raw_deriv c Y hs) (raw_pos c s Y).ne'
  have he (p) : rateAt c s Y p * inc (read c f s) Y p =
      (gainAt c Y f (timeLeft S s) p * raw c s Y -
       back c f s Y * gainAt c Y (fun _ => 1) (timeLeft S s) p) / (raw c s Y)^2 := by
    rw [rate_ratio, inc, read,read]
    have hx (p) := (raw_pos c s p).ne'
    change (Real.exp _ * raw c s (insert p Y) / raw c s Y) * _ =
      (Real.exp _ * back c f s (insert p Y) * raw c s Y -
        back c f s Y * (Real.exp _ * raw c s (insert p Y))) / _
    field_simp [hx]
  simp_rw [he]
  rw [integral_div,integral_sub ((gainAt_int c hf Y hs).mul_const _)
    ((gainAt_int c (Regular.const 1) Y hs).const_mul _),integral_mul_const,integral_const_mul]
  exact hd

end RsaFormal.ForceFront.Local
