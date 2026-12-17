import SoftShelteringPoissonRain.Local.Generator
import SoftShelteringPoissonRain.Local.Normalize

/-! # Finite Euler products and their scalar derivatives -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Local
open Window

variable {S : Scene}

open Kind

/-! Only finite sums of scalar coefficient functions times fixed bounded
observations occur. Differentiating these avoids any choice of topology
on the collection of all states, or assumptions on unbounded operators. -/

inductive Expansion (T : ℝ) (D : Set ℝ) : (ℝ → Test) → (ℝ → Test) → Prop where
  | atom {a d : ℝ → ℝ} {f : Test} (hf : Regular f) (ha : ContinuousOn a (Icc 0 T))
      (hd : ∀ t ∈ D, HasDerivAt a (d t) t) :
      Expansion T D (fun t Y => a t * f Y) (fun t Y => d t * f Y)
  | add {f f' g g'} (hf : Expansion T D f f') (hg : Expansion T D g g') :
      Expansion T D (fun t Y => f t Y + g t Y) (fun t Y => f' t Y + g' t Y)

namespace Expansion
variable {T : ℝ} {D : Set ℝ} {f f' : ℝ → Test} {a d : ℝ → ℝ}

theorem reg (h : Expansion T D f f') (t : ℝ) : Regular (f t) ∧ Regular (f' t) := by
  induction h with
  | atom hf _ _ => exact ⟨hf.scale _,hf.scale _⟩
  | add _ _ ih ik => exact ⟨ih.1.add ik.1,ih.2.add ik.2⟩

theorem cont (h : Expansion T D f f') (Y) : ContinuousOn (fun t => f t Y) (Icc 0 T) := by
  induction h with
  | atom _ ha _ => exact ha.mul continuousOn_const
  | add _ _ ih ik => exact ih.add ik

theorem deriv (h : Expansion T D f f') (Y) {s : ℝ} (hs : s ∈ D) :
    HasDerivAt (fun t => f t Y) (f' s Y) s := by
  induction h with
  | atom _ _ hd => exact (hd s hs).mul_const _
  | add _ _ ih ik => exact ih.add ik

theorem constant {g : Test} (hg : Regular g) :
    Expansion T D (fun _ => g) (fun _ _ => 0) := by
  simpa only [one_mul,zero_mul] using
    (Expansion.atom (T := T) (D := D) (a := fun _ => 1) (d := fun _ => 0)
      hg continuousOn_const (fun t _ => hasDerivAt_const _ _))

theorem scale (h : Expansion T D f f') (ha : ContinuousOn a (Icc 0 T))
    (hd : ∀ t ∈ D, HasDerivAt a (d t) t) :
    Expansion T D (fun t Y => a t * f t Y)
      (fun t Y => d t * f t Y + a t * f' t Y) := by
  induction h with
  | @atom b e g hg hb he =>
    have h := Expansion.atom (T := T) (D := D) (a := fun t => a t * b t)
      (d := fun t => d t * b t + a t * e t) hg (ha.mul hb)
      (fun t ht => (hd t ht).fun_mul (he t ht))
    simpa only [add_mul,mul_assoc] using h
  | @add f f' g g' _ _ ih ik =>
    convert ih.add ik using 1 <;> funext t Y <;> ring

theorem act (h : Expansion T D f f') (S : Scene) (j : Kind) :
    Expansion T D (fun t => j.act S (f t)) (fun t => j.act S (f' t)) := by
  induction h with
  | atom hf ha hd =>
    simp_rw [j.act_mul]
    exact Expansion.atom (j.act_reg _ hf) ha hd
  | add hf hg ih ik =>
    convert ih.add ik using 1
    · funext t; exact j.act_add S (hf.reg t).1 (hg.reg t).1
    · funext t; exact j.act_add S (hf.reg t).2 (hg.reg t).2

theorem step (h : Expansion T D f f') (S : Scene) (j : Kind)
    (ha : ContinuousOn a (Icc 0 T)) (hd : ∀ t ∈ D, HasDerivAt a (d t) t) :
    Expansion T D (fun t => j.step S (a t) (f t))
      (fun t Y => j.step S (a t) (f' t) Y + d t * j.act S (f t) Y) := by
  have he := h.add ((h.act S j).scale ha hd)
  convert he using 1
  · rfl
  funext t Y
  simp only [Kind.step]
  ring

theorem steps (h : Expansion T D f f') (S : Scene) (j : Kind)
    (ha : ContinuousOn a (Icc 0 T)) (hd : ∀ t ∈ D, HasDerivAt a (d t) t) (n : ℕ) :
    Expansion T D (fun t => j.steps S (a t) n (f t))
      (fun t Y => j.steps S (a t) n (f' t) Y +
        (n * d t) * j.act S (j.steps S (a t) (n-1) (f t)) Y) := by
  induction n with
  | zero => simpa [Kind.steps]
  | succ n ih =>
    have hh := ih.step S j ha hd
    simp only [j.steps_succ,Nat.succ_sub_one]
    convert hh using 1
    funext t Y
    have h0 := j.steps_reg S (a t) (h.reg t).2 n
    have h1 := j.steps_reg S (a t) (h.reg t).1 (n-1)
    have he : (n:ℝ)*d t * j.step S (a t) (j.act S (j.steps S (a t) (n-1) (f t))) Y =
        (n:ℝ)*d t * j.act S (j.steps S (a t) n (f t)) Y := by
      rw [← j.act_step S (a t) h1]
      cases n with
      | zero => simp
      | succ n => rw [Nat.succ_sub_one, j.steps_succ S (a t) n (f t)]
    simp only [Kind.step] at he ⊢
    rw [j.act_add S h0 ((j.act_reg S h1).scale _),j.act_mul,Nat.cast_succ]
    linarith only [he]

end Expansion

namespace Kind

theorem steps_zero (j : Kind) (S : Scene) (u : ℝ) (n : ℕ) :
    j.steps S u n (fun _ => 0) = fun _ => 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [steps_succ,ih]
    funext Y
    simp [Kind.step,act,inc]

theorem steps_zero_time (j : Kind) (S : Scene) (n : ℕ) (f : Test) :
    j.steps S 0 n f = f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [steps_succ,ih]
    funext Y
    simp [Kind.step]

theorem steps_sub (j : Kind) (S : Scene) (u : ℝ) {f g : Test}
    (hf : Regular f) (hg : Regular g) (n : ℕ) :
    j.steps S u n (fun Y => f Y - g Y) =
      fun Y => j.steps S u n f Y - j.steps S u n g Y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [steps_succ,ih]
    exact j.step_sub S u (j.steps_reg S u hf n) (j.steps_reg S u hg n)

end Kind

variable {h : ℝ} (c : Clock S.T h)

/-- n+1 steps so all divisions are by a strictly positive integer. -/
def tick (n : ℕ) (x : ℝ) := x / ((n:ℝ)+1)

def flow (S : Scene) (n m : ℕ) (s : ℝ) (f : Test) := plain.steps S (tick n s) m f

def adjust (n m : ℕ) (s : ℝ) (f : Test) := weighted.steps S (tick n (primitive c s)) m f

def path (n : ℕ) (f : Test) (s : ℝ) :=
  adjust c n (n+1) s (flow S n (n+1) s f)

def velocity (n : ℕ) (f : Test) (s : ℝ) (Y : State) :=
  adjust c n (n+1) s (plain.act S (flow S n n s f)) Y +
    shift c s * weighted.act S (adjust c n n s (flow S n (n+1) s f)) Y

theorem flow_expansion {f : Test} (hf : Regular f) (n : ℕ) :
    Expansion S.T {s | interiorTime c s} (fun s => flow S n (n+1) s f)
      (fun s => plain.act S (flow S n n s f)) := by
  have hh := (Expansion.constant (T := S.T) (D := {s | interiorTime c s}) hf).steps
    S plain (a := tick n) (d := fun _ => 1/((n:ℝ)+1)) (continuousOn_id.div_const _)
    (fun t _ => (hasDerivAt_id' t).div_const _) (n+1)
  simpa only [Nat.succ_sub_one,Nat.cast_succ,mul_div_cancel₀ _ (by positivity : (n:ℝ)+1 ≠ 0),
    steps_zero,zero_add,one_mul,flow] using hh

theorem path_expansion {f : Test} (hf : Regular f) (n : ℕ) :
    Expansion S.T {s | interiorTime c s} (path c n f) (velocity c n f) := by
  have hh := (flow_expansion c hf n).steps S weighted
    (a := fun s => tick n (primitive c s)) (d := fun s => tick n (shift c s))
    ((primitive_cont c).div_const _) (fun t ht => (primitive_deriv c ht).div_const _) (n+1)
  have he (s) : ((n+1:ℕ) : ℝ) * tick n (shift c s) = shift c s := by
    rw [tick,Nat.cast_succ,mul_div_cancel₀ _ (by positivity)]
  simp only [Nat.succ_sub_one,he] at hh
  exact hh

theorem path_zero (n : ℕ) (f : Test) : path c n f 0 = f := by
  simp [path,adjust,flow,tick,primitive,timeLeft,c.finish,Kind.steps_zero_time]

theorem path_end (n : ℕ) (f : Test) :
    path c n f S.T = flow S n (n+1) S.T f := by
  simp [path,adjust,tick,primitive,timeLeft,c.start,Kind.steps_zero_time]

end RsaFormal.ForceFront.Local
