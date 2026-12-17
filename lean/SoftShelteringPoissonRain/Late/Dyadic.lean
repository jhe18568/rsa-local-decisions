import SoftShelteringPoissonRain.Late.Defect

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Late
open Window Midpoint

variable {t₀ T x y z δ : ℝ} {b n : ℕ}

private theorem concat {l l' : Cells} (h : Mesh T x y l) (h' : Mesh T y z l')
    (a : Relative t₀ b l) (a' : Relative t₀ b l') :
    Mesh T x z (l ++ l') ∧ Relative t₀ b (l ++ l') := by
  constructor
  · clear a a'
    induction h with
    | nil => exact h'
    | cons hp hs _ ih => exact .cons hp hs (ih h')
  · intro I hI
    exact (List.mem_append.mp hI).elim (a I) (a' I)

private def steps (δ : ℝ) : ℕ → ℝ → Cells
  | 0, _ => []
  | n+1, x => (x,x+δ) :: steps δ n (x+δ)

private theorem steps_ok (hd : 0 < δ) (hT : δ ≤ T)
    (hw : b * δ ≤ max t₀ x) (n : ℕ) :
    (steps δ n x).length = n ∧ Mesh T x (x+n*δ) (steps δ n x) ∧
      Relative t₀ b (steps δ n x) := by
  induction n generalizing x with
  | zero => simp [steps,Mesh.nil,Relative]
  | succ n ih =>
    obtain ⟨hl,hm,hw'⟩ := ih (x := x+δ) (hw.trans (max_le_max le_rfl (by linarith)))
    rw [steps,Nat.cast_succ,show x + (n+1:ℝ)*δ = x + δ + n*δ by ring]
    refine ⟨by simp [hl],.cons (by linarith) (by linarith) hm,?_⟩
    intro I hI
    rcases List.mem_cons.mp hI with rfl|h
    · simpa using hw
    · exact hw' I h

def subdiv (b : ℕ) (x y : ℝ) := steps ((y-x)/b) b x

private theorem subdiv_ok (hb : 0 < b) (hx : 0 ≤ x) (hy : y ≤ T)
    (h : x < y) (hd : y-x ≤ max t₀ x) :
    (subdiv b x y).length = b ∧ Mesh T x y (subdiv b x y) ∧ Relative t₀ b (subdiv b x y) := by
  have hp : 0 < (b:ℝ) := by positivity
  have hδ : (b:ℝ)*((y-x)/b) = y-x := mul_div_cancel₀ _ hp.ne'
  have he := steps_ok (t₀ := t₀) (b := b) (div_pos (sub_pos.mpr h) hp)
    ((div_le_self (sub_nonneg.mpr h.le) (show 1 ≤ (b:ℝ) by exact_mod_cast hb)).trans
      (show y-x ≤ T by linarith)) (hδ.le.trans hd) b
  rwa [hδ,add_sub_cancel] at he

def bands (b : ℕ) (t₀ T : ℝ) : ℕ → Cells
  | 0 => subdiv b 0 (min T t₀)
  | n+1 => bands b t₀ T n ++ subdiv b (min T (2^n*t₀)) (min T (2^(n+1)*t₀))

/-- Natural ceiling clips the number of late bands at zero. -/
def depth (t₀ T : ℝ) := ⌈Real.log (T/t₀) / Real.log 2⌉₊

def dyadic (b : ℕ) (t₀ T : ℝ) := bands b t₀ T (depth t₀ T)

theorem depth_le (ht : 0 < t₀) (hT : 0 < T) (n : ℕ) :
    depth t₀ T ≤ n ↔ T ≤ 2^n * t₀ := by
  rw [depth,Nat.ceil_le, div_le_iff₀ (Real.log_pos (by norm_num)), ← Real.log_pow,
    Real.log_le_log_iff (by positivity) (by positivity),div_le_iff₀ ht]

private theorem bands_ok (ht : 0 < t₀) (hT : 0 < T) (hb : 0 < b)
    (hn : n ≤ depth t₀ T) :
    (bands b t₀ T n).length = b*(1+n) ∧
    Mesh T 0 (min T (2^n*t₀)) (bands b t₀ T n) ∧ Relative t₀ b (bands b t₀ T n) := by
  induction n with
  | zero =>
    simp only [bands, pow_zero,one_mul,add_zero,mul_one]
    exact subdiv_ok hb le_rfl (min_le_left _ _) (lt_min hT ht)
      (by rw [sub_zero]; exact (min_le_right _ _).trans (le_max_left _ _))
  | succ n ih =>
    have h : 2^n * t₀ < T := not_le.mp (mt (depth_le ht hT n).mpr (Nat.not_le.mpr hn))
    have ha : 0 < 2^n * t₀ := by positivity
    have he : 2^(n+1)*t₀ = 2*(2^n*t₀) := by ring
    obtain ⟨hl,hm,hg⟩ := ih (Nat.le_of_succ_le hn)
    have hx : min T (2^n*t₀) = 2^n*t₀ := min_eq_right h.le
    obtain ⟨hl',hm',hg'⟩ := subdiv_ok (t₀ := t₀) hb (show 0 ≤ min T (2^n*t₀) by positivity)
      (min_le_left T (2^(n+1)*t₀)) (by rw [hx,he]; exact lt_min h (by linarith))
      (by rw [hx,he]; apply le_max_of_le_right; linarith [min_le_right T (2*(2^n*t₀))])
    rw [bands]
    exact ⟨by rw [List.length_append,hl,hl']; ring,concat hm hm' hg hg'⟩

theorem dyadic_mesh (ht : 0 < t₀) (hT : 0 < T) (hb : 0 < b) :
    (dyadic b t₀ T).length = b * (1 + depth t₀ T) ∧
    Mesh T 0 T (dyadic b t₀ T) ∧ Relative t₀ b (dyadic b t₀ T) := by
  have he := bands_ok ht hT hb (n := depth t₀ T) le_rfl
  rwa [min_eq_left ((depth_le ht hT _).mp le_rfl)] at he

end RsaFormal.ForceFront.Late
