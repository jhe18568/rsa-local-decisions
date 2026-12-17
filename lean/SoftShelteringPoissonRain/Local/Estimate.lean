import SoftShelteringPoissonRain.Local.Consistency

/-! # Normalised local error, finite time and arbitrary bounded measurable readouts -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Local
open Window

variable {S : Scene}

open Midpoint Kind Filter
open scoped Topology
variable {h E s C : ℝ} {n : ℕ} {l : Cells} {w : Pose → ℝ} {f : Test}

/-- The integrated, volume-independent error allowance. -/
def allowance (E h t : ℝ) (m : ℝ) := m / E * (3/2) * (E*h)^2 * (Real.exp (2*E*t) - 1)

theorem allowance_nn (hE : 0 < E) (hs : 0 ≤ s) {m : ℝ} (hm : 0 ≤ m) :
    0 ≤ allowance E h s m :=
  mul_nonneg (by positivity) (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity)))

theorem allowance_derivative (S : Scene) (hE : 0 < E) (h : ℝ) (w : Pose → ℝ) (s : ℝ) :
    HasDerivAt (fun t => allowance E h t (mass S w)) (source S E h s w) s := by
  have he := hE.ne'
  convert ((((hasDerivAt_id' s).const_mul (2*E)).exp.sub_const 1).const_mul
    (mass S w / E * (3/2) * (E*h)^2)) using 1
  · rfl
  unfold source
  field_simp

/-- Compare the corrected Euler product against the normalised *actual*
future law. All extensive constants are confined to the comparison
principle or the term remCost, which vanishes at fixed domain. -/
theorem finite_error (c : Clock S.T h) (hE : Ceiling S E) (hh : Regime c E)
    (hf : Regular f) (hf0 : ∀ Y, 0 ≤ f Y) (hb : Bdd f C)
    (hw : Envelope w) (hc : Controls S w f) (hN : Fine S h n) :
    |read c f S.T ∅ - flow S n (n+1) S.T f ∅| ≤
      remCost S h C n * S.T + allowance E h S.T (mass S w) := by
  let I := {Y // Legal S Y}
  let m (s : ℝ) (Y : I) := read c f s Y.1 - path c n f s Y.1
  let d (s : ℝ) (Y : I) := tilted c s (read c f s) Y.1 - velocity c n f s Y.1
  let b (s : ℝ) := remCost S h C n * s + allowance E h s (mass S w)
  let db (s : ℝ) := remCost S h C n + source S E h s w
  have hd (s) : HasDerivAt b (db s) s := by
    simpa only [b,db,mul_one] using (((hasDerivAt_id' s).const_mul (remCost S h C n)).fun_add
      (allowance_derivative S hE.1 h w s))
  have hj := path_expansion c hf n
  have herr : ∀ s ∈ Icc 0 S.T, ∀ i, |m s i| ≤ b s := by
    refine compare_abs S.pos.le (exceptions c) (g := m) (d := d) (b := b) (b' := db)
      (fun i => (read_cont c hf hf0 i.1).sub (hj.cont _))
      (continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt).continuousOn
      (fun t ht hn i => (read_deriv c hf hf0 i.1 ⟨ht,hn⟩).sub (hj.deriv _ ⟨ht,hn⟩))
      (fun t _ _ => hd t)
      (fun i => by simp [m,read_start,path_zero,b,allowance])
      ⟨C * rough S + C,?_⟩
      (mul_nonneg (total_nn S) (rough_pos S).le) (le_refl (0:ℝ)) ?_
    · intro t ht i
      have hb0 : 0 ≤ b t := add_nonneg (mul_nonneg (remCost_nn S hh.nonneg hb.nonneg n) ht.1)
        (allowance_nn hE.1 ht.1 (mass_nn S hw))
      exact (abs_sub _ _).trans ((add_le_add (read_bound c hb t i.1) (path_bdd c hf hb hN ht i.1)).trans
        (le_add_of_nonneg_right hb0))
    · intro t ht hn M _ hm i r hr
      have ht' : interiorTime c t := ⟨ht,hn⟩
      let diff (X : State) := read c f t X - path c n f t X
      have hdiff : Regular diff := (read_regular c hf t).sub (path_regular c hf n t)
      have hu := tilted_upper c hdiff ht' i.2 hr (B := b t + M)
        (fun Y hY => hm ⟨Y,hY⟩)
      have h₀ := path_defect c hE hh hf hb hw hc hN ht' i.2
      rw [abs_sub_comm] at h₀
      have hsource := (sign_le hr).trans h₀
      unfold diff at hu
      rw [tilted_sub c (read_regular c hf t) (path_regular c hf n t) ht'] at hu
      dsimp only [m,d,db]
      linarith only [hu,hsource]
  have hend := herr _ (right_mem_Icc.mpr S.pos.le) ⟨∅,legal_nil S⟩
  simpa only [m,path_end,b] using hend

theorem local_nonneg (hl : Mesh h 0 S.T l) (hE : Ceiling S E) (hh : Small S.T E h)
    (hf : Regular f) (hf0 : ∀ Y, 0 ≤ f Y) (hw : Envelope w) (hc : Controls S w f) :
    |approx S l f - P S f| ≤ allowance E h S.T (mass S w) := by
  obtain ⟨C,hb⟩ := hf.2
  let B := allowance E h S.T (mass S w)
  have he : Tendsto (fun n => (remCost S h C n * S.T + B) + remCost S 0 C n * S.T)
      atTop (𝓝 B) := by
    simpa only [zero_mul,zero_add,add_zero] using
      (((remCost_zero S h C).mul_const S.T).add_const B).add ((remCost_zero S 0 C).mul_const S.T)
  apply ge_of_tendsto he
  filter_upwards [fine_eventually S h,fine_eventually S 0] with n hn hn'
  have hm := finite_error (rounded hl) hE (Or.inl hh) hf hf0 hb hw hc hn
  have hp := finite_error (original S.T) hE (Or.inr ⟨rfl,rfl⟩) hf hf0 hb hw hc hn'
  rw [read_rounded hl hf.1] at hm
  rw [read_exact S hf.1 hf0,abs_sub_comm] at hp
  have hp' : |flow S n (n+1) S.T f ∅ - P S f| ≤ remCost S 0 C n * S.T := by
    simpa [allowance] using hp
  exact (abs_sub_le _ _ _).trans (add_le_add hm hp')

theorem approx_add_const (S : Scene) (l : Cells) (hf : Regular f) (C : ℝ) :
    approx S l (fun Y => f Y + C) = approx S l f + C := by
  have he : Qf S l (fun _ => C) = Z S.window l * C := by
    rw [Qf,value,integral_mul_const]
    rfl
  have hq : Qf S l (fun Y => f Y + C) = Qf S l f + Qf S l (fun _ => C) :=
    value_add S _ hf (Regular.const C)
  rw [approx,approx,hq,he,add_div,mul_div_cancel_left₀ _ (positive_total S.window l).ne']

theorem mesh_pos (hl : Mesh h 0 S.T l) : 0 < h := by
  have hpos : 0 < S.T := S.pos
  generalize S.T = t at hpos hl
  cases hl with
  | nil => exact (lt_irrefl _ hpos).elim
  | cons hx hw _ => exact (sub_pos.mpr hx).trans_le hw

theorem local_midpoint (hl : Mesh h 0 S.T l) (hE : Ceiling S E)
    (hk : E*h ≤ 1/4) (hs : 5*(E*h)*(Real.exp (E*S.T)-1) < 1)
    (hf : Regular f) (hw : Envelope w) (hc : Controls S w f) :
    |Qf S l f / Z S.window l - P S f| ≤
      (∫ p, w p ∂S.window.μ) / E * (3/2) * (E*h)^2 * (Real.exp (2*E*S.T)-1) := by
  obtain ⟨C,hb⟩ := hf.2
  have hp (Y) : 0 ≤ f Y + C := by linarith only [(abs_le.mp (hb Y)).1]
  have he : Controls S w (fun Y => f Y + C) := by
    intro Y hy p h
    simpa [inc] using hc Y hy p h
  have hi := local_nonneg hl hE ⟨mesh_pos hl,hk,hs⟩ (hf.add (Regular.const C)) hp hw he
  have hconst : P S (fun _ => C) = C := by simp [P]
  rw [approx_add_const S l hf C,P_add S hf (Regular.const C),hconst,add_sub_add_right_eq_sub] at hi
  exact hi

end RsaFormal.ForceFront.Local
