import SoftShelteringPoissonRain.Local.Bracket
import SoftShelteringPoissonRain.Local.Euler
import SoftShelteringPoissonRain.Local.Stability

/-! # An Euler comparison path with a local commutator and a vanishing remainder

For n+1 factors it is the ordinary evolution over s followed by the
newly-blocked-volume evolution over R. At both end times R vanishes.
Only the explicit O(1/(n+1)) term may depend on the whole window.
-/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain Filter
open scoped ENNReal Classical Topology
namespace RsaFormal.ForceFront.Local
open Window Kind

variable {S : Scene} {n : ℕ} {f : Test} {w : Pose → ℝ} {C h s E : ℝ}

def Fine (S : Scene) (h : ℝ) (n : ℕ) :=
  S.T * Kind.scale S ≤ (n:ℝ)+1 ∧ h^2/8 * Kind.scale S ≤ (n:ℝ)+1

theorem fine_eventually (S : Scene) (h : ℝ) : ∀ᶠ n in atTop, Fine S h n := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  exact (ht.eventually_ge_atTop _).and (ht.eventually_ge_atTop _)

theorem Fine.safe_of {u : ℝ} (hu : 0 ≤ u) (h : u * Kind.scale S ≤ (n:ℝ) + 1) :
    Safe S (tick n u) := by
  rw [Safe,tick,div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul]
  exact ⟨div_nonneg hu (by positivity),h⟩

theorem Fine.flow_ok (hN : Fine S h n) (hs : s ∈ Icc 0 S.T) : Safe S (tick n s) :=
  Fine.safe_of hs.1 ((mul_le_mul_of_nonneg_right hs.2 (scale_nn S)).trans hN.1)

variable (c : Clock S.T h)

theorem adjust_ok (hN : Fine S h n) (hs : s ∈ Icc 0 S.T) :
    Safe S (tick n (primitive c s)) :=
  Fine.safe_of (primitive_mem c hs).1 ((mul_le_mul_of_nonneg_right (primitive_mem c hs).2
    (scale_nn S)).trans hN.2)

theorem tick_mul (n : ℕ) (a b : ℝ) : ((n+1:ℕ):ℝ) * (tick n a * b) = a*b := by
  rw [Nat.cast_succ,← mul_assoc,tick,mul_div_cancel₀ _ (by positivity)]

theorem tick_le (n : ℕ) {a b : ℝ} (h : a ≤ b) : tick n a ≤ tick n b :=
  div_le_div_of_nonneg_right h (by positivity)

def squareCost (S : Scene) (C : ℝ) := 2 * Kind.scale S * (2 * Kind.scale S * C)

def remCost (S : Scene) (h C : ℝ) (n : ℕ) :=
  tick n S.T * squareCost S C + h/2 * (tick n (h^2/8) * squareCost S C)

theorem squareCost_nn (S : Scene) (hC : 0 ≤ C) : 0 ≤ squareCost S C := by
  have := scale_nn S
  unfold squareCost
  positivity

theorem remCost_nn (S : Scene) (h0 : 0 ≤ h) (hC : 0 ≤ C) (n : ℕ) : 0 ≤ remCost S h C n := by
  have := S.pos
  have := squareCost_nn S hC
  unfold remCost tick
  positivity

theorem remCost_zero (S : Scene) (h C : ℝ) :
    Tendsto (remCost S h C) atTop (𝓝 0) := by
  have ht (a : ℝ) : Tendsto (fun n => tick n a) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  unfold remCost
  simpa only [zero_mul,mul_zero,add_zero] using
    ((ht S.T).mul_const (squareCost S C)).add (((ht (h^2/8)).mul_const
      (squareCost S C)).const_mul (h/2))

theorem Kind.last_change (j : Kind) {u : ℝ} (hu : Safe S u)
    (hf : Regular f) (hb : Bdd f C) (m : ℕ) :
    Bdd (fun Y => j.act S (j.steps S u m f) Y - j.act S (j.steps S u (m+1) f) Y)
      (u * squareCost S C) := by
  let g := j.steps S u m f
  have hg : Regular g := j.steps_reg S u hf m
  intro Y
  rw [j.steps_succ, j.act_step S u hg]
  change |j.act S g Y - (j.act S g Y + u * j.act S (j.act S g) Y)| ≤ _
  rw [sub_add_cancel_left,abs_neg,abs_mul,abs_of_nonneg hu.1]
  exact mul_le_mul_of_nonneg_left (j.act_bound S (j.act_bound S
    (j.steps_bound hu hf hb m)) Y) hu.1

theorem path_bdd (hf : Regular f) (hb : Bdd f C) (hN : Fine S h n) (hs : s ∈ Icc 0 S.T) :
    Bdd (path c n f s) C :=
  weighted.steps_bound (adjust_ok c hN hs) (plain.steps_reg S _ hf _)
    (plain.steps_bound (hN.flow_ok hs) hf hb _) _

theorem path_regular (hf : Regular f) (n s) : Regular (path c n f s) :=
  weighted.steps_reg S _ (plain.steps_reg S _ hf _) _

theorem flow_env (hE : Ceiling S E) (hf : Regular f) (hw : Envelope w)
    (hc : Controls S w f) (hN : Fine S h n) (hs : s ∈ Icc 0 S.T) :
    ∃ v, Envelope v ∧ Controls S v (flow S n (n+1) s f) ∧
      mass S v ≤ Real.exp (s*E) * mass S w := by
  have he := plain.steps_controls (hN.flow_ok hs) hE hf hw hc (n+1)
  rw [tick_mul,speed] at he
  exact he

def amplitude (c : Clock S.T h) (s E : ℝ) (w : Pose → ℝ) :=
  Real.exp (primitive c s * (2*E^2)) * (Real.exp (s*E) * mass S w)

theorem path_env (hE : Ceiling S E) (hf : Regular f) (hw : Envelope w)
    (hc : Controls S w f) (hN : Fine S h n) (hs : s ∈ Icc 0 S.T) :
    ∃ v, Envelope v ∧ Controls S v (path c n f s) ∧ mass S v ≤ amplitude c s E w := by
  obtain ⟨v,hv,hc',hm⟩ := flow_env hE hf hw hc hN hs
  obtain ⟨v',hv',hc'',hm'⟩ := weighted.steps_controls (adjust_ok c hN hs)
    hE (plain.steps_reg S _ hf _) hv hc' (n+1)
  rw [tick_mul,speed] at hm'
  exact ⟨v',hv',hc'',hm'.trans (mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le)⟩

/-- The discrepancy of the finite product from the corrected equation.
The commutator cost survives as n increases. The other two terms vanish. -/
theorem product_error (hE : Ceiling S E) (hf : Regular f) (hb : Bdd f C)
    (hw : Envelope w) (hc : Controls S w f) (hN : Fine S h n)
    (hs : interiorTime c s) {Y : State} (hy : Legal S Y) :
    |velocity c n f s Y -
      (plain.act S (path c n f s) Y + shift c s * weighted.act S (path c n f s) Y)| ≤
        remCost S h C n + primitive c s * (2*E^2) * amplitude c s E w := by
  let u := tick n s
  let v := tick n (primitive c s)
  let G := flow S n (n+1) s f
  let G' := flow S n n s f
  let H := path c n f s
  let H' := adjust c n n s G
  have hs' := Ioo_subset_Icc_self hs.1
  have hu : Safe S u := hN.flow_ok hs'
  have hv : Safe S v := adjust_ok c hN hs'
  have hu' := tick_le n hs'.2
  have hv' := tick_le n (primitive_mem c hs').2
  have hG : Regular G := plain.steps_reg S u hf _
  have hG' : Regular G' := plain.steps_reg S u hf _
  have hgrad := plain.act_reg S hG
  have hcost := squareCost_nn S hb.nonneg
  have he₁ : |adjust c n (n+1) s (plain.act S G') Y -
      adjust c n (n+1) s (plain.act S G) Y| ≤ tick n S.T * squareCost S C := by
    have he := weighted.steps_bound hv ((plain.act_reg S hG').sub hgrad)
      (plain.last_change hu hf hb n) (n+1) Y
    rw [weighted.steps_sub S v (plain.act_reg S hG') hgrad] at he
    exact he.trans (mul_le_mul_of_nonneg_right hu' hcost)
  have he₂ : |shift c s * (weighted.act S H' Y - weighted.act S H Y)| ≤
      h/2 * (tick n (h^2/8) * squareCost S C) := by
    have he := weighted.last_change hv hG (plain.steps_bound hu hf hb _) n Y
    rw [abs_mul]
    have hh := c.shift _ hs.mem
    exact mul_le_mul hh (he.trans (mul_le_mul_of_nonneg_right hv' hcost)) (abs_nonneg _)
      ((abs_nonneg _).trans hh)
  obtain ⟨v₀,he,hv₀,hm⟩ := flow_env hE hf hw hc hN hs'
  have he₃ : |plain.act S H Y - adjust c n (n+1) s (plain.act S G) Y| ≤
      primitive c s * (2*E^2) * amplitude c s E w := by
    have hbr := steps_bracket hE hG he hv₀ (adjust_ok c hN hs') (n+1) hy
    rw [mul_assoc (↑(n+1:ℕ)) (tick n (primitive c s)) (2*E^2), tick_mul] at hbr
    exact hbr.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le)
        (mul_nonneg (primitive_mem c hs').1 (by positivity)))
  change |adjust c n (n+1) s (plain.act S G') Y + shift c s * weighted.act S H' Y -
    (plain.act S H Y + shift c s * weighted.act S H Y)| ≤ _
  unfold remCost
  rw [abs_le] at he₁ he₂ he₃ ⊢
  constructor <;> linarith only [he₁.1,he₁.2,he₂.1,he₂.2,he₃.1,he₃.2]

end RsaFormal.ForceFront.Local
