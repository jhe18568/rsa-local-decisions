import SoftShelteringPoissonRain.Late.Propagation

/-! # One-sided domination for measurable unit-interval configuration tests -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Late
open Window Midpoint

open Local Targets

def UnitTest (f : Test) := Reads f ∧ ∀ Y, f Y ∈ Icc (0:ℝ) 1

namespace UnitTest
variable {f : Test} (hf : UnitTest f) (S : Scene) {l : Cells} {h : ℝ}

theorem regular (hf : UnitTest f) : Regular f :=
  ⟨hf.1,1,fun Y => (abs_of_nonneg (hf.2 Y).1).trans_le (hf.2 Y).2⟩

theorem compl (hf : UnitTest f) : UnitTest (fun Y => 1 - f Y) :=
  ⟨(Reads.const _).sub hf.1,fun Y => ⟨sub_nonneg.mpr (hf.2 Y).2,sub_le_self _ (hf.2 Y).1⟩⟩

include hf

theorem P_bounds : P S f ∈ Icc 0 1 := by
  refine ⟨integral_nonneg fun _ => (hf.2 _).1,?_⟩
  have he := integral_mono (P_int S hf.regular) (integrable_const (1:ℝ)) (fun _ => (hf.2 _).2)
  simpa [P] using he

theorem Q_nn (l : Cells) : 0 ≤ Qf S l f :=
  integral_nonneg fun a => mul_nonneg (densityAt_bounds _ _ a).1 (hf.2 _).1

theorem underestimate_test (hl : Mesh h 0 S.T l) : Qf S l f ≤ P S f := by
  rw [← value_exact_nonneg S hf.1 (fun Y => (hf.2 Y).1),Qf,
    ← ENNReal.ofReal_le_ofReal_iff (show 0 ≤ value S S.window.time f from
      integral_nonneg fun a => mul_nonneg (densityAt_bounds _ _ a).1 (hf.2 _).1)]
  have hs (η : Measure ℝ) [IsFiniteMeasure η] :
      ENNReal.ofReal (value S η f) = ∑' n, ENNReal.ofReal (1 / (n.factorial:ℝ)) *
      ∫⁻ x, ENNReal.ofReal (densityAt S.window univ ⟨n,x⟩ * f (out ⟨n,x⟩))
        ∂iidArray (S.window.μ.prod η) n := by
    rw [value,ofReal_integral_eq_lintegral_ofReal (value_int S η hf.regular)
      (Filter.Eventually.of_forall fun a => mul_nonneg (densityAt_bounds _ _ a).1 (hf.2 _).1),
      tables_integral _ (value_meas S hf.1).ennreal_ofReal]
  rw [hs,hs]
  refine ENNReal.tsum_le_tsum fun n => mul_le_mul_of_nonneg_left ?_ bot_le
  let g (x : Row Pose n) := densityAt S.window univ ⟨n,x⟩ * f (out ⟨n,x⟩)
  have hm : Measurable g := (value_meas S hf.1).comp (measurable_layer _)
  have hb (x) : g x ∈ Icc 0 1 := by
    have h₁ := densityAt_bounds S.window univ ⟨n,x⟩
    have h₂ := hf.2 (out ⟨n,x⟩)
    exact ⟨mul_nonneg h₁.1 h₂.1,(mul_le_of_le_one_right h₁.1 h₂.2).trans h₁.2⟩
  have hc : Separate g := by
    intro i x p
    apply ((layer_convex S.window univ i x p).smul
      (hf.2 (out (changeTime x i p 0))).1).congr
    intro t _
    have he : poses (changeTime x i p t) = poses (changeTime x i p 0) :=
      congrArg (Sigma.mk n) (funext (change_pose x i p t 0))
    change f (out (changeTime x i p 0)) * _ = _ * f (out (changeTime x i p t))
    rw [out,out,he,mul_comm]
    rfl
  have he := mixed_le (W := S.window) hl hm hb hc Finset.univ
  have he' : mixed S.window l (Finset.univ : Finset (Fin n)) =
      (fun _ => S.window.μ.prod (nodes l)) := by funext; simp [mixed]
  rw [he'] at he
  have eq (η : Measure ℝ) [IsFiniteMeasure η] :=
    ofReal_integral_eq_lintegral_ofReal
      (bounded_integrable (μ := iidArray (S.window.μ.prod η) n) hm hb)
      (Filter.Eventually.of_forall fun x => (hb x).1)
  change (∫⁻ x, ENNReal.ofReal (g x) ∂iidArray (S.window.μ.prod (nodes l)) n) ≤
    ∫⁻ x, ENNReal.ofReal (g x) ∂iidArray (S.window.μ.prod S.window.time) n
  rw [← eq,← eq]
  exact ENNReal.ofReal_le_ofReal he

theorem test_gap (hl : Mesh h 0 S.T l) :
    Qf S l f ≤ P S f ∧ P S f ≤ 1 - Qf S l (fun Y => 1 - f Y) ∧
    |approx S l f - P S f| ≤ 1 - Z S.window l := by
  have ha := hf.underestimate_test S hl
  have hc := hf.compl.underestimate_test S hl
  have hp := P_add S hf.regular hf.compl.regular
  have hq := value_add S (nodes l) hf.regular hf.compl.regular
  simp only [add_sub_cancel] at hp hq
  change Qf S l (fun _ => 1) = Qf S l f + Qf S l (fun Y => 1 - f Y) at hq
  rw [Qf_one] at hq
  have hp₁ : P S (fun _ => 1) = 1 := by simp [P]
  rw [hp₁] at hp
  have hz := positive_total S.window l
  have hd : 0 ≤ 1 - Z S.window l := by linarith only [ha,hc,hq,hp]
  have h₁ : Qf S l f ≤ Z S.window l := by linarith only [hq,hf.compl.Q_nn S l]
  have h₀ := mul_nonneg hd (div_nonneg (hf.Q_nn S l) hz.le)
  have hu := mul_le_of_le_one_right hd ((div_le_one hz).mpr h₁)
  rw [sub_mul,one_mul,mul_div_cancel₀ _ hz.ne'] at h₀ hu
  exact ⟨ha,by linarith only [hc,hp],abs_le.mpr
    ⟨by unfold approx; linarith only [h₀,hq,hc,hp],by unfold approx; linarith only [ha,hu]⟩⟩

end UnitTest
end RsaFormal.ForceFront.Late
