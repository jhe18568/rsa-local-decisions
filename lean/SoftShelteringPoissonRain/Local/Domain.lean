import SoftShelteringPoissonRain.Local.Uniform
import SoftShelteringPoissonRain.Front.Readout

/-! # Restricting measurements to legal configurations and the given pose domain -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Local
open Window

variable {S : Scene}

open Midpoint

variable {E h : ℝ} {l : Cells} {w : Pose → ℝ} {f g : Test}

/-- Validity can be checked before passing to the unordered quotient.
Repeated labels represent the same finite set in this test. -/
theorem legal_meas (S : Scene) : MeasurableSet {a : CloudP | Legal S (cfg a)} := by
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro n
  have he (v : Fin n → Pose) : Legal S (cfg ⟨n,v⟩) ↔
      (∀ i, v i ∈ S.F) ∧ (∀ i j, v i ≠ v j → ¬ S.collide (v i) (v j)) := by
    have hm (i) : v i ∈ cfg ⟨n,v⟩ := (cfg_mem _ _).mpr ⟨i,rfl⟩
    constructor
    · exact fun hv => ⟨fun i => hv.1 _ (hm i),fun i j => hv.2 _ (hm i) _ (hm j)⟩
    · rintro ⟨hf,hc⟩
      constructor
      · intro p hp
        obtain ⟨i,rfl⟩ := (cfg_mem _ _).mp hp
        exact hf i
      · intro p hp q hq
        obtain ⟨i,rfl⟩ := (cfg_mem _ _).mp hp
        obtain ⟨j,rfl⟩ := (cfg_mem _ _).mp hq
        exact hc i j
  change MeasurableSet {v : Fin n → Pose | Legal S (cfg ⟨n,v⟩)}
  simp only [he]
  apply Measurable.setOf
  exact (Measurable.forall fun i => S.borel.mem.comp (measurable_pi_apply i)).and
    (Measurable.forall fun i => Measurable.forall fun j => Measurable.imp
      (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl.mem
      (hit_comp S (measurable_pi_apply i) (measurable_pi_apply j)).compl.mem)

theorem out_legal {a : Rain} (ha : compatible S.window.C a)
    (hi : ∀ i, (a.2 i).1 ∈ S.F) : Legal S (out a) := by
  constructor
  · intro p hp
    obtain ⟨i,rfl⟩ := (out_mem _ _).mp hp
    exact hi i
  · intro p hp q hq hn
    obtain ⟨i,rfl⟩ := (out_mem _ _).mp hp
    obtain ⟨j,rfl⟩ := (out_mem _ _).mp hq
    exact ha i j (by rintro rfl; exact hn rfl)

theorem P_congr (he : ∀ Y, Legal S Y → f Y = g Y) : P S f = P S g := by
  apply integral_congr_ae
  filter_upwards [S.raw_support,S.distinct_arrivals] with a ha ht
  have hc : compatible S.window.C (S.rsa a) :=
    ((split_greedy S.window.C univ ht (winners S.window.C univ a.2)).mpr rfl).1
  exact he _ (out_legal hc (fun i => (accepted_inside S.window.C ha univ i).1))

theorem Qf_congr (l : Cells) (he : ∀ Y, Legal S Y → f Y = g Y) :
    Qf S l f = Qf S l g := by
  have hd : ∀ᵐ q ∂S.window.μ.prod (nodes l), q.1 ∈ S.F :=
    Measure.quasiMeasurePreserving_fst.ae (ae_domain S)
  apply integral_congr_ae
  rw [tables_eq]
  apply Measure.ae_smul_measure
  filter_upwards [process_inside _ (S.borel.preimage measurable_fst) hd] with a ha
  by_cases hc : compatible S.window.C a
  · rw [he _ (out_legal hc ha)]
  · simp [densityAt,hc]

private theorem extend_meas {X : Type*} [MeasurableSpace X] {A : Set X} (hm : MeasurableSet A)
    {f : X → ℝ} (hf : Measurable (fun x : A => f x)) : Measurable (A.indicator f) := by
  have he : A.indicator f = fun x => if _h : x ∈ A then f x else 0 := by
    funext x
    by_cases hx : x ∈ A <;> simp [indicator,hx]
  rw [he]
  exact hf.dite (g := fun _ => 0) measurable_const hm

theorem local_midpoint_on (hl : Mesh h 0 S.T l) (hE : Ceiling S E)
    (hk : E*h ≤ 1/4) (hs : 5*(E*h)*(Real.exp (E*S.T)-1) < 1)
    (hf : Measurable (fun a : {a : CloudP // Legal S (cfg a)} => f (cfg a.val)))
    (hb : ∃ C, ∀ Y, Legal S Y → |f Y| ≤ C)
    (hw : Measurable (fun p : S.F => w p))
    (hd : ∃ B, ∀ p ∈ S.F, w p ∈ Icc 0 B) (hc : Controls S w f) :
    |Qf S l f / Z S.window l - P S f| ≤
      (∫ p, w p ∂S.window.μ) / E * (3/2) * (E*h)^2 * (Real.exp (2*E*S.T)-1) := by
  let g := {Y | Legal S Y}.indicator f
  let v := S.F.indicator w
  have he (Y) (hy : Legal S Y) : g Y = f Y := indicator_of_mem (show Y ∈ {Y | Legal S Y} from hy) _
  have he' (p) (hp : p ∈ S.F) : v p = w p := indicator_of_mem hp _
  have hg : Regular g := by
    obtain ⟨B,hB⟩ := hb
    refine ⟨?_,max 0 B,fun Y => ?_⟩
    · have hm := extend_meas (legal_meas S) (f := fun a => f (cfg a)) hf
      unfold Reads g
      convert hm using 1
      funext a
      by_cases ha : Legal S (cfg a) <;> simp [ha]
    · by_cases hy : Legal S Y
      · rw [he _ hy]; exact (hB _ hy).trans (le_max_right _ _)
      · simp [g,hy]
  have hv : Envelope v := by
    obtain ⟨B,hB⟩ := hd
    refine ⟨extend_meas S.borel hw,max 0 B,fun p => ?_⟩
    by_cases hp : p ∈ S.F
    · rw [he' _ hp]
      exact ⟨(hB p hp).1,(hB p hp).2.trans (le_max_right _ _)⟩
    · simp [v,hp]
  have hcontrol : Controls S v g := by
    intro Y hy p hp
    rw [inc,he Y hy, he _ (hy.ins hp), he' _ hp.1]
    exact hc Y hy p hp
  have hmain := local_midpoint hl hE hk hs hg hv hcontrol
  rw [Qf_congr l he,P_congr he,integral_congr_ae ((ae_domain S).mono he')] at hmain
  exact hmain

/-- In particular, any measurable event determined by the accepted
positions in B costs only μ(B ∩ Ω). -/
theorem local_event (hl : Mesh h 0 S.T l) (hE : Ceiling S E)
    (hk : E*h ≤ 1/4) (hs : 5*(E*h)*(Real.exp (E*S.T)-1) < 1)
    {B : Set Pose} (hB : MeasurableSet B) {A : Set State} (hA : MeasurableSet (cfg ⁻¹' A))
    (depends : ∀ Y X, Legal S Y → Legal S X →
      (∀ p ∈ B, p ∈ Y ↔ p ∈ X) → (Y ∈ A ↔ X ∈ A)) :
    |Q S.window l (cfg ⁻¹' A) / Z S.window l -
      (process S.window.spacetime).real {a | out (S.rsa a) ∈ A}| ≤
        allowance E h S.T (S.window.μ.real B) := by
  let f : Test := A.indicator 1
  have hf : Regular f := by
    refine ⟨?_,1,fun Y => ?_⟩
    · exact Measurable.ite hA measurable_const measurable_const
    · by_cases hy : Y ∈ A <;> simp [f,hy]
  have hw : Envelope (B.indicator 1) := (Envelope.const zero_le_one).indicator hB
  have hc : Controls S (B.indicator 1) f := by
    intro Y hy p hp
    by_cases hb : p ∈ B
    · by_cases ha : insert p Y ∈ A <;> by_cases h : Y ∈ A <;> simp [inc,f,ha,h,hb]
    · have he := depends Y (insert p Y) hy (hy.ins hp) (by
        intro q hq
        have hn : q ≠ p := by rintro rfl; contradiction
        simp [hn])
      by_cases ha : Y ∈ A
      · simp [inc,f,hb,ha,he.mp ha]
      · simp [inc,f,hb,ha,mt he.mpr ha]
  have he := local_midpoint hl hE hk hs hf hw hc
  have hp : P S f = (process S.window.spacetime).real {a | out (S.rsa a) ∈ A} := by
    have hm : MeasurableSet {a | out (S.rsa a) ∈ A} :=
      hA.preimage (poses_meas.comp S.rsa_meas)
    have he' : (fun a => f (out (S.rsa a))) =
        {a | out (S.rsa a) ∈ A}.indicator (1 : Rain → ℝ) := by
      funext a
      by_cases ha : out (S.rsa a) ∈ A <;> simp [f,ha]
    rw [P,he',integral_indicator_one hm]
  rw [hp,integral_indicator_one hB,show Qf S l f = _ from Qf_indicator S l A] at he
  exact he

end RsaFormal.ForceFront.Local
