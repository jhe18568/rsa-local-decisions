import SoftShelteringPoissonRain.Midpoint.Pinned

/-! # All factorial layers and the probability of a position event -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Midpoint
open Window

variable {P : Type*} [MeasurableSpace P] {W : Window P} {n : ℕ}

variable (W) [Inhabited P] {A : Set (Cloud P)} {l : Cells} {h : ℝ}

/-- Probability for the original unit-intensity Poisson rain in the
window, accepting in physical time order from the empty configuration. -/
def probability (A : Set (Cloud P)) :=
  (process W.spacetime).real {a | poses (accepted W.C univ a) ∈ A}

/-- Only the reference time integration changes. The clock inside
`densityAt` always uses Lebesgue exposure up to W.T. -/
def mass (η : Measure ℝ) (A : Set (Cloud P)) :=
  ∫ a, densityAt W A a ∂tables (W.μ.prod η)

def Q (l : Cells) (A : Set (Cloud P)) := mass W (nodes l) A

def Z (l : Cells) := Q W l univ

omit [Inhabited P] in
theorem mass_nonneg (η : Measure ℝ) (A : Set (Cloud P)) : 0 ≤ mass W η A :=
  integral_nonneg fun a => (densityAt_bounds W A a).1

theorem mass_integral (η : Measure ℝ) [IsFiniteMeasure η] (hA : MeasurableSet A) :
    ENNReal.ofReal (mass W η A) =
      ∫⁻ a, ENNReal.ofReal (densityAt W A a) ∂tables (W.μ.prod η) :=
  ofReal_integral_eq_lintegral_ofReal
    (bounded_integrable (densityAt_meas W hA) (densityAt_bounds W A))
    (Filter.Eventually.of_forall fun a => (densityAt_bounds W A a).1)

/-- The all-length expansion explicitly separates the spatial product
measure from the tensor of time measures. For `η = nodes l` each factor is
the discrete length-weighted midpoint rule. The sum starts at zero. -/
theorem tensor_formula (η : Measure ℝ) [IsFiniteMeasure η] (hA : MeasurableSet A) :
    ENNReal.ofReal (mass W η A) =
      ∑' k, ENNReal.ofReal (1 / (k.factorial : ℝ)) *
        ∫⁻ p, ∫⁻ t, ENNReal.ofReal (layer W A (fun i => (p i,t i)))
          ∂iidArray η k ∂iidArray W.μ k := by
  rw [mass_integral W η hA,tables_integral _ (densityAt_meas W hA).ennreal_ofReal]
  congr 1
  funext k
  congr 1
  let e := MeasurableEquiv.arrowProdEquivProdArrow P ℝ (Fin k)
  have hp := MeasurePreserving.symm e (measurePreserving_arrowProdEquivProdArrow
    P ℝ (Fin k) (fun _ => W.μ) (fun _ => η))
  have hm := (layer_meas W (n := k) hA).ennreal_ofReal
  exact ((hp.lintegral_comp hm).symm.trans
    (lintegral_prod _ (hm.comp e.symm.measurable).aemeasurable))

theorem mass_series (η : Measure ℝ) [IsFiniteMeasure η] (hA : MeasurableSet A) :
    ENNReal.ofReal (mass W η A) =
      ∑' k, ENNReal.ofReal (1 / (k.factorial : ℝ)) *
        ENNReal.ofReal (∫ v, layer W A v ∂iidArray (W.μ.prod η) k) := by
  rw [mass_integral W η hA,tables_integral _ (densityAt_meas W hA).ennreal_ofReal]
  congr 1
  funext k
  exact congrArg (_ * ·) (ofReal_integral_eq_lintegral_ofReal
    (bounded_integrable (layer_meas W (n := k) hA) (layer_bounds W A))
    (Filter.Eventually.of_forall fun v => (layer_bounds W A v).1)).symm

/-- Link the exact time integral to the chronological process. In
particular this is not a normalisation postulate for a table density. -/
theorem exact_mass (hA : MeasurableSet A) : mass W W.time A = probability W A := by
  let F : Record P → ℝ≥0∞ := (poses ⁻¹' A).indicator 1
  have hm : Measurable F := measurable_one.indicator (hA.preimage poses_meas)
  have he := density W.C univ W.spacetime MeasurableSet.univ W.no_time_atoms hm
  have hh : MeasurableSet {a | poses (accepted W.C univ a) ∈ A} :=
    (hA.preimage poses_meas).preimage (measurable_accepted W.C univ MeasurableSet.univ)
  apply (ENNReal.ofReal_eq_ofReal_iff (mass_nonneg W _ _) measureReal_nonneg).mp
  rw [mass_integral W _ hA,Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _),
    ← lintegral_indicator_one hh]
  refine Eq.trans ?_ he.symm
  apply lintegral_congr
  intro a
  rw [hole_exposure]
  by_cases hc : compatible W.C a <;> by_cases hp : poses a ∈ A <;>
    simp [F,densityAt,inside,hc,hp]

theorem exact_total : mass W W.time univ = 1 := by
  rw [exact_mass W MeasurableSet.univ, probability]
  simp

theorem mass_compl (η : Measure ℝ) [IsFiniteMeasure η] (hA : MeasurableSet A) :
    mass W η A + mass W η Aᶜ = mass W η univ := by
  have hi {D : Set (Cloud P)} (hd : MeasurableSet D) :
      Integrable (densityAt W D) (tables (W.μ.prod η)) :=
    bounded_integrable (densityAt_meas W hd) (densityAt_bounds W D)
  rw [mass,mass,mass, ← integral_add (hi hA) (hi hA.compl)]
  apply integral_congr_ae
  filter_upwards with a
  by_cases hp : poses a ∈ A <;> simp [densityAt,hp]

theorem underestimate (hl : Mesh h 0 W.T l) (hA : MeasurableSet A) :
    Q W l A ≤ probability W A := by
  rw [Q,← exact_mass W hA,← ENNReal.ofReal_le_ofReal_iff (mass_nonneg W _ _),
    mass_series W _ hA, mass_series W _ hA]
  exact ENNReal.tsum_le_tsum fun k => mul_le_mul_of_nonneg_left
    (ENNReal.ofReal_le_ofReal (sub_nonneg.mp (layer_error W hA hl k).1)) bot_le

/-- Every event loses at most the loss of total mass, by applying the
same inequality to its complement. No signed cancellation is required. -/
theorem event_gap (hl : Mesh h 0 W.T l) (hA : MeasurableSet A) :
    probability W A - Q W l A ∈ Icc 0 (1 - Z W l) := by
  have ha := underestimate W hl hA
  have hc := underestimate W hl hA.compl
  have hq : Q W l A + Q W l Aᶜ = Z W l := mass_compl W (nodes l) hA
  have hp := mass_compl W W.time hA
  rw [exact_total, exact_mass W hA,exact_mass W hA.compl] at hp
  exact ⟨sub_nonneg.mpr ha,by linarith only [hc,hq,hp]⟩

theorem positive_total (l : Cells) : 0 < Z W l := by
  rw [Z,Q,← ENNReal.ofReal_pos, mass_series W _ MeasurableSet.univ,
    tsum_eq_zero_add' ENNReal.summable]
  apply lt_of_lt_of_le _ le_self_add
  have he (v : Row P 0) : layer W univ v = Real.exp (-(W.μ.real univ * W.T)) := by
    have hc : compatible W.C ⟨0,v⟩ := fun i => i.elim0
    have hb (p) : W.full.block ⟨0,v⟩ p = W.T :=
      W.full.block_eq _ (fun i => i.elim0)
    simp [layer,densityAt,hc,exposure,hb,integral_const,smul_eq_mul]
  simp only [he,integral_const,smul_eq_mul,measureReal_def,iidArray,Measure.pi_univ]
  simp [Real.exp_pos]

section Formula

/-- The finite sum used for inspection of the quadrature convention. -/
def center (l : Cells) (j : Fin l.length) := ((l.get j).1 + (l.get j).2) / 2
def lengthMass (l : Cells) (j : Fin l.length) := ENNReal.ofReal ((l.get j).2 - (l.get j).1)

theorem Mesh.ordered {a b : ℝ} (hl : Mesh h a b l) : a ≤ b := by
  induction hl with
  | nil => exact le_rfl
  | cons h _ _ ih => exact h.le.trans ih

theorem Mesh.centers {a b : ℝ} (hl : Mesh h a b l) (j : Fin l.length) :
    center l j ∈ Ioo a b ∧ 0 < lengthMass l j := by
  induction hl with
  | nil => exact j.elim0
  | @cons x y z l hxy _ tail ih =>
    change Fin (l.length+1) at j
    cases j using Fin.cases with
    | zero =>
      change (x+y)/2 ∈ Ioo x z ∧ 0 < ENNReal.ofReal (y-x)
      exact ⟨⟨by linarith,by linarith [tail.ordered]⟩,ENNReal.ofReal_pos.mpr (sub_pos.mpr hxy)⟩
    | succ k =>
      have m := ih k
      exact ⟨⟨hxy.trans m.1.1,m.1.2⟩,m.2⟩

private theorem nodes_apply (l : Cells) (s : Set ℝ) :
    nodes l s = ∑ j : Fin l.length, lengthMass l j * s.indicator 1 (center l j) := by
  induction l with
  | nil => simp [nodes]
  | cons c l ih =>
    obtain ⟨x,y⟩ := c
    rw [nodes,Measure.add_apply,Measure.smul_apply,smul_eq_mul,Measure.dirac_apply,ih]
    exact (Fin.sum_univ_succ (n := l.length) (fun j => lengthMass ((x,y) :: l) j *
      s.indicator 1 (center ((x,y) :: l) j))).symm

theorem tensor_atoms (l : Cells) (k : ℕ) :
    iidArray (nodes l) k =
      Measure.sum (fun j : Fin k → Fin l.length =>
        (∏ i, lengthMass l (j i)) • Measure.dirac (fun i => center l (j i))) := by
  apply Measure.pi_eq
  intro s hs
  rw [Measure.sum_apply _ (MeasurableSet.univ_pi hs),tsum_fintype]
  simp_rw [nodes_apply]
  rw [Fintype.prod_sum (fun i j => lengthMass l j * (s i).indicator 1 (center l j))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Measure.smul_apply,smul_eq_mul,Measure.dirac_apply,Finset.prod_mul_distrib]
  simp [indicator,mem_pi,Finset.prod_boole]

/-- Literal tensor sum. The assignment j need not be injective. This is
the same Q as in the error bound, without discretising spatial coordinates. -/
theorem quadrature_formula (l : Cells) (hA : MeasurableSet A) :
    ENNReal.ofReal (Q W l A) =
      ∑' k, ENNReal.ofReal (1 / (k.factorial : ℝ)) *
        ∫⁻ p, ∑ j : Fin k → Fin l.length,
          (∏ i, lengthMass l (j i)) *
            ENNReal.ofReal (layer W A (fun i => (p i,center l (j i)))) ∂iidArray W.μ k := by
  rw [Q, tensor_formula W (nodes l) hA]
  simp_rw [tensor_atoms,lintegral_sum_measure,lintegral_smul_measure,smul_eq_mul,
    lintegral_dirac,tsum_fintype]

end Formula
end RsaFormal.ForceFront.Midpoint
