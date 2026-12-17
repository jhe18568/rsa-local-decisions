import SoftShelteringPoissonRain.Fluctuation.LocalPrice.Certificate

/-! # Void probabilities, intensity, covariance and normalized variance from the same RSA rain -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

open Grid ProbabilityTheory

/-- The only inputs are a compact solid and a deterministic horizon.
The plane, angle law, empty initial state and chronological decisions
are fixed by the definitions of storm and winnersAt. -/
theorem rain_observables {H : Set Point} (hc : IsCompact H) (hi : (interior H).Nonempty)
    (T : ℝ≥0∞) :
    let S := shape H hc hi
    (∀ᵐ ω ∂storm, film S T ω = materialUnion S (raw ω ∩ active T)) ∧
    theta S T = 1-emptyProb S plane (ground S plane 0) T ∧
    theta S T = area S * density S T ∧
    density S T = (∫ s in limitTimes T, emptyProb S plane (exclusion S 0) (ENNReal.ofReal s)) ∧
    (∀ C D : Set Pose, NullMeasurableSet C poseMeasure → Bornology.IsBounded C →
      NullMeasurableSet D poseMeasure → Bornology.IsBounded D →
      covariance (read S plane C T) (read S plane D T) storm =
        emptyProb S plane (C ∪ D) T - emptyProb S plane C T * emptyProb S plane D T) ∧
    (∀ C : Set Pose, NullMeasurableSet C poseMeasure → Bornology.IsBounded C →
      (∫ ω, number S C T ω ∂storm) = poseMeasure.real C * density S T) ∧
    (∀ C : Set Pose, ∀ P : Division S C, variance (number S C T) storm =
      ∑ i, ∑ j, K S plane (P.cell i) (P.cell j) T) ∧
    Integrable (kernel S T) ∧
    (∀ W : Set Point, NullMeasurableSet W volume → 0 < volume.real W →
      (∫ ω, fraction S T W ω ∂storm) = theta S T ∧
      variance (mass S T W) storm = volume.real W * weighted S T (alpha W) ∧
      volume.real W * variance (fraction S T W) storm = weighted S T (alpha W)) := by
  intro S
  exact ⟨(actual_film S).mono (fun _ h => h T),theta_eq _ _,theta_density _ _,density_eq _ _,
    fun _ _ => full_covariance _ _,fun _ hm hb => (full_count S T hm hb).2,
    fun _ P => (P.eq75 T).2,kernel_integrable _ _,fun _ => full_area _ _⟩

/-- The local test is existential over all compatible selections, and it
is only evaluated on one fixed box. The cutoff and starting index are
chosen before the observation point, age and arbitrarily large window. -/
theorem spatial_certificate {S : Scene} {d : ℝ} (hd : 0 < d) (hr : enclosing S (d/2))
    (P : Division S (poses 0 d)) :
    (∀ t : ℝ, 0 ≤ t → risk S d t ≤ budget S d t) ∧
    Tendsto (budget S d) atTop (nhds 0) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ m : ℕ,
      tail S (ENNReal.ofReal t) d m ≤ d^2*tail76 (d^2*t) m ∧
      Counts.tail S (ENNReal.ofReal t) d m ≤ P.pieces^2*tail76 (d^2*t) m) ∧
    (∃ t > 0, ∃ m : ℕ, budget S d t < thresholdValue ∧ start S d t m ∧
      ∀ j ≥ m, ∀ T, (∀ z, 2*errorProb S z d (2*j) T ≤ decayRate j) ∧
        tail S T d j ≤ d^2*R j ∧ Counts.tail S T d j ≤ P.pieces^2*R j) ∧
    (∀ ε > 0, ∀ᶠ m in atTop, ∀ T, tail S T d m < ε) := by
  refine ⟨fun _ => risk_le hd hr,budget_limit _ _,fun t ht m =>
    ⟨(eq76 hd hr ht m).2,Counts.finite_tail P hd hr ht m⟩,?_,fun _ => uniform_tail hd hr⟩
  obtain ⟨t,ht,_,hb,hp⟩ := ((eventually_gt_atTop (0:ℝ)).and (eventually_small hd hr)).exists
  obtain ⟨n,hn⟩ := exists_nat_gt (44*d^2*t)
  have hm : start S d t (n+1) := ⟨ht.le,hp,by omega,by push_cast; linarith⟩
  refine ⟨t,ht,n+1,hb,hm,fun j hj T => ⟨fun z => ?_,(eq77 hd hr (hm.more hj) T).2,
    Counts.all_tail P hd hr (hm.more hj) T⟩⟩
  exact (mul_le_mul_of_nonneg_left (all_error hd hr ht.le z (hm.more hj).2.2.1 T)
    (by norm_num : (0:ℝ) ≤ 2)).trans (combined_le (hm.more hj))

/-- For fixed shape, simultaneous approximation of finite and
thermodynamic variance densities. No computability assumption enters
the existence of m, the mesh or either positive-series order. -/
theorem variance_precision {H : Set Point} (hc : IsCompact H) (hi : (interior H).Nonempty) :
    let S := shape H hc hi
    ∃ d > 0, ∃ P : Division S (poses 0 d), enclosing S (d/2) ∧
    ∀ ε > 0, ∃ m j : ℕ, ∃ M : Mesh (near (radius d m)), ∀ T : ℝ≥0∞, ∀ᶠ n in atTop,
      (∀ w, Weight w → |M.quote S T d n w - weighted S T w| < ε) ∧
      (∀ v, (∀ i, v i ∈ Icc (0:ℝ) 1) →
        |Counts.seriesEstimate P j T n v - Counts.weighted S T d v| < ε) := by
  intro S
  obtain ⟨r,h,h'⟩ := exists_radius S
  have hd : 0 < 2*r := by positivity
  have hr : enclosing S (2*r/2) := by rwa [mul_div_cancel_left₀ _ (by norm_num)]
  let P := Division.build S (Grid.poses_meas 0 (2*r)) (poses_bounded _ _)
  refine ⟨2*r,hd,P,hr,fun ε he => ?_⟩
  obtain ⟨m,_,M,_,_,h₁⟩ := precision hd hr he
  obtain ⟨j,h₂⟩ := Counts.precision P hd hr he
  exact ⟨m,j,M,fun T => (h₁ T).and (h₂ T)⟩

/-- The large-square limit is a centred variance, and the two
normalizations agree for every positive age, including saturation. -/
theorem zero_frequency {S : Scene} {d : ℝ} (hd : 0 < d) (hr : enclosing S (d/2))
    {T : ℝ≥0∞} (ht : 0 < T) (z : Point) :
    0 < density S T ∧
    zeroMode S T = Counts.unit S T d / density S T ∧
    Tendsto (fun L => variance (Counts.N S T L z) storm / (density S T * L^2)) atTop
      (nhds (zeroMode S T)) ∧
    Tendsto (fun L => variance (mass S T (Grid.square z L)) storm /
      (density S T * area S^2 * L^2)) atTop (nhds (zeroMode S T)) ∧
    Tendsto (fun t => ∫ h, |kernel S (ENNReal.ofReal t) h - kernel S ⊤ h|) atTop (nhds 0) ∧
    Tendsto (fun t => zeroMode S (ENNReal.ofReal t)) atTop (nhds (zeroMode S ⊤)) :=
  ⟨density_pos S ht,(same_mode hd hr ht).2.2,(normalized_limits S ht z).2.1,
    (normalized_limits S ht z).2.2,L1_limit S,mode_limit S⟩

end RsaFormal.ForceFront.Fluctuation
