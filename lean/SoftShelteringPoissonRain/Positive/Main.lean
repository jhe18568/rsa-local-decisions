import SoftShelteringPoissonRain.Positive.Disks.LossAngle

/-! # Positive pure RSA brackets from the full plane rain -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

/-- The two exact branch masses at any age. At infinity both truncations
are finite sums of pose integrals with all physical clocks eliminated. -/
theorem positive_series {S : Scene} {Ω C : Set Pose} {z : Point} {r d : ℝ}
    (h : Setup S Ω C z r d) (t : ℝ≥0∞) :
    (storm (hitEvent S Ω C t)ᶜ = (miss Ω C t z r d).H S) ∧
    (storm (hitEvent S Ω C t) = ∫⁻ x in C, ∫⁻ s in limitTimes t,
      (afterFirst S Ω C t z r d (x,s)).H S ∂volume ∂poseMeasure) ∧
    (∀ n, hitProb S Ω C t ∈ Icc (plus S Ω C t z r d n) (1-minus S Ω C t z r d n)) ∧
    Antitone (gap S Ω C t z r d) ∧ Tendsto (gap S Ω C t z r d) atTop (nhds 0) ∧
    (∀ n, plus S Ω C ⊤ z r d n = (Clocks.sum (hit Ω C ⊤ z r d) S n).toReal ∧
      minus S Ω C ⊤ z r d n = (Clocks.sum (miss Ω C ⊤ z r d) S n).toReal) :=
  ⟨(miss_price S h.subset t z r d).symm,plus_eq h t,(bracket h t).1,
    (bracket h t).2.1,(bracket h t).2.2,Clocks.both h⟩

/-- For a fixed rigid body choose the frame and the reference radius
before the query point, the deterministic prefix time and the tolerance.
The relative intensity of the angle component is one full normalized turn. -/
theorem positive_coverage {K : Set Point} (hc : IsCompact K) (hi : (interior K).Nonempty) :
    let S := shape K hc hi
    ∃ (R : ℝ) (hr : enclosing S R) (F : Frame) (hf : F.Fits K), 0 < R ∧
    ∀ (z : Point) (t ε : ℝ) (ht : 0 < t), 0 < ε →
    let P := panel hr z
    let q := fun n => P.plan n hf ht ε
    (∀ W : Set Point, 0 < volume.real W → ∀ n, areaMean S (law plane) W ∈
      Icc (Clocks.sum (hit plane P.C ⊤ z R (2*R)) S n).toReal
        (1 - (Clocks.sum (miss plane P.C ⊤ z R (2*R)) S n).toReal)) ∧
    Tendsto (gap S plane P.C ⊤ z R (2*R)) atTop (nhds 0) ∧
    (∀ n, P.encloses n (q n).site (q n).times (q n).spatialError t) ∧
    ∀ p : ℕ → Report, (∀ n, (p n).accurate (P.values n (q n)) ε) →
      ∃ n, (q n).accept (p n) ε ∧ (∀ j < n, ¬ (q j).accept (p j) ε) ∧
        ∀ W : Set Point, 0 < volume.real W →
          (p n).containsBoth (q n).spatialError (areaMean S (law plane) W)
            (areaMean S (law plane) W - areaMean S (old plane t) W) := by
  intro S
  obtain ⟨R,hR,hr⟩ := exists_radius S
  obtain ⟨F,hf⟩ := Frame.exists_fit hc hi
  refine ⟨R,hr,F,hf,hR,?_⟩
  intro z t ε ht he P q
  have h := ground_setup hr plane_meas plane_turns z
  refine ⟨?_,(bracket h ⊤).2.2,fun n => (P.plan_ok n hf ht he).1,ground_stop hr hf z ht he⟩
  intro W hw n
  have hb := (ground_bracket hr z hw).1 n
  rw [(Clocks.both h n).1,(Clocks.both h n).2] at hb
  exact hb

end RsaFormal.ForceFront.Positive
