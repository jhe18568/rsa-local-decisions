import SoftShelteringPoissonRain.Fluctuation.Certificates.Reader

/-! # A theorem from the unit rain for every two bounded targets and every fixed age -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

open ProbabilityTheory

/-- A label pair has a deterministic independence test before the two
experiments are sampled. The union reader uses a single first hit. -/
theorem window_pair {S : Scene} (a b u : Probe S)
    (h₀ : a.Ω = b.Ω) (ht : a.T = b.T) (ho : u.Ω = a.Ω)
    (hu : u.T = a.T) (he : u.C = a.C ∪ b.C) :
    let k := covariance (flag a.event) (flag b.event) storm
    k = emptyProb S a.Ω (a.C ∪ b.C) a.T -
      emptyProb S a.Ω a.C a.T * emptyProb S a.Ω b.C a.T ∧
    Tendsto (fun n => (u.positionsOnly n).mid -
      (a.positionsOnly n).mid*(b.positionsOnly n).mid) atTop (nhds k) ∧
    (∀ i, ReadsPart (a.region i) (a.label i)) ∧
    (∀ i, a.apart b i → storm (a.joint b i) = (storm.prod storm) (a.copies b i)) ∧
    k ∈ Icc (-(a.leftOver b true)/2) (a.leftOver b false/2) ∧
    ∀ l : a.Lower, ∀ r : b.Lower,
      k ∈ Icc (-min (1/4) ((l.known r true + l.allFour r true)/2))
        (min (1/4) ((l.known r false + l.allFour r false)/2)) := by
  intro k
  have hk : k = cov a.event b.event := cov_eq a.meas b.meas
  refine ⟨?_,Probe.by_shell h₀ ht ho hu he,a.reads,fun _ => a.independent_bin b,
    hk.symm ▸ a.eq71 b,fun l r => hk.symm ▸ l.exact_corners r⟩
  rw [hk,Probe.event,Probe.event,← h₀,← ht]
  exact union_formula _ a.ok.domain a.ok.target b.ok.target _

/-- Actual bounded queries with no shape-specific witness supplied. -/
theorem wall_free_pair (S : Scene) {C D : Set Pose} (hc : MeasurableSet C)
    (hd : MeasurableSet D) (hb : Bornology.IsBounded C) (hb' : Bornology.IsBounded D)
    (hs : C ⊆ plane) (hs' : D ⊆ plane) (T : ℝ≥0∞) :
    ∃ a b u : Probe S, a.C = C ∧ b.C = D ∧ u.C = C ∪ D ∧
      a.Ω = plane ∧ b.Ω = plane ∧ u.Ω = plane ∧ a.T = T ∧ b.T = T ∧ u.T = T ∧
      (∀ n, (u.positionsOnly n).valid (emptyProb S plane (C ∪ D) T)) ∧
      Tendsto (fun n => (u.positionsOnly n).mid -
        (a.positionsOnly n).mid*(b.positionsOnly n).mid) atTop
        (nhds (covariance (read S plane C T) (read S plane D T) storm)) ∧
      K S plane C D T ∈ Icc (-(a.leftOver b true)/2) (a.leftOver b false/2) := by
  obtain ⟨r,d,h⟩ := setup_of_bounded S hc hb hs
  obtain ⟨r',d',h'⟩ := setup_of_bounded S hd hb' hs'
  obtain ⟨r₀,d₀,h₀⟩ := setup_of_bounded S (hc.union hd) (hb.union hb') (union_subset hs hs')
  let a : Probe S := ⟨plane,C,T,0,r,d,h⟩
  let b : Probe S := ⟨plane,D,T,0,r',d',h'⟩
  let u : Probe S := ⟨plane,C ∪ D,T,0,r₀,d₀,h₀⟩
  exact ⟨a,b,u,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,u.prices.1,
    Probe.by_shell (a := a) (b := b) (u := u) rfl rfl rfl rfl rfl,a.eq71 b⟩

end RsaFormal.ForceFront.Fluctuation
