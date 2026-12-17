import SoftShelteringPoissonRain.Positive.Depth

/-! # Exhaustion by finite positive certificates on the infinite plane -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

namespace Task
variable {Q : Task} {S : Scene} {Ω : Set Pose} {X : Sky}
    {z : Point} {r d : ℝ} {k : ℕ}

theorem all_finite (S : Scene) (z : Point) (ho : MeasurableSet Ω) (ht : Turns Ω)
    (hr : 0 ≤ r) (hd : 0 ≤ d) :
    ∀ᵐ ω ∂storm, ∀ Q : Task, Q.Sweep S Ω z r d 0 →
      (Q.pass S (raw ω) ↔ ∃ n, Q.cert S n (raw ω)) := by
  have hb (n : ℕ) := bounded_path (band_meas ho z r d) (band_bounded ht z r d)
    (speed_nonneg r d) (band_rate Ω z hr hd) (Nat.cast_nonneg n)
  filter_upwards [regular S MeasurableSet.univ,ae_all_iff.mpr hb] with ω hw hω
  intro Q h
  refine ⟨fun hp => ?_,fun ⟨n,hc⟩ => cert_pass h.valid hw.1 hw.2.1 hc⟩
  by_contra! hn
  obtain ⟨m,x,hl,_hg,hs,hp',hn'⟩ := h.length ht hw.1 hw.2.1 hp hn
  obtain ⟨u,hu⟩ := exists_nat_gt (cutoff x)
  obtain ⟨j,hj⟩ := hω u
  cases j with
  | zero => exact hj trivial
  | succ j =>
    have hn'' : ¬ (Q.next S x).fewer S j (raw ω) := by
      intro hh
      obtain ⟨n,he⟩ := fewer_cert hh
      exact hn' n he
    have h' := (h.next hl).long ht hw hp' hn'' (timed_next _ _ _)
    have h₁ : x (Fin.last m) ∈ raw ω := hs ⟨_,rfl⟩
    refine hj (descends_prepend h₁ (h.band (hl.1 _)) hu (hw.2.2 h₁).2 ?_)
    simpa only [zero_add,Nat.add_comm 1,cutoff] using h'

theorem finite_certificate (h : Q.Sweep S Ω z r d 0) (ho : MeasurableSet Ω) (ht : Turns Ω)
    (hr : 0 ≤ r) (hd : 0 ≤ d) :
    ∀ᵐ ω ∂storm, Q.pass S (raw ω) ↔ ∃ n, Q.cert S n (raw ω) :=
  (all_finite S z ho ht hr hd).mono fun _ hw => hw Q h

theorem mass_mono (Q : Task) (S : Scene) : Monotone (Q.mass S) :=
  fun _ _ h => measure_mono fun _ => cert_mono h

theorem mass_le (hv : Q.Valid) (S : Scene) (n) : Q.mass S n ≤ Q.H S := by
  apply measure_mono_ae
  filter_upwards [regular S MeasurableSet.univ] with ω h
  exact cert_pass hv h.1 h.2.1

theorem mass_limit_of (he : ∀ᵐ ω ∂storm, Q.pass S (raw ω) ↔ ∃ n, Q.cert S n (raw ω)) :
    Tendsto (Q.mass S) atTop (nhds (Q.H S)) := by
  let A := fun n => {ω | Q.cert S n (raw ω)}
  have hm : Monotone A := fun _ _ h _ => cert_mono h
  have he' : (⋃ n, A n) =ᵐ[storm] {ω | Q.pass S (raw ω)} := by
    filter_upwards [he] with ω hw
    exact propext (mem_iUnion.trans hw.symm)
  rw [H,← measure_congr he']
  exact tendsto_measure_iUnion_atTop hm

/-- No deterministic upper bound on the last relevant time is needed.
The exceptional null sets for integer cutoffs are removed before selecting that time. -/
theorem converges (h : Q.Sweep S Ω z r d 0) (ho : MeasurableSet Ω) (ht : Turns Ω)
    (hr : 0 ≤ r) (hd : 0 ≤ d) :
    Tendsto (Q.mass S) atTop (nhds (Q.H S)) :=
  mass_limit_of (finite_certificate h ho ht hr hd)

end Task

end RsaFormal.ForceFront.Positive
