import SoftShelteringPoissonRain.Fluctuation.FiniteTime.Before

/-! # A sentinel clock makes the finite deadline an actual column of every prefix -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

namespace Clock
open Clocks

def family (Q : ℝ → Task) (m : ℕ) (u : Vec (m+1)) :=
  Q (Clocks.clock u (Fin.last m))

def query (s : Bool) (Ω C : Set Pose) (z : Point) (r d t : ℝ) :=
  (if s then hit else miss) Ω C (ENNReal.ofReal t) z r d

variable {S : Scene} {Ω C : Set Pose} {t : ℝ} {z : Point} {r d : ℝ} {Q : ℝ → Task}

theorem ordered (ho : MeasurableSet Ω) (hc : MeasurableSet C)
    (s z r d m) : OrderedTask (family (query s Ω C z r d) m) := by
  cases s with
  | false =>
    refine ⟨miss_borel ho hc _ _ _ _,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,
      fun _ _ => Iff.rfl,fun _ _ _ _ => Iff.rfl,?_⟩
    intro u v hu hv p x y he
    change (p,x) ∈ space C ∩ active _ ↔ (p,y) ∈ space C ∩ active _
    rw [active_finite (clock_pos hu _),active_finite (clock_pos hv _)]
    exact and_congr Iff.rfl (lt_iff_not_ge.trans ((not_congr (he _)).trans lt_iff_not_ge.symm))
  | true =>
    refine ⟨hit_borel ho hc _ _ _ _,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,
      fun _ _ => Iff.rfl,?_,fun _ _ _ _ _ _ _ _ => Iff.rfl⟩
    intro u hu p i
    change (p,Clocks.clock u i) ∈ space C ∩ active _ ↔
      (p,Clocks.clock 1 i) ∈ space C ∩ active _
    rw [active_finite (clock_pos hu _),active_finite (clock_pos (Clocks.ones (m+1)) _)]
    simp only [mem_inter_iff,Saturation.earlier,mem_ofPred_eq]
    exact and_congr Iff.rfl ((clock_mono hu).lt_iff_lt.trans
      (clock_mono (Clocks.ones _)).lt_iff_lt.symm)

theorem query_bounded (s Ω C z r d) (ht : 0 < t) :
    boundedAt (query s Ω C z r d t) t := by
  cases s <;> simp [boundedAt,query,hit,miss,active_finite ht,inter_subset_right]

def compile (Q : ℝ → Task) (S : Scene) (l : List ℕ) (a : vector (Task.size l))
    (σ : Order (Task.size l)) : Form (Task.size l+1) :=
  build S l (family Q (Task.size l)) a fun i => (σ.symm i).castSucc

theorem compile_nn (Q S l a σ) : (compile Q S l a σ).Nonneg := build_nn _ _ _ _

theorem eval (h : ∀ m, OrderedTask (family Q m)) (S : Scene)
    (l : List ℕ) (a : vector (Task.size l)) (σ : Order (Task.size l)) (u : Vec (Task.size l))
    (hu : positive u) (he : finish u < t) :
    Task.term S l (Q t) (join a (Clocks.clock u ∘ σ.symm)) =
      (compile Q S l a σ).run (fill t u) := by
  have hh := build_eval (h _) S l a (fun i => (σ.symm i).castSucc) (fill_pos hu he)
  simp only [family,fill_end] at hh
  have hl : stamped a (fun i => (σ.symm i).castSucc) (fill t u) =
      Clocks.join a (Clocks.clock u ∘ σ.symm) := by
    ext <;> simp [stamped,Clocks.join,fill_at]
  rw [hl] at hh
  exact hh

end Clock

end RsaFormal.ForceFront.Fluctuation
