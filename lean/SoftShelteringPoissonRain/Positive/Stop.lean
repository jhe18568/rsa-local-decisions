import SoftShelteringPoissonRain.Positive.Interval

/-! # Certified finite stopping at a fixed prefix time, with the actual midpoint budget -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

variable {S : Scene} {Ω C : Set Pose} {z : Point} {r d : ℝ}

theorem mass_zero {Q : Task} (hv : Q.Valid) (hb : Q.Borel) (S : Scene) :
    Q.mass S 0 = Q.weight S ∅ := by simp [Task.budget hv hb S 0]

theorem plus_zero_order (h : Setup S Ω C z r d) (t) :
    plus S Ω C t z r d 0 = 0 := by
  rw [plus,mass_zero (hit_valid h.subset _ _ _ _)
    (hit_borel h.domain h.target _ _ _ _),hit_weight]
  simp

theorem minus_zero_order (h : Setup S Ω C z r d) (hv : 0 < poseMeasure C) :
    minus S Ω C ⊤ z r d 0 = 0 := by
  let Q := miss Ω C ⊤ z r d
  have h' := perpetual_price S C h.bounded.measure_lt_top.ne (Q := Q)
    (by simp [Q,miss]) trivial (Fin.elim0 : RowT 0)
  have he : Q.weight S ∅ = 0 := by simpa [residual,hv.ne'] using h'
  rw [minus,mass_zero (h.negative _).valid (h.negative _).borel,he,ENNReal.toReal_zero]

namespace Panel
variable (P : Panel) (n : ℕ) {t ε : ℝ} {F : Late.Frame}

theorem order_zero (Y : Set Pose) :
    P.earn 0 Y = (if P.G Y then 1 else 0) ∧ P.lose 0 Y = (if P.L Y then 1 else 0) ∧
    P.unresolved 0 Y = (if P.A Y then 1 else 0) := by
  have hs : P.success 0 Y = 0 := plus_zero_order (P.ok.restrict Y) _
  by_cases ha : P.A Y
  · have hf : P.failure 0 Y = 0 := minus_zero_order (P.ok.restrict Y) ha.2.1
    simp [earn,lose,unresolved,hs,hf,ha]
  · simp [earn,lose,unresolved,ha]

def plan (hf : F.Fits P.S.K) (ht : 0 < t) (ε : ℝ) :=
  schedule P.S hf P.ok.domain P.ok.turns (F.key P.z) (P.size n F) ε ht

def values (q : Plan) := P.report n q.site q.times

theorem plan_ok (hf : F.Fits P.S.K) (ht : 0 < t) (hε : 0 < ε) :
    let q := P.plan n hf ht ε
    P.encloses n q.site q.times q.spatialError t ∧ q.spatialError ≤ ε/10 ∧
      1 - Midpoint.Z q.site.window q.times ≤ ε/5 := by
  let s := P.size n F
  let E := shapeE P.S.K
  let k := rings (F.C s) (F.C F.d-1) (F.v E) t (ε/10)
  let b := divisions (F.C (Saturation.reach F s k)) (ε/5)
  have hE : 0 < E := (shape_ceiling P.S).1
  have hb : 0 < b := divisions_pos _ _
  have hm := (dyadic_mesh (inv_pos.mpr hE) ht hb).2.1
  exact ⟨P.interval n ht hf (P.covers_root n hf) hm k,
    rings_ok _ _ (le_min (sq_nonneg _) hE.le) ht.le (by positivity),
    (site_defect (S := P.S) hf P.ok.domain P.ok.turns ht (F.key P.z) (Saturation.reach F s k) hb).trans
      (time_ok _ (by positivity))⟩

theorem guarantee (hf : F.Fits P.S.K) (ht : 0 < t) (hε : 0 < ε) :
    let q := P.plan n hf ht ε
    let a := hitProb P.S P.Ω P.C ⊤
    ∀ p : Report, p.accurate (P.values n q) ε →
      p.containsBoth q.spatialError a (a - hitProb P.S P.Ω P.C (ENNReal.ofReal t)) ∧
      p.width q.spatialError ≤ P.unpaid t n + 7*ε/10 := by
  intro q a p hp
  obtain ⟨⟨hc,hw,hq⟩,hs,hz⟩ := P.plan_ok n hf ht hε
  obtain ⟨he,hw'⟩ := Report.enlarge hp.1 hc
  refine ⟨he,?_⟩
  unfold q
  rw [hw',values,hw]
  have hh := hp.2
  unfold values q at hh
  linarith only [hh,hq,hs,hz]

theorem finite_stop (hf : F.Fits P.S.K) (ht : 0 < t) (hε : 0 < ε) :
    ∀ᶠ k in atTop, let q := P.plan k hf ht ε
                  ∀ p : Report, p.accurate (P.values k q) ε → q.accept p ε := by
  filter_upwards [(P.unpaid_limit t).eventually_le_const (show 0 < 3*ε/10 by positivity)]
    with k hk
  intro q p hp
  have hh := (P.guarantee k hf ht hε p hp).2
  unfold Plan.accept q
  linarith only [hk,hh]

theorem first_stop (hf : F.Fits P.S.K) (ht : 0 < t) (hε : 0 < ε)
    (p : ℕ → Report) (hp : ∀ k, (p k).accurate (P.values k (P.plan k hf ht ε)) ε) :
    let q := fun k => P.plan k hf ht ε
    let a := hitProb P.S P.Ω P.C ⊤
    ∃ k, (q k).accept (p k) ε ∧ (∀ i < k, ¬ (q i).accept (p i) ε) ∧
      (p k).containsBoth (q k).spatialError a (a - hitProb P.S P.Ω P.C (ENNReal.ofReal t)) := by
  intro q a
  have hs : ∃ k, (q k).accept (p k) ε := by
    obtain ⟨k,hk⟩ := (P.finite_stop hf ht hε).exists
    exact ⟨k,hk _ (hp k)⟩
  exact ⟨Nat.find hs,Nat.find_spec hs,fun _ => Nat.find_min hs,
    (P.guarantee _ hf ht hε _ (hp _)).1⟩

end Panel

end RsaFormal.ForceFront.Positive
