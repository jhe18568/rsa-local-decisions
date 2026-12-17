import SoftShelteringPoissonRain.Positive.Arrival

/-! # A time-ordered chain in deterministic cells, which may overlap -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

variable {D : Set Pose} {u v : ℝ} {P : ℝ → Sky → Prop}

theorem arrival (hd : MeasurableSet D) (hb : Bornology.IsBounded D) (hu : 0 ≤ u) (v : ℝ)
    (hm : Measurable (fun z : ℝ × Sample => P z.1 (raw z.2)))
    (hr : ∀ s, ReadsPart (future s) (P s)) :
    storm {ω | ∃ q ∈ raw ω, firstIn D u v q (raw ω) ∧ P q.2 (raw ω)} =
      poseMeasure D * ∫⁻ s in Ioo u v, ENNReal.ofReal (Real.exp (-(poseMeasure.real D * (s-u)))) *
        storm {ω | P s (raw ω)} := by
  let f := fun s => ENNReal.ofReal (Real.exp (-(poseMeasure.real D * (s-u)))) *
    storm {ω | P s (raw ω)}
  have hf : Measurable f :=
    (show Continuous (fun s => Real.exp (-(poseMeasure.real D * (s-u)))) by fun_prop).measurable.ennreal_ofReal.mul
      (measurable_measure_prodMk_left (ν := storm) hm.setOf)
  let Q := fun q X => firstIn D u v q X ∧ P q.2 X
  have hQ : Measurable (fun z : Atom × Sample => Q z.1 (raw z.2)) :=
    (firstIn_meas hd u v).and (hm.comp (measurable_fst.snd.prodMk measurable_snd))
  have he (q) : storm {ω | Q q (insert q (raw ω))} =
      (D ×ˢ Ioo u v).indicator (fun p => f p.2) q := by
    by_cases hq : q ∈ D ×ˢ Ioo u v
    · rw [indicator_of_mem hq]
      exact first_prob hd hb hu hm hr hq
    · simp only [Q,firstIn,hq,false_and,ofPred_false,measure_empty,indicator_of_notMem hq]
  rw [one (G := Distinct) distinct_meas.mem (distinct univ) hQ
    (fun _ h _ hp _ hq h₁ h₂ => first_unique h hp hq h₁.1 h₂.1)]
  simp_rw [he]
  rw [lintegral_indicator (hd.prod measurableSet_Ioo),slab_base D hu,ambient,
    ← Measure.prod_restrict,lintegral_prod (fun p : Atom => f p.2) (hf.comp measurable_snd).aemeasurable]
  dsimp only
  rw [setLIntegral_const,mul_comm]

/-- Strictly decreasing physical times from cell 0 onwards. The
recursion removes the *earliest* mark, at the far end. -/
def descends (A : ℕ → Set Pose) : ℕ → ℝ → ℝ → Sky → Prop
  | 0,_,_,_ => True
  | k+1,u,v,X => ∃ p ∈ X, p ∈ A k ×ˢ Ioo u v ∧ descends A k p.2 v X

variable {A : ℕ → Set Pose} {k : ℕ} {X Y : Sky}

theorem descends_meas (h : ∀ i, MeasurableSet (A i)) (k : ℕ) (v : ℝ) :
    Measurable (fun z : ℝ × Sample => descends A k z.1 v (raw z.2)) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    exact search measurable_snd (P := fun z p => p ∈ A k ×ˢ Ioo z.1 v ∧ descends A k p.2 v (raw z.2))
      ((((h k).mem.comp measurable_snd.fst).and
        ((measurableSet_lt measurable_fst.fst measurable_snd.snd).mem.and
          (measurableSet_lt measurable_snd.snd measurable_const).mem)).and
        (ih.comp (measurable_snd.snd.prodMk measurable_fst.snd)))

theorem descends.extend {s} (h : descends A k u v X) (hs : s ≤ u) : descends A k s v X := by
  cases k with
  | zero => trivial
  | succ k =>
    obtain ⟨p,hp,⟨ha,ht,ht'⟩,h⟩ := h
    exact ⟨p,hp,⟨ha,hs.trans_lt ht,ht'⟩,h⟩

theorem descends.include (h : descends A k u v X) (hs : X ∩ future u ⊆ Y) :
    descends A k u v Y := by
  induction k generalizing u with
  | zero => trivial
  | succ k ih =>
    obtain ⟨p,hp,ha,h⟩ := h
    exact ⟨p,hs ⟨hp,ha.2.1⟩,ha,ih h (fun _ h => hs ⟨h.1,ha.2.1.trans h.2⟩)⟩

theorem descends_part (A : ℕ → Set Pose) (k : ℕ) (v u : ℝ) :
    ReadsPart (future u) (fun X => descends A k u v X) :=
  fun _ => ⟨fun h => h.include Subset.rfl,fun h => h.include (inter_subset_left.trans inter_subset_left)⟩

theorem descends_prepend {p : Atom} (hp : p ∈ X) (ha : p.1 ∈ A 0) (ht : p.2 < v)
    (hu : u < p.2) (h : descends (fun i => A (i+1)) k u p.2 X) : descends A (k+1) u v X := by
  induction k generalizing u with
  | zero => exact ⟨p,hp,⟨ha,hu,ht⟩,trivial⟩
  | succ k ih =>
    obtain ⟨q,hq,⟨h',hu',ht'⟩,h⟩ := h
    exact ⟨q,hq,⟨h',hu',ht'.trans ht⟩,ih ht' h⟩

def pathProb (A : ℕ → Set Pose) (k : ℕ) (u v : ℝ) := storm {ω | descends A k u v (raw ω)}

theorem path_step (h : ∀ i, MeasurableSet (A i)) (hf : Bornology.IsBounded (A k))
    (hu : 0 ≤ u) (v : ℝ) :
    pathProb A (k+1) u v = poseMeasure (A k) *
      ∫⁻ s in Ioo u v, ENNReal.ofReal (Real.exp (-(poseMeasure.real (A k) * (s-u)))) *
        pathProb A k s v := by
  refine Eq.trans ?_ (arrival (P := fun s => descends A k s v) (h k) hf hu v
    (descends_meas h k v) (descends_part A k v))
  apply measure_congr
  filter_upwards [aligned base] with ω hw
  apply propext
  constructor
  · rintro ⟨p,hp,hs,hh⟩
    obtain ⟨q,hq,hq',he⟩ := first_exists hf hw hp hs
    exact ⟨q,hq,hq',hh.extend he⟩
  · rintro ⟨p,hp,hs,hh⟩
    exact ⟨p,hp,hs.1,hh⟩

end RsaFormal.ForceFront.Positive
