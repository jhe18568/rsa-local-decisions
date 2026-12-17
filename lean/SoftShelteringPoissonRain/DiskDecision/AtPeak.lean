import SoftShelteringPoissonRain.DiskDecision.LateCircle
import SoftShelteringPoissonRain.DiskDecision.RowTime

/-! # Observable peaks in a fixed bounded window through a deterministic time -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


variable {n : ℕ} {z : Point} {s h : ℝ} {l : Face (Fin n)} {q : RowT n} {X : Sky}

/-- A peak read from the full winning table. The center is within ten
units of z. The winner tests include the time s itself. -/
structure AtPeak (z : Point) (s h : ℝ) (l : Face (Fin n)) (q : RowT n) (X : Sky) : Prop where
  old : ∀ i, q (l i) ∈ winnersAt (arena z) X ∧ (q (l i)).2 ≤ s
  frame : supported (corners l q)
  high : 1 < sizeOfCircle (corners l q)
  band : sizeOfCircle (corners l q) ≤ 1+h
  near : euclid (centerOf (corners l q)) z ≤ 10
  empty : vacantThrough z X (corners l q) s

theorem atPeak_meas (z s h) (l : Face (Fin n)) : Rule.Borel (AtPeak z s h l) := by
  have he (q X) : AtPeak z s h l q X ↔
      (∀ i, q (l i) ∈ winnersAt (arena z) X ∧ (q (l i)).2 ≤ s) ∧ supported (corners l q) ∧
      1 < sizeOfCircle (corners l q) ∧ sizeOfCircle (corners l q) ≤ 1+h ∧
      euclid (centerOf (corners l q)) z ≤ 10 ∧ vacantThrough z X (corners l q) s :=
    ⟨fun x => ⟨x.old,x.frame,x.high,x.band,x.near,x.empty⟩,
      fun ⟨a,b,c,d,e,f⟩ => ⟨a,b,c,d,e,f⟩⟩
  have ha : Measurable (fun u : RowT n × Sample => corners l u.1) :=
    (corners_meas _).comp measurable_fst
  have hp := centerOf_meas.comp ha
  have hr := sizeOfCircle_meas.comp ha
  have hq (i : Fin n) : Measurable (fun u : RowT n × Sample => u.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  unfold Rule.Borel
  simp_rw [he]
  exact (Measurable.forall fun i => (winner_joint z measurable_snd (hq (l i))).and
      (measurableSet_le (hq (l i)).snd measurable_const).mem).and
    ((supported_meas.comp ha).and ((measurableSet_lt measurable_const hr).mem.and
      ((measurableSet_le hr measurable_const).mem.and
        ((measurableSet_le (euclid_meas hp measurable_const) measurable_const).mem.and
        (vacant_meas z measurable_snd ha measurable_const)))))

theorem AtPeak.nearby (hp : AtPeak z s h l q X) (i) : q (l i) ∈ localTable z X := by
  obtain ⟨hr,w,hw⟩ := hp.frame
  refine ⟨(hp.old i).1,(euclid_tri _ (centerOf (corners l q)) _).trans ?_⟩
  rw [euclid_sym]
  change euclid _ (corners l q i) + _ ≤ _
  rw [hw.radial]
  linarith [hp.near,hr.2]

theorem AtPeak.grow (hp : AtPeak z s h l q X) {b} (hh : h ≤ b) : AtPeak z s b l q X :=
  {hp with band := hp.band.trans (by linarith)}

theorem AtPeak.width (hp : AtPeak z s h l q X) :
    |sizeOfCircle (corners l q)-1| ≤ h := by
  rw [abs_of_pos (sub_pos.mpr hp.high)]
  linarith [hp.band]

theorem AtPeak.place (hp : AtPeak z s h l q X) {m : ℕ} {u : RowT m}
    (h₁ : range q ⊆ range u) (h₂ : ∀ i, u i ∈ winnersAt (arena z) X ∧ (u i).2 ≤ s)
    {w : Weights} (hw : Support (centerOf (corners l q)) (sizeOfCircle (corners l q))
      (corners l q) w) :
    ∃ k, Placed (coords z u) z (centerOf (corners l q)) (sizeOfCircle (corners l q))
      (corners l q) w k := by
  have hh (i) := h₁ (mem_range_self (l i))
  choose k hk using hh
  have hm (i) : coords z u (k i) = corners l q i-z := by rw [coords,hk]; rfl
  refine ⟨k,hm,?_,hp.frame.1,?_⟩
  · rw [show coords z u ∘ k = (fun i => corners l q i-z) from funext hm]
    exact hw.shift z
  · intro j
    rw [coords,dist_shift]
    exact hp.empty _ (h₂ j).1 (h₂ j).2

theorem move_scene (hr : RegularRain (arena z) plane X) (p : Point) :
    RegularRain (arena p) plane X := by
  refine ⟨?_,hr.2⟩
  have he (i : ℕ) (q : Atom) : chain (arena p) X i q = chain (arena z) X i q := by
    induction i generalizing q with
    | zero => rfl
    | succ i ih => simp only [chain,pred,Scene.collide,Scene.material,ih]; rfl
  simpa only [Causal,he] using hr.1

theorem AtPeak.peak (hp : AtPeak z s h l q X) (hr : RegularRain (arena z) plane X)
    {p : Point} (hl : euclid (centerOf (corners l q)) p ≤ 3) {w}
    (hw : Support (centerOf (corners l q)) (sizeOfCircle (corners l q)) (corners l q) w) :
    Peak p (X ∩ byTime s) (centerOf (corners l q)) (sizeOfCircle (corners l q))
      (corners l q) w := by
  have he : winnersAt (arena p) (X ∩ byTime s) = winnersAt (arena z) X ∩ byTime s :=
    (winners_eq (S := arena p) (U := arena z) rfl _).trans (winners_inclusive hr.1 s)
  refine ⟨hw,fun i => ⟨q (l i),he.symm.subset (hp.old i),rfl⟩,hl,?_,hp.high,hp.frame.1.2⟩
  rintro _ ⟨u,hu,rfl⟩
  exact hp.empty u (he.subset hu).1 (he.subset hu).2

end RsaFormal.ForceFront.DiskDecision
