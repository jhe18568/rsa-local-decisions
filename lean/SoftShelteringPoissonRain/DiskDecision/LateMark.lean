import SoftShelteringPoissonRain.DiskDecision.LateCircle

/-! # Transporting the last label without extending the emptiness of an earlier circle -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


variable {z : Point} {q : RowT 4} {v : ℝ} {X : Sky} {n : ℕ}

theorem Candidate.find (h : Candidate z v q (X ∩ space plane)) (u : RowT n)
    (he : ∀ p ∈ observed z X, euclid p.1.2 z ≤ 16 → p.2 ≤ (q 3).2 → p ∈ range u) :
    ∃ l : Face (Fin n), ∀ i, u (l i) = q i.castSucc := by
  have hh (i : Fin 3) := he _ (h.win i.castSucc) (h.local i.castSucc).2 (h.latest i)
  choose l hl using hh
  exact ⟨l,hl⟩

theorem Candidate.check (h : Candidate z v q X) {u : RowT n} {l : Face (Fin n)}
    (hl : ∀ i, u (l i) = q i.castSucc) (J : Set (Fin n))
    (he : ∀ j ∈ J, sizeOfCircle (anchors q) ≤ euclid (centerOf (anchors q)) (u j).1.2) :
    coords z u ∈ request (fun R => locus R l J) (oneRow (radiusScore l))
      (oneRow (1/2)) (oneRow (2*v)) := by
  obtain ⟨hr,w,hw⟩ := h.frame
  have hs : Support (centerOf (anchors q)-z) (sizeOfCircle (anchors q)) (coords z u ∘ l) w := by
    have hh : coords z u ∘ l = fun i => anchors q i-z := by
      funext i
      rw [Function.comp_apply,coords,hl]; rfl
    rw [hh]
    exact hw.shift z
  intro R hc hd
  refine ⟨locus_iff.mpr ⟨hc,hd,_,_,_,hr,hs,?_⟩,?_⟩
  · intro j hj
    rw [coords,dist_shift]
    exact he j hj
  · intro i
    change |radiusScore l (coords z u)-1/2| ≤ 2*v
    rw [(support_chart hs).2.2]
    exact energy_band hr h.band

/-- The fourth winner alone is tested for clearance. There is deliberately
no assumption about the circle being empty at its time, or even earlier. -/
theorem candidate_records (z v) :
    Rule.Records (Candidate z v) z lastTime (latePeak (oneRow (2*v))) := by
  intro X _ q h
  refine ⟨q 3,⟨h.win 3,(h.local 3).2,?_⟩,rfl⟩
  intro n u y hy _ he
  obtain ⟨l,hl⟩ := h.find u he
  refine mem_iUnion.mpr ⟨l,h.check hl {y} ?_⟩
  rintro j hj
  rw [mem_singleton_iff.mp hj,hy]
  exact h.outside.1

/-- Empty only through the last anchor. Intervening winners may fill the
circle before y. This uses the specific-head and bonus rank estimates. -/
theorem anchor_records (z v) :
    (circles false z v).Records z lastTime (latePeak (oneRow (2*v))) :=
  fun X hr q h => candidate_records z v X hr q h.1

/-- Emptiness through y gives clearance for *all* earlier labels, so the
ordinary one-circle rank estimate applies in this case. -/
theorem last_records (z v) :
    (circles true z v).Records z lastTime (onePeak (oneRow (2*v))) := by
  rintro X _ q ⟨h,hc⟩
  refine ⟨q 3,⟨h.win 3,(h.local 3).2,?_⟩,rfl⟩
  intro n u y _ hu he
  obtain ⟨l,hl⟩ := h.find u he
  exact mem_iUnion.mpr ⟨l,h.check hl univ fun i _ => hc 0 _ (hu i).1 (hu i).2⟩

theorem circle_price {F : (Unit → ℝ) → Query} (hf : Estimable F costs) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ v ∈ Icc (0:ℝ) δ, ∀ z (R : Rule 4), R.Borel → R.Local z →
        R.Records z lastTime (F (oneRow (2*v))) → moment R lastTime ≤ C * ENNReal.ofReal v := by
  obtain ⟨ε,he,C,hC,h⟩ := hf.moment_bound 4
  refine ⟨min (1/4) (ε/2),by positivity,C*2,ENNReal.mul_ne_top hC (by finiteness),?_⟩
  intro v hv z R hR hl hr
  have hw : Tiny (oneRow (2*v)) ε := fun _ =>
    ⟨mul_nonneg (by norm_num) hv.1,by unfold oneRow; linarith [(le_min_iff.mp hv.2).2]⟩
  refine (h _ hw z R _ hR hl lastTime_meas hr).trans_eq ?_
  simp [costs,oneRow,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),mul_assoc]

end RsaFormal.ForceFront.DiskDecision
