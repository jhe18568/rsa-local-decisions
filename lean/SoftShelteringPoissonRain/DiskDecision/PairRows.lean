import SoftShelteringPoissonRain.DiskDecision.SingleCount

/-! # Distinct ordered centers from two supported triples, including shared labels -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


def leftFace : Face (Fin 6) := Fin.castAdd 3
def rightFace : Face (Fin 6) := Fin.natAdd 3

def pairKey (q : RowT 6) :=
  (centerOf (corners leftFace q),centerOf (corners rightFace q))

def gapSize (p : Point × Point) := euclid p.1 p.2

def twoLabels (z : Point) (s v h : ℝ) (D : Set ℝ) : Rule 6 := fun q X =>
  AtPeak z s v leftFace q X ∧ AtPeak z s h rightFace q X ∧
    (pairKey q).1 ≠ (pairKey q).2 ∧ gapSize (pairKey q) ∈ D

variable {n : ℕ} {z : Point} {s v h : ℝ} {D : Set ℝ} {q : RowT 6} {X : Sky}

theorem pairKey_meas : Measurable pairKey :=
  (centerOf_meas.comp (corners_meas _)).prodMk (centerOf_meas.comp (corners_meas _))

theorem gapSize_meas : Measurable gapSize := euclid_meas measurable_fst measurable_snd

theorem two_meas (z s v h) (hd : MeasurableSet D) :
    (twoLabels z s v h D).Borel := by
  have hk : Measurable (fun p : RowT 6 × Sample => pairKey p.1) :=
    pairKey_meas.comp measurable_fst
  exact Measurable.and (atPeak_meas _ _ _ _) (Measurable.and (atPeak_meas _ _ _ _)
    ((measurableSet_eq_fun hk.fst hk.snd).mem.not.and (hd.mem.comp (gapSize_meas.comp hk))))

theorem two_local (z s v h D) : (twoLabels z s v h D).Local z :=
  fun _ _ hh => Fin.addCases (m := 3) (n := 3) hh.1.nearby hh.2.1.nearby

theorem two_old (hh : twoLabels z s v h D q X) : ∀ i, (q i).2 ≤ s :=
  Fin.addCases (m := 3) (n := 3) (fun i => (hh.1.old i).2) (fun i => (hh.2.1.old i).2)

theorem two_dist (hh : twoLabels z s v h D q X) :
    gapSize (pairKey q) ∈ Ioc (0:ℝ) 20 := by
  refine ⟨(euclid_nn _ _).lt_of_ne (Ne.symm (mt zero_iff.mp hh.2.2.1)),
    (euclid_tri _ z _).trans ?_⟩
  change euclid (centerOf (corners leftFace q)) z +
    euclid z (centerOf (corners rightFace q)) ≤ _
  rw [euclid_sym z]
  linarith [hh.1.near,hh.2.1.near]

theorem restriction_iff {a : RowT n} {l : Face (Fin n)} :
    AtPeak z s v l a X ↔ threeLabels z s v (a ∘ l) X := by
  constructor <;> intro he <;> exact
    ⟨he.old,he.frame,he.high,he.band,he.near,he.empty⟩

def peaks (z : Point) (s h : ℝ) (X : Sky) := keys (threeLabels z s h) peakKey X

def pairsAt (z : Point) (s v h : ℝ) (D : Set ℝ) (X : Sky) :=
  keys (twoLabels z s v h D) pairKey X

theorem pairsAt_iff {p : Point × Point} :
    p ∈ pairsAt z s v h D X ↔ p.1 ∈ peaks z s v X ∧ p.2 ∈ peaks z s h X ∧
      p.1 ≠ p.2 ∧ gapSize p ∈ D := by
  constructor
  · rintro ⟨a,⟨ha,h₁,h₂,hn,hd⟩,rfl⟩
    exact ⟨⟨a ∘ leftFace,⟨range_subset_iff.mpr fun i => ha (mem_range_self (leftFace i)),
      restriction_iff.mp h₁⟩,rfl⟩,⟨a ∘ rightFace,⟨range_subset_iff.mpr fun i =>
      ha (mem_range_self (rightFace i)),restriction_iff.mp h₂⟩,rfl⟩,hn,hd⟩
  · rintro ⟨⟨a,⟨ha,h₁⟩,he⟩,⟨b,⟨hb,h₂⟩,hf⟩,hn,hd⟩
    let u : RowT 6 := Fin.append a b
    have hl : u ∘ leftFace = a := funext (Fin.append_left a b)
    have hr : u ∘ rightFace = b := funext (Fin.append_right a b)
    have hu : pairKey u = p := Prod.ext
      (show peakKey (u ∘ leftFace) = p.1 by rw [hl,he])
      (show peakKey (u ∘ rightFace) = p.2 by rw [hr,hf])
    refine ⟨u,⟨range_subset_iff.mpr ?_,restriction_iff.mpr ?_,restriction_iff.mpr ?_,?_⟩,hu⟩
    · exact Fin.addCases (m := 3) (n := 3)
        (fun i => by rw [show u (Fin.castAdd 3 i) = a i from Fin.append_left _ _ _]
                     exact ha (mem_range_self i))
        (fun i => by rw [show u (Fin.natAdd 3 i) = b i from Fin.append_right _ _ _]
                     exact hb (mem_range_self i))
    · rwa [hl]
    · rwa [hr]
    · rw [hu]
      exact ⟨hn,hd⟩

end RsaFormal.ForceFront.DiskDecision
