import SoftShelteringPoissonRain.DiskDecision.Moment

/-! # Measurability of supported circles and emptiness up to a specified arrival -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


def centerOf (a : Triple) := pole id a
def sizeOfCircle (a : Triple) := euclid (centerOf a) (a 0)

def supported (a : Triple) :=
  sizeOfCircle a ∈ Icc (1/2:ℝ) (5/4) ∧
    ∃ w, Support (centerOf a) (sizeOfCircle a) a w

variable {a : Triple} {p z : Point} {r : ℝ} {w : Weights}

theorem Support.centerOf_eq (ha : Support p r a w) : centerOf a = p :=
  (support_chart (l := id) (x := a) ha).2.1

theorem Support.sizeOfCircle_eq (ha : Support p r a w) : sizeOfCircle a = r := by
  rw [sizeOfCircle,ha.centerOf_eq]
  exact ha.radial 0

theorem Support.supported (ha : Support p r a w) (hr : r ∈ Icc (1/2:ℝ) (5/4)) :
    supported a := by
  rw [DiskDecision.supported,ha.sizeOfCircle_eq,ha.centerOf_eq]
  exact ⟨hr,w,ha⟩

theorem supported_iff_locus :
    supported a ↔ ∃ k : ℕ, a ∈ locus (k:ℝ) id ∅ := by
  constructor
  · rintro ⟨hr,w,hw⟩
    obtain ⟨i,_,he⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3))
      (fun i => euclid (a i) 0) Finset.univ_nonempty
    obtain ⟨k,hk⟩ := exists_nat_gt (euclid (a i) 0)
    exact ⟨k,locus_iff.mpr ⟨fun j => (he j (Finset.mem_univ _)).trans hk.le,
      hw.sep,_,_,w,hr,hw,by simp⟩⟩
  · rintro ⟨k,hk⟩
    obtain ⟨_,_,p,r,w,hr,ha,_⟩ := locus_iff.mp hk
    exact ha.supported hr

theorem supported_meas : Measurable supported := by
  have he : supported = (fun a : Triple => ∃ k : ℕ, a ∈ locus (k:ℝ) id ∅) :=
    funext fun _ => propext supported_iff_locus
  rw [he]
  exact Measurable.exists fun _ => (locus_compact _ _ _).isClosed.measurableSet.mem

theorem centerOf_meas : Measurable centerOf := by
  unfold centerOf pole circum orient det energy turn
  fun_prop

variable {E : Type} [MeasurableSpace E] {a b : E → Point}

theorem euclid_meas (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun x => euclid (a x) (b x)) :=
  (dist_cont (X := Point × Point) continuous_fst continuous_snd).measurable.comp
    (ha.prodMk hb)

theorem sizeOfCircle_meas : Measurable sizeOfCircle :=
  euclid_meas centerOf_meas (measurable_pi_apply 0)

variable {ω : E → Sample} {q : E → Atom} {s : E → ℝ} {u : E → Triple}

theorem raw_contains (hω : Measurable ω) (hq : Measurable q) :
    Measurable (fun x => q x ∈ raw (ω x)) := by
  have he (x) : q x ∈ raw (ω x) ↔ ∃ p ∈ raw (ω x), p = q x := by simp
  simp_rw [he]
  exact search hω (P := fun x p => p = q x)
    (measurableSet_eq_fun measurable_snd (hq.comp measurable_fst)).mem

theorem winner_joint (z : Point) (hω : Measurable ω) (hq : Measurable q) :
    Measurable (fun x => q x ∈ winnersAt (arena z) (raw (ω x))) :=
  (raw_contains hω hq).and ((chosen_meas _).comp (hω.prodMk hq))

theorem localTable_meas (z : Point) (hω : Measurable ω) (hq : Measurable q) :
    Measurable (fun x => q x ∈ localTable z (raw (ω x))) :=
  (winner_joint z hω hq).and (measurableSet_le
    (euclid_meas hq.fst.snd measurable_const) measurable_const).mem

/-- Includes a possible proposal exactly at the chosen cut. -/
def vacantThrough (z : Point) (X : Sky) (a : Triple) (t : ℝ) :=
  ∀ p ∈ winnersAt (arena z) X, p.2 ≤ t → sizeOfCircle a ≤ euclid (centerOf a) p.1.2

theorem vacant_meas (z : Point) (hω : Measurable ω) (hu : Measurable u) (hs : Measurable s) :
    Measurable (fun x => vacantThrough z (raw (ω x)) (u x) (s x)) := by
  have he (x) : vacantThrough z (raw (ω x)) (u x) (s x) ↔
      ∀ p ∈ raw (ω x), chosen (arena z) (raw (ω x)) p →
        p.2 ≤ s x → sizeOfCircle (u x) ≤ euclid (centerOf (u x)) p.1.2 :=
    ⟨fun h p hp hc => h p ⟨hp,hc⟩,fun h p hp => h p hp.1 hp.2⟩
  simp_rw [he]
  exact all_marks hω (P := fun x p => chosen (arena z) (raw (ω x)) p →
        p.2 ≤ s x → sizeOfCircle (u x) ≤ euclid (centerOf (u x)) p.1.2)
    (((chosen_meas _).comp ((hω.comp measurable_fst).prodMk measurable_snd)).imp
      ((measurableSet_le measurable_snd.snd (hs.comp measurable_fst)).mem.imp
        (measurableSet_le ((sizeOfCircle_meas.comp hu).comp measurable_fst)
          (euclid_meas ((centerOf_meas.comp hu).comp measurable_fst) measurable_snd.fst.snd)).mem))

end RsaFormal.ForceFront.DiskDecision
