import SoftShelteringPoissonRain.Fluctuation.LocalTest.Tree

/-! # Integrating the empty interval up to a candidate costs the inverse free mass -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

namespace Test

variable {S : Scene} {B D : Set Pose} {s u : ℝ}

theorem gap_reads (S : Scene) (B s k D u) : ReadsPart (future u) (longGap S B s k D u) := by
  induction k generalizing D u with
  | zero =>
    intro X
    exact and_congr Iff.rfl ((vacant_part D u (u+s)).mono (fun _ h => h.2.1) X)
  | succ k ih =>
    intro X
    have hv (p : Atom) := (vacant_part D u p.2).mono (B := future u) (fun _ h => h.2.1) X
    have hh (p : Atom) (hp : u < p.2) :=
      (ih (D \ ban S p.1) p.2).mono (B := future u) (fun _ h => hp.trans h) X
    rw [longGap,longGap]
    refine and_congr Iff.rfl ⟨?_,?_⟩
    · rintro ⟨p,hp,h,hv',h'⟩
      exact ⟨p,⟨hp,h.2⟩,h,(hv p).mp hv',(hh p h.2).mp h'⟩
    · rintro ⟨p,hp,h,hv',h'⟩
      exact ⟨p,hp.1,h,(hv p).mpr hv',(hh p h.2).mpr h'⟩

def advance (S : Scene) (B : Set Pose) (s : ℝ) (k : ℕ) (D : Set Pose) (u : ℝ) (p : Atom) (X : Sky) :=
  p ∈ B ×ˢ Ioi u ∧ vacant D u p.2 X ∧ longGap S B s k (D \ ban S p.1) p.2 X

theorem advance_meas (S : Scene) (hb : MeasurableSet B) (s k) (hd : MeasurableSet D) (u) :
    Measurable fun z : Atom × Sample => advance S B s k D u z.1 (raw z.2) :=
  ((hb.prod measurableSet_Ioi).mem.comp measurable_fst).and
    (((vacant_meas hd u).comp (measurable_fst.snd.prodMk measurable_snd)).and
      (gap_meas _ hb _ _ ((fixed hd).shrink S measurable_fst.fst) measurable_fst.snd measurable_snd))

theorem separate_time (S : Scene) (hb : MeasurableSet B) (s k)
    (hd : MeasurableSet D) (hf : Bornology.IsBounded D) (hu : 0 ≤ u) {p : Atom}
    (hp : p ∈ B ×ˢ Ioi u) :
    storm {ω | advance S B s k D u p (insert p (raw ω))} =
      noArrival (poseMeasure.real D) (p.2-u) *
        storm {ω | longGap S B s k (D \ ban S p.1) p.2 (raw ω)} := by
  let P := longGap S B s k (D \ ban S p.1) p.2
  have he (A : Sky) (hn : p ∉ A) (X : Sky) : insert p X ∩ A = X ∩ A := by
    ext; simp only [mem_inter_iff,mem_insert_iff]; grind
  have hv (X) := (vacant_part D u p.2).eq (he _ (fun h => (lt_irrefl p.2) h.2.2) X)
  have hp' (X) := (gap_reads S B s k (D \ ban S p.1) p.2).eq (he _ (lt_irrefl p.2) X)
  simp only [advance,hp,true_and,hv,hp',noArrival]
  rw [← vacant_prob hd hf hu (le_of_lt hp.2)]
  exact parts (P := vacant D u p.2) (Q := P) (hd.prod measurableSet_Ioo)
    ((vacant_meas hd u).comp (f := Prod.mk p.2) measurable_prodMk_left)
    (gap_meas S hb s k (fixed (hd.diff (ban_meas S _))) measurable_const measurable_id)
    (vacant_part _ _ _) ((gap_reads S B s k _ _).mono fun _ h h' => lt_asymm h h'.2.2)

theorem inverse_mass {a : ℝ} (ha : 0 < a) (u : ℝ) :
    (∫⁻ v in Ioi u, noArrival a (v-u)) = ENNReal.ofReal (1/a) := by
  have he : (fun v => v-u) ⁻¹' Ioi 0 = Ioi u := by ext; simp
  have h := (measurePreserving_sub_right volume u).restrict_preimage (measurableSet_Ioi (a := 0))
  rw [he] at h
  exact (h.lintegral_comp (noArrival_meas a)).trans (exponential ha)

theorem price (hu : 0 ≤ u) {a : ℝ} (ha : 0 < a) (f : Pose → ℝ≥0∞)
    (hm : Measurable f) :
    (∫⁻ p in B ×ˢ Ioi u, noArrival a (p.2-u)*f p.1 ∂base) =
      (∫⁻ x in B, f x ∂poseMeasure)*ENNReal.ofReal (1/a) := by
  have he : base.restrict (B ×ˢ Ioi u) = ambient.restrict (B ×ˢ Ioi u) :=
    Measure.restrict_restrict_of_subset fun _ h => ⟨trivial,hu.trans_lt h.2⟩
  have ht : Measurable fun t => noArrival a (t-u) := (noArrival_meas _).comp
    (measurable_id.sub measurable_const)
  rw [he,ambient,← Measure.prod_restrict,lintegral_prod (fun p : Atom => noArrival a (p.2-u)*f p.1)
    (((ht.comp measurable_snd).mul (hm.comp measurable_fst)).aemeasurable)]
  simp only [lintegral_mul_const _ ht,inverse_mass ha]
  rw [lintegral_const_mul _ hm,mul_comm]

end Test

end RsaFormal.ForceFront.Fluctuation
