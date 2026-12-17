import SoftShelteringPoissonRain.Positive.Price

/-! # Conditioning on the external winners, without assuming a prefix density -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

theorem spatial_law {D : Set Pose} (hd : MeasurableSet D) :
    restrictRain (space D) = law D := by
  have he : base.restrict (space D) = intensity D := by
    rw [base,intensity,space,Measure.restrict_restrict (hd.preimage measurable_fst),intensity]
    congr 1
    ext; simp
  simp only [restrictRain,he,law]

namespace Task
variable {Q : Task} {S : Scene} {X Y Z : Sky}

theorem enough_dep (he : X ∩ Q.A = Y ∩ Q.A) :
    Q.enough S X Z ↔ Q.enough S Y Z := by
  refine and_congr_right fun _ => ?_
  exact ⟨fun h p hp ha => h p (he.symm.subset ⟨hp,ha⟩).1 ha,
    fun h p hp ha => h p (he.subset ⟨hp,ha⟩).1 ha⟩

theorem enough_out (hv : Q.Valid) (X Z : Sky) :
    Q.enough S X Z ↔ Q.enough S (X ∩ (space Q.D)ᶜ) Z :=
  enough_dep (Set.ext fun _ => ⟨fun h => ⟨⟨h.1,hv.sep _ h.2⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩)

theorem independent_weight (hv : Q.Valid) (hb : Q.Borel) (S : Scene) (hy : Y.Countable) :
    restrictRain (space Q.D)ᶜ {ω | Q.enough S (raw ω) Y} = Q.weight S Y := by
  rw [← enough_prob hb S hy,← (cut_law_raw base (hb.domain.preimage measurable_fst).compl
    (D := (space Q.D)ᶜ)).measure_preimage (enough_meas hb S hy).setOf.nullMeasurableSet]
  exact congrArg storm (Set.ext fun ω => by
    simp only [mem_preimage,mem_ofPred_eq,raw_cut]
    exact (enough_out hv _ _).symm)

theorem joint_cost (hb : Q.Borel) (S : Scene) :
    MeasurableSet {z : Sample × Sample | Q.enough S (raw z.2) (winnersAt S (raw z.1))} := by
  have he (z : Sample × Sample) : Q.enough S (raw z.2) (winnersAt S (raw z.1)) ↔
      (Q.plain ∨ ∃ q ∈ raw z.1, chosen S (raw z.1) q ∧ q ∈ Q.mark) ∧
      ∀ p ∈ raw z.2, p ∈ Q.A →
        ∃ q ∈ raw z.1, chosen S (raw z.1) q ∧ q.2 ≤ p.2 ∧ S.collide p.1 q.1 := by
    simp only [enough,asks,stops,winnersAt,mem_ofPred_eq,and_assoc]
  simp only [he]
  refine ((measurable_const.or (search measurable_fst
    (P := fun (z : Sample × Sample) q => chosen S (raw z.1) q ∧ q ∈ Q.mark)
    (((chosen_meas S).comp (measurable_fst.fst.prodMk measurable_snd)).and
      (hb.marked.mem.comp measurable_snd)))).and (all_marks measurable_snd
        (P := fun z p => p ∈ Q.A → ∃ q ∈ raw z.1, chosen S (raw z.1) q ∧
          q.2 ≤ p.2 ∧ S.collide p.1 q.1) ((hb.test.mem.comp measurable_snd).imp ?_))).setOf
  exact search measurable_fst.fst (P := fun (z : (Sample × Sample) × Atom) q =>
    chosen S (raw z.1.1) q ∧ q.2 ≤ z.2.2 ∧ S.collide z.2.1 q.1)
    (((chosen_meas S).comp (measurable_fst.fst.fst.prodMk measurable_snd)).and
      ((measurableSet_le measurable_snd.snd measurable_fst.snd.snd).mem.and
        (hit_comp S measurable_fst.snd.fst measurable_snd.fst).mem))

theorem average (hv : Q.Valid) (hb : Q.Borel) (S : Scene) :
    Q.H S = ∫⁻ ω, Q.weight S (winnersAt S (raw ω)) ∂law Q.D := by
  let P := {z : Sample × Sample | Q.enough S (raw z.2) (winnersAt S (raw z.1))}
  have hp : MeasurableSet P := joint_cost hb S
  have hd : MeasurableSet (space Q.D) := hb.domain.preimage measurable_fst
  have he : {ω | Q.pass S (raw ω)} = separate (space Q.D) ⁻¹' P := by
    ext ω
    simp only [P,mem_ofPred_eq,mem_preimage,separate,raw_cut,pass,kept]
    exact enough_out hv _ _
  rw [H,he,(separate_law base hd).measure_preimage hp.nullMeasurableSet,
    Measure.prod_apply hp,← spatial_law hb.domain]
  exact lintegral_congr fun ω => independent_weight hv hb S
    ((raw_countable ω).mono (show winnersAt S (raw ω) ⊆ raw ω from fun _ h => h.1))

end Task

end RsaFormal.ForceFront.Positive
