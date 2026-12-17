import SoftShelteringPoissonRain.Saturation.Ground

/-! # Translation of a finite Poisson window and its ordered decisions -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Saturation
open Local Midpoint Window Late

open SoftSheltering Filter
open RsaFormal.ForceFront.Late.Frame
variable {S U : Scene} {F : Late.Frame} {Ω : Set Pose} {t : ℝ}

def applyRow (g : Atom → Atom) (a : Rain) : Rain := ⟨a.1,g ∘ a.2⟩

theorem applyRow_meas {g : Atom → Atom} (hg : Measurable g) : Measurable (applyRow g) :=
  measurable_on_layers fun n => (measurable_layer n).comp
    (Measurable.of_eval fun i => hg.comp (measurable_pi_apply i))

theorem map_process {μ ν : Measure Atom} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {g : Atom → Atom} (hg : MeasurePreserving g μ ν) :
    MeasurePreserving (applyRow g) (process μ) (process ν) := by
  have hm := applyRow_meas hg.measurable
  have hw : (tables μ).map (applyRow g) = tables ν := by
    apply Measure.ext_of_lintegral
    intro f hf
    rw [lintegral_map hf hm,tables_integral μ (f := fun a => f (applyRow g a)) (hf.comp hm),
      tables_integral ν hf]
    congr 1
    funext n
    have he := measurePreserving_pi (fun _ : Fin n => μ) (fun _ => ν)
      (f := fun _ => g) (fun _ => hg)
    exact congrArg (_ * ·) (he.lintegral_comp (hf.comp (measurable_layer n)))
  have he : μ univ = ν univ := by
    simpa using hg.measure_preimage MeasurableSet.univ.nullMeasurableSet
  refine ⟨hm,?_⟩
  rw [process_eq,process_eq,Measure.map_smul _ hm.aemeasurable,hw,measureReal_def,
    measureReal_def,he]

def translate (z : Point) (p : Pose) : Pose := (p.1,p.2+z)

def shift (z : Point) (q : Atom) : Atom := (translate z q.1,q.2)

theorem translate_preserves (z : Point) :
    MeasurePreserving (translate z) poseMeasure poseMeasure :=
  (MeasurePreserving.id orientMeasure).prod (measurePreserving_add_right volume z)

theorem motion_translate (z : Point) (p : Pose) (x : Point) :
    (poseMotion (translate z p)).apply x = (poseMotion p).apply x + z := by
  ext <;> simp [poseMotion,RigidMotion2D.apply,translate,add_assoc]

theorem shift_hit (hk : S.K = U.K) (z : Point) (p q : Pose) :
    U.collide (translate z p) (translate z q) ↔ S.collide p q := by
  rw [Scene.collide,Scene.collide,not_disjoint_iff,not_disjoint_iff]
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,y,hy,he⟩
    rw [motion_translate,motion_translate,add_left_inj] at he
    exact ⟨_,⟨x,hk.symm ▸ hx,rfl⟩,y,hk.symm ▸ hy,he⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,y,hy,he⟩
    exact ⟨_,⟨x,hk ▸ hx,rfl⟩,y,hk ▸ hy,by rw [motion_translate,motion_translate,he]⟩

theorem translate_fiber (B : Set Point) (z : Point) (p : Pose) :
    translate z p ∈ fiber B z ↔ p ∈ fiber B 0 := by
  change (∃ x ∈ B, (poseMotion (translate z p)).apply x = z) ↔
    ∃ x ∈ B, (poseMotion p).apply x = 0
  simp only [motion_translate,add_eq_right]

theorem shifted_winners (hk : S.K = U.K) (z : Point) (a : Rain) :
    winners U.window.C univ (applyRow (shift z) a).2 = winners S.window.C univ a.2 := by
  apply (greedy_unique S.window.C univ a.2).choose_spec.2
  intro i
  refine (wins U.window.C univ (applyRow (shift z) a).2 i).trans ?_
  exact and_congr_right fun _ => forall_congr' fun j => forall_congr' fun _ =>
    forall_congr' fun _ => not_congr (shift_hit hk z (a.2 i).1 (a.2 j).1)

theorem shifted_mem (hk : S.K = U.K) (z : Point) (a : Rain) (p : Pose) :
    p ∈ out (U.rsa (applyRow (shift z) a)) ↔ ∃ q ∈ out (S.rsa a), translate z q = p := by
  have hw := shifted_winners hk z a
  rw [out_mem,Scene.rsa,accepted,hw]
  simp only [out_mem,Scene.rsa,accepted]
  exact ⟨by rintro ⟨i,rfl⟩; exact ⟨_,⟨i,rfl⟩,rfl⟩,
    by rintro ⟨_,⟨i,rfl⟩,rfl⟩; exact ⟨i,rfl⟩⟩

theorem shifted_read (hk : S.K = U.K) (z : Point) (a : Rain) (B : Set Point) :
    atPoint B z (out (U.rsa (applyRow (shift z) a))) = atPoint B 0 (out (S.rsa a)) := by
  have he : z ∈ covered B (out (U.rsa (applyRow (shift z) a))) ↔
      (0 : Point) ∈ covered B (out (S.rsa a)) := by
    constructor
    · intro h
      obtain ⟨p,hp,h⟩ := mem_iUnion₂.mp h
      obtain ⟨q,hq,rfl⟩ := (shifted_mem hk z a p).mp hp
      exact mem_iUnion₂.mpr ⟨q,hq,(translate_fiber B z q).mp h⟩
    · intro h
      obtain ⟨p,hp,h⟩ := mem_iUnion₂.mp h
      exact mem_iUnion₂.mpr ⟨_,(shifted_mem hk z a _).mpr ⟨p,hp,rfl⟩,(translate_fiber _ _ _).mpr h⟩
  exact if_congr he rfl rfl

theorem translated_P (hk : S.K = U.K) (ht : S.T = U.T) (z : Point)
    (hf : translate z ⁻¹' U.F = S.F) {B : Set Point} (hB : MeasurableSet B) :
    P U (atPoint B z) = P S (atPoint B 0) := by
  have hm : MeasurePreserving (translate z) S.window.μ U.window.μ := by
    have h := (translate_preserves z).restrict_preimage U.borel
    rw [hf] at h
    exact h
  have hc : MeasurePreserving id S.window.time U.window.time := by
    have he : S.window.time = U.window.time := by
      change volume.restrict (Ioo 0 S.T) = volume.restrict (Ioo 0 U.T)
      rw [ht]
    rw [he]
    exact MeasurePreserving.id _
  have he := map_process (μ := S.window.spacetime) (ν := U.window.spacetime)
    (g := shift z) (hm.prod hc)
  rw [P,P,← he.map_eq,integral_map he.measurable.aemeasurable
    (P_meas U (point_unit hB z).1).aestronglyMeasurable]
  exact integral_congr_ae (Eventually.of_forall fun a => shifted_read hk z a _)

end RsaFormal.ForceFront.Saturation
