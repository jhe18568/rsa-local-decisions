import SoftShelteringPoissonRain.Saturation.Finite

/-! # Bounded conflict neighborhoods in the unrestricted plane -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Saturation
open Local Midpoint Window Late

open SoftSheltering Filter
open RsaFormal.ForceFront.Late.Frame
variable {S U : Scene} {F : Late.Frame} {Ω : Set Pose} {t : ℝ}

/-- No translational wall. A single angular turn carries its full
normalised measure, including the harmless endpoint convention. -/
def plane : Set Pose := Icc 0 (2*Real.pi) ×ˢ univ

theorem plane_meas : MeasurableSet plane := measurableSet_Icc.prod MeasurableSet.univ

def Turns (Ω : Set Pose) := ∃ b : ℝ, ∀ p ∈ Ω, |p.1| ≤ b

theorem plane_turns : Turns plane :=
  ⟨2*Real.pi,fun _ hp => (abs_of_nonneg hp.1.1).trans_le hp.1.2⟩

theorem turns_of_bounded (h : Bornology.IsBounded Ω) : Turns Ω := by
  obtain ⟨r,hr⟩ := h.exists_norm_le
  refine ⟨r,fun p hp => ?_⟩
  have he := hr p hp
  rw [Prod.norm_def,Real.norm_eq_abs] at he
  exact (max_le_iff.mp he).1

def nearPoses (F : Late.Frame) (Ω : Set Pose) (z : Point) (s : ℝ) :=
  {p ∈ Ω | euclid (F.center p) z ≤ s}

theorem near_meas (F : Late.Frame) (hΩ : MeasurableSet Ω) (z : Point) (s : ℝ) :
    MeasurableSet (nearPoses F Ω z s) :=
  hΩ.inter (measurableSet_le ((euclid_cont z).comp F.center_cont).measurable measurable_const)

theorem center_offset (F : Late.Frame) (p : Pose) :
    euclid p.2 (F.center p) = euclid 0 F.c := by
  have he : (poseMotion p).apply 0 = p.2 := by
    simp [poseMotion,RigidMotion2D.apply]
  exact he ▸ euclid_rigid (poseMotion p) 0 F.c

theorem near_bounded (F : Late.Frame) (h : Turns Ω) (z : Point) (s : ℝ) :
    Bornology.IsBounded (nearPoses F Ω z s) := by
  obtain ⟨b,hb⟩ := h
  refine (Metric.isBounded_iff_subset_closedBall 0).mpr
    ⟨max b (euclid 0 F.c + s + euclid z 0),?_⟩
  rintro p ⟨hp,hs⟩
  rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs]
  refine max_le_max (hb _ hp) ?_
  rw [← dist_zero_right]
  refine (sup_le_euclid p.2 0).trans ((euclid_tri _ z _).trans
    (add_le_add ((euclid_tri _ (F.center p) _).trans ?_) le_rfl))
  rw [center_offset]
  exact add_le_add le_rfl hs

/-- In any compact observation time interval there are finitely many
raw proposals in a bounded region. -/
theorem Aligned.locally_finite {ω : Sample} (h : Aligned ω) {D : Sky}
    (hb : Bornology.IsBounded D) : (raw ω ∩ D).Finite := by
  obtain ⟨r,hr⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hb
  obtain ⟨k,hk⟩ := exists_nat_gt r
  refine (finite_range (accum ω k).2).subset ?_
  rintro p ⟨hp,hd⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp hp
  have he := Metric.mem_closedBall.mp (hr hd)
  rw [dist_zero_right] at he
  refine (accum_iff _ _ _).mpr ⟨i,?_,hi⟩
  rw [← (show ⌊‖p‖⌋₊ = i from h i hi)]
  exact (Nat.floor_lt (norm_nonneg p)).mpr (he.trans_lt hk)

theorem branching (hΩ : Turns Ω) {ω : Sample} (ha : Aligned ω)
    (hs : raw ω ⊆ Ω ×ˢ Ioi (0:ℝ)) (S : Scene) (p : Atom) :
    {q ∈ raw ω | pred S p q}.Finite := by
  obtain ⟨F,hf⟩ := Late.Frame.exists_fit S.compact S.solid
  refine (ha.locally_finite ((near_bounded F hΩ (F.center p.1) (2*F.R)).prod
    (isCompact_Icc (a := (0:ℝ)) (b := p.2)).isBounded)).subset ?_
  rintro q ⟨hq,ht,hc⟩
  exact ⟨hq,⟨(hs hq).1,centers_close hf (sym S hc)⟩,(show 0 < q.2 from (hs hq).2).le,ht.le⟩

/-- A scene with the same material used for the bounded two-layer readout.
Its positive time field is unused by the geometric tests. -/
def observer (S : Scene) (F : Late.Frame) (hΩ : MeasurableSet Ω) (ht : Turns Ω)
    (z : Point) : Scene :=
  {S with F := nearPoses F Ω z (5*F.R), borel := near_meas _ hΩ _ _,
          bounded := near_bounded _ ht _ _}

def target (S : Scene) (F : Late.Frame) (hΩ : MeasurableSet Ω) (ht : Turns Ω)
    (z : Point) := covers (observer S F hΩ ht z) z

theorem target_C (hf : F.Fits S.K) (hΩ : MeasurableSet Ω) (ht : Turns Ω) (z : Point) :
    (target S F hΩ ht z).C = Ω ∩ fiber (interior S.K) z := by
  ext p
  constructor
  · exact fun h => ⟨h.1.1,h.2⟩
  · rintro ⟨hp,hz⟩
    have h := near hf (p := p) (z := z) (image_mono interior_subset hz)
    exact ⟨⟨hp,(euclid_sym _ _).trans_le (h.trans (by linarith [hf.bound]))⟩,hz⟩

theorem target_encloses (hf : F.Fits S.K) (hΩ : MeasurableSet Ω) (ht : Turns Ω) (z : Point) :
    (target S F hΩ ht z).Encloses Ω := by
  let Z := target S F hΩ ht z
  have h₁ (p) (hp : p ∈ Z.C) : euclid (F.center p) z ≤ F.R :=
    (euclid_sym _ _).trans_le (near hf (image_mono interior_subset hp.2))
  have h₂ (p) (hp : p ∈ Z.C ∪ Z.H) : euclid (F.center p) z ≤ 3*F.R := by
    rcases hp with hc|hh
    · linarith [h₁ _ hc,hf.bound]
    · obtain ⟨q,hq,hit⟩ := hh.2
      exact (euclid_tri _ (F.center q) _).trans
        ((add_le_add (centers_close (S := S) hf hit) (h₁ _ hq)).trans_eq (by ring))
  refine ⟨fun _ h => h.1,?_⟩
  intro p hp q hq hit
  exact ⟨hq,(euclid_tri _ (F.center p) _).trans
    ((add_le_add (centers_close (S := S) hf (sym S hit)) (h₂ _ hp)).trans_eq (by ring))⟩

end RsaFormal.ForceFront.Saturation
