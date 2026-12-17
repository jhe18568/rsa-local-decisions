import SoftShelteringPoissonRain.Saturation.Neighborhood

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Saturation
open Local Midpoint Window Late

open SoftSheltering Filter
open RsaFormal.ForceFront.Late.Frame
variable {S U : Scene} {F : Late.Frame} {Ω : Set Pose} {t : ℝ}

variable {D H : Set Pose}

/-- The actual positive residual mass event using *all* accepted
exterior poses. No local window or capacity is part of its definition. -/
def activeOutside (S : Scene) (H : Set Pose) (X : Sky) :=
  0 < poseMeasure {p ∈ H | (p,0) ∈ legalFuture S (positions S X)}

def outsideProbability (S : Scene) (D H : Set Pose) (t : ℝ) :=
  (old D t).real {ω | activeOutside S H (raw ω)}

theorem active_meas (S : Scene) (hH : MeasurableSet H) :
    MeasurableSet {ω | activeOutside S H (raw ω)} := by
  have h : MeasurableSet {z : Sample × Pose | z.2 ∈ H ∧
      (z.2,0) ∈ legalFuture S (positions S (raw z.1))} :=
    (hH.preimage measurable_snd).inter
      ((legalFuture_meas S).preimage (measurable_fst.prodMk
        (measurable_snd.prodMk measurable_const)))
  exact measurableSet_lt measurable_const (measurable_measure_prodMk_left (ν := poseMeasure) h)

theorem protect (S : Scene) (hD : MeasurableSet D) (ht : Turns D)
    (hH : Bornology.IsBounded H) (hs : H ⊆ D) :
    ∃ U : Scene, S.K = U.K ∧ H ⊆ U.F ∧ U.F ⊆ D ∧ Shield U D H := by
  obtain ⟨F,hf⟩ := Late.Frame.exists_fit S.compact S.solid
  obtain ⟨r,hr⟩ := hH.isCompact_closure.bddAbove_image
    ((euclid_cont 0).comp F.center_cont).continuousOn
  let U : Scene := ⟨S.K,S.compact,S.solid,nearPoses F D 0 (2*F.R+r),
    near_meas _ hD _ _,near_bounded _ ht _ _,S.T,S.pos⟩
  have hb (p) (hp : p ∈ H) : euclid (F.center p) 0 ≤ r := hr ⟨p,subset_closure hp,rfl⟩
  refine ⟨U,rfl,fun _ hp => ⟨hs hp,(hb _ hp).trans
    (le_add_of_nonneg_left (mul_nonneg (by norm_num) hf.bound))⟩,fun _ h => h.1,?_⟩
  intro p hp q hq hit
  exact ⟨hq,(euclid_tri _ (F.center p) _).trans
    (add_le_add (centers_close hf (sym S hit)) (hb p hp))⟩

theorem outside_eq (hk : S.K = U.K) (hD : MeasurableSet D) (hH : MeasurableSet H)
    (hs : H ⊆ U.F) (hg : Shield U D H) (t : ℝ) :
    outsideProbability S D H t = now U D t (Zone.event (openSet U H)) := by
  rw [outsideProbability,now,expect_event _ _ (open_meas U hH)]
  apply measureReal_congr
  filter_upwards [old_regular U hD t] with x hx
  have hlegal : legalFuture S (positions S (raw x)) = legalFuture U (positions U (raw x)) := by
    simp only [positions,winners_eq hk,legalFuture,Scene.collide,Scene.material,hk]
  have eq : {p ∈ H | (p,0) ∈ legalFuture S (positions S (raw x))} = H ∩ free U (seen U (raw x)) := by
    rw [hlegal]
    exact Set.ext fun p => and_congr_right fun hp =>
      legalFuture_iff (p := (p,0)) hg hx hp (hs hp)
  apply propext
  change activeOutside S H (raw x) ↔ 0 < U.window.μ (H ∩ free U (seen U (raw x)))
  rw [activeOutside,eq,local_measure (inter_subset_left.trans hs)]

/-- A fixed exterior D with a common rule, plus a bounded Borel H
containing all possible direct competitors. No uniform lower bound on
the target volumes or acceptance rates is needed. -/
theorem fixed_exterior {ι : Type*} [Nonempty ι] {V : ι → Scene}
    (Z : ∀ i, Zone (V i)) (hD : MeasurableSet D) (ht : Turns D)
    (hH : MeasurableSet H) (hb : Bornology.IsBounded H) (hs : H ⊆ D)
    (he : ∀ i, (Z i).Encloses (D ∪ (Z i).C))
    (hd : ∀ i, SameOutside (V i) S D) (hh : ∀ i, (Z i).H ⊆ H) :
    (∀ t, (⨆ i, (Z i).undecided (D ∪ (Z i).C) t) ≤ outsideProbability S D H t) ∧
    Tendsto (outsideProbability S D H) atTop (nhds 0) ∧
    Tendsto (fun t => ⨆ i, (Z i).undecided (D ∪ (Z i).C) t) atTop (nhds 0) := by
  obtain ⟨U,hk,hu,hf,hg⟩ := protect S hD ht hb hs
  have hx (i) : SameOutside (V i) U D := by
    intro p hp q hq
    simpa only [Scene.collide,Scene.material,hk] using hd i p hp q hq
  have h := uniform_exterior Z hD hH hu hf hg he hx hh
  rw [show outsideProbability S D H = fun t => now U D t (Zone.event (openSet U H)) from
    funext (outside_eq hk hD hH hu hg)]
  exact ⟨h.1,vanishing hD hf hH hg,h.2⟩

end RsaFormal.ForceFront.Saturation
