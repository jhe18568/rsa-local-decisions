import SoftShelteringPoissonRain.Saturation.Interval

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Saturation
open Local Midpoint Window Late

open Filter
variable {S U : Scene} {D Ω H : Set Pose} {X : Sky}

/-- The same physical proposals are retained on the subdomain. -/
theorem subdomain_law (hD : MeasurableSet D) (hs : D ⊆ Ω) (t : ℝ) :
    MeasurePreserving (cut (Prod.fst ⁻¹' D)) (old Ω t) (old D t) := by
  have he : ((intensity Ω).restrict (earlier t)).restrict (Prod.fst ⁻¹' D) =
      (intensity D).restrict (earlier t) := by
    rw [intensity,intensity,Measure.restrict_restrict (earlier_meas t),
      Measure.restrict_restrict (hD.preimage measurable_fst),Measure.restrict_restrict (earlier_meas t)]
    congr 1
    ext p
    simp only [mem_inter_iff,mem_preimage,mem_prod]
    exact ⟨fun h => ⟨h.2.1,h.1,h.2.2.2⟩,fun h => ⟨h.2.1,h.1,hs h.2.1,h.2.2⟩⟩
  have h := cut_law_raw ((intensity Ω).restrict (earlier t)) (hD.preimage measurable_fst)
  simpa only [he] using h

/-- The two rules need agree only on pairs in the fixed exterior. -/
def SameOutside (S U : Scene) (D : Set Pose) :=
  ∀ p ∈ D, ∀ q ∈ D, S.collide p q ↔ U.collide p q

theorem delete_unused (hd : SameOutside S U D)
    (h : Causal S X) (h' : Causal U (X ∩ (Prod.fst ⁻¹' D)))
    (hm : ∀ p ∈ winnersAt S X, p.1 ∈ D) :
    winnersAt S X = winnersAt U (X ∩ (Prod.fst ⁻¹' D)) := by
  let R := X ∩ (Prod.fst ⁻¹' D)
  have he : ∀ p ∈ R, chosen S X p ↔ chosen U R p := by
    apply unique_decisions h'
    intro p hp
    rw [decision h hp.1]
    constructor
    · exact fun b q hq hc => b q hq.1 ⟨hc.1,(hd _ hp.2 _ hq.2).mpr hc.2⟩
    · intro b q hq hc ha
      have he := hm q ⟨hq,ha⟩
      exact b q ⟨hq,he⟩ ⟨hc.1,(hd _ hp.2 _ he).mp hc.2⟩ ha
  ext p
  exact ⟨fun hp => ⟨⟨hp.1,hm _ hp⟩,(he p ⟨hp.1,hm _ hp⟩).mp hp.2⟩,
    fun hp => ⟨hp.1.1,(he p hp.1).mpr hp.2⟩⟩

namespace Zone
variable (Z : Zone S)

/-- Coupling for one member of the family. Only an upper bound is used
on the common direct-competitor region. -/
theorem outside_path (he : Z.Encloses (D ∪ Z.C))
    (hd : SameOutside S U D) (hh : Z.H ⊆ H) (hu : H ⊆ U.F) (hs : U.F ⊆ D)
    (hx : RegularRain S (D ∪ Z.C) X) (hy : RegularRain U D (X ∩ (Prod.fst ⁻¹' D)))
    (ha : seen S X ∈ Z.A) : remains U H (X ∩ (Prod.fst ⁻¹' D)) := by
  have hn : ¬ struck S Z.C X := fun h => ha.1.ne' (Z.hit_closed ((Z.hit_seen hx).mpr h))
  have hem := delete_unused hd hx.1 hy.1
    (fun p hp => ((hx.2.2 hp.1).1).resolve_right fun hc => hn ⟨p,hp,hc⟩)
  have hsub : Z.D (seen S X) ⊆ H ∩ free U (seen U (X ∩ (Prod.fst ⁻¹' D))) := by
    intro p hp
    have hp' := hu (hh hp.1)
    refine ⟨hh hp.1,hp',?_⟩
    intro q hq hit
    obtain ⟨hq',t,ht⟩ := (seen_mem hy).mp hq
    rw [← hem] at ht
    have hhit := (hd p (hs hp') q (hs hq')).mpr hit
    have hqf := he.2 p (.inr hp.1) q (.inl (hs hq')) hhit
    exact hp.2.2 q ((seen_mem hx).mpr ⟨hqf,t,ht⟩) hhit
  have hj := Z.D_positive ha.2
  rw [local_measure (B := Z.D (seen S X)) (inter_subset_left.trans Z.H_sub)] at hj
  rw [remains,local_measure (inter_subset_left.trans hu)]
  exact hj.trans_le (measure_mono hsub)

theorem outside_bound (hD : MeasurableSet D) (he : Z.Encloses (D ∪ Z.C))
    (hd : SameOutside S U D) (hh : Z.H ⊆ H) (hu : H ⊆ U.F) (hs : U.F ⊆ D)
    (hH : MeasurableSet H) (t : ℝ) :
    Z.undecided (D ∪ Z.C) t ≤ now U D t (event (openSet U H)) := by
  have h := subdomain_law hD (subset_union_left (t := Z.C)) t
  rw [undecided,now,now,expect_event _ _ Z.A_meas,expect_event _ _ (open_meas _ hH),
    measureReal_def,measureReal_def,← h.measure_preimage
      (seen_meas U (open_meas _ hH)).nullMeasurableSet]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [old_regular S (hD.union Z.meas) t,
    h.quasiMeasurePreserving.ae (old_regular U hD t)] with x hx hy
  rw [raw_cut] at hy
  intro ha
  change remains U H (raw (cut (Prod.fst ⁻¹' D) x))
  rw [raw_cut]
  exact Z.outside_path he hd hh hu hs hx hy ha

end Zone

theorem uniform_exterior {ι : Type*} [Nonempty ι] {S : ι → Scene}
    (Z : ∀ i, Zone (S i)) (hD : MeasurableSet D)
    (hH : MeasurableSet H) (hu : H ⊆ U.F) (hs : U.F ⊆ D) (hg : Shield U D H)
    (he : ∀ i, (Z i).Encloses (D ∪ (Z i).C))
    (hd : ∀ i, SameOutside (S i) U D) (hh : ∀ i, (Z i).H ⊆ H) :
    (∀ t, (⨆ i, (Z i).undecided (D ∪ (Z i).C) t) ≤ now U D t (Zone.event (openSet U H))) ∧
    Tendsto (fun t => ⨆ i, (Z i).undecided (D ∪ (Z i).C) t) atTop (nhds 0) := by
  have hb (t i) := (Z i).outside_bound hD (he i) (hd i) (hh i) hu hs hH t
  have upper (t) := ciSup_le (hb t)
  refine ⟨upper,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (vanishing hD hs hH hg) ?_ upper⟩
  intro t
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact (expect_nn (S i) _ (Zone.event_unit (Z i).A_meas)).trans
    (le_ciSup ⟨_,by rintro _ ⟨j,rfl⟩; exact hb t j⟩ i)

end RsaFormal.ForceFront.Saturation
