import SoftShelteringPoissonRain.DiskDecision.Angles

/-! # One forecasting version measurable from the accepted centers alone -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


def centers (z : Point) (t : ℝ) (ω : Sample) :=
  Prod.snd '' positions (arena z) (raw (arrivals t ω))

abbrev centerInfo (z : Point) (t : ℝ) := information (centers z t)
abbrev planarHistory (t : ℝ) := information (fun ω => planeTrace (raw (arrivals t ω)))

theorem centers_eq (z t ω) :
    centers z t ω = Prod.fst '' acceptedTrace z (planeTrace (raw (arrivals t ω))) := by
  rw [erase_winners,centers,positions,planeTrace,image_image,image_image]
  rfl

theorem center_order (z t) :
    centerInfo z t ≤ poseInfo z t ∧ centerInfo z t ≤ planarHistory t ∧
    planarHistory t ≤ rainHistory t := by
  refine ⟨forget_info _ (fun P : Set Pose => Prod.snd '' P),?_,forget_info _ planeTrace⟩
  let f := fun D : Set Drop => Prod.fst '' acceptedTrace z D
  have he : centers z t = f ∘ (fun ω => planeTrace (raw (arrivals t ω))) :=
    funext (centers_eq z t)
  rw [centerInfo,he]
  exact forget_info _ f

def zeroed (ω : Sample) : Sample := fun k => applyRow zeroAngle (ω k)

theorem zeroed_meas : Measurable zeroed :=
  Measurable.of_eval fun k => (applyRow_meas
    ((measurable_const.prodMk measurable_fst.snd).prodMk measurable_snd)).comp
      (measurable_pi_apply k)

theorem raw_zeroed (ω) : raw (zeroed ω) = zeroAngle '' raw ω := by
  rw [raw,raw,image_iUnion]
  exact iUnion_congr fun k => Set.range_comp zeroAngle (ω k).2

theorem arrivals_zeroed (t ω) :
    raw (arrivals t (zeroed ω)) = zeroAngle '' raw (arrivals t ω) := by
  rw [arrivals,raw_cut,raw_cut,raw_zeroed]
  ext p
  exact ⟨by rintro ⟨⟨p,hp,rfl⟩,ht⟩; exact ⟨p,⟨hp,ht⟩,rfl⟩,
    by rintro ⟨p,⟨hp,ht⟩,rfl⟩; exact ⟨⟨p,hp,rfl⟩,ht⟩⟩

def atZero (x : Point) : Pose := (0,x)

theorem zero_positions (z X) :
    positions (arena z) (zeroAngle '' X) =
      atZero '' (Prod.snd '' positions (arena z) X) := by
  rw [positions,positions,zero_winners,image_image,image_image,image_image]
  rfl

theorem zero_struck (z) {X : Sky} (hs : X ⊆ space plane) :
    struck (arena z) (query z).C (zeroAngle '' X) ↔ struck (arena z) (query z).C X := by
  rw [struck,struck,zero_winners,target_set]
  constructor
  · rintro ⟨_,⟨p,hp,rfl⟩,h⟩
    exact ⟨p,hp,hs hp.1,h.2⟩
  · rintro ⟨p,hp,h⟩
    exact ⟨_,mem_image_of_mem _ hp,⟨⟨le_rfl,mul_nonneg (by norm_num) pi_pos.le⟩,trivial⟩,h.2⟩

theorem zero_legal (z) (U : Set Pose) :
    legalFuture (arena z) (atZero '' (Prod.snd '' U)) = legalFuture (arena z) U := by
  ext p
  simp only [legalFuture,mem_ofPred_eq,Disk.collision (S := arena z) rfl]
  constructor
  · exact fun h q hq => h (atZero q.2) (mem_image_of_mem atZero (mem_image_of_mem Prod.snd hq))
  · rintro h _ ⟨_,⟨q,hq,rfl⟩,rfl⟩
    exact h q hq

def centerForecast (z : Point) (t : ℝ) := forecast z t ∘ zeroed

theorem centerForecast_joint (z) :
    Measurable (fun u : ℝ × Sample => centerForecast z u.1 u.2) := by
  let g : ℝ × Sample → ℝ × Sample := fun u => (u.1,zeroed u.2)
  have hg : Measurable g := measurable_fst.prodMk (zeroed_meas.comp measurable_snd)
  change Measurable ((fun x : ℝ × Sample => forecast z x.1 x.2) ∘ g)
  exact (forecast_joint z).comp hg

theorem factor_record {α β : Type} (a : Sample → α) (b : Sample → β)
    (c : α → β) {u : Sample → Sample} {g : Sample → ℝ}
    (hu : Measurable u) (he : b ∘ u = c ∘ a) (hg : Measurable[information b] g) :
    Measurable[information a] (g ∘ u) := by
  intro B hb
  obtain ⟨A,h,hh⟩ := hg hb
  rw [preimage_comp,← hh,← preimage_comp,he,preimage_comp]
  refine ⟨c ⁻¹' A,?_,rfl⟩
  change MeasurableSet (a ⁻¹' (c ⁻¹' A))
  rw [← preimage_comp,← he,preimage_comp]
  exact MeasurableSet.preimage (show MeasurableSet (b ⁻¹' A) from h) hu

theorem centerForecast_adapted (z t) : Measurable[centerInfo z t] (centerForecast z t) := by
  have he : (fun ω => positions (arena z) (raw (arrivals t (zeroed ω)))) =
      (fun D : Set Point => atZero '' D) ∘ (centers z t) := by
    funext ω
    rw [arrivals_zeroed,zero_positions]
    rfl
  exact factor_record (centers z t) (fun ω => positions (arena z) (raw (arrivals t ω)))
    (fun D => atZero '' D) zeroed_meas he (forecast_adapted z t)

/-- Equality of the two chosen versions on one probability-one set for
every real cut time, using the physical angular support of the proposals. -/
theorem centerForecast_path (z) :
    ∀ᵐ ω ∂law plane, ∀ t, centerForecast z t ω = forecast z t ω := by
  filter_upwards [raw_inside plane_meas] with ω hs
  intro t
  have hx : raw (arrivals t ω) ⊆ space plane :=
    fun _ h => (hs ((raw_cut _ _).subset h).1).1
  rw [centerForecast,Function.comp_apply,forecast,forecast,arrivals_zeroed,replayChance,
    replayChance,zero_positions,Zone.chance,Zone.chance,Zone.next,Zone.next,zero_legal]
  simp only [zero_struck z hx]

theorem centerForecast_eq (z t) : centerForecast z t =ᵐ[law plane] forecast z t :=
  (centerForecast_path z).mono fun _ h => h t

end RsaFormal.ForceFront.DiskDecision
