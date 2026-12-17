import SoftShelteringPoissonRain.Front.Volterra

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical

namespace RsaFormal.ForceFront
open Window

section Support

variable {P : Type*} [MeasurableSpace P] {D : Set (Drop P)}

theorem accepted_inside (C : Collision P) {a : Record P} (h : inside D a)
    (U : Set (Drop P)) : inside D (accepted C U a) :=
  (subrow_all _ _ (· ∈ D)).mpr fun i _ => h i

theorem accepted_all (C : Collision P) {a : Record P} (h : inside D a) :
    accepted C D a = accepted C univ a := by
  have he : winners C D a.2 = winners C univ a.2 := by
    apply (greedy_unique C univ a.2).choose_spec.2
    intro i
    rw [wins C D a.2 i]
    simp only [h i,mem_univ]
  rw [accepted,accepted,he]

theorem process_inside [Inhabited P] (μ : Measure (Drop P)) [IsFiniteMeasure μ]
    (hm : MeasurableSet D) (ha : ∀ᵐ q ∂μ, q ∈ D) :
    ∀ᵐ a ∂process μ, inside D a := by
  have hz : μ Dᶜ = 0 := ae_iff.mp ha
  have hv : ∀ᵐ a ∂process μ, a ∈ voidEvent Dᶜ := by
    rw [ae_iff_prob_eq_one (void_meas hm.compl).mem]
    change process μ (voidEvent Dᶜ) = 1
    rw [process_void _ hm.compl, Measure.real,hz]
    simp
  exact hv.mono fun _ h i => not_not.mp (h i)

end Support

namespace Scene

variable (S : Scene)

theorem raw_support :
    ∀ᵐ a ∂process S.window.spacetime, inside (S.F ×ˢ Ioo 0 S.T) a := by
  apply process_inside _ (S.borel.prod measurableSet_Ioo)
  have hp : ∀ᵐ p ∂S.window.μ, p ∈ S.F := ae_restrict_mem S.borel
  exact ((Measure.quasiMeasurePreserving_fst (ν := S.window.time)).ae hp).and S.window.ae_time

/-- No drop is activated at the initial cut, for any query. -/
theorem initial (g : Mark Pose) {x : ℝ} (hx : ∀ p ∈ S.F, x ≤ S.window.left p)
    (b : S.window.Query) : response g x b = 1 := by
  have he : (fun a => score g x b (accepted S.window.C (active x b) a))
      =ᵐ[process S.window.spacetime] fun _ => 1 := by
    filter_upwards [S.raw_support] with a ha
    have hw : winners S.window.C (active x b) a.2 = ∅ := by
      ext i
      rw [wins _ _ _ i]
      simp [active,(hx _ (ha i).1).not_gt]
    rw [accepted,hw]
    simp [score,inside,subrow,marks]
    exact Finset.prod_eq_one fun i _ => Fin.elim0 i
  rw [response,responseN,lintegral_congr_ae he]
  simp

/-- Pure RSA on the whole finite rain. -/
def rsa (a : Record Pose) := accepted S.window.C univ a

theorem rsa_meas : Measurable S.rsa := measurable_accepted _ _ MeasurableSet.univ

theorem terminal_table (g : Mark Pose) {y : ℝ} (hy : ∀ p ∈ S.F, S.window.right p < y) :
    responseN g y S.window.full =
      ∫⁻ a, marks g (S.rsa a) ∂process S.window.spacetime := by
  apply lintegral_congr_ae
  filter_upwards [S.raw_support] with a ha
  have he : inside (eligible y S.window.full) a := fun i =>
    ⟨(ha i).2,hy _ (ha i).1,rfl⟩
  have hd : inside (active y S.window.full) a := fun i => eligible_active _ _ (he i)
  rw [accepted_all S.window.C hd, score, ite_eq_left (accepted_inside S.window.C he univ)]
  rfl

/-- A Borel zero mark for testing whether at least one acceptance hits B. -/
def miss {B : Set Pose} (hB : MeasurableSet B) : Mark Pose where
  val q := if q.1 ∈ B then 0 else 1
  meas := Measurable.ite (hB.preimage measurable_fst) measurable_const measurable_const
  bounds q := by split <;> simp

def hitEvent (B : Set Pose) := {a | ∃ i, ((S.rsa a).2 i).1 ∈ B}

theorem miss_event {B : Set Pose} (hB : MeasurableSet B) :
    MeasurableSet (S.hitEvent B)ᶜ := by
  have he : (S.hitEvent B)ᶜ = S.rsa ⁻¹' voidEvent (Prod.fst ⁻¹' B) := by
    ext a
    simp [hitEvent,voidEvent]
  rw [he]
  exact (void_meas (hB.preimage measurable_fst)).preimage S.rsa_meas

/-- The complement of the terminal response reads a genuine acceptance
probability. Mutual exclusion in B is unnecessary for this event. -/
theorem terminal_hit {y : ℝ} (hy : ∀ p ∈ S.F, S.window.right p < y)
    {B : Set Pose} (hB : MeasurableSet B) :
    1 - response (miss hB) y S.window.full =
      (process S.window.spacetime).real (S.hitEvent B) := by
  have h (a : Record Pose) : marks (miss hB) (S.rsa a) =
      (S.hitEvent B)ᶜ.indicator 1 a := by
    by_cases ha : a ∈ S.hitEvent B
    · rw [indicator_of_notMem (notMem_compl_iff.mpr ha)]
      obtain ⟨i,hi⟩ := ha
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [miss,hi])
    · rw [indicator_of_mem (mem_compl ha),Pi.one_apply]
      exact Finset.prod_eq_one fun i _ => by
        have hn : ((S.rsa a).2 i).1 ∉ B := fun hi => ha ⟨i,hi⟩
        simp [miss,hn]
  rw [response, S.terminal_table _ hy]
  simp_rw [h]
  rw [lintegral_indicator_one (S.miss_event hB), ← measureReal_def,
    measureReal_compl (MeasurableSet.compl_iff.mp (S.miss_event hB)),probReal_univ]
  ring

/-- Each pose has a neighbourhood in which all pairs hit. Compactness of
the domain closure gives a *finite* cover even for a nonclosed F. -/
theorem cells : ∃ (U : Pose → Set Pose) (t : Finset Pose),
    (∀ p ∈ S.F, ∃ i ∈ t, p ∈ U i) ∧
    ∀ i p q, p ∈ U i → q ∈ U i → S.window.C.hit p q := by
  have h (p : Pose) : ∃ A : Set Pose, IsOpen A ∧ p ∈ A ∧
      ∀ r s, r ∈ A → s ∈ A → S.window.C.hit r s := by
    have hh : S.collide p p := by
      obtain ⟨z,hz⟩ := S.solid.image (SoftSheltering.poseMotion p).apply
      exact not_disjoint_iff.mpr ⟨z,hz,hz⟩
    obtain ⟨U,V,hu,hv,hp,hq,he⟩ := isOpen_prod_iff.mp S.open_collision p p hh
    exact ⟨U ∩ V,hu.inter hv,⟨hp,hq⟩,fun r s hr hs => @he (r,s) ⟨hr.1,hs.2⟩⟩
  choose U ho hu hh using h
  obtain ⟨t,ht⟩ := S.bounded.isCompact_closure.elim_finite_subcover U ho
    (fun p _ => mem_iUnion.mpr ⟨p,hu p⟩)
  refine ⟨U,t,fun p hp => ?_,hh⟩
  obtain ⟨i,hi,hp'⟩ := mem_iUnion₂.mp (ht (subset_closure hp))
  exact ⟨i,hi,hp'⟩

theorem packing : ∃ N : ℕ, ∀ a : Record Pose, compatible S.window.C a →
    (∀ i, (a.2 i).1 ∈ S.F) → a.1 ≤ N := by
  obtain ⟨U,t,hc,hh⟩ := S.cells
  refine ⟨t.card,fun a ha hf => ?_⟩
  have h (i) : ∃ j : ↥t, (a.2 i).1 ∈ U j := by
    obtain ⟨j,hj,hj'⟩ := hc _ (hf i)
    exact ⟨⟨j,hj⟩,hj'⟩
  choose f hw using h
  have hi : Function.Injective f := by
    intro i j e
    by_contra ne
    exact ha i j ne (hh _ _ _ (hw i) (e.symm ▸ hw j))
  simpa using Fintype.card_le_of_injective f hi

/-- Equality at one cut pins down the entire family. Each contributing
insertion removes at least one cell from the cover of full-clock poses.
Thus even a uniform bound on competitors is not needed. -/
theorem unique (g : Mark Pose) (M : S.window.Family) {x₀ : ℝ}
    (hx : ∀ p ∈ S.F, x₀ ≤ S.window.left p)
    (hi : ∀ b, M x₀ b = 1)
    (he : ∀ x y : ℝ, x ≤ y → ∀ b, M y b = E x y b * M x b +
      ∫ r in x..y, E r y b * S.gain g M r b) :
    M = response g := by
  obtain ⟨U,t,hc,hh⟩ := S.cells
  have aux (s : Finset Pose) (b : S.window.Query)
      (hs : ∀ p ∈ S.F, b p = S.window.T → ∃ i ∈ s, p ∈ U i) :
      ∀ y, M y b = response g y b := by
    induction s using Finset.strongInductionOn generalizing b with
    | _ s ih =>
      have hgain (r) : S.gain g M r b = S.gain g (response g) r b := by
        rw [S.gain_eq, S.gain_eq]
        apply integral_congr_ae
        filter_upwards with z
        dsimp only
        split
        · rename_i hz
          let p := atEdge S.hi r z
          obtain ⟨i,his,hp⟩ := hs p hz.1 hz.2
          apply integral_congr_ae
          filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := 0) (b := S.T))]
            with u hu
          congr 1
          apply ih (s.erase i) (Finset.erase_ssubset his) (b.cut (p,u)) _ r
          intro q hq hfull
          obtain ⟨hfull',hn⟩ := (b.cut_full (q := (p,u)) hu q).mp hfull
          obtain ⟨j,hjs,hj⟩ := hs q hq hfull'
          have ne : j ≠ i := fun hji => hn (hh i q p (hji ▸ hj) hp)
          exact ⟨j,Finset.mem_erase.mpr ⟨ne,hjs⟩,hj⟩
        · rfl
      intro y
      rcases le_total x₀ y with h|h
      · rw [he _ _ h, S.spatial_integral g h b, hi, S.initial g hx]
        simp_rw [hgain]
      · have H := he _ _ h b
        have H' := S.spatial_integral g h b
        rw [hi] at H
        rw [S.initial g hx] at H'
        simp_rw [hgain] at H
        exact mul_left_cancel₀ (E_pos _ _ _).ne' (add_right_cancel (H.symm.trans H'))
  funext x b
  exact aux t b (fun p hp _ => hc p hp) x

end Scene
end RsaFormal.ForceFront
