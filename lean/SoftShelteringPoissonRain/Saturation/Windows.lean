import SoftShelteringPoissonRain.Saturation.Rain

/-! # The raw process seen in every finite-intensity window -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Saturation
open Local Midpoint Window Late

theorem shell_sep {i j} (hn : i ≠ j) : shell i ⊆ (shell j)ᶜ :=
  fun _ h hj => hn (Eq.trans (Eq.symm h) hj)

theorem tag_law (μ : Measure Atom) [IsFiniteMeasure μ] :
    MeasurePreserving tag (process μ) (spray μ) := by
  refine ⟨tag_meas,Measure.eq_infinitePi _ ?_⟩
  intro s t ht
  rw [Measure.map_apply tag_meas (MeasurableSet.pi s.countable_toSet (fun i _ => ht i))]
  induction s using Finset.induction_on generalizing μ with
  | empty => simp
  | @insert i s hi ih =>
    have hsub (j) (hj : j ∈ s) : shell j ⊆ (shell i)ᶜ :=
      shell_sep (by rintro rfl; exact hi hj)
    have he : tag ⁻¹' (↑(insert i s) : Set ℕ).pi t =
        split (shell i) ⁻¹' (t i ×ˢ (tag ⁻¹' (s : Set ℕ).pi t)) := by
      ext a
      change (∀ j ∈ (↑(insert i s) : Set ℕ), tag a j ∈ t j) ↔
        keep (shell i) a ∈ t i ∧ ∀ j ∈ (s : Set ℕ), tag (keep (shell i)ᶜ a) j ∈ t j
      have hk (j) (hj : j ∈ s) : tag (keep (shell i)ᶜ a) j = tag a j := by
        rw [tag,keep_keep,inter_eq_self_of_subset_right (hsub _ hj)]
        rfl
      simp only [Finset.mem_coe,Finset.mem_insert]
      exact ⟨fun h => ⟨h i (.inl rfl),fun j hj => (hk j hj).symm ▸ h j (.inr hj)⟩,
        fun h j hj => hj.elim (by rintro rfl; exact h.1) (fun e => hk j e ▸ h.2 j e)⟩
    rw [he,(split_law μ (shell_meas i)).measure_preimage
      ((ht i).prod ((MeasurableSet.pi s.countable_toSet (fun j _ => ht j)).preimage
        tag_meas)).nullMeasurableSet,Measure.prod_prod,ih,Finset.prod_insert hi]
    refine congrArg (process (part μ i) (t i) * ·) (Finset.prod_congr rfl fun j hj => ?_)
    have h : part (μ.restrict (shell i)ᶜ) j = part μ j :=
      Measure.restrict_restrict_of_subset (hsub j hj)
    simp only [h]

theorem cut_law_raw (μ : Measure Atom) [IsFiniteMeasureOnCompacts μ] {D : Sky}
    (hd : MeasurableSet D) :
    MeasurePreserving (cut D) (spray μ) (spray (μ.restrict D)) := by
  refine ⟨cut_meas hd,?_⟩
  unfold spray cut
  rw [Measure.infinitePi_map_pi _ (f := fun _ => keep D) (fun _ => keep_meas hd)]
  congr 1
  funext i
  rw [(keep_law _ hd).map_eq]
  have he : (part μ i).restrict D = part (μ.restrict D) i := by
    rw [part,part,Measure.restrict_restrict hd,Measure.restrict_restrict (shell_meas i),inter_comm]
  simp only [he]

/-- Transfer any measurable event of the rain clipped to D to a single
labelled Poisson row, even when the total spacetime volume is infinite. -/
theorem window_law (μ : Measure Atom) [IsFiniteMeasureOnCompacts μ]
    {D : Sky} [IsFiniteMeasure (μ.restrict D)] (hd : MeasurableSet D)
    {A : Set Sample} (ha : MeasurableSet A) :
    spray μ (cut D ⁻¹' A) = process (μ.restrict D) (tag ⁻¹' A) :=
  ((cut_law_raw μ hd).measure_preimage ha.nullMeasurableSet).trans
    ((tag_law _).measure_preimage ha.nullMeasurableSet).symm

theorem window_ae (μ : Measure Atom) [IsFiniteMeasureOnCompacts μ]
    {D : Sky} [IsFiniteMeasure (μ.restrict D)] (hd : MeasurableSet D)
    {A : Set Sample} (ha : MeasurableSet A)
    (he : ∀ᵐ a ∂process (μ.restrict D), tag a ∈ A) :
    ∀ᵐ ω ∂spray μ, cut D ω ∈ A := by
  rw [ae_iff] at he ⊢
  exact (window_law μ hd ha.compl).trans he

end RsaFormal.ForceFront.Saturation
