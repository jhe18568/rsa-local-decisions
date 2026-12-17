import SoftShelteringPoissonRain.Saturation.Sharp

/-! # Almost-sure monotonicity for all times and finite meeting of the indicators -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Saturation
open Local Midpoint Window Late

open Filter
variable {S : Scene} {Ω : Set Pose} {t s : ℝ} {X : Sky}

theorem cut_twice (ω : Sample) (hst : s ≤ t) :
    cut (earlier s) (cut (earlier t) ω) = cut (earlier s) ω := by
  funext k
  rw [cut,cut,cut,keep_keep,inter_eq_self_of_subset_right]
  exact fun q h => (show q.2 < s from h).trans_le hst

theorem preserve_once {B : Set State} (hb : MeasurableSet (cfg ⁻¹' B))
    {P : Sky → Prop}
    (hc : ∀ u, 0 ≤ u → ∀ A : Set Sample, MeasurableSet A →
      ((∀ᵐ ω ∂law Ω, cut (earlier u) ω ∈ A → P (raw ω)) ↔
        ∀ᵐ x ∂old Ω u, x ∈ A → seen S (raw x) ∈ B))
    (hs : 0 ≤ s) (hst : s ≤ t) :
    ∀ᵐ ω ∂law Ω, seen S (past s (raw ω)) ∈ B → seen S (past t (raw ω)) ∈ B := by
  let A := {x | seen S (raw x) ∈ B}
  have ha : MeasurableSet A := seen_meas S hb
  have h₁ := (hc s hs A ha).mpr (Eventually.of_forall fun _ h => h)
  have h₂ := (hc t (hs.trans hst) _ (ha.preimage (cut_meas (earlier_meas s)))).mp
    (show ∀ᵐ ω ∂law Ω, cut (earlier t) ω ∈ cut (earlier s) ⁻¹' A → P (raw ω) by
      simpa only [mem_preimage,fun ω => cut_twice ω hst] using h₁)
  have he := (cut_law_raw (intensity Ω) (earlier_meas t)).quasiMeasurePreserving.ae h₂
  simpa only [A,mem_preimage,mem_ofPred_eq,fun ω => cut_twice ω hst,raw_cut,
    past,law] using he

theorem match_left (h : RegularRain S Ω X) (hst : s < t) :
    ∃ r : ℚ, s < (r:ℝ) ∧ (r:ℝ) < t ∧ seen S (past r X) = seen S (past t X) := by
  have he (A : State) (ha : A ⊆ seen S (past t X)) :
      ∃ r : ℚ, s < (r:ℝ) ∧ (r:ℝ) < t ∧ A ⊆ seen S (past r X) := by
    induction A using Finset.induction_on with
    | empty =>
      obtain ⟨r,hr⟩ := exists_rat_btwn hst
      exact ⟨r,hr.1,hr.2,Finset.empty_subset _⟩
    | @insert p A hp ih =>
      obtain ⟨r,hs,hr,hh⟩ := ih ((Finset.subset_insert _ _).trans ha)
      obtain ⟨hf,u,hu,ht⟩ := (before_mem h).mp (ha (Finset.mem_insert_self _ _))
      obtain ⟨q,hq,hqt⟩ := exists_rat_btwn (max_lt hr ht)
      obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hq
      exact ⟨q,hs.trans h₁,hqt,Finset.insert_subset
        ((before_mem h).mpr ⟨hf,u,hu,h₂⟩) (hh.trans (seen_mono h h₁.le))⟩
  obtain ⟨r,hs,ht,he⟩ := he _ (Finset.Subset.refl _)
  exact ⟨r,hs,ht,Finset.Subset.antisymm (seen_mono h ht.le) he⟩

theorem simultaneous {B : Set State}
    (hh : ∀ s t, 0 ≤ s → s ≤ t → ∀ᵐ ω ∂law Ω,
      seen S (past s (raw ω)) ∈ B → seen S (past t (raw ω)) ∈ B)
    (hΩ : MeasurableSet Ω) :
    ∀ᵐ ω ∂law Ω, ∀ s t, 0 ≤ s → s ≤ t →
      seen S (past s (raw ω)) ∈ B → seen S (past t (raw ω)) ∈ B := by
  have hr (a b : ℚ) : ∀ᵐ ω ∂law Ω, 0 ≤ (a:ℝ) → (a:ℝ) ≤ b →
      seen S (past a (raw ω)) ∈ B → seen S (past b (raw ω)) ∈ B := by
    by_cases h : 0 ≤ (a:ℝ) ∧ (a:ℝ) ≤ b
    · exact (hh _ _ h.1 h.2).mono fun _ e _ _ => e
    · exact Eventually.of_forall fun _ h₁ h₂ => (h ⟨h₁,h₂⟩).elim
  filter_upwards [regular S hΩ,ae_all_iff.mpr fun a => ae_all_iff.mpr (hr a)] with ω h hw
  intro s t hs hst
  rcases hst.eq_or_lt with rfl|hlt
  · exact id
  obtain ⟨b,hb,_,he⟩ := match_left h hlt
  rw [← he]
  rcases hs.eq_or_lt with rfl|hs
  · simpa only [Rat.cast_zero] using hw 0 b (by simp) (by simpa using hb.le)
  obtain ⟨a,ha,ha',he'⟩ := match_left h hs
  rw [← he']
  exact hw a b ha.le (ha'.trans hb).le

namespace Zone
variable (Z : Zone S)

theorem sure_eq (Y : State) : Z.sure Y = event (Z.I ∪ Z.G) Y := by
  by_cases hi : Y ∈ Z.I
  · have hg : Y ∉ Z.G := fun h => h.1.ne' (Z.hit_closed hi)
    simp [sure,event,indicator,hi,hg]
  · simp [sure,event,indicator,hi]

def upper (Y : State) := 1 - event Z.L Y

theorem pathwise (hΩ : MeasurableSet Ω) (he : Z.Encloses Ω) :
    ∀ᵐ ω ∂law Ω,
      MonotoneOn (fun t => Z.sure (seen S (past t (raw ω)))) (Ici 0) ∧
      AntitoneOn (fun t => Z.upper (seen S (past t (raw ω)))) (Ici 0) ∧
      ∀ᶠ t in atTop, Z.sure (seen S (past t (raw ω))) = event Z.I (seen S (raw ω)) ∧
        Z.upper (seen S (past t (raw ω))) = event Z.I (seen S (raw ω)) := by
  have h₁ := simultaneous (S := S) (B := Z.I ∪ Z.G) (fun _ _ hs hst =>
    preserve_once (Z.I_meas.union Z.G_meas) (P := struck S Z.C)
      (fun _ hu _ => Z.sharp_lower hΩ he hu) hs hst) hΩ
  have h₂ := simultaneous (S := S) (B := Z.L) (fun _ _ hs hst =>
    preserve_once Z.L_meas (P := fun X => ¬ struck S Z.C X)
      (fun _ hu _ => Z.sharp_upper hΩ he hu) hs hst) hΩ
  have hm {A : Set State} {Y Y'} (h : Y ∈ A → Y' ∈ A) : event A Y ≤ event A Y' := by
    by_cases ha : Y ∈ A
    · simp [event,ha,h ha]
    · by_cases hb : Y' ∈ A <;> simp [event,ha,hb]
  filter_upwards [regular S hΩ,h₁,h₂,cleared hΩ he.1 (he.2.mono subset_union_left)
    Z.meas] with ω hr hL hU hz
  refine ⟨?_,?_,?_⟩
  · intro s hs t _ hst
    simp only [sure_eq]
    exact hm (hL _ _ hs hst)
  · intro s hs t _ hst
    exact sub_le_sub_left (hm (hU _ _ hs hst)) _
  · filter_upwards [stabilizes hr] with t ht
    rw [ht]
    have hv : Z.v (seen S (raw ω)) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hz)
    by_cases h : Z.hit (seen S (raw ω)) <;>
      simp [sure,upper,event,I,G,L,h,hv,indicator]

end Zone
end RsaFormal.ForceFront.Saturation
