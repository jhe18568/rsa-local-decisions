import SoftShelteringPoissonRain.Saturation.Neighborhood

/-! # Exhaustion at fixed finite time before passing to a terminal observable -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Saturation
open Local Midpoint Window Late

open SoftSheltering Filter
open RsaFormal.ForceFront.Late.Frame
variable {S U : Scene} {F : Late.Frame} {Ω : Set Pose} {t : ℝ}

variable {X : Sky} {D : ℕ → Set Pose} {B : Set Pose} {f : Test}

def select (D : Set Pose) (X : Sky) := X ∩ (Prod.fst ⁻¹' D)

theorem stable_ancestors (hc : Causal S X)
    (hl : ∀ p, {q ∈ X | pred S p q}.Finite)
    (hd : ∀ p ∈ X, ∀ᶠ k in atTop, p.1 ∈ D k) :
    ∀ p ∈ X, ∀ᶠ k in atTop, p ∈ select (D k) X ∧
      (chosen S X p ↔ chosen S (select (D k) X) p) := by
  refine causal_induction hc fun p hp ih => ?_
  have he : ∀ᶠ k in atTop, ∀ q ∈ {q ∈ X | pred S p q},
      q ∈ select (D k) X ∧ (chosen S X q ↔ chosen S (select (D k) X) q) :=
    (hl p).eventually_all.mpr fun q hq => ih q hq.1 hq.2
  filter_upwards [he,hd p hp] with k hk hm
  have hp' : p ∈ select (D k) X := ⟨hp,hm⟩
  refine ⟨hp',?_⟩
  rw [decision hc hp,decision (hc.sub (Y := select (D k) X) inter_subset_left) hp']
  exact ⟨fun h q hq e h' => h q hq.1 e ((hk q ⟨hq.1,e⟩).2.mpr h'),
    fun h q hq e h' => h q (hk q ⟨hq,e⟩).1 e ((hk q ⟨hq,e⟩).2.mp h')⟩

theorem stable_local (hΩ : Turns Ω) {x : Sample} (ha : Aligned x)
    (hr : RegularRain S Ω (raw x)) (ht : raw x ⊆ earlier t)
    (hd : ∀ p ∈ Ω, ∀ᶠ k in atTop, p ∈ D k) :
    ∀ᶠ k in atTop, seen S (select (D k) (raw x)) = seen S (raw x) := by
  have hs := stable_ancestors hr.1 (branching hΩ ha hr.2.2 S)
    (D := D) (fun _ h => hd _ (hr.2.2 h).1)
  let A := raw x ∩ (S.F ×ˢ Icc (0:ℝ) t)
  have hf : A.Finite := ha.locally_finite (S.bounded.prod isCompact_Icc.isBounded)
  have hh : ∀ᶠ k in atTop, ∀ p ∈ A, p ∈ select (D k) (raw x) ∧
      (chosen S (raw x) p ↔ chosen S (select (D k) (raw x)) p) :=
    hf.eventually_all.mpr (fun p hp => hs _ hp.1)
  have hx {p : Atom} (hp : p ∈ raw x) (hy : p.1 ∈ S.F) : p ∈ A :=
    ⟨hp,hy,(show 0 < p.2 from (hr.2.2 hp).2).le,(show p.2 < t from ht hp).le⟩
  filter_upwards [hh] with k hk
  ext p
  rw [seen_mem (hr.sub (Y := select (D k) (raw x)) inter_subset_left),seen_mem hr]
  refine and_congr_right fun hp => exists_congr fun s => ?_
  constructor
  · rintro ⟨hq,hc⟩
    exact ⟨hq.1,(hk _ (hx hq.1 hp)).2.mpr hc⟩
  · rintro ⟨hq,hc⟩
    have h := hk _ (hx hq hp)
    exact ⟨h.1,h.2.mp hc⟩

theorem P_select (hk : S.K = U.K) (hu : U.F ⊆ Ω) (ht : U.T = t) (hb : B ⊆ S.F)
    (hf : Reads f) (hr : LocalOn Ω B f) :
    P U f = ∫ x, f (seen S (select U.F (raw x))) ∂old Ω t := by
  subst t
  have hm := subdomain_law U.borel hu U.T
  rw [← projected hk hu hb hf hr,now,expect,← hm.map_eq,
    integral_map hm.measurable.aemeasurable (read_meas S hf).aestronglyMeasurable]
  simp only [raw_cut,select]

/-- Local convergence of ordinary empty-start RSA for any exhausting
sequence at the same time t. The finite sites need not be nested. -/
theorem prefix_limit (hΩ : MeasurableSet Ω) (hturn : Turns Ω) {L : ℕ → Scene}
    (hk : ∀ k, S.K = (L k).K) (hu : ∀ k, (L k).F ⊆ Ω) (ht : ∀ k, (L k).T = t)
    (hd : ∀ p ∈ Ω, ∀ᶠ k in atTop, p ∈ (L k).F)
    (hb : B ⊆ S.F) (hf : UnitTest f) (hr : LocalOn Ω B f) :
    Tendsto (fun k => P (L k) f) atTop (nhds (now S Ω t f)) := by
  simp_rw [fun k => P_select (hk k) (hu k) (ht k) hb hf.1 hr]
  refine tendsto_integral_filter_of_dominated_convergence (f := fun ω => f (seen S (raw ω)))
    (fun _ => 1) ?_ ?_ (integrable_const _) ?_
  · refine Eventually.of_forall fun k => ?_
    have h := (read_meas S hf.1).comp (cut_meas ((L k).borel.preimage
      (measurable_fst (β := ℝ))))
    simp only [Function.comp_def,raw_cut] at h
    exact h.aestronglyMeasurable
  · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
      (Real.norm_of_nonneg (hf.2 _).1).trans_le (hf.2 _).2
  · filter_upwards [aligned ((intensity Ω).restrict (earlier t)),old_regular S hΩ t,
      old_support Ω t] with x ha hx hs
    apply tendsto_const_nhds.congr'
    filter_upwards [stable_local hturn ha hx hs hd] with k he
    rw [he]

end RsaFormal.ForceFront.Saturation
