import SoftShelteringPoissonRain.DiskDecision.Grid

/-! # Strictly available centres on opposite sides of the ground test -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

variable {z : Point} {Y : State} {X : Sky} {p : Pose}

def strict (z : Point) (X : Sky) (x : Point) :=
  ∀ q ∈ positions (arena z) X, 1 < euclid x q.2

def generic (z : Point) (Y : State) (p : Pose) :=
  euclid p.2 z ≠ 1/2 ∧ ∀ q ∈ Y, euclid p.2 q.2 ≠ 1

theorem generic_ae (z Y) :
    ∀ᵐ p ∂(arena z).window.μ, generic z Y p := by
  have ht (x r) : ∀ᵐ p ∂(arena z).window.μ, euclid p.2 x ≠ r :=
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp (Disk.tangent_null x r))
  filter_upwards [ht z (1/2),ae_all_iff.mpr
    (fun q : ↥Y => ht q.val.2 1)] with p hp h
  exact ⟨hp,fun q hq => h ⟨q,hq⟩⟩

private theorem choose_positive {α : Type} [MeasurableSpace α] {μ : Measure α}
    {A : Set α} {P : α → Prop} (h : 0 < μ A) (hp : ∀ᵐ p ∂μ, P p) :
    ∃ p ∈ A, P p := by
  by_contra! hn
  exact h.ne' (measure_eq_zero_iff_ae_notMem.mpr (hp.mono fun p hh h => hn p h hh))

theorem strict_of_free (hr : RegularRain (arena z) plane X)
    (hp : p ∈ (query z).C ∪ (query z).H) (hf : p ∈ free (arena z) (seen (arena z) X))
    (hg : generic z (seen (arena z) X) p) : strict z X p.2 := by
  rintro q ⟨a,ha,rfl⟩
  by_contra! hn
  have hs : a.1 ∈ (arena z).F := by
    rcases hp with h|h
    · refine ⟨(hr.2.2 ha.1).1,(euclid_tri _ p.2 _).trans_lt ?_⟩
      rw [euclid_sym a.1.2]
      linarith [((target_set z).subset h).2]
    obtain ⟨u,hu,he⟩ := h.2
    have hx := (euclid_tri p.2 u.2 z).trans_lt (show _ < 3/2 by
      linarith [((target_set z).subset hu).2,(Disk.collision (S := arena z) rfl _ _).mp he])
    refine ⟨(hr.2.2 ha.1).1,(euclid_tri _ p.2 _).trans_lt ?_⟩
    rw [euclid_sym a.1.2]
    linarith
  have hm := (position_mem hr hs).mp ⟨a,ha,rfl⟩
  exact hf.2 _ hm ((Disk.collision rfl _ _).mpr (lt_of_le_of_ne hn (hg.2 _ hm)))

theorem active_center (hr : RegularRain (arena z) plane X)
    (hv : test z false X) :
    ∃ x, euclid x z < 1/2 ∧ strict z X x := by
  obtain ⟨p,hp,hg⟩ := choose_positive (show 0 < (arena z).window.μ
    ((query z).V (seen (arena z) X)) from hv) (generic_ae z _)
  exact ⟨p.2,((target_set z).subset hp.1).2,strict_of_free hr (.inl hp.1) hp.2 hg⟩

theorem generic_block (ha : Y ∈ (query z).A) :
    ∃ n, ∃ x ∈ (query z).witness Y n, ∀ i, generic z Y (x i) := by
  obtain ⟨n,_,hj⟩ := ha.2
  refine ⟨n,choose_positive (P := fun x => ∀ i, generic z Y (x i))
    (show 0 < iidArray (arena z).window.μ n ((query z).witness Y n) from hj) ?_⟩
  refine ae_all_iff.mpr fun i => ?_
  rw [ae_iff]
  exact Measure.pi_eval_preimage_null (fun _ : Fin n => (arena z).window.μ) (i := i)
    (s := {p | ¬ generic z Y p}) (ae_iff.mp (generic_ae z Y))

/-- Only a necessary condition. A single conflicting outsider need not
kill the entire target. Product-null witnesses have been removed first. -/
theorem competing_centers (hr : RegularRain (arena z) plane X)
    (ha : test z true X) :
    ∃ x y, euclid x z < 1/2 ∧ 1/2 < euclid y z ∧ euclid x y < 1 ∧
      strict z X x ∧ strict z X y := by
  let Y := seen (arena z) X
  let Z := query z
  have hh : Y ∈ Z.A := ha
  obtain ⟨n,f,hf,hg⟩ := generic_block hh
  have he : ∀ᵐ p ∂(arena z).window.μ, p ∉ Z.V (Y ∪ cfg ⟨n,f⟩) :=
    measure_eq_zero_iff_ae_notMem.mp hf.2.2
  obtain ⟨p,hp,hu,hn⟩ := choose_positive (show 0 < (arena z).window.μ (Z.V Y) from hh.1)
    ((generic_ae z Y).and he)
  rw [Zone.V_join] at hn
  have hc : ∃ i, (arena z).collide p (f i) := by
    by_contra! h
    exact hn ⟨hp,fun q hq => by obtain ⟨i,rfl⟩ := (cfg_mem _ _).mp hq; exact h i⟩
  obtain ⟨i,hi⟩ := hc
  have hq := hf.1 i
  have ho : 1/2 < euclid (f i).2 z := by
    apply lt_of_le_of_ne _ (hg i).1.symm
    exact le_of_not_gt fun h => Z.H_out hq.1
      ((target_set z).symm.subset ⟨(enclosing_query z).1 (Z.H_sub hq.1),h⟩)
  exact ⟨p.2,(f i).2,((target_set z).subset hp.1).2,ho,(Disk.collision rfl _ _).mp hi,
    strict_of_free hr (.inl hp.1) hp.2 hu,strict_of_free hr (.inr hq.1) hq.2 (hg i)⟩

end RsaFormal.ForceFront.DiskDecision
