import SoftShelteringPoissonRain.DiskDecision.Annulus

/-! # An outer annulus is probed by finitely many raw, local tests -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

def ring (i : ℕ) := {x : Point | euclid x 0 ∈ Icc (radius i) (radius i+4)}

theorem cover_ring (i : ℕ) :
    ∃ F : Finset Point, (∀ p ∈ F, p ∈ ring i) ∧
      ∀ x ∈ ring i, ∃ p ∈ F, euclid x p ≤ 1 := by
  have hk : IsCompact (ring i) := (disk_compact 0 (radius i+4)).of_isClosed_subset
    (isClosed_Icc.preimage (euclid_cont 0)) (fun _ h => h.2)
  let U := fun p => {x | euclid x p < 1}
  have hs : ring i ⊆ ⋃ p ∈ ring i, U p :=
    fun p hp => mem_iUnion₂.mpr ⟨p,hp,by simp [U]⟩
  obtain ⟨F,hF,hf,h⟩ := hk.elim_finite_subcover_image (b := ring i) (c := U)
    (fun _ _ => isOpen_lt (euclid_cont _) continuous_const) hs
  refine ⟨hf.toFinset,fun _ hp => hF (hf.mem_toFinset.mp hp),?_⟩
  intro x hx
  obtain ⟨p,hp,he⟩ := mem_iUnion₂.mp (h hx)
  exact ⟨p,hf.mem_toFinset.mpr hp,le_of_lt he⟩

def probes (i : ℕ) := (cover_ring i).choose

def supportRing (z : Point) (i : ℕ) : Sky :=
  {q | euclid q.1.2 z ∈ Ioo (radius i-7) (radius i+11)}

theorem supportRing_meas (z i) : MeasurableSet (supportRing z i) :=
  measurableSet_Ioo.preimage ((euclid_cont z).measurable.comp measurable_fst.snd)

theorem supportRing_apart (z) {i j} (h : i < j) : Disjoint (supportRing z i) (supportRing z j) :=
  disjoint_left.mpr fun _ h₁ h₂ => by linarith [radius_gap h,h₁.2,h₂.1]

theorem supportRing_halo (z) {i} (h : 0 < i) :
    supportRing z i ⊆ (space (halo z (radius 0)))ᶜ :=
  fun _ h₁ h₂ => by linarith [radius_gap h,h₁.1,h₂.2]

theorem probe_support (z : Point) {i} {p} (hp : p ∈ probes i) :
    space (ball (p+z) 7) ⊆ supportRing z i := by
  have hx := (cover_ring i).choose_spec.1 p hp
  have he : euclid (p+z) z = euclid p 0 := by
    rw [← len_sub,add_sub_cancel_right]; rfl
  intro q hq
  have hf := euclid_tri (p+z) q.1.2 z
  rw [he,euclid_sym (p+z) q.1.2] at hf
  constructor <;> linarith [hx.1,hx.2,hq.2,euclid_tri q.1.2 (p+z) z]

def alarm (a : ℝ) (z : Point) (i b : ℕ) (X : Sky) :=
  ∃ p ∈ probes i, risk a (p+z) b X

theorem alarm_meas (a z i b) : Measurable fun ω => alarm a z i b (raw ω) := by
  have he : {ω | alarm a z i b (raw ω)} = ⋃ p ∈ probes i,
      {ω | risk a (p+z) b (raw ω)} := by ext; simp [alarm]
  exact (show MeasurableSet {ω | alarm a z i b (raw ω)} from by
    rw [he]
    exact MeasurableSet.biUnion (probes i).countable_toSet fun _ _ =>
      (risk_meas _ _ _).setOf).mem

theorem alarm_reads {a} (ha : Small a) (z i b) : ReadsPart (supportRing z i) (alarm a z i b) := by
  intro X
  exact exists_congr fun _ => and_congr_right fun hp =>
    (risk_reads ha _ _).mono (probe_support z hp) X

def riskFactor (C : ℝ≥0∞) (i : ℕ) := (probes i).card * C

theorem alarm_price {a C} (ha : RiskBound a C) (z i b) :
    storm {ω | alarm a z i b (raw ω)} * 2^b ≤ riskFactor C i := by
  have hs : {ω | alarm a z i b (raw ω)} ⊆ ⋃ p ∈ probes i, {ω | risk a (p+z) b (raw ω)} :=
    by rintro _ ⟨p,hp,he⟩; exact mem_iUnion₂.mpr ⟨p,hp,he⟩
  refine (mul_le_mul_left ((measure_mono hs).trans (measure_biUnion_finset_le _ _)) _).trans ?_
  rw [Finset.sum_mul]
  refine (Finset.sum_le_sum (fun p _ => ha.price (p+z) b)).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  rfl

theorem alarm_of_late {z : Point} {X : Sky} {a C} (ha : RiskBound a C)
    (hr : RegularRain (arena z) plane (X ∩ space plane)) (hg : genericTable X)
    {p} (hp : p ∈ winnersAt (arena z) (X ∩ space plane))
    {i} (hf : p.1 ∈ fringe z i) {b} (ht : cutoffTime b ≤ p.2) : alarm a z i b X := by
  have hx : p.1.2-z ∈ ring i := by
    change len (p.1.2-z) ∈ Icc (radius i) (radius i+4)
    rw [len_sub]
    exact ⟨(fringe_in hf).1,(fringe_in hf).2.le⟩
  obtain ⟨y,hy,he⟩ := (cover_ring i).choose_spec.2 _ hx
  exact ⟨y,hy,risk_at_offset ha hr hg hp he ht⟩

end RsaFormal.ForceFront.DiskDecision
