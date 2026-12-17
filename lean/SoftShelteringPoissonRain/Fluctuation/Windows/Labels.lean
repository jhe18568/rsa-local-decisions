import SoftShelteringPoissonRain.Fluctuation.Windows.Intervals

/-! # Exact first-prefix labels use deterministic parts of the rain -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

/-- Two queries may use their own horizons, pose restrictions and centres. -/
structure Probe (S : Scene) where
  Ω : Set Pose
  C : Set Pose
  T : ℝ≥0∞
  z : Point
  r : ℝ
  d : ℝ
  ok : Setup S Ω C z r d

abbrev Label := Bool × ℕ

variable {S : Scene}

namespace Probe

variable (a : Probe S)

def event := hitEvent S a.Ω a.C a.T

theorem meas : MeasurableSet a.event := event_meas _ a.ok.domain a.ok.target _

def task (s : Bool) := (if s then hit else miss) a.Ω a.C a.T a.z a.r a.d

def radius (i : Label) := a.r + (2 * (i.2:ℝ) - if i.1 then 1 else 0)*a.d

def region (i : Label) := space (around a.z (a.radius i))

def label (i : Label) (X : Sky) :=
  (a.task i.1).cert S i.2 X ∧ ∀ k < i.2, ¬ (a.task i.1).cert S k X

def bin (i : Label) := {ω | a.label i (raw ω)}

def weight (i : Label) := storm.real (a.bin i)

theorem borel (s : Bool) : (a.task s).Borel := by
  cases s
  · exact miss_borel a.ok.domain a.ok.target _ _ _ _
  · exact hit_borel a.ok.domain a.ok.target _ _ _ _

theorem region_meas (i) : MeasurableSet (a.region i) := (around_meas _ _).preimage measurable_fst

theorem cert_reads (i : Label) :
    ReadsPart (a.region i) ((a.task i.1).cert S i.2) := by
  rcases i with ⟨_|_,n⟩
  · simpa only [task,region,radius,Bool.false_eq_true,ite_false,sub_zero] using miss_reads a.ok a.T n
  · exact hit_reads a.ok a.T n


theorem reads (i : Label) : ReadsPart (a.region i) (a.label i) := by
  intro X
  apply and_congr (a.cert_reads i X)
  refine forall_congr' fun k => forall_congr' fun hk => not_congr ?_
  apply (a.cert_reads (i.1,k)).mono _ X
  refine fun _ hp => around_mono (show a.radius (i.1,k) ≤ a.radius i from ?_) hp
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (sub_le_sub (mul_le_mul_of_nonneg_left (by exact_mod_cast hk.le) (by norm_num)) le_rfl)
    a.ok.distance)

theorem bin_zero (s) : a.bin (s,0) = {ω | (a.task s).cert S 0 (raw ω)} := by
  ext; simp [bin,label]

theorem bin_succ (s n) : a.bin (s,n+1) =
    {ω | (a.task s).cert S (n+1) (raw ω)} \ {ω | (a.task s).cert S n (raw ω)} := by
  ext ω
  exact and_congr Iff.rfl ⟨fun h => h n (Nat.lt_succ_self _),
    fun h k hk hc => h (Task.cert_mono (Nat.le_of_lt_succ hk) hc)⟩

theorem bin_meas (i) : MeasurableSet (a.bin i) := by
  rcases i with ⟨s,_|n⟩
  · rw [bin_zero]; exact ((a.borel s).cert S _).setOf
  · rw [bin_succ]; exact ((a.borel s).cert S _).setOf.diff ((a.borel s).cert S _).setOf

theorem weight_zero (s) : a.weight (s,0) = ((a.task s).mass S 0).toReal := by
  rw [weight,bin_zero]; rfl

theorem weight_succ (s n) : a.weight (s,n+1) =
    ((a.task s).mass S (n+1)).toReal - ((a.task s).mass S n).toReal := by
  rw [weight,bin_succ,measureReal_sdiff _ ((a.borel s).cert S n).setOf]
  · rfl
  · exact fun _ h => Task.cert_mono (Nat.le_succ _) h

theorem positive_start : a.weight (true,0) = 0 := by
  rw [weight_zero]; exact plus_zero_order a.ok a.T

/-- The quantifier over labels is inside the common full-measure event. -/
theorem complete : ∀ᵐ ω ∂storm, (∃ i, ω ∈ a.bin i) ∧
    (∀ i, ω ∈ a.bin i → (i.1 = true ↔ ω ∈ a.event)) ∧
    (∀ i j, ω ∈ a.bin i → ω ∈ a.bin j → i = j) := by
  filter_upwards [a.ok.hit_finite a.T,a.ok.miss_finite a.T] with ω hp hn
  have ex (s : Bool) (h : ∃ n, (a.task s).cert S n (raw ω)) : ∃ i, ω ∈ a.bin i :=
    ⟨(s,Nat.find h),Nat.find_spec h,fun _ => Nat.find_min h⟩
  have eq (i : Label) (hi : ω ∈ a.bin i) : i.1 = true ↔ ω ∈ a.event := by
    rcases i with ⟨_|_,n⟩
    · exact iff_of_false (by simp) (hn.mpr ⟨n,hi.1⟩)
    · exact iff_of_true rfl (hp.mpr ⟨n,hi.1⟩)
  refine ⟨?_,eq,?_⟩
  · by_cases h : ω ∈ a.event
    · exact ex true (hp.mp h)
    · exact ex false (hn.mp h)
  · rintro ⟨s,m⟩ ⟨t,n⟩ hi hj
    have e : s = t := by
      have u : s = true ↔ t = true := (eq _ hi).trans (eq _ hj).symm
      cases s <;> cases t <;> simp_all only [Bool.false_eq_true,iff_false,iff_true,not_true_eq_false]
    subst t
    rcases lt_trichotomy m n with h|h|h
    · exact (hj.2 m h hi.1).elim
    · rw [h]
    · exact (hi.2 n h hj.1).elim

end Probe

end RsaFormal.ForceFront.Fluctuation
