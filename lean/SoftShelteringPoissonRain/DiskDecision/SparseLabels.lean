import SoftShelteringPoissonRain.DiskDecision.Exterior

/-! # A separated subfamily carries a fixed share of the logarithmic time sum -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


def lateLog (p : Atom) := log (1+p.2)

def spread (s : Finset Atom) :=
  (s : Set Atom).Pairwise fun a b => 16 < euclid a.1.2 b.1.2

variable {z : Point} {X : Sky} {s : Finset Atom} {p : Atom}

theorem lateLog_nonneg (hr : RegularRain (arena z) plane X)
    (hp : p ∈ winnersAt (arena z) X) : 0 ≤ lateLog p :=
  log_nonneg (le_add_of_nonneg_right (le_of_lt (hr.2.2 hp.1).2))

theorem log_cluster (hr : RegularRain (arena z) plane X)
    (hp : p ∈ winnersAt (arena z) X)
    (hw : ∀ q ∈ s, q ∈ winnersAt (arena z) X)
    (hd : ∀ q ∈ s, euclid q.1.2 p.1.2 ≤ 16)
    (ht : ∀ q ∈ s, lateLog q ≤ lateLog p) :
    ∑ q ∈ s, lateLog q ≤ (capacityAt 0:ℝ) * lateLog p := by
  have hh := table_limit (s := s) (relocate hr p.1.2)
    (fun q h => ⟨(winners_relocate z _ X).subset (hw q h),hd q h⟩)
  have he := Finset.sum_le_card_nsmul s lateLog _ ht
  rw [nsmul_eq_mul] at he
  exact he.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hh) (lateLog_nonneg hr hp))

/-- Greedily keep the largest remaining clock and remove its bounded
cluster. This avoids assigning colors to overlapping raw tests. -/
theorem sparse_labels (hr : RegularRain (arena z) plane X) (s : Finset Atom)
    (hw : ∀ q ∈ s, q ∈ winnersAt (arena z) X) :
    ∃ U ⊆ s, spread U ∧ ∑ q ∈ s, lateLog q ≤ (capacityAt 0:ℝ) * ∑ q ∈ U, lateLog q := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with hs|hs
    · subst s; exact ⟨∅,le_rfl,by simp [spread],by simp⟩
    obtain ⟨p,hp,hm⟩ := s.exists_max_image lateLog hs
    let B := s.filter (fun q => euclid q.1.2 p.1.2 ≤ 16)
    have he : B ⊆ s := Finset.filter_subset _ _
    have hb : p ∈ B := Finset.mem_filter.mpr ⟨hp,by rw [zero_dist]; norm_num⟩
    have hB := log_cluster hr (hw _ hp) (s := B) (fun q hq => hw _ (he hq))
      (fun _ hq => (Finset.mem_filter.mp hq).2) (fun _ hq => hm _ (he hq))
    obtain ⟨U,hU,hu,hi⟩ := ih (s \ B) (Finset.sdiff_ssubset he ⟨p,hb⟩)
      (fun _ h => hw _ (Finset.mem_sdiff.mp h).1)
    have hne : p ∉ U := fun h => (Finset.mem_sdiff.mp (hU h)).2 hb
    refine ⟨insert p U,Finset.insert_subset hp (hU.trans Finset.sdiff_subset),?_,?_⟩
    · rw [spread,Finset.coe_insert,pairwise_insert]
      refine ⟨hu,fun q hq _ => ?_⟩
      obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp (hU hq)
      have hd : 16 < euclid q.1.2 p.1.2 :=
        lt_of_not_ge fun h => hb (Finset.mem_filter.mpr ⟨ha,h⟩)
      exact ⟨by rwa [euclid_sym],hd⟩
    · rw [Finset.sum_insert hne,← Finset.sum_sdiff he,mul_add,add_comm]
      exact add_le_add hB hi

theorem weak_pos : 0 < weakExponent := by unfold weakExponent; positivity

def logFactor := log (3/2) / ((weakExponent:ℝ)*log 2)

def exteriorPower := logFactor / capacityAt 0

theorem logFactor_pos : 0 < logFactor := by
  have hp := weak_pos
  exact div_pos (log_pos (by norm_num)) (mul_pos (by positivity) (log_pos (by norm_num)))

theorem exteriorPower_pos : 0 < exteriorPower :=
  div_pos logFactor_pos (by unfold capacityAt; positivity)

theorem sparse_charge {U : Finset Atom}
    (h : ∑ q ∈ s, lateLog q ≤ (capacityAt 0:ℝ) * ∑ q ∈ U, lateLog q) :
    exp (exteriorPower * ∑ q ∈ s, lateLog q) ≤ ∏ q ∈ U, exp (logFactor*lateLog q) := by
  rw [← exp_sum,← Finset.mul_sum]
  refine exp_le_exp.mpr ((mul_le_mul_of_nonneg_left h exteriorPower_pos.le).trans_eq ?_)
  rw [← mul_assoc,exteriorPower,div_mul_cancel₀ _ (by unfold capacityAt; positivity)]

end RsaFormal.ForceFront.DiskDecision
