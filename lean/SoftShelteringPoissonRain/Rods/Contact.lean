import SoftShelteringPoissonRain.Rods.Endpoints

/-! # Ordinary admissibility, null contacts and exact endpoint continuation laws -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Rods
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

variable {t z a s : ℝ} {X : Sky}

def remaining (z : ℝ) (X : Sky) :=
  {u ∈ Ioo (z-1) z | ∀ p ∈ accepted X, 1 ≤ |u-coord p|}

theorem active_iff_volume (h : Good X) :
    active z X ↔ 0 < volume (remaining z X) := by
  constructor
  · intro ha
    obtain ⟨a,b,hl,hab,hr,hu⟩ := active_open h ha
    refine lt_of_lt_of_le (b := volume (Ioo a b)) ?_ (measure_mono (fun u hh =>
      ⟨⟨hl.trans_lt hh.1,hh.2.trans_le hr⟩,fun p hp => (hu u hh p hp).le⟩))
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  · intro hv
    by_contra hn
    have hf := local_finite h (z-2) (z+1)
    have hu : ∀ᵐ u ∂volume, ∀ p ∈ {p ∈ accepted X | coord p ∈ Icc (z-2) (z+1)},
        u ≠ coord p - 1 ∧ u ≠ coord p + 1 :=
      (ae_ball_iff hf.countable).mpr fun p _ => (volume.ae_ne _).and (volume.ae_ne _)
    apply hv.ne'
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hu] with u he hh
    refine hn ⟨u,hh.1,fun p hp => lt_of_le_of_ne (hh.2 p hp) ?_⟩
    intro ht
    obtain ⟨h₁,h₂⟩ := abs_le.mp ht.ge
    have hl := he p ⟨hp,by constructor <;> linarith [hh.1.1,hh.1.2]⟩
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp ht.symm with h|h
    · exact hl.2 (by linarith)
    · exact hl.1 (by linarith)

theorem endpoint_chances (ht : 0 ≤ t) :
    ∀ᵐ x ∂old univ t, ∀ a s, Gap (raw x) a s → 0 < s →
      chance (a+1) t (raw x) = 1 ∧ chance (a+s) t (raw x) = 1 := by
  have hm := avoid_pos (base.restrict (Saturation.earlier t)ᶜ)
    (Measure.restrict_le_self.trans Measure.restrict_le_self)
  filter_upwards [full_continues t] with x hf
  intro a s hg hs
  have he : ∀ᵐ y ∂fresh univ t, hit (a+1) (raw x ∪ raw y) ∧ hit (a+s) (raw x ∪ raw y) := by
    filter_upwards [hm a,hm (a+1),hm (a+s),hm (a+s-1),hf,future_rich ht] with y h₁ h₂ h₃ h₄ h hr
    exact hg.hits_ends hs h hr fun p hp => ⟨h₁ p hp,h₂ p hp,h₃ p hp,h₄ p hp⟩
  have hh (z : ℝ) (h : ∀ᵐ y ∂fresh univ t, hit z (raw x ∪ raw y)) :
      chance z t (raw x) = 1 :=
    (measureReal_congr (show outcome z (raw x) =ᵐ[fresh univ t] univ from
      h.mono fun _ h => propext (iff_true_intro h))).trans probReal_univ
  exact ⟨hh _ (he.mono fun _ h => h.1),hh _ (he.mono fun _ h => h.2)⟩

theorem no_slack (t : ℝ) :
    ∀ᵐ x ∂old univ t, ∀ a s, Gap (raw x) a s → s ≤ 0 →
      ∀ u ∈ Ioo 0 (1+s), chance (a+u) t (raw x) = 0 := by
  filter_upwards [full_continues t] with x hf
  intro a s hg hs u hu
  rw [chance,measureReal_eq_zero_iff,measure_eq_zero_iff_ae_notMem]
  filter_upwards [hf,no_new_endpoints x t] with y h he
  exact fun hh => (new_hit h he hh).elim (hg.interior hu) (fun hv => hs.not_gt ((hg.live_iff hu).mp hv))

end RsaFormal.ForceFront.Rods
