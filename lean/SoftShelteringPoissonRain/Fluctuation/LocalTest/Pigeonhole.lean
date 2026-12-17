import SoftShelteringPoissonRain.Fluctuation.LocalTest.Selection

/-! # Any surviving selection has a long vacancy in a positive-volume centre -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

namespace Test

variable {S : Scene} {B D : Set Pose} {X Y : Sky} {s u t : ℝ} {M : ℕ}

theorem plan_gap (hd : Bornology.IsBounded D) (hx : Distinct X) (hy : Y ⊆ X)
    (hf : Y.Finite) (hp : plan S B D u t X Y) (hm : Y.ncard ≤ M)
    (hs : 0 ≤ s) (ht : u+((M:ℝ)+1)*s ≤ t) :
    ∃ k ≤ M, longGap S B s k D u X := by
  induction M generalizing Y u D
  all_goals
    have hv : 0 < poseMeasure.real D :=
      ENNReal.toReal_pos_iff.mpr ⟨lt_of_lt_of_le hp.2.2.2
        (measure_mono fun _ h => h.1),hd.measure_lt_top⟩
    by_cases he : vacant D u (u+s) X
    · exact ⟨0,Nat.zero_le _,hv,he⟩
    have hn : ∃ p ∈ Y, p.2 < u+s := by
      unfold vacant at he
      push Not at he
      obtain ⟨q,hq,hq'⟩ := he
      obtain ⟨p,hp',hle,_⟩ := hp.2.2.1 q hq
        ⟨hq'.1,hq'.2.1,hq'.2.2.trans_le (by nlinarith [Nat.cast_nonneg (α := ℝ) Y.ncard])⟩
      exact ⟨p,hp',hle.trans_lt hq'.2.2⟩
    obtain ⟨r,hr,hr'⟩ := hn
    have hpos := (ncard_pos hf).mpr ⟨r,hr⟩
  · omega
  · rename_i M ih
    obtain ⟨p,hp',hmin⟩ := hf.toFinset.exists_min_image Prod.snd ⟨r,hf.mem_toFinset.mpr hr⟩
    have hmin' (q) (hq : q ∈ Y) : p.2 ≤ q.2 := hmin _ (hf.mem_toFinset.mpr hq)
    have h₁ := hf.mem_toFinset.mp hp'
    have h₂ := hp.1 h₁
    have h₃ := (hmin' r hr).trans_lt hr'
    have h₄ : vacant D u p.2 X := by
      rintro q hq ⟨hq',hu,hl⟩
      obtain ⟨a,ha,ha',_⟩ := hp.2.2.1 q hq ⟨hq',hu,hl.trans h₂.2.2⟩
      exact (hmin' _ ha).not_gt (ha'.trans_lt hl)
    have hp'' : plan S B (D \ ban S p.1) p.2 t X (Y \ {p}) := by
      refine ⟨fun q hq => ⟨(hp.1 hq.1).1,lt_of_le_of_ne (hmin' _ hq.1)
        (fun e => hq.2 (hx (hy hq.1) (hy h₁) e.symm)),(hp.1 hq.1).2.2⟩,
        fun q hq r hr => hp.2.1 _ hq.1 _ hr.1,?_,lt_of_lt_of_le hp.2.2.2 (measure_mono ?_)⟩
      · rintro q hq ⟨⟨ha,hb⟩,hc,he⟩
        obtain ⟨a,ha,hl,hm⟩ := hp.2.2.1 _ hq ⟨ha,h₂.2.1.trans hc,he⟩
        exact ⟨a,⟨ha,fun e => hb (show S.collide q.1 p.1 by rwa [← mem_singleton_iff.mp e])⟩,hl,hm⟩
      · exact fun _ h => ⟨⟨h.1,h.2 p h₁⟩,fun q hq => h.2 _ hq.1⟩
    obtain ⟨k,hk,hk'⟩ := ih (hd.subset sdiff_subset) (sdiff_subset.trans hy)
      (hf.subset sdiff_subset) hp'' (by rw [ncard_sdiff_singleton_of_mem h₁]; omega)
      (by push_cast at ht; linarith)
    exact ⟨k+1,Nat.succ_le_succ hk,hv,p,hy h₁,⟨h₂.1,h₂.2.1⟩,h₄,hk'⟩

def capacity (S : Scene) (B : Set Pose) (M : ℕ) :=
  ∀ Y : Sky, Y.Finite → Y ⊆ space B →
    (∀ p ∈ Y, ∀ q ∈ Y, p ≠ q → ¬ S.collide p.1 q.1) → Y.ncard ≤ M

theorem chance_le (hb : MeasurableSet B) (hb' : Bornology.IsBounded B)
    (hd : MeasurableSet D) (hd' : Bornology.IsBounded D)
    (hm : capacity S B M) (ht : 0 ≤ t) : chance S B D t ≤ sumBound S B D M t := by
  let s := t/((M:ℝ)+1)
  let F := fun k => {ω | longGap S B s k D 0 (raw ω)}
  have hs : 0 ≤ s := by unfold s; positivity
  refine le_trans (b := storm (⋃ k ∈ Finset.range (M+1), F k)) (measure_mono_ae ?_)
    ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun k _ =>
      gap_bound S hb hb' hs k hd hd' le_rfl))
  filter_upwards [distinct univ] with ω hw h
  obtain ⟨Y,hy,hf,hp⟩ := h
  have hy' := hm Y hf (fun _ h => (hp.1 h).1) hp.2.1
  obtain ⟨k,hk,h⟩ := plan_gap hd' hw hy hf hp hy' hs (by
    unfold s; rw [zero_add,mul_div_cancel₀ _ (by positivity)])
  exact mem_iUnion₂.mpr ⟨k,Finset.mem_range.mpr (Nat.lt_succ_of_le hk),h⟩

theorem chance_limit (hb : MeasurableSet B) (hb' : Bornology.IsBounded B)
    (hd : MeasurableSet D) (hd' : Bornology.IsBounded D)
    (hm : capacity S B M) : Tendsto (chance S B D) atTop (nhds 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (decay_sum S hb' hd M) (Eventually.of_forall fun _ => bot_le)
    ((eventually_ge_atTop 0).mono fun _ h => chance_le hb hb' hd hd' hm h)

end Test

end RsaFormal.ForceFront.Fluctuation
