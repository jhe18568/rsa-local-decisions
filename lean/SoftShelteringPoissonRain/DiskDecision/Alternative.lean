import SoftShelteringPoissonRain.DiskDecision.Early

/-! # A surviving centre forces a local wide void or an early triple -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

variable {z p x : Point} {r h u v : ℝ} {a : Triple} {w : Weights} {X : Sky}

theorem Support.shift (hs : Support p r a w) (z : Point) :
    Support (p-z) r (fun i => a i-z) w := by
  refine ⟨fun i => ?_,fun i j hij => ?_,hs.nn,hs.mass,?_⟩
  · rw [dist_shift,hs.radial]
  · rw [dist_shift]
    exact hs.sep i j hij
  · simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,hs.mass,one_smul,hs.center]

theorem energy_band (hr : r ∈ Icc (1/2:ℝ) (5/4)) (hh : |r-1| ≤ h) :
    |r^2/2-1/2| ≤ 2*h := by
  rw [show r^2/2-1/2 = (r-1)*((r+1)/2) by ring,abs_mul,
    abs_of_pos (by linarith [hr.1] : 0 < (r+1)/2),mul_comm]
  exact mul_le_mul (by linarith [hr.2]) hh (abs_nonneg _) (by norm_num)

theorem clearance_ball (hh : h ∈ Ioc (0:ℝ) (1/4)) (hp : euclid p z ≤ 3)
    (hc : clearance z X p (1+h)) : ball p h ⊆ field z X := by
  intro q hq
  refine ⟨⟨hq.1,(euclid_tri _ p _).trans_lt (by linarith [hq.2,hh.2])⟩,?_⟩
  rintro ⟨k,hk,he⟩
  have hh' := euclid_tri p q.2 k.2
  rw [euclid_sym p q.2] at hh'
  linarith [hc _ hk,hq.2,(Disk.collision (S := arena z) rfl _ _).mp he]

theorem local_alternative (hr : RegularRain (arena z) plane X) (hh : Small h)
    (hx : strict z X x) (hz : euclid x z ≤ 1) :
    (∃ p, euclid p z ≤ 3 ∧ clearance z X p (1+h)) ∨
    ∃ p r a w, Peak z X p r a w ∧ r ≤ 1+h := by
  by_cases hn : ∃ p, euclid p z ≤ 3 ∧ clearance z X p (1+h)
  · exact .inl hn
  obtain ⟨S,hS,hc,hd⟩ := finite_sites hr
  obtain ⟨c,hc',hx'⟩ := hS.strict_cut hx
  have hu : ceilingAt S c x h := by
    intro y _ hy
    by_contra! he
    have hp : euclid y z ≤ 3 := (euclid_tri y x z).trans (by linarith)
    exact hn ⟨y,hp,hS.full (by linarith) (by linarith [hh.1.2]) (fun i hi => (he _ hi).le)⟩
  obtain ⟨p,r,h₁,h₂,h₃,h₄,h₅⟩ := peak_exists hc' hx' hd hc hh.1 hu hh.2
  obtain ⟨a,w,ha,hw⟩ := h₄.triple hd
  have hl : euclid p x ≤ 1/2 := h₅.trans
    ((mul_le_mul_of_nonneg_left (sqrt_le_sqrt (show r-1 ≤ h by linarith)) slope_nn).trans hh.2)
  have hp : euclid p z ≤ 3 := (euclid_tri p x z).trans (by linarith)
  exact .inr ⟨p,r,a,w,⟨hw,fun i => ((hS _).mp (ha i)).1,hp,
    hS.full (by linarith) (by linarith [hh.1.2]) h₃,h₁,by linarith [hh.1.2]⟩,h₂⟩

theorem Peak.early_witness (hp : Peak z (past u (X ∩ space plane)) p r a w)
    (hrain : RegularRain (arena z) plane (X ∩ space plane)) (hr : r ≤ 1+h) : early z h u X := by
  choose q hq he using hp.old
  have hs : Support (p-z) r (coords z q ∘ id) w := by
    have hu : coords z q ∘ id = fun i => a i-z := funext fun i => by
      rw [Function.comp_apply,id_eq,coords,he]
    rw [hu]
    exact hp.toSupport.shift z
  have hv (i) : euclid (coords z q i) 0 ≤ 7 := by
    change len ((q i).1.2-z) ≤ 7
    rw [len_sub,he]
    linarith [hp.bounded i]
  have hw : Spaced (coords z q) := fun i j hij => hs.sep i j hij
  have ht : coords z q ∈ earlySet h := by
    refine ⟨locus_iff.mpr ⟨hv,hw,_,r,w,⟨by linarith [hp.high],hp.low⟩,
      hs,fun i _ => (hs.radial i).ge⟩,fun i => ?_⟩
    change |radiusScore id (coords z q)-1/2| ≤ 2*h
    rw [(support_chart hs).2.2]
    exact energy_band ⟨by linarith [hp.high],hp.low⟩
      (by rw [abs_of_pos (sub_pos.mpr hp.high)]; linarith)
  refine ⟨q,range_subset_iff.mpr (fun i => (hq i).1.1.1),⟨ht,fun i => ?_⟩,
    fun _ _ h => h.elim⟩
  exact ⟨⟨(hq i).1.1.2,by rw [he]; linarith [hp.bounded i]⟩,
    (hrain.2.2 (hq i).1.1).2,(show (q i).2 < u from (hq i).1.2).le⟩

end RsaFormal.ForceFront.DiskDecision
