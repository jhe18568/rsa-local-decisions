import SoftShelteringPoissonRain.Pocket.Wait

/-! # Exact filling at the first available proposal and the restart on a fixed history -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Pocket
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

variable {z : Point} {t u : ℝ} {X Y : Sky} {a : Box} {p : Atom} {E : Set State}

theorem time_eq (hs : persists z E X) (ht : 0 ≤ t) (hu : t ≤ u)
    (he : ∀ v, t ≤ v → (snapshot z v X ∉ E ↔ v ≤ u)) :
    firstTime z E X = ENNReal.ofReal u := by
  refine le_antisymm (le_of_not_gt ?_) (le_iInf fun q => ?_)
  · intro h
    obtain ⟨v,_,hv,hh⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
    have h' := (ENNReal.ofReal_lt_ofReal_iff'.mp hv).1
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn h'
    have h₀ : 0 ≤ q := by exact_mod_cast (ht.trans (hu.trans hq.le) : 0 ≤ (q:ℝ))
    have hh' : snapshot z q X ∈ E := by_contra fun hn =>
      hq.not_ge ((he q (hu.trans hq.le)).mp hn)
    exact hh.not_ge (iInf_le_of_le q (by
      rw [ite_eq_left ⟨h₀,hh'⟩]
      exact ENNReal.ofReal_le_ofReal hq'.le))
  · split
    · rename_i h
      exact ENNReal.ofReal_le_ofReal (le_of_not_gt fun hq =>
        (he _ hu).mpr le_rfl (hs q u (by exact_mod_cast h.1) hq.le h.2))
    · exact le_top

theorem first_taken (h : Fits z a) (hr : RegularRain (arena z) plane (X ∪ Y))
    (ho : Ordered t X Y) (hi : present a (seen (arena z) X))
    (hw : waiting a (seen (arena z) X)) (hf : First a Y p) :
    p ∈ winnersAt (arena z) (X ∪ Y) := by
  have ht : t ≤ p.2 := le_of_not_gt (ho.2 hf.1)
  have hh := still hr ho hw ((hf.quiet_iff p.2).mpr le_rfl)
  have hp := unblocked h (seen_legal (hr.sub inter_subset_left)) (present_after hr ho hi ht) hh hf.2.1
  refine ⟨.inr hf.1,(decision hr.1 (.inr hf.1)).mpr ?_⟩
  intro q hq he hh'
  exact hp.2 q.1 ((before_mem hr).mpr
    ⟨nearby h hf.2.1 (hr.2.2 hq).1 he.2,q.2,⟨hq,hh'⟩,he.1⟩) he.2

theorem centered_time (h : Fits z a) (hd : euclid (origin a) z < 1/8)
    (hr : RegularRain (arena z) plane (X ∪ Y)) (ho : Ordered t X Y)
    (hi : present a (seen (arena z) X)) (hw : waiting a (seen (arena z) X))
    (ht : 0 ≤ t) (hf : First a Y p) :
    firstTime z (query z).I (X ∪ Y) = ENNReal.ofReal p.2 :=
  time_eq (hits_stay hr) ht (le_of_not_gt (ho.2 hf.1)) fun _ hu =>
    (center_first h hd hr ho hi hw hu).symm.trans (hf.quiet_iff _)

theorem crossing_time (h : Fits z a) (hd : crosses z a)
    (hr : RegularRain (arena z) plane (X ∪ Y)) (ho : Ordered t X Y)
    (hi : present a (seen (arena z) X)) (hw : waiting a (seen (arena z) X))
    (ht : 0 ≤ t) (hf : First a Y p) (hs : persists z (query z).Aᶜ (X ∪ Y)) :
    firstTime z (query z).Aᶜ (X ∪ Y) = ENNReal.ofReal p.2 := by
  refine time_eq hs ht (le_of_not_gt (ho.2 hf.1)) fun u hu => ?_
  rw [Set.notMem_compl_iff]
  exact (cross_first h hd hr ho hi hw hu).symm.trans (hf.quiet_iff _)

theorem wait_strict (h : Valid a) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    fresh plane t {y | u < wait a t y} = noArrival (size a) u := by
  have he : ∀ᵐ y ∂fresh plane t, ∀ p ∈ raw y, p.2 ≠ u+t := by
    have hn : ((intensity plane).restrict (earlier t)ᶜ) (Prod.snd ⁻¹' {u+t}) = 0 :=
      le_bot_iff.mp ((show (intensity plane).restrict (earlier t)ᶜ ≤ ambient from
        Measure.restrict_le_self.trans Measure.restrict_le_self) _ |>.trans_eq (atomless_time _))
    exact supported (measurableSet_singleton _ |>.preimage measurable_snd).compl
      (measure_eq_zero_iff_ae_notMem.mp hn)
  refine (measure_congr ?_).trans (wait_tail h ht hu)
  filter_upwards [first_exists h ht,he,fresh_strict plane t] with y hy hn hs
  obtain ⟨q,hq⟩ := hy
  apply propext
  rw [hq.wait_eq (hs _ hq.1)]
  exact ⟨le_of_lt,fun he => lt_of_le_of_ne he fun he' => hn _ hq.1 (by linarith)⟩

def continued (z : Point) (x y : Sample) := paste (seed (arena z) x) y

theorem seeded {x : Sample} (hr : RegularRain (arena z) plane (raw x))
    (hx : raw x ⊆ earlier t) : raw (seed (arena z) x) ⊆ earlier t ∧
      seen (arena z) (raw (seed (arena z) x)) = seen (arena z) (raw x) := by
  rw [raw_seed]
  refine ⟨fun _ h => hx h.1,?_⟩
  ext p
  rw [seen_mem (hr.sub (Y := winnersAt _ _) (fun _ h => h.1)),seen_mem hr,self_seed hr]

theorem fixed_clock (h : Fits z a) (hd : euclid (origin a) z < 1/8) (ht : 0 ≤ t)
    {x : Sample} (hr : RegularRain (arena z) plane (raw x)) (hx : raw x ⊆ earlier t)
    (hi : present a (seen (arena z) (raw x))) (hw : waiting a (seen (arena z) (raw x))) :
    (∀ T ≥ t, fresh plane t {y | ENNReal.ofReal T < tau z (continued z x y)} =
      noArrival (size a) (T-t)) ∧
    (∫⁻ y, tau z (continued z x y) - ENNReal.ofReal t ∂fresh plane t) =
      ENNReal.ofReal (1 / size a) := by
  have he : ∀ᵐ y ∂fresh plane t, ∃ p, First a (raw y) p ∧ t < p.2 ∧
      tau z (continued z x y) = ENNReal.ofReal p.2 := by
    filter_upwards [merged_regular plane_meas hx hr,first_exists h.1 ht,
      fresh_strict plane t,fresh_support plane t] with y hy hf hs hy'
    obtain ⟨p,hp⟩ := hf
    obtain ⟨h₁,h₂⟩ := seeded hr hx
    refine ⟨p,hp,hs _ hp.1,?_⟩
    rw [tau,continued,raw_paste]
    exact centered_time h hd hy ⟨h₁,hy'⟩ (h₂.symm ▸ hi) (h₂.symm ▸ hw) ht hp
  constructor
  · intro T hT
    refine (measure_congr ?_).trans (wait_strict h.1 ht (sub_nonneg.mpr hT))
    filter_upwards [he] with y hy
    obtain ⟨p,hp,hs,hh⟩ := hy
    apply propext
    rw [hh,ENNReal.ofReal_lt_ofReal_iff (ht.trans_lt hs),hp.wait_eq hs]
    exact (sub_lt_sub_iff_right t).symm
  · refine (lintegral_congr_ae ?_).trans (wait_mean h.1 ht)
    filter_upwards [he] with y hy
    obtain ⟨p,hp,_,hh⟩ := hy
    rw [hh,hp.time,ENNReal.ofReal_sub _ ht]

end RsaFormal.ForceFront.Pocket
