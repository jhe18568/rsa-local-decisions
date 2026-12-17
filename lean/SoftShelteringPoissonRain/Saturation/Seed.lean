import SoftShelteringPoissonRain.Saturation.Force

/-! # Independent continuation from a fixed realized history, including null prefixes -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Saturation
open Local Midpoint Window Late

open Filter
variable {S : Scene} {Ω : Set Pose} {X Y : Sky} {t u : ℝ} {x : Sample}

/-- Only the accepted marks of a prefix are needed. Artificial ordering of
the seed is unnecessary, since all these marks are mutually compatible. -/
def seed (S : Scene) (x : Sample) := cut (winnersAt S (raw x)) x

theorem raw_seed (S : Scene) (x : Sample) :
    raw (seed S x) = winnersAt S (raw x) := by
  rw [seed,raw_cut,inter_eq_self_of_subset_right]
  exact fun _ h => h.1

theorem self_seed (h : RegularRain S Ω X) : winnersAt S (winnersAt S X) = winnersAt S X := by
  have hc := h.1.sub (Y := winnersAt S X) (fun _ hp => hp.1)
  ext p
  refine ⟨And.left,fun hp => ⟨hp,(decision hc hp).mpr ?_⟩⟩
  intro q hq he _
  exact winners_compatible h.1 h.2.1 hp hq (fun e => he.1.ne' (congrArg Prod.snd e)) he.2

theorem seed_chain {p : Atom} {n : ℕ} (ho : Ordered t X Y) (ht : Zone.together S X)
    (h : chain S (X ∪ Y) (n+1) p) : chain S Y n p := by
  induction n generalizing p with
  | zero => trivial
  | succ n ih =>
    obtain ⟨q,hq,hp,hc⟩ := h
    rcases hq with hq|hq
    · obtain ⟨r,hr,he,_⟩ := hc
      have hh : r.2 < t := he.1.trans (ho.1 hq)
      exact (ht q hq r (hr.resolve_right (fun hy => ho.2 hy hh))
        (fun e => he.1.ne' (congrArg Prod.snd e)) he.2).elim
    · exact ⟨q,hq,hp,ih hc⟩

theorem seed_merge (hx : RegularRain S Ω X) (hy : RegularRain S Ω Y)
    (ho : Ordered t X Y) (hc : Zone.together S X) :
    RegularRain S Ω (X ∪ Y) := by
  have hn (p q : Atom) (hp : p ∈ X) (hq : q ∈ Y) : p.2 ≠ q.2 :=
    ((show p.2 < t from ho.1 hp).trans_le (le_of_not_gt (show ¬q.2 < t from ho.2 hq))).ne
  refine ⟨?_,?_,union_subset hx.2.2 hy.2.2⟩
  · rintro p (hp|hp)
    · refine ⟨1,?_⟩
      rintro ⟨q,hq,h,_⟩
      have hq' : q ∈ X := hq.resolve_right (fun he => ho.2 he
        (show q.2 < t from h.1.trans (ho.1 hp)))
      exact hc p hp q hq' (fun e => h.1.ne' (congrArg Prod.snd e)) h.2
    · obtain ⟨n,h⟩ := hy.1 p hp
      exact ⟨n+1,fun he => h (seed_chain ho hc he)⟩
  · rintro p (hp|hp) q (hq|hq) ht
    · exact hx.2.1 hp hq ht
    · exact (hn p q hp hq ht).elim
    · exact (hn q p hq hp ht.symm).elim
    · exact hy.2.1 hp hq ht

theorem fresh_regular (S : Scene) (hΩ : MeasurableSet Ω) (t : ℝ) :
    ∀ᵐ y ∂fresh Ω t, RegularRain S Ω (raw y) := by
  have h := cut_law_raw (intensity Ω) (earlier_meas t).compl
  rw [fresh,← h.map_eq,ae_map_iff (p := fun x => RegularRain S Ω (raw x))
    h.measurable.aemeasurable (regular_meas S hΩ)]
  filter_upwards [regular S hΩ] with ω hw
  rw [raw_cut]
  exact hw.sub inter_subset_left

theorem merged_regular (hΩ : MeasurableSet Ω) (hp : raw x ⊆ earlier t)
    (h : RegularRain S Ω (raw x)) :
    ∀ᵐ y ∂fresh Ω t, RegularRain S Ω (raw (seed S x) ∪ raw y) := by
  filter_upwards [fresh_regular S hΩ t,fresh_support Ω t] with y hy hs
  rw [raw_seed]
  exact seed_merge (h.sub (fun _ hx => hx.1)) hy
    ⟨fun _ hx => hp hx.1,hs⟩ (fun _ hx _ hq => winners_compatible h.1 h.2.1 hx hq)

/-- A second deterministic time cut inside a restarted run. It gives
a fresh last component regardless of the fixed earlier input. -/
theorem fixed_cut {P : Sky → Prop} (hΩ : MeasurableSet Ω)
    (hm : MeasurableSet {y | P (raw y)}) (htu : t ≤ u) (hx : raw x ⊆ earlier t)
    (hs : ∀ᵐ y ∂fresh Ω t, RegularRain S Ω (raw x ∪ raw y))
    (h : ∀ B : Sky, B ⊆ earlier u → ∀ᵐ y ∂fresh Ω u,
      RegularRain S Ω (B ∪ raw y) → P (B ∪ raw y)) :
    ∀ᵐ y ∂fresh Ω t, P (raw x ∪ raw y) := by
  let μ := (intensity Ω).restrict (earlier t)ᶜ
  have he : μ.restrict (earlier u)ᶜ = (intensity Ω).restrict (earlier u)ᶜ :=
    Measure.restrict_restrict_of_subset
      (fun _ hy ht => hy (lt_of_lt_of_le (show _ < t from ht) htu))
  let R := fun y : Sample => RegularRain S Ω (raw x ∪ raw y) → P (raw x ∪ raw y)
  have hr : MeasurableSet {y | R y} := by
    have hh := ((regular_meas S hΩ).mem.imp hm.mem).setOf.preimage
      (paste_meas.comp (measurable_prodMk_left (x := x)))
    simpa only [Function.comp_def,Function.uncurry_apply_pair,preimage_ofPred_eq,
      mem_ofPred_eq,raw_paste] using hh
  have hp : ∀ᵐ z ∂(spray (μ.restrict (earlier u))).prod (spray (μ.restrict (earlier u)ᶜ)),
      R (paste z.1 z.2) := by
    apply (Measure.ae_prod_iff_ae_ae (p := fun z => R (paste z.1 z.2)) (hr.preimage paste_meas)).mpr
    have hx' : raw x ⊆ earlier u := fun _ hp => (show _ < t from hx hp).trans_le htu
    filter_upwards [supported (μ := μ.restrict (earlier u)) (earlier_meas u)
      (ae_restrict_mem (earlier_meas u))] with b hb
    simpa only [R,raw_paste,union_assoc,he,fresh] using h _ (union_subset hx' hb)
  have ha := (separate_law μ (earlier_meas u)).quasiMeasurePreserving.ae hp
  have ha' : ∀ᵐ y ∂fresh Ω t, R y := by
    simpa only [R,separate,paste_separate] using ha
  exact hs.mp ha'

end RsaFormal.ForceFront.Saturation
