import SoftShelteringPoissonRain.Pocket.Mark

/-! # Both fates in a straddling opening have probability at least one in 576 -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Pocket
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

variable {z : Point} {X Y : Sky} {a : Box} {t : ℝ} {p : Atom}

theorem new_cover (h : Fits z a) (hr : RegularRain (arena z) plane (X ∪ Y)) (ho : Ordered t X Y)
    (hi : present a (seen (arena z) X)) {q : Atom}
    (hq : q ∈ winnersAt (arena z) (X ∪ Y)) (ht : t ≤ q.2)
    (hc : q.1 ∈ (query z).C) : q.1 ∈ hole a := by
  have hs := hr.sub (Y := X) subset_union_left
  apply h.only_cover hc
  intro i
  obtain ⟨b,hb,he⟩ := hi i
  obtain ⟨_,s,hw⟩ := (seen_mem hs).mp hb
  rw [ho.winners hr.1] at hw
  have hn : q ≠ (b,s) := fun e => ht.not_gt (show q.2 < t from e.symm ▸ hw.2)
  rw [← he]
  exact le_of_not_gt fun he => winners_compatible hr.1 hr.2.1 hq hw.1 hn
    ((Disk.collision rfl _ _).mpr he)

theorem first_decides (h : Fits z a) (hr : RegularRain (arena z) plane (X ∪ Y))
    (ho : Ordered t X Y) (hi : present a (seen (arena z) X))
    (hw : waiting a (seen (arena z) X)) (hf : First a Y p) :
    (query z).laterHit t (X ∪ Y) ↔ p.1 ∈ (query z).C := by
  have hp := first_taken h hr ho hi hw hf
  constructor
  · rintro ⟨q,hq,ht,hc⟩
    have hq' := new_cover h hr ho hi hq ht hc
    have he : p = q := by_contra fun hn => winners_compatible hr.1 hr.2.1 hp hq hn
      (h.1.clique hf.2.1 hq')
    exact he.symm ▸ hc
  · exact fun hc => ⟨p,hp,le_of_not_gt (ho.2 hf.1),hc⟩

theorem chance_eq {x : Sample} (h : Fits z a) (ht : 0 ≤ t)
    (hr : RegularRain (arena z) plane (raw x)) (hx : raw x ⊆ earlier t)
    (hi : present a (seen (arena z) (raw x))) (hw : waiting a (seen (arena z) (raw x))) :
    (query z).chance plane t (positions (arena z) (raw x)) =
      poseMeasure.real (hole a ∩ (query z).C) / size a := by
  rw [← uniform h.1 ((hole_meas a).inter (query z).meas) inter_subset_left ht,Zone.chance]
  apply measureReal_congr
  filter_upwards [merged_regular plane_meas hx hr,first_exists h.1 ht,fresh_support plane t] with y hy hf hs
  obtain ⟨h₁,h₂⟩ := seeded hr hx
  have hp : positions (arena z) (raw (seed (arena z) x)) = positions (arena z) (raw x) := by
    rw [raw_seed,positions,positions,self_seed hr]
  have ho : Ordered t (raw (seed (arena z) x)) (raw y) := ⟨h₁,hs⟩
  have he (q) (hq : First a (raw y) q) := first_decides h hy ho (h₂.symm ▸ hi) (h₂.symm ▸ hw) hq
  apply propext
  rw [← hp,(query z).next_iff ho hy.1]
  obtain ⟨p,hp⟩ := hf
  exact ⟨fun hh => ⟨p,hp.1,⟨hp.2.1,(he _ hp).mp hh⟩,hp⟩,
    fun ⟨q,_,hq,h'⟩ => (he _ h').mpr hq.2⟩

theorem side_bound (h : Valid a) {C : Set Pose} {p : Point} (hs : patch p (gap a) ⊆ C)
    (hc : C ⊆ hole a) : 1/576 ≤ poseMeasure.real C / size a := by
  have he : poseMeasure.real (patch p (gap a)) = π*gap a^2/16 := by
    rw [measureReal_def,patch_volume _ h.small.1,ENNReal.toReal_ofReal (by positivity)]
  have hh := measureReal_mono (μ := poseMeasure) hs (measure_ne_top_of_subset hc (hole_bounded _).measure_lt_top.ne)
  rw [le_div_iff₀ h.pos]
  linarith only [hh,he,h.volume_bounds.2]

theorem both_possible {x : Sample} (h : Fits z a) (hd : crosses z a) (ht : 0 ≤ t)
    (hr : RegularRain (arena z) plane (raw x)) (hx : raw x ⊆ earlier t)
    (hi : present a (seen (arena z) (raw x))) (hw : waiting a (seen (arena z) (raw x))) :
    (query z).chance plane t (positions (arena z) (raw x)) ∈ Icc (1/576:ℝ) (1-1/576) := by
  obtain ⟨u,v,hu,hv⟩ := patches h.1 hd
  rw [chance_eq h ht hr hx hi hw]
  have hf := (hole_bounded a).measure_lt_top (μ := poseMeasure)
  have he : poseMeasure.real (hole a ∩ (query z).C) +
      poseMeasure.real (hole a \ (query z).C) = size a := by
    have hdis : Disjoint (hole a ∩ (query z).C) (hole a \ (query z).C) :=
      Set.disjoint_left.mpr fun _ h h' => h'.2 h.2
    rw [← measureReal_union hdis
      ((hole_meas _).diff (query z).meas) (measure_ne_top_of_subset inter_subset_left hf.ne)
      (measure_ne_top_of_subset sdiff_subset hf.ne),inter_union_sdiff]
    rfl
  refine ⟨side_bound h.1 hu inter_subset_left,?_⟩
  have hs := side_bound h.1 hv sdiff_subset
  have eq := congrArg (· / size a) he
  rw [add_div,div_self h.1.pos.ne'] at eq
  linarith only [hs,eq]

end RsaFormal.ForceFront.Pocket
