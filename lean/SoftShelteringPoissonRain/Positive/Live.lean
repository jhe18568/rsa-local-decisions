import SoftShelteringPoissonRain.Positive.Local

/-! # When the two full-time branches have strictly positive mass -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

variable {S : Scene} {Ω C : Set Pose} {z : Point} {r d : ℝ} {Q : Task}
    {Y : Sky} {k : ℕ}

theorem low_price (hb : Q.Borel) (hp : Q.plain) (S : Scene) :
    decay (base Q.A) ≤ Q.H S := by
  have hw : Q.weight S ∅ = decay (base Q.A) := by
    simp [Task.weight,Task.asks,hp,Task.price,Task.forbidden,stops]
  rw [← hw,← Task.enough_prob hb S countable_empty]
  exact measure_mono fun _ => Task.enough_mono (empty_subset _)

theorem slab_volume (D : Set Pose) (t : ℝ) :
    base (space D ∩ earlier t) = poseMeasure D * ENNReal.ofReal t := by
  have he : space D ∩ earlier t ∩ (univ ×ˢ Ioi (0:ℝ)) = D ×ˢ Ioo 0 t := by
    ext; simp [space,Saturation.earlier,and_left_comm,and_assoc,and_comm]
  rw [base,intensity,Measure.restrict_apply' (MeasurableSet.univ.prod measurableSet_Ioi),
    he,ambient,Measure.prod_prod,Real.volume_Ioo,sub_zero]

theorem layer_finite (S : Scene) (h : poseMeasure Q.V ≠ ⊤) (x : RowT (k+1)) :
    poseMeasure (Q.layer S x) ≠ ⊤ := by
  have hs : Q.layer S x ⊆ Q.V ∪ ⋃ i, ban S (x i).1 :=
    fun _ hp => hp.imp_right fun h => mem_iUnion.mpr h.2
  apply measure_ne_top_of_subset hs
  refine (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨h.lt_top,?_⟩) |>.ne
  refine (measure_iUnion_le _).trans_lt ?_
  rw [tsum_fintype]
  exact ENNReal.sum_lt_top.mpr fun i _ => (ban_mass S (x i).1).trans_lt ENNReal.ofReal_lt_top

theorem child_pos (hb : Q.Borel) (hf : Bornology.IsBounded Q.V)
    (S : Scene) (x : RowT (k+1)) : 0 < (Q.next S x).H S := by
  refine (decay_pos.mpr ?_).trans_le (low_price (hb.next S x) trivial S)
  have hs : (Q.next S x).A ⊆ space (Q.layer S x) ∩ earlier (Task.cutoff x) :=
    fun _ hp => ⟨hp.1,hp.2.1⟩
  exact measure_ne_top_of_subset hs ((slab_volume _ _).trans_ne
    (ENNReal.mul_ne_top (layer_finite _ hf.measure_lt_top.ne x) ENNReal.ofReal_ne_top))

theorem plus_zero (h : Setup S Ω C z r d) :
    hitProb S Ω C ⊤ = 0 ↔ poseMeasure C = 0 := by
  rw [hitProb,measureReal_eq_zero_iff,plus_eq h,times_top]
  have hm := (first_family S h.domain h.target ⊤ z r d).H S
  constructor
  · intro hz
    have hz' := (lintegral_eq_zero_iff (μ := poseMeasure.restrict C)
      (hm.lintegral_prod_right' (ν := volume.restrict (Ioi 0)))).mp hz
    have hne (p : Atom) : (afterFirst S Ω C ⊤ z r d p).H S ≠ 0 :=
      (child_pos (hit_borel h.domain h.target ⊤ z r d) h.bounded S _).ne'
    by_contra hn
    have : NeZero (poseMeasure.restrict C) :=
      ⟨fun e => hn (by simpa using congrArg (fun μ : Measure Pose => μ univ) e)⟩
    obtain ⟨x,hx⟩ := hz'.exists
    have hh := (lintegral_eq_zero_iff (μ := volume.restrict (Ioi (0:ℝ)))
      (hm.comp (f := Prod.mk x) measurable_prodMk_left)).mp hx
    have : NeZero (volume.restrict (Ioi (0:ℝ))) :=
      ⟨fun e => by simpa [Real.volume_Ioi] using congrArg (fun μ : Measure ℝ => μ univ) e⟩
    obtain ⟨s,hs⟩ := hh.exists
    exact hne (x,s) hs
  · intro h
    rw [Measure.restrict_eq_zero.mpr h,lintegral_zero_measure]

def residual (S : Scene) (C : Set Pose) (Y : Sky) :=
  {p ∈ C | ∀ q ∈ Y, ¬ S.collide p q.1}

theorem perpetual_price (S : Scene) (C : Set Pose) (h : poseMeasure C ≠ ⊤)
    {Q : Task} (ha : Q.A = space C) (hp : Q.plain) (x : RowT k) :
    0 < Q.weight S (range x) ↔ poseMeasure (residual S C (range x)) = 0 := by
  rw [Task.weight,ite_eq_left (show Q.asks (range x) from .inl hp),Task.price,decay_pos]
  let B := residual S C (range x)
  have he : space B ⊆ Q.forbidden S (range x) :=
    fun _ h => ⟨ha.symm ▸ (show _ ∈ space C from h.1),fun ⟨q,hq,_,hh⟩ => h.2 q hq hh⟩
  have hv : base (space B) = poseMeasure B * ⊤ := by
    have eq : space B ∩ (univ ×ˢ Ioi (0:ℝ)) = B ×ˢ Ioi 0 := by ext; simp [space]
    rw [base,intensity,Measure.restrict_apply' (MeasurableSet.univ.prod measurableSet_Ioi),
      eq,ambient,Measure.prod_prod,Real.volume_Ioi]
  constructor
  · intro hn
    by_contra h'
    exact hn (top_unique (le_trans (le_of_eq (hv.trans (ENNReal.mul_top h')).symm) (measure_mono he)))
  · intro hz
    have hz' : base (space B) = 0 := by rw [hv,show poseMeasure B = 0 from hz,zero_mul]
    obtain ⟨u,hu⟩ := (finite_range fun i => (x i).2).bddAbove
    have hs : Q.forbidden S (range x) ⊆ (space C ∩ earlier u) ∪ space B := by
      intro p h
      have hc : p.1 ∈ C := ha.subset h.1
      by_cases ht : p.2 < u
      · exact .inl ⟨hc,ht⟩
      · refine .inr ⟨hc,?_⟩
        rintro _ ⟨i,rfl⟩ hh
        exact h.2 ⟨_,⟨i,rfl⟩,(hu ⟨i,rfl⟩).trans (le_of_not_gt ht),hh⟩
    apply measure_ne_top_of_subset hs
    exact ((measure_union_le _ _).trans_eq (by rw [hz',add_zero,slab_volume])).trans_lt
      (ENNReal.mul_lt_top h.lt_top ENNReal.ofReal_lt_top) |>.ne

end RsaFormal.ForceFront.Positive
