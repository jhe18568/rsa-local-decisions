import SoftShelteringPoissonRain.Saturation.Null

/-! # Every terminal miss with positive initial room extracts a finite killing family -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Saturation
open Local Midpoint Window Late

variable {S : Scene} {Ω : Set Pose} {X Y : Sky} {t : ℝ}

theorem finitely_many (h : RegularRain S Ω X) :
    {p ∈ winnersAt S X | p.1 ∈ S.F}.Finite := by
  refine Set.Finite.of_injOn (f := Prod.fst) ?_ ?_ (held_finite h.1 h.2.1)
  · exact fun p hp => ⟨hp.2,p.2,hp.1⟩
  · intro p hp q hq he
    by_contra hn
    exact winners_compatible h.1 h.2.1 hp.1 hq.1 hn (he ▸ self_hit S p.1)

namespace Zone
variable (Z : Zone S)

/-- On a miss, take precisely the future accepted direct competitors.
The second layer is only needed to evaluate their eligibility. -/
theorem miss_extract (he : Z.Encloses Ω) (ho : Ordered t X Y)
    (h : RegularRain S Ω (X ∪ Y))
    (hc : ¬ remains S Z.C (X ∪ Y))
    (hm : ¬ Z.laterHit t (X ∪ Y)) :
    contains (Z.block (seen S X)) Y := by
  let B := {q ∈ winnersAt S (X ∪ Y) | t ≤ q.2 ∧ q.1 ∈ Z.H}
  have hb : B ⊆ Y := by
    rintro q ⟨hq,ht,_⟩
    exact hq.1.resolve_left (fun hx => ht.not_gt (ho.1 hx))
  have hf : B.Finite := (finitely_many h).subset (fun _ hp => ⟨hp.1,Z.H_sub hp.2.2⟩)
  have hx : RegularRain S Ω X := h.sub subset_union_left
  refine ⟨B,hb,hf,?_,?_,?_⟩
  · intro q hq
    exact ⟨hq.2.2,(legalFuture_iff (he.2.mono subset_union_right) hx
      hq.2.2 (Z.H_sub hq.2.2) (p := q)).mp (ho.eligible h.1 (hb hq) hq.1.2)⟩
  · exact fun _ hp _ hq => winners_compatible h.1 h.2.1 hp.1 hq.1
  · have hz : Z.v (seen S (X ∪ Y)) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hc)
    refine measure_mono_null ?_ hz
    rintro p ⟨⟨hp,_,ha⟩,hg⟩
    refine ⟨hp,Z.sub hp,?_⟩
    intro q hq hit
    obtain ⟨hF,u,hw⟩ := (seen_mem h).mp hq
    rcases lt_or_ge u t with ht|ht
    · have h' : (q,u) ∈ winnersAt S X := by
        rw [ho.winners h.1]
        exact ⟨hw,ht⟩
      exact ha q ((seen_mem hx).mpr ⟨hF,u,h'⟩) hit
    · rcases Z.neighbor hp hF hit with hc|hh
      · exact hm ⟨_,hw,ht,hc⟩
      · exact hg _ ⟨hw,ht,hh⟩ hit

end Zone
end RsaFormal.ForceFront.Saturation
