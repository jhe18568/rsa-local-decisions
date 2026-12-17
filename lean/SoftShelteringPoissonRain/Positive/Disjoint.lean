import SoftShelteringPoissonRain.Positive.Average

/-! # The child query uses disjoint rain and none of the inserted labels -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

namespace Task
variable {Q : Task} {S : Scene} {X Y : Sky} {k : ℕ} {x : RowT (k+1)}

def region (Q : Task) := Q.A ∪ space Q.D

theorem next_region (h : Q.Valid) (S : Scene) (x : RowT (k+1)) :
    (Q.next S x).region ⊆ space Q.D :=
  fun _ hp => hp.elim (fun ha => layer_sub h S x ha.1) (fun hd => hd.1)

theorem legal.disjoint (hl : Q.legal S x) : Disjoint (range x) (Q.next S x).region := by
  apply Set.disjoint_left.mpr
  rintro p hp (ha|hd)
  · exact ha.2.2 ⟨p,hp,le_rfl,self_hit S p.1⟩
  · exact hd.2 (.inl (hl.in_V hp))

def supportedBy (P : Task → Sky → Prop) :=
  ∀ ⦃Q : Task⦄, Q.Valid → ∀ ⦃X Y : Sky⦄, X ∩ Q.region = Y ∩ Q.region → (P Q X ↔ P Q Y)

theorem agrees {A B : Sky} (h : X ∩ A = Y ∩ A) (hb : B ⊆ A) : X ∩ B = Y ∩ B :=
  Set.ext fun _ => ⟨fun hp => ⟨(h.subset ⟨hp.1,hb hp.2⟩).1,hp.2⟩,
    fun hp => ⟨(h.symm.subset ⟨hp.1,hb hp.2⟩).1,hp.2⟩⟩

theorem pass_support (S : Scene) : supportedBy (fun Q => Q.pass S) := by
  intro Q _ X Y h
  change Q.pass S X ↔ Q.pass S Y
  unfold pass kept
  rw [agrees h (show space Q.D ⊆ Q.region from subset_union_right)]
  exact enough_dep (agrees h subset_union_left)

theorem gain_dep (h : X ∩ Q.A = Y ∩ Q.A) :
    Q.gain S x X ↔ Q.gain S x Y :=
  and_congr (enough_dep h) (not_congr (enough_dep h))

theorem cert_support (S : Scene) (n : ℕ) : supportedBy (fun Q => Q.cert S n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro Q hv X Y h
    change Q.cert S n X ↔ Q.cert S n Y
    rw [cert,cert.eq_1 (X := Y)]
    have he := agrees h (show Q.A ⊆ Q.region from subset_union_left)
    refine or_congr (enough_dep he) (exists_congr fun k => exists_congr fun hk =>
      exists_congr fun x => ?_)
    have hn := ih (n-(k+1)) (by omega) (next_valid Q S x)
      (agrees h ((next_region hv S x).trans subset_union_right))
    have hs (hl : Q.legal S x) : range x ⊆ X ↔ range x ⊆ Y :=
      ⟨fun hs _ hp => (h.subset ⟨hs hp,.inr (hl.in_D hv hp)⟩).1,
       fun hs _ hp => (h.symm.subset ⟨hs hp,.inr (hl.in_D hv hp)⟩).1⟩
    exact ⟨fun ⟨h₁,hl,hg,hc⟩ => ⟨(hs hl).mp h₁,hl,(gain_dep he).mp hg,hn.mp hc⟩,
      fun ⟨h₁,hl,hg,hc⟩ => ⟨(hs hl).mpr h₁,hl,(gain_dep he).mpr hg,hn.mpr hc⟩⟩

variable {R : Task → Sky → Prop}

theorem skip_labels (hr : supportedBy R) (hl : Q.legal S x) (X : Sky) :
    R (Q.next S x) (range x ∪ X) ↔ R (Q.next S x) X := by
  apply hr (next_valid Q S x)
  rw [union_inter_distrib_right,Set.disjoint_iff_inter_eq_empty.mp hl.disjoint,empty_union]

theorem skip_gain (hv : Q.Valid) (hl : Q.legal S x) (X : Sky) :
    Q.gain S x (range x ∪ X) ↔ Q.gain S x X := by
  apply gain_dep
  have hd : Disjoint (range x) Q.A := Set.disjoint_left.mpr fun _ hp ha =>
    hv.sep _ ha (hl.in_D hv hp)
  rw [union_inter_distrib_right,Set.disjoint_iff_inter_eq_empty.mp hd,empty_union]

theorem product (hv : Q.Valid) (hb : Q.Borel) (hr : supportedBy R)
    (hm : Measurable (fun ω => R (Q.next S x) (raw ω))) :
    storm {ω | Q.gain S x (raw ω) ∧ R (Q.next S x) (raw ω)} =
      (Q.weight S (range x) - Q.weight S (beforeLast x)) *
        storm {ω | R (Q.next S x) (raw ω)} := by
  rw [← gain_prob hb S x]
  refine parts (P := Q.gain S x) (Q := R (Q.next S x)) hb.test
    (hb.const.gain S (x := fun _ => x) measurable_const measurable_id) hm
    (fun X => gain_dep (by rw [inter_assoc,inter_self])) ?_
  intro X
  apply hr (next_valid Q S x)
  have hs : (Q.next S x).region ⊆ Q.Aᶜ :=
    fun _ hp ha => hv.sep _ ha (next_region hv S x hp)
  rw [inter_assoc,inter_eq_self_of_subset_right hs]

end Task

end RsaFormal.ForceFront.Positive
