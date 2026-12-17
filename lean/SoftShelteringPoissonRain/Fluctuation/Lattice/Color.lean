import SoftShelteringPoissonRain.Fluctuation.Lattice.Early

/-! # Nine colours select deterministic independent subfamilies of large enough size -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

namespace Grid

abbrev Color := Fin 3 × Fin 3

def color (i : Site) : Color :=
  (⟨(i.1%3).toNat,by omega⟩,⟨(i.2%3).toNat,by omega⟩)

theorem apart_color {i j : Site} (he : color i = color j) (hn : i ≠ j) : 2 < rad (i-j) := by
  have h₁ : (i.1%3).toNat = (j.1%3).toNat := congrArg (fun c : Color => c.1.val) he
  have h₂ : (i.2%3).toNat = (j.2%3).toNat := congrArg (fun c : Color => c.2.val) he
  simp only [rad,Prod.fst_sub,Prod.snd_sub]
  by_contra! h
  exact hn (Prod.ext (by omega) (by omega))

theorem large_class (I : Finset Site) :
    ∃ J : Finset Site, J ⊆ I ∧ I.card ≤ 9*J.card ∧
      ∀ i ∈ J, ∀ j ∈ J, i ≠ j → 2 < rad (i-j) := by
  let f := fun c => (I.filter fun i => color i = c).card
  obtain ⟨c,_,hc⟩ := Finset.univ.exists_max_image f Finset.univ_nonempty
  refine ⟨I.filter fun i => color i = c,Finset.filter_subset _ _,?_,?_⟩
  · have h := Finset.sum_card_fiberwise_eq_card_filter I Finset.univ color
    simp only [Finset.mem_univ,Finset.filter_true] at h
    exact h.symm.le.trans ((Finset.sum_le_sum hc).trans_eq (by simp [Color,f]))
  · exact fun _ hi _ hj => apart_color
      ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)

variable {S : Scene} {z : Point} {d t : ℝ}

def localTest (S : Scene) (z : Point) (d t : ℝ) (i : Site) :=
  Test.bad S (patch (centre z d i) d 1) (cell z d i) t

def allTests (S : Scene) (z : Point) (d t : ℝ) (I : Finset Site) (X : Sky) :=
  ∀ i ∈ I, localTest S z d t i X

theorem all_meas (S : Scene) (z d t I) : Measurable fun ω => allTests S z d t I (raw ω) :=
  Measurable.forall fun _ => measurable_const.imp
    (Test.bad_meas S (patch_meas _ _ _) (poses_meas _ _) _)

theorem all_prob (S : Scene) (z : Point) (hd : 0 < d) (t : ℝ) (I : Finset Site)
    (h : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → 2 < rad (i-j)) :
    storm {ω | allTests S z d t I (raw ω)} = risk S d t ^ I.card := by
  induction I using Finset.induction_on with
  | empty => simp [allTests]
  | @insert i I hi ih =>
    let A := patch (centre z d i) d 1 ×ˢ Ioo 0 t
    let P := localTest S z d t i
    let Q := allTests S z d t I
    have hl : ReadsPart A P := Test.bad_reads S (in_halo hd z i) _
    have hr : ReadsPart Aᶜ Q := by
      intro X
      refine forall_congr' fun j => forall_congr' fun hj => ?_
      refine (Test.bad_reads S (in_halo hd z j) t).mono ?_ X
      intro p hp he
      have hij := h i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj)
        (fun e => hi (e.symm ▸ hj))
      exact disjoint_left.mp (disjoint_halo hd z hij) he.1 hp.1
    have hp : storm {ω | P (raw ω)} = risk S d t := risk_eq _ _ _ _
    have hq : storm {ω | Q (raw ω)} = risk S d t ^ I.card :=
      ih fun _ hx _ hy => h _ (Finset.mem_insert_of_mem hx) _ (Finset.mem_insert_of_mem hy)
    have he (X) : allTests S z d t (insert i I) X ↔ P X ∧ Q X := by
      simp [allTests,P,Q]
    simp_rw [he]
    rw [parts ((patch_meas _ _ _).prod measurableSet_Ioo)
      (P := P) (Q := Q) (Test.bad_meas _ (patch_meas _ _ _) (poses_meas _ _) _)
      (all_meas _ _ _ _ _) hl hr,hp,hq,Finset.card_insert_of_notMem hi,pow_succ',mul_comm]

end Grid

end RsaFormal.ForceFront.Fluctuation
