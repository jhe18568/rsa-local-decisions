import SoftShelteringPoissonRain.Positive.Disks.Round

/-! # An antipodal test for one outsider and for disjoint protruding pieces -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

namespace Round
open Real Disk
variable {S : Scene} {z x : Point} {p q : Pose}

theorem antipode (h : 0 < euclid x z) :
    ∃ y, euclid y z = 1/2 ∧ euclid x y = euclid x z + 1/2 := by
  let t := (1/2) / euclid x z
  let y := z - t • (x-z)
  have ht : 0 < t := by unfold t; positivity
  have h₁ : euclid y z = t * euclid x z := by
    rw [← sq_eq_sq₀ (euclid_nn _ _) (mul_nonneg ht.le (euclid_nn _ _)),
      mul_pow,euclid_sq,euclid_sq]
    simp only [y,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  have h₂ : euclid x y = (1+t) * euclid x z := by
    rw [← sq_eq_sq₀ (euclid_nn _ _) (mul_nonneg (by positivity) (euclid_nn _ _)),
      mul_pow,euclid_sq,euclid_sq]
    simp only [y,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  have he : t * euclid x z = 1/2 := div_mul_cancel₀ _ h.ne'
  exact ⟨y,h₁.trans he,by rw [h₂,add_mul,one_mul,he]⟩

theorem single_open (h : S.K = K) (hp : 1/2 < euclid p.2 z) :
    0 < poseMeasure (residue S (ball z (1/2)) (fun _ : Fin 1 => p)) := by
  obtain ⟨y,hy,he⟩ := antipode (show 0 < euclid p.2 z by linarith)
  exact uncovered h hy.le (fun _ => by rw [euclid_sym y,he]; linarith)

theorem no_double (h : S.K = K) {a : vector 2}
    (hz : poseMeasure (residue S (ball z (1/2)) a) = 0) (hx : 3/2 ≤ euclid x z)
    (hp : euclid x (a 0).2 < 1) (hq : euclid x (a 1).2 < 1) : False := by
  obtain ⟨y,hy,he⟩ := antipode (show 0 < euclid x z by linarith)
  apply (uncovered h (a := a) hy.le ?_).ne' hz
  intro i
  have hh := euclid_tri x (a i).2 y
  rw [euclid_sym (a i).2 y] at hh
  rw [he] at hh
  fin_cases i
  · exact (show 1 < euclid y (a 0).2 by norm_num at hh; linarith)
  · exact (show 1 < euclid y (a 1).2 by norm_num at hh; linarith)

theorem protrusions (h : S.K = K) {a : vector 2}
    (hz : poseMeasure (residue S (ball z (1/2)) a) = 0) :
    Disjoint (ball (a 0).2 1 \ win z (3/2)) (ball (a 1).2 1 \ win z (3/2)) := by
  apply Set.disjoint_left.mpr
  intro x hp hq
  have he : 3/2 ≤ euclid x.2 z := le_of_not_gt fun he => hp.2 ⟨hp.1.1.1,he.le⟩
  exact no_double h hz he hp.1.2 hq.1.2

def failQ (z : Point) := miss plane (ball z (1/2)) ⊤ z (1/2) 1

theorem miss_alone (h : S.K = K) (z : Point) :
    ∀ᵐ p ∂base, p.1 ∈ (failQ z).V → (failQ z).weight S {p} = 0 := by
  have hn : ∀ᵐ p ∂base, euclid p.1.2 z ≠ 1/2 := by
    rw [ae_iff]
    exact measure_mono_null (t := {p : Pose | euclid p.2 z = 1/2} ×ˢ univ) (fun p hp =>
      ⟨not_not.mp hp,trivial⟩) (by rw [split_base,Measure.prod_prod,tangent_null,zero_mul])
  filter_upwards [hn] with p hp
  intro hv
  have ht : 1/2 < euclid p.1.2 z :=
    lt_of_le_of_ne (le_of_not_gt fun h => hv.1.2 ⟨hv.1.1,h⟩) hp.symm
  have he := perpetual_price S (ball z (1/2)) (setup h z).bounded.measure_lt_top.ne (Q := failQ z)
    (by simp [failQ,miss]) trivial (singletonRow p)
  rw [residual_sites] at he
  have hh : ¬0 < (failQ z).weight S (range (singletonRow p)) :=
    fun hh => (single_open h ht).ne' (he.mp hh)
  have e : range (singletonRow p) = {p} := by ext; simp [singletonRow,eq_comm]
  simpa [e] using hh

end Round

end RsaFormal.ForceFront.Positive
