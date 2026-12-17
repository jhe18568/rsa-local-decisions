import SoftShelteringPoissonRain.Positive.Disks.Opposite

/-! # Which one-block terms remain at total degree two -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

variable {S : Scene} {Q : Task} {z : Point}

theorem one_legal (Q : Task) (S : Scene) (p) :
    Q.legal S (singletonRow p) ↔ p.1 ∈ Q.V :=
  ⟨fun h => h.1 0,fun h => ⟨fun _ => h,
    fun {_ _} e => (e.ne (by omega)).elim,fun _ _ he => (he (by omega)).elim⟩⟩

theorem single_range (p) : range (singletonRow p) = {p} := by ext; simp [singletonRow,eq_comm]

theorem single_delta (Q : Task) (S : Scene) (p) :
    Q.delta S (singletonRow p) = Q.weight S {p} - Q.weight S ∅ := by
  have he : Task.beforeLast (singletonRow p) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro _ ⟨⟨_,rfl⟩,h⟩
    exact (lt_irrefl p.2) h
  rw [Task.delta,he,single_range]

theorem one_step (Q : Task) (S : Scene) (P : Task → ℝ≥0∞) :
    Q.step S P 0 =
      ∫⁻ q, if q.1 ∈ Q.V then (Q.weight S {q} - Q.weight S ∅) * P (Q.next S (singletonRow q))
        else 0 ∂base := by
  let e := MeasurableEquiv.funUnique (Fin 1) Atom
  have he := (measurePreserving_funUnique base (Fin 1)).symm e
  refine Eq.trans (he.lintegral_comp_emb e.symm.measurableEmbedding (fun x : RowT 1 =>
    if Q.legal S x then Q.delta S x * P (Q.next S x) else 0)).symm ?_
  apply lintegral_congr
  intro q
  rw [show e.symm q = singletonRow q from rfl,one_legal,single_delta]

theorem next_one (Q : Task) (S : Scene) (p) :
    (Q.next S (singletonRow p)).A = space (Q.layer S (singletonRow p)) ∩ earlier p.2 := by
  ext q
  exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,by
    rintro ⟨_,⟨_,rfl⟩,he,_⟩
    exact he.not_gt h.2⟩⟩

namespace Round
open Real Disk

theorem no_blank (h : S.K = K) (z : Point) : (failQ z).weight S ∅ = 0 := by
  have hv : 0 < poseMeasure (ball z (1/2)) := by
    rw [ball_mass z (by norm_num)]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  have hp := perpetual_price S (ball z (1/2)) (setup h z).bounded.measure_lt_top.ne (Q := failQ z)
    (by simp [failQ,miss]) trivial (Fin.elim0 : RowT 0)
  have he : residual S (ball z (1/2)) (range (Fin.elim0 : RowT 0)) = ball z (1/2) :=
    by ext; simp [residual]
  rw [he,range_eq_empty] at hp
  exact nonpos_iff_eq_zero.mp (not_lt.mp (fun hh => hv.ne' (hp.mp hh)))

theorem one_loss (h : S.K = K) (z : Point) (P : Task → ℝ≥0∞) :
    (failQ z).step S P 0 = 0 := by
  rw [one_step]
  refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans lintegral_zero
  filter_upwards [miss_alone h z] with q hq
  split
  · rename_i hq'
    rw [hq hq',zero_tsub,zero_mul]
  · rfl

theorem minus_one (h : S.K = K) (z : Point) :
    minus S plane (ball z (1/2)) ⊤ z (1/2) 1 1 = 0 := by
  have hv : (failQ z).Valid := ((setup h z).negative _).valid
  have hb : (failQ z).Borel := ((setup h z).negative _).borel
  change ((failQ z).mass S 1).toReal = _
  simp [Task.budget hv hb,no_blank h z,one_loss h z]

def pair (S : Scene) (z : Point) (x : RowT 2) :=
  if (failQ z).legal S x then (failQ z).delta S x * ((failQ z).next S x).weight S ∅ else 0

theorem two_loss (h : S.K = K) (z : Point) :
    (failQ z).mass S 2 = ∫⁻ x, pair S z x ∂iidArray base 2 := by
  have hv : (failQ z).Valid := ((setup h z).negative _).valid
  have hb : (failQ z).Borel := ((setup h z).negative _).borel
  rw [Task.budget hv hb,no_blank h z,Finset.sum_range_succ,Finset.sum_range_succ,
    Finset.sum_range_zero,zero_add,one_loss h z,zero_add,zero_add]
  apply lintegral_congr
  intro x
  simp only [pair,mass_zero (Task.next_valid _ _ _) (hb.next _ _)]

end Round

end RsaFormal.ForceFront.Positive
