import SoftShelteringPoissonRain.Fluctuation.Certificates.Windows

/-! # The nine-cell complement is a finite Boolean test on each Poisson table -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

open Grid

namespace LocalPrice

def boxes (d : ℝ) := patch 0 d 1

def cylinder (d t : ℝ) := boxes d ×ˢ Ioo 0 t

def test (S : Scene) (d t : ℝ) := Test.bad S (boxes d) (poses 0 d) t

def closed (S : Scene) (d t : ℝ) (n : ℕ) : Set (RowT n) :=
  {x | ∀ I : Finset (Fin n),
    ¬Test.plan S (boxes d) (poses 0 d) 0 t (range x) (x '' (I : Set (Fin n)))}

variable {S : Scene} {d t : ℝ} {n : ℕ}

theorem closed_iff (S : Scene) (d t) (x : RowT n) :
    x ∈ closed S d t n ↔ ¬ test S d t (range x) := by
  constructor
  · rintro h ⟨Y,hy,hf,hp⟩
    let I := Finset.univ.filter fun i => x i ∈ Y
    have he : x '' (I : Set (Fin n)) = Y := by
      ext p
      constructor
      · rintro ⟨i,hi,rfl⟩
        exact (Finset.mem_filter.mp hi).2
      · intro h
        obtain ⟨i,rfl⟩ := hy h
        exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,h⟩,rfl⟩
    exact h I (he.symm ▸ hp)
  · intro h I hp
    exact h ⟨_,image_subset_range _ _,I.finite_toSet.image _,hp⟩

theorem cylinder_meas (d t) : MeasurableSet (cylinder d t) :=
  (patch_meas _ _ _).prod measurableSet_Ioo

theorem test_meas (S : Scene) (d t) : Measurable fun ω => test S d t (raw ω) :=
  Test.bad_meas S (patch_meas _ _ _) (Grid.poses_meas _ _) t

theorem closed_meas (S : Scene) (d t n) : MeasurableSet (closed S d t n) := by
  have hm := on_row (Q := fun X => ¬ test S d t X) (test_meas S d t).not.setOf
  have he : closed S d t n = Sigma.mk n ⁻¹' {a | ¬ test S d t (pts a)} :=
    Set.ext fun x => closed_iff _ _ _ x
  rw [he]
  exact hm.preimage (measurable_layer _)

theorem test_reads (hd : 0 < d) (S : Scene) (t) :
    ReadsPart (cylinder d t) (test S d t) := by
  have h : Grid.poses 0 d ⊆ boxes d := by simpa [cell,boxes] using in_halo hd 0 0
  exact Test.bad_reads S h t

abbrev slab (d t : ℝ) := base.restrict (cylinder d t)

instance finite (d t : ℝ) : IsFiniteMeasure (slab d t) := by
  rw [slab,cylinder,slab_base _ le_rfl]
  exact slab_finite (poses_bounded _ _) _ _

theorem slab_mass (hd : 0 < d) (ht : 0 ≤ t) : (slab d t).real univ = 9*d^2*t := by
  rw [slab,cylinder,slab_base _ le_rfl,measureReal_restrict_apply_univ,ambient,
    measureReal_prod_prod,Real.volume_real_Ioo,sub_zero,max_eq_left ht]
  have hw : width d 1 = 3*d := by unfold width; push_cast; ring
  have he := cell_mass 0 0 (show 0 ≤ 3*d by positivity)
  rw [cell,centre_zero] at he
  rw [boxes,patch,hw,measureReal_def,he,ENNReal.toReal_ofReal (by positivity)]
  ring

theorem transfer (hd : 0 < d) (S : Scene) (t) :
    storm {ω | ¬test S d t (raw ω)} =
      process (slab d t) {a | ¬test S d t (pts a)} := by
  have he := window_law base (cylinder_meas d t) (test_meas S d t).not.setOf
  simp only [preimage_ofPred_eq,raw_cut,raw_tag] at he
  simp_rw [← test_reads hd S t _] at he
  exact he

end LocalPrice

end RsaFormal.ForceFront.Fluctuation
