import SoftShelteringPoissonRain.Late.Frame

/-! # A measurable square grid covering every pose and angle -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Late
open Window Midpoint

open Local SoftSheltering

namespace Frame
variable {F : Frame} {K : Set Point} {S : Scene}

abbrev Index := ℤ × ℤ

def key (F : Frame) (z : Point) : Index := (⌊z.1/F.ℓ⌋,⌊z.2/F.ℓ⌋)

def tile (F : Frame) (i : Index) := {z | F.key z = i}

def mid (F : Frame) (i : Index) : Point := (((i.1:ℝ)+1/2)*F.ℓ,((i.2:ℝ)+1/2)*F.ℓ)

theorem tile_eq (h : 0 < F.ℓ) (i : Index) :
    F.tile i = Ico ((i.1:ℝ)*F.ℓ) ((i.1+1:ℝ)*F.ℓ) ×ˢ
      Ico ((i.2:ℝ)*F.ℓ) ((i.2+1:ℝ)*F.ℓ) := by
  ext z
  simp [tile,key,Prod.ext_iff,Int.floor_eq_iff,le_div_iff₀ h,div_lt_iff₀ h]

theorem tile_borel (h : 0 < F.ℓ) (i : Index) : MeasurableSet (F.tile i) := by
  rw [tile_eq h]
  exact measurableSet_Ico.prod measurableSet_Ico

theorem tile_area (h : 0 < F.ℓ) (i : Index) : volume (F.tile i) = ENNReal.ofReal (F.ℓ^2) := by
  rw [tile_eq h,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ico,Real.volume_Ico]
  simp [add_mul,pow_two,ENNReal.ofReal_mul h.le]

theorem within_tile (h : 0 < F.ℓ) {z : Point} {i : Index} (hz : z ∈ F.tile i) :
    euclid z (F.mid i) ≤ Real.sqrt 2 * F.ℓ / 2 := by
  rw [tile_eq h] at hz
  rcases hz with ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩
  have hx : |z.1 - (F.mid i).1| ≤ F.ℓ/2 := by
    simp only [mid,abs_le]; constructor <;> linarith
  have hy : |z.2 - (F.mid i).2| ≤ F.ℓ/2 := by
    simp only [mid,abs_le]; constructor <;> linarith
  rw [← sq_le_sq₀ (euclid_nn _ _) (by positivity),euclid_sq,div_pow,mul_pow,
    Real.sq_sqrt (by norm_num)]
  linarith [sq_le_sq.mpr (hx.trans (le_abs_self _)),sq_le_sq.mpr (hy.trans (le_abs_self _))]

theorem center_inside (hf : F.Fits S.K) {p : Pose} {i : Index}
    (hp : F.center p ∈ F.tile i) : F.mid i ∈ S.material p := by
  apply inside_material hf
  rw [euclid_sym]
  refine (within_tile hf.step hp).trans_lt ?_
  have h₂ : (0:ℝ) < Real.sqrt 2 := by positivity
  have he := mul_lt_mul_of_pos_left hf.small h₂
  rw [← mul_assoc,← pow_two,Real.sq_sqrt (by norm_num)] at he
  linarith

theorem finite_keys (F : Frame) (S : Scene) : ((F.key ∘ F.center) '' S.F).Finite := by
  let g (p : Pose) : Point := ((F.center p).1/F.ℓ,(F.center p).2/F.ℓ)
  have hg : Continuous g := (F.center_cont.fst.div_const _).prodMk (F.center_cont.snd.div_const _)
  obtain ⟨C,hC⟩ := (S.bounded.isCompact_closure.image hg).isBounded.exists_norm_le
  refine (finite_Icc (⌊-C⌋,⌊-C⌋) (⌊C⌋,⌊C⌋)).subset ?_
  rintro _ ⟨p,hp,rfl⟩
  have h := hC _ (mem_image_of_mem g (subset_closure hp))
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff,abs_le,abs_le] at h
  exact ⟨⟨Int.floor_mono h.1.1,Int.floor_mono h.2.1⟩,Int.floor_mono h.1.2,Int.floor_mono h.2.2⟩

def indices (F : Frame) (S : Scene) := (F.finite_keys S).toFinset
abbrev Label (F : Frame) (S : Scene) := ↥(F.indices S)

def grid (S : Scene) {F : Frame} (hf : F.Fits S.K) : Tiling S (F.Label S) where
  cell i := S.F ∩ F.center ⁻¹' F.tile i.val
  borel i := S.borel.inter ((tile_borel hf.step i.val).preimage F.center_cont.measurable)
  sub _ := inter_subset_left
  cover p hp := by
    have hi : F.key (F.center p) ∈ F.indices S :=
      (F.finite_keys S).mem_toFinset.mpr ⟨p,hp,rfl⟩
    exact ⟨⟨_,hi⟩,hp,rfl⟩
  separate := fun h h' => Subtype.ext (Eq.trans (Eq.symm h.2) h'.2)
  clique i _ hp _ hq := not_disjoint_iff.mpr
    ⟨_,center_inside hf hp.2,center_inside hf hq.2⟩

theorem translation_area (h : 0 < F.ℓ) (i : Index) :
    poseMeasure (F.center ⁻¹' F.tile i) = ENNReal.ofReal (F.ℓ^2) := by
  rw [poseMeasure,Measure.prod_apply ((tile_borel h _).preimage F.center_cont.measurable)]
  have he (θ : ℝ) : volume (Prod.mk θ ⁻¹' (F.center ⁻¹' F.tile i)) =
      ENNReal.ofReal (F.ℓ^2) := by
    let c := F.center (θ,0)
    have he' : Prod.mk θ ⁻¹' (F.center ⁻¹' F.tile i) = (fun z => z+c) ⁻¹' F.tile i := by
      have hc (z : Point) : F.center (θ,z) = z+c := by
        ext <;> simp [c,center,poseMotion,RigidMotion2D.apply,add_comm]
      ext z
      change F.center (θ,z) ∈ F.tile i ↔ z+c ∈ F.tile i
      rw [hc]
    rw [he',measure_preimage_add_right,tile_area h]
  simp [he]

theorem grid_mass (hf : F.Fits S.K) {E : ℝ} (hE : Ceiling S E) (i : F.Label S) :
    S.window.μ.real ((grid S hf).cell i) ≤ min (F.ℓ^2) E := by
  refine le_min ?_ ((grid S hf).cell_bound hE i)
  have hx : S.window.μ ((grid S hf).cell i) ≤ ENNReal.ofReal (F.ℓ^2) := by
    rw [← translation_area hf.step i.val]
    exact (Measure.restrict_le_self _).trans (measure_mono inter_subset_right)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hx).trans_eq
    (ENNReal.toReal_ofReal (sq_nonneg _))

end Frame
end RsaFormal.ForceFront.Late
