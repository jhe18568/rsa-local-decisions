import SoftShelteringPoissonRain.Fluctuation.Area.Mesh

/-! # Constructing a finite near mesh for every positive spatial tolerance -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

variable {W : Set Point} {w : Point → ℝ} {b d u ε δ L : ℝ} {m : ℕ}

theorem finite_tiles {F : Frame} (hu : 0 < F.ℓ) (b : ℝ) :
    (F.key '' near b).Finite := by
  refine (finite_Icc (⌊-b/F.ℓ⌋,⌊-b/F.ℓ⌋) (⌊b/F.ℓ⌋,⌊b/F.ℓ⌋)).subset ?_
  rintro _ ⟨p,⟨h₁,h₂⟩,rfl⟩
  have h (x y : ℝ) (h : x ≤ y) : ⌊x/F.ℓ⌋ ≤ ⌊y/F.ℓ⌋ :=
    Int.floor_mono (div_le_div_of_nonneg_right h hu.le)
  exact ⟨⟨h _ _ h₁.1,h _ _ h₂.1⟩,h _ _ h₁.2,h _ _ h₂.2⟩

def tiles (b) (hu : 0 < u) : Mesh (near b) :=
  let F : Frame := ⟨0,1,1,u⟩
  let h := finite_tiles (F := F) hu b
  { ι := ↥h.toFinset
    fin := inferInstance
    tile := fun i => near b ∩ F.tile i
    tag := fun i => F.mid i
    meas := fun i => (near_meas b).inter (Frame.tile_borel hu i)
    total := Subset.antisymm (iUnion_subset fun _ => inter_subset_left)
      (fun p hp => mem_iUnion.mpr ⟨⟨_,h.mem_toFinset.mpr ⟨p,hp,rfl⟩⟩,hp,rfl⟩)
    apart := fun _ _ hn => disjoint_left.mpr fun _ h₁ h₂ =>
      hn (Subtype.ext (Eq.trans (Eq.symm h₁.2) h₂.2)) }

theorem tiles_fine (b) (hu : 0 < u) : (tiles b hu).fine u := by
  let F : Frame := ⟨0,1,1,u⟩
  intro i x hx
  have h : x ∈ F.tile i.val := hx.2
  have hs : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  refine (Frame.within_tile (F := F) hu h).trans ?_
  change Real.sqrt 2 * u / 2 ≤ u
  nlinarith

open Grid

theorem Mesh.global (P : Mesh (near (radius d m))) (hw : Weight w)
    {S : Scene} {T : ℝ≥0∞} {f : P.ι → ℝ} (hL : (∫ h in near (radius d m), w h) ≤ L)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (he : ∀ i, |f i-kernel S T (P.tag i)| ≤ ε)
    (hd : ∀ i, ∀ x ∈ P.tile i, |kernel S T (P.tag i)-kernel S T x| ≤ δ) :
    |P.quad w f - weighted S T w| ≤ (ε+δ)*L + tail S T d m :=
  (abs_sub_le _ _ _).trans (add_le_add
    ((P.sampled (near_finite _) hw he hd).trans (mul_le_mul_of_nonneg_left hL (add_nonneg hε hδ)))
    (hw.truncate S T d m))

end RsaFormal.ForceFront.Fluctuation
