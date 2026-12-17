import SoftShelteringPoissonRain.Fluctuation.Boundary.Nested

/-! # Inner and outer boundary geometry and the actual variance comparison -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

open ProbabilityTheory Grid
namespace Edge

variable {S : Scene} {d L t : ℝ} {m : ℕ} {x z : Point}

theorem axis_add {x p z : ℝ} (h : |x-p| ≤ d/2) (hp : p ∈ Grid.axis z L) :
    x ∈ Grid.axis z (L+d) := by
  rw [abs_le] at h
  rw [Grid.axis,mem_Ico] at hp ⊢
  constructor <;> linarith

theorem add_square {p : Point} (h : dist x p ≤ d/2) (hp : p ∈ Grid.square z L) :
    x ∈ Grid.square z (L+d) := by
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff] at h
  exact ⟨axis_add h.1 hp.1,axis_add h.2 hp.2⟩

theorem nested_square (h : d ≤ L) (z) : Grid.square z d ⊆ Grid.square z L := by
  intro x hx
  have he : dist x x ≤ (L-d)/2 := by rw [dist_self]; linarith
  simpa using add_square he hx

theorem outer_body (hr : enclosing S (d/2)) (L z) :
    ∀ p ∈ poses z L, S.material p ⊆ Grid.square z (L+d) := by
  intro p hp x hx
  exact add_square ((sup_le_euclid x _).trans ((euclid_sym _ _).trans_le (reaches hr hx))) hp.2

theorem inner_ground (hr : enclosing S (d/2)) (hx : x ∈ Grid.square z (L-d)) :
    ground S (poses z L) x = ground S plane x := by
  refine Subset.antisymm (fun _ h => ⟨poses_sub _ _ h.1,h.2⟩) ?_
  intro p hp
  have hl := add_square ((sup_le_euclid p.2 x).trans (reaches (p := p) hr hp.2)) hx
  rw [sub_add_cancel] at hl
  exact ⟨⟨hp.1.1,hl⟩,hp.2⟩

theorem inner_read (hr : enclosing S (d/2)) (z L T) :
    readout S T (poses z L) (Grid.square z (L-d)) = mass S T (Grid.square z (L-d)) := by
  rw [← read_full]
  ext ω
  exact setIntegral_congr_fun (square_meas z _) (fun x hx => by
    rw [field,event,inner_ground hr hx]; rfl)

theorem compare (hd : 0 < d) (hr : enclosing S (d/2)) (hm : start S d t m)
    (hL : d < L) (z T) :
    |area S ^ 2 * variance (Counts.N S T L z) storm - variance (mass S T (Grid.square z L)) storm| ≤
      12*d*rowBudget d m*L := by
  have h₁ := square_pos z (sub_pos.mpr hL)
  have h₂ := square_pos z (hd.trans hL)
  have h₃ := square_pos z (show 0 < L+d by linarith)
  have hs := nested_square (show L-d ≤ L by linarith) z
  have ht := nested_square (show L-d ≤ L+d by linarith) z
  have hg := nested hd hr hm (poses_meas z L) (poses_sub _ _) T
    (finite_ground h₃) (square_meas _ _) ht
  have ha := nested hd hr hm plane_meas Subset.rfl T
    (finite_ground h₂) (square_meas _ _) hs
  rw [variance_congr (whole S (poses_meas _ _) (poses_bounded _ _) (outer_body hr L z) T),
    variance_const_mul,inner_read hr,measureReal_sdiff ht (square_meas _ _) (finite_ground h₃),
    square_real _ (sub_pos.mpr hL),square_real _ (show 0 < L+d by linarith)] at hg
  rw [read_full,read_full,abs_sub_comm,measureReal_sdiff hs (square_meas _ _) (finite_ground h₂),
    square_real _ (sub_pos.mpr hL),square_real _ (hd.trans hL)] at ha
  refine (abs_sub_le _ _ _).trans ((add_le_add hg ha).trans ?_)
  linarith only [mul_nonneg (sq_nonneg d) (row_nonneg d m)]

end Edge

end RsaFormal.ForceFront.Fluctuation
