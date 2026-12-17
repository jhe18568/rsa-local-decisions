import SoftShelteringPoissonRain.Fluctuation.Lattice.Index

/-! # Support of covering sites, blockers and cropped windows in the half-open grid -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

namespace Grid

variable {i j k : Site} {n : ℕ} {d : ℝ} {z x y : Point} {p q : Pose} {S : Scene}

theorem axis_close {a b r t : ℝ} (ha : t ∈ axis a r) (hb : t ∈ axis b r) :
    |a-b| < r := by
  rw [axis,mem_Ico] at ha hb
  rw [abs_lt]; constructor <;> linarith

theorem square_disjoint (h : d ≤ dist x y) : Disjoint (square x d) (square y d) := by
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq] at h
  exact disjoint_left.mpr fun _ hx hy => h.not_gt
    (max_lt (axis_close hx.1 hy.1) (axis_close hx.2 hy.2))

theorem crop_disjoint (h : width d n ≤ dist x y) :
    Disjoint (space (patch x d n)) (space (patch y d n)) :=
  disjoint_left.mpr fun _ hx hy => disjoint_left.mp (square_disjoint h) hx.2 hy.2

theorem collision_key (hd : 0 < d) (hr : enclosing S (d/2)) (z : Point)
    (hc : S.collide p q) : rad (key z d p - key z d q) ≤ 1 := by
  apply neighbours hd
  exact (sup_le_euclid _ _).trans ((diameter hr hc).trans_eq (by ring))

theorem material_strict (hd : 0 < d) (hr : enclosing S (d/2))
    (hx : x ∈ S.material p) : dist x p.2 < d/2 := by
  have hm : S.material p ⊆ roundDisk p.2 (d/2) :=
    fun y hy => (euclid_sym y p.2).trans_le (reaches hr hy)
  have ho : IsOpen (S.material p) := by rw [Scene.material_eq]; exact isOpen_interior
  have hi := interior_maximal hm ho hx
  rw [disk_int _ (by positivity)] at hi
  exact (sup_le_euclid _ _).trans_lt hi

theorem axis_in {x a : ℝ} (hr : |x-a| < d/2) : x ∈ axis a d := by
  rw [abs_lt] at hr
  rw [axis,mem_Ico]
  constructor <;> linarith

theorem cover_cell (hd : 0 < d) (hr : enclosing S (d/2)) (z : Point) :
    ground S plane z ⊆ cell z d 0 := by
  intro p hp
  have h := material_strict (p := p) (x := z) hd hr hp.2
  rw [dist_comm,Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq] at h
  rw [cell,centre_zero]
  exact ⟨hp.1.1,axis_in h.1,axis_in h.2⟩

theorem in_halo (hd : 0 < d) (z : Point) (i) : cell z d i ⊆ patch (centre z d i) d 1 := by
  intro p hp
  obtain ⟨h,e⟩ := (key_eq hd _ _ _).mp hp
  exact (patch_key hd _ _ _ _).mpr ⟨h,by simp [e]⟩

theorem halo_blocker (hd : 0 < d) (hr : enclosing S (d/2)) (z : Point) (i)
    (hp : p ∈ cell z d i) (hq : q ∈ plane) (hc : S.collide p q) :
    q ∈ patch (centre z d i) d 1 := by
  have hi := ((key_eq hd _ _ _).mp hp).2
  exact (patch_key hd _ _ _ _).mpr ⟨hq,by rw [← hi,rad_sub]; exact collision_key hd hr z hc⟩

theorem in_patch (hd : 0 < d) (z : Point) (hi : rad i + 1 ≤ n) :
    patch (centre z d i) d 1 ⊆ patch z d n := by
  intro p hp
  obtain ⟨h,e⟩ := (patch_key hd _ _ _ _).mp hp
  have h' := rad_add (key z d p - i) i
  rw [sub_add_cancel] at h'
  exact (root_key hd _ _ _).mpr ⟨h,by omega⟩

theorem disjoint_halo (hd : 0 < d) (z : Point) (hi : 2 < rad (i-j)) :
    Disjoint (patch (centre z d i) d 1) (patch (centre z d j) d 1) := by
  refine disjoint_left.mpr fun p hp hq => ?_
  have h₁ := ((patch_key hd _ _ _ _).mp hp).2
  have h₂ := ((patch_key hd _ _ _ _).mp hq).2
  rw [rad_sub] at h₁
  exact hi.not_ge ((rad_tri _ _ _).trans (Nat.add_le_add h₁ h₂))

end Grid

end RsaFormal.ForceFront.Fluctuation
