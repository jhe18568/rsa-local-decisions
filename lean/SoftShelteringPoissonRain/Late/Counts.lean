import SoftShelteringPoissonRain.Late.Grid

/-! # Explicit, domain-independent root, degree and crop counts -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Late
open Window Midpoint

open Local SoftSheltering

namespace Frame
variable {F : Frame} {K : Set Point} {S : Scene}

def span (F : Frame) (s : ℝ) := 2 * ⌈s/F.ℓ⌉₊ + 1

def C (F : Frame) (s : ℝ) := (F.span s)^2

/-- An integer square centered at a grid index. -/
def box (i : Index) (N : ℕ) :=
  Finset.Icc (i.1-N) (i.1+N) ×ˢ Finset.Icc (i.2-N) (i.2+N)

private theorem box_card (i : Index) (N : ℕ) : (box i N).card = (2*N+1)^2 := by
  have h (z : ℤ) : (z+N+1-(z-N)).toNat = 2*N+1 := by omega
  rw [box,Finset.card_product,Int.card_Icc,Int.card_Icc,h,h,pow_two]

private theorem coord_in {x y : ℤ} {s : ℝ} (h : 0 < F.ℓ)
    (hx : |((x:ℝ)+1/2)*F.ℓ - ((y:ℝ)+1/2)*F.ℓ| ≤ s) :
    x ∈ Finset.Icc (y-⌈s/F.ℓ⌉₊) (y+⌈s/F.ℓ⌉₊) := by
  have he : |(x:ℝ)-y| ≤ (⌈s/F.ℓ⌉₊ : ℝ) := by
    refine le_trans ((le_div_iff₀ h).mpr ?_) (Nat.le_ceil _)
    rw [← abs_of_pos h,← abs_mul]
    convert hx using 2
    ring
  rw [abs_le] at he
  rw [Finset.mem_Icc]
  constructor
  · apply (Int.cast_le (R := ℝ)).mp
    push_cast
    linarith
  · apply (Int.cast_le (R := ℝ)).mp
    push_cast
    linarith

theorem box_mem (h : 0 < F.ℓ) {i j : Index} {s : ℝ}
    (ha : euclid (F.mid j) (F.mid i) ≤ s) :
    j ∈ box i ⌈s/F.ℓ⌉₊ := by
  have he := (sup_le_euclid _ _).trans ha
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff] at he
  exact Finset.mem_product.mpr ⟨coord_in h he.1,coord_in h he.2⟩

theorem count (h : 0 < F.ℓ) (i : Index) {s : ℝ} {A : Finset (F.Label S)}
    (ha : ∀ j ∈ A, euclid (F.mid j.val) (F.mid i) ≤ s) :
    A.card ≤ F.C s := by
  rw [C,span,← box_card i]
  refine Finset.card_le_card_of_injOn Subtype.val ?_ (Subtype.val_injective.injOn)
  exact fun j hj => box_mem h (ha j hj)

theorem edge_length (hf : F.Fits S.K) {i j : F.Label S}
    (h : j ∈ (grid S hf).neighbors i) : euclid (F.mid j.val) (F.mid i.val) ≤ F.d := by
  obtain ⟨_,p,hp,q,hq,hc⟩ := (grid S hf).neighbor.mp h
  have h₁ := within_tile hf.step (show F.center p ∈ F.tile i.val from hp.2)
  have h₂ := within_tile hf.step (show F.center q ∈ F.tile j.val from hq.2)
  rw [euclid_sym _ _]
  refine (euclid_tri _ (F.center p) _).trans ?_
  rw [euclid_sym _ (F.center p)]
  refine (add_le_add h₁ ((euclid_tri _ (F.center q) _).trans
    (add_le_add (centers_close hf hc) h₂))).trans ?_
  unfold d
  linarith

theorem degree (hf : F.Fits S.K) (i : F.Label S) :
    ((grid S hf).neighbors i).card ≤ F.C F.d - 1 := by
  let G := grid S hf
  have hn : i ∉ G.neighbors i := fun h => (G.neighbor.mp h).1 rfl
  have hb : (insert i (G.neighbors i)).card ≤ F.C F.d := by
    apply count hf.step i.val
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|h
    · simpa [euclid] using (d_pos hf).le
    · exact edge_length hf h
  rw [Finset.card_insert_of_notMem hn] at hb
  exact Nat.le_sub_one_of_lt hb

/-- One set of roots covers all observations on a single ground square. -/
def roots (F : Frame) (S : Scene) (z : Index) : Finset (F.Label S) :=
  Finset.univ.filter fun i => euclid (F.mid i.val) (F.mid z) ≤ F.d

theorem root_count (hf : F.Fits S.K) (z : Index) : (F.roots S z).card ≤ F.C F.d :=
  count hf.step z fun _ h => (Finset.mem_filter.mp h).2

def close (F : Frame) (z : Index) (x : Point) :=
  euclid x (F.mid z) ≤ F.R + Real.sqrt 2 * F.ℓ / 2

theorem tile_close (hf : F.Fits K) {z : Index} {x : Point} (hx : x ∈ F.tile z) :
    F.close z x := (within_tile hf.step hx).trans (le_add_of_nonneg_left hf.bound)

theorem half_diagonal (hf : F.Fits K) : Real.sqrt 2 * F.ℓ / 2 ≤ F.R := by
  let a := Real.sqrt 2 * F.ℓ / 2
  have ha : a < F.ρ := by
    have he := mul_lt_mul_of_pos_left hf.small (by positivity : (0:ℝ) < Real.sqrt 2)
    rw [← mul_assoc,← pow_two,Real.sq_sqrt (by norm_num)] at he
    unfold a
    linarith
  let x : Point := (F.c.1+a,F.c.2)
  have he : euclid x F.c = a := by
    rw [← sq_eq_sq₀ (euclid_nn _ _) (by have := hf.step; unfold a; positivity),euclid_sq]
    simp [x]
  exact he.symm.trans_le (hf.outer x (interior_subset (hf.inner x (he.trans_lt ha))))

theorem piece_close (hf : F.Fits K) {y x : Point}
    (hx : euclid x y ≤ Real.sqrt 2 * F.ℓ / 2) : F.close (F.key y) x :=
  (euclid_tri _ y _).trans (add_le_add (hx.trans (half_diagonal hf)) (within_tile hf.step rfl))

theorem root_cover (hf : F.Fits S.K) {z : Index} {x : Point} (hx : F.close z x)
    {p : Pose} (hp : p ∈ S.F) (h : x ∈ (poseMotion p).apply '' S.K) :
    p ∈ (grid S hf).patch (F.roots S z) := by
  obtain ⟨i,hi⟩ := (grid S hf).cover p hp
  have h₁ := within_tile hf.step (show F.center p ∈ F.tile i.val from hi.2)
  unfold close at hx
  rw [(grid S hf).mem_patch hi]
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,(euclid_tri _ (F.center p) _).trans ?_⟩
  rw [euclid_sym _ (F.center p)]
  have h₃ := (euclid_sym (F.center p) x).trans_le (near hf h)
  exact (add_le_add h₁ ((euclid_tri _ x _).trans (add_le_add h₃ hx))).trans
    (by unfold d; ring_nf; exact le_rfl)

private theorem ball_cases {ι : Type} [Fintype ι] (G : Tiling S ι) {i : ι} {R : Finset ι}
    {r : ℕ} (h : i ∈ G.ball R (r+1)) :
    i ∈ G.ball R r ∨ ∃ j ∈ G.ball R r, i ∈ G.neighbors j := by
  rwa [Tiling.ball,Finset.mem_union,Finset.mem_biUnion] at h

theorem ball_reach (hf : F.Fits S.K) (z : Index) {r : ℕ} {i : F.Label S}
    (hi : i ∈ (grid S hf).ball (F.roots S z) r) :
    euclid (F.mid i.val) (F.mid z) ≤ (r+1:ℝ) * F.d := by
  induction r generalizing i with
  | zero =>
    rw [Tiling.ball] at hi
    simpa using (Finset.mem_filter.mp hi).2
  | succ r ih =>
    push_cast
    rcases ball_cases _ hi with hi|hi
    · linarith [ih hi,d_pos hf]
    · obtain ⟨j,hj,he⟩ := hi
      exact (euclid_tri _ (F.mid j.val) _).trans ((add_le_add (edge_length hf he)
        (ih hj)).trans_eq (by ring))

theorem crop_count (hf : F.Fits S.K) (z : Index) (r : ℕ) :
    ((grid S hf).ball (F.roots S z) r).card ≤ F.C ((r+1:ℝ) * F.d) :=
  count hf.step z fun _ hi => ball_reach hf z hi

end Frame
end RsaFormal.ForceFront.Late
