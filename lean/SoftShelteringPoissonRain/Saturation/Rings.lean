import SoftShelteringPoissonRain.Saturation.Exhaust

/-! # Finite whole-cell windows surrounding the two protective layers -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Saturation
open Local Midpoint Window Late

open SoftSheltering Filter
open RsaFormal.ForceFront.Late.Frame
variable {S U : Scene} {F : Late.Frame} {Ω : Set Pose} {t : ℝ}

variable {s : ℝ} {j : Index} {r : ℕ}

def disk (F : Late.Frame) (Ω : Set Pose) (j : Index) (s : ℝ) :=
  {p ∈ Ω | euclid (F.mid (F.key (F.center p))) (F.mid j) ≤ s}

theorem disk_meas (h : 0 < F.ℓ) (hΩ : MeasurableSet Ω) (j : Index) (s : ℝ) :
    MeasurableSet (disk F Ω j s) := by
  have he : disk F Ω j s = Ω ∩ ⋃ i : Index, ⋃ (_ : euclid (F.mid i) (F.mid j) ≤ s),
      F.center ⁻¹' F.tile i := by
    ext p
    exact and_congr_right fun _ =>
      ⟨fun hp => mem_iUnion₂.mpr ⟨_,hp,rfl⟩,fun hp => by
        obtain ⟨i,hi,hm⟩ := mem_iUnion₂.mp hp
        rwa [show F.key (F.center p) = i from hm]⟩
  rw [he]
  exact hΩ.inter (MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ =>
    (tile_borel h i).preimage F.center_cont.measurable)

theorem disk_bounded (h : 0 < F.ℓ) (ht : Turns Ω) (j : Index) (s : ℝ) :
    Bornology.IsBounded (disk F Ω j s) := by
  refine (near_bounded F ht (F.mid j) (Real.sqrt 2 * F.ℓ/2 + s)).subset ?_
  exact fun _ hp => ⟨hp.1,(euclid_tri _ _ _).trans (add_le_add (within_tile h rfl) hp.2)⟩

def band (F : Late.Frame) (S : Scene) (j : Index) (s : ℝ) :=
  Finset.univ.filter fun i : F.Label S => euclid (F.mid i.val) (F.mid j) ≤ s

theorem band_card (hf : F.Fits S.K) (j : Index) (s : ℝ) :
    (band F S j s).card ≤ F.C s :=
  count hf.step j fun _ h => (Finset.mem_filter.mp h).2

theorem patch_band (hf : F.Fits S.K) (j : Index) (s : ℝ) :
    (grid S hf).patch (band F S j s) = disk F S.F j s := by
  ext p
  constructor
  · intro hp
    obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp hp
    refine ⟨h.1,?_⟩
    rw [show F.key (F.center p) = i.val from h.2]
    exact (Finset.mem_filter.mp hi).2
  · rintro ⟨h,hp⟩
    obtain ⟨i,hi⟩ := (grid S hf).cover p h
    rw [(grid S hf).mem_patch hi]
    rw [show F.key (F.center p) = i.val from hi.2] at hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩

def reach (F : Late.Frame) (s : ℝ) (r : ℕ) := s + r * F.d

theorem reach_ge (hf : F.Fits S.K) (s : ℝ) (r : ℕ) : s ≤ reach F s r :=
  le_add_of_nonneg_right (mul_nonneg (by positivity) (d_pos hf).le)

theorem reach_mono (hf : F.Fits S.K) (s : ℝ) : Monotone (reach F s) :=
  fun _ _ h => add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (d_pos hf).le)

private theorem ball_next {ι : Type} [Fintype ι] {G : Tiling S ι} {i : ι} {R : Finset ι}
    (h : i ∈ G.ball R (r+1)) : i ∈ G.ball R r ∨ ∃ j ∈ G.ball R r, i ∈ G.neighbors j := by
  rwa [Tiling.ball,Finset.mem_union,Finset.mem_biUnion] at h

theorem band_ball (hf : F.Fits S.K) (j : Index) (s : ℝ) (r : ℕ) :
    (grid S hf).ball (band F S j s) r ⊆ band F S j (reach F s r) := by
  induction r with
  | zero => simp [reach,Tiling.ball]
  | succ r ih =>
    intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rcases ball_next hi with h|⟨k,hk,h⟩
    · exact (Finset.mem_filter.mp (ih h)).2.trans (reach_mono hf _ (Nat.le_succ _))
    · exact (euclid_tri _ (F.mid k.val) _).trans
        ((add_le_add (edge_length hf h) (Finset.mem_filter.mp (ih hk)).2).trans_eq
          (by unfold reach; push_cast; ring))

def site (S : Scene) (hf : F.Fits S.K) (hΩ : MeasurableSet Ω) (hb : Turns Ω)
    (ht : 0 < t) (j : Index) (s : ℝ) : Scene :=
  ⟨S.K,S.compact,S.solid,disk F Ω j s,disk_meas hf.step hΩ _ _,disk_bounded hf.step hb _ _,t,ht⟩

theorem sites_exhaust (hf : F.Fits S.K) (j : Index) (s : ℝ) (p : Pose) (hp : p ∈ Ω) :
    ∀ᶠ k in atTop, p ∈ disk F Ω j (reach F s k) := by
  have hh := tendsto_natCast_atTop_atTop.atTop_mul_const (d_pos hf)
  filter_upwards [hh.eventually (eventually_ge_atTop
    (euclid (F.mid (F.key (F.center p))) (F.mid j) - s))] with k hk
  exact ⟨hp,by unfold reach; linarith⟩

theorem scene_ext {S U : Scene} (hK : S.K = U.K) (hF : S.F = U.F) (hT : S.T = U.T) :
    S = U := by cases S; cases U; dsimp at *; subst_vars; rfl

theorem subsite (hf : F.Fits S.K) (hΩ : MeasurableSet Ω) (hb : Turns Ω)
    (ht : 0 < t) (j : Index) {s u : ℝ} (hs : s ≤ u) :
    let L := site S hf hΩ hb ht j u
    (grid L hf).crop (band F L j s) = site S hf hΩ hb ht j s := by
  intro L
  refine scene_ext (S := (grid L hf).crop (band F L j s))
    (U := site S hf hΩ hb ht j s) rfl ?_ rfl
  change (grid L hf).patch (band F L j s) = _
  refine (patch_band (S := L) hf j s).trans ?_
  ext p
  change ((p ∈ Ω ∧ _ ≤ u) ∧ _ ≤ s) ↔ p ∈ Ω ∧ _ ≤ s
  exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,h.2.trans hs⟩,h.2⟩⟩

end RsaFormal.ForceFront.Saturation
