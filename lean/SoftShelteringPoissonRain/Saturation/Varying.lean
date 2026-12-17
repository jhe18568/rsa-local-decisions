import SoftShelteringPoissonRain.Saturation.Clique
import SoftShelteringPoissonRain.Saturation.Four

/-! # Why a varying exterior cannot be used in the uniform conclusion -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Saturation
open Local Midpoint Window Late

open SoftSheltering
namespace Disk
variable {g : ℝ} {b : Bool} {p q : Pose}

open Filter
namespace Small

def size (n : ℕ) : ℝ := (1/16) * (1/((n:ℝ)+1))

theorem size_pos (n : ℕ) : 0 < size n := by unfold size; positivity

theorem size_le (n : ℕ) : size n ≤ 1/16 :=
  mul_le_of_le_one_right (by norm_num) ((div_le_one (by positivity)).mpr
    (le_add_of_nonneg_left (Nat.cast_nonneg _)))

def other : Point := (3/4,0)

theorem apart : euclid 0 other = 3/4 := by
  rw [← sq_eq_sq₀ (euclid_nn _ _) (by norm_num),euclid_sq]
  norm_num [other]

def region (n : ℕ) := win 0 (size n) ∪ win other (size n)

def scene (n : ℕ) : Scene :=
  let h : IsCompact (region n) := (win_compact _ _).union (win_compact _ _)
  ⟨K,compact,solid,region n,h.measurableSet,h.isBounded,1,zero_lt_one⟩

def goal (n : ℕ) := covers (scene n) 0

theorem clique (n : ℕ) (p) (hp : p ∈ (scene n).F) (q) (hq : q ∈ (scene n).F) :
    (scene n).collide p q := by
  rw [collision rfl]
  have he (z w : Point) (hz : z = 0 ∨ z = other) (hw : w = 0 ∨ w = other) :
      euclid z w ≤ 3/4 := by
    rcases hz with rfl|rfl <;> rcases hw with rfl|rfl
    · simp [euclid]; norm_num
    · exact apart.le
    · rw [euclid_sym]; exact apart.le
    · simp [euclid]; norm_num
  have hc {p} (h : p ∈ (scene n).F) : ∃ z, (z = 0 ∨ z = other) ∧ p ∈ win z (size n) :=
    h.elim (fun h => ⟨0,.inl rfl,h⟩) (fun h => ⟨other,.inr rfl,h⟩)
  obtain ⟨z,hz,hp'⟩ := hc hp
  obtain ⟨w,hw,hq'⟩ := hc hq
  exact (dist_windows hp' hq').1.trans_lt (by linarith [size_le n,he z w hz hw])

theorem goal_in (n : ℕ) : win 0 (size n) ⊆ (goal n).C := by
  intro p hp
  refine ⟨.inl hp,(covers_iff (S := scene n) rfl _ _).mpr ?_⟩
  rw [euclid_sym]
  exact (show euclid p.2 0 ≤ size n from hp.2).trans_lt (by linarith [size_le n])

theorem other_in (n : ℕ) : win other (size n) ⊆ (goal n).H := by
  intro p hp
  have hn : p ∉ (goal n).C := by
    intro h
    have hh := (covers_iff (S := scene n) rfl p 0).mp h.2
    linarith [euclid_tri 0 p.2 other,apart,size_le n,show euclid p.2 other ≤ size n from hp.2]
  have hq := center_mem 0 (size_pos n).le
  exact ⟨⟨.inr hp,hn⟩,_,goal_in n hq,clique n p (.inr hp) _ (.inl hq)⟩

theorem initial_A (n : ℕ) : ∅ ∈ (goal n).A := by
  have hv : 0 < (goal n).v ∅ := by
    rw [Zone.initial_volume]
    exact (win_pos _ (size_pos n)).trans_le (measure_mono (goal_in n))
  refine ⟨hv,1,one_pos,?_⟩
  let B := win other (size n)
  have hB (x : Fin 1 → Pose) (hx : x ∈ univ.pi (fun _ => B)) :
      x ∈ (goal n).witness ∅ 1 := by
    refine ⟨fun i => by rw [Zone.D_empty]; exact other_in n (hx i trivial),
      fun i j h => (h (Subsingleton.elim i j)).elim,?_⟩
    rw [Zone.v]
    apply measure_mono_null (t := ∅) _ measure_empty
    intro p hp
    exact hp.2.2 (x 0) (Finset.mem_union_right _ ((cfg_mem _ _).mpr ⟨0,rfl⟩))
      (clique n p hp.2.1 _ (.inr (hx 0 trivial)))
  refine lt_of_lt_of_le ?_ (measure_mono (μ := iidArray (scene n).window.μ 1) hB)
  rw [iidArray,Measure.pi_pi,Fin.prod_univ_one,local_measure
    (show B ⊆ (scene n).F from subset_union_right)]
  exact win_pos _ (size_pos n)

theorem shrinking : Tendsto (fun n => poseMeasure.real (scene n).F) atTop (nhds 0) := by
  have hs : Tendsto size atTop (nhds 0) := by
    unfold size
    simpa only [mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1/16)
  have h := (hs.pow 2).const_mul (2*Real.pi)
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => measureReal_nonneg) ?_
  intro n
  refine (measureReal_union_le (μ := poseMeasure) (win 0 (size n)) (win other (size n))).trans ?_
  rw [measureReal_def,measureReal_def,win_mass _ (size_pos n).le,win_mass _ (size_pos n).le,
    ENNReal.toReal_ofReal (by positivity)]
  ring_nf
  exact le_rfl

/-- True planar disks. Each individual indecision probability vanishes
but the sup over the family is 1 at *every* finite time, even though
the material and its internal collision relation are unchanged. -/
theorem varying_exterior :
    (∀ n, Tendsto ((goal n).undecided (scene n).F) atTop (nhds 0)) ∧
    (∀ t : ℝ, 0 ≤ t → (⨆ n, (goal n).undecided (scene n).F t) = 1) := by
  refine ⟨fun n => (goal n).undecided_limit (scene n).borel (goal n).encloses_self,?_⟩
  intro t ht
  have hb (n) : (goal n).undecided (scene n).F t ≤ 1 :=
    by
      rw [Zone.undecided,now,expect_event _ _ (goal n).A_meas]
      exact measureReal_le_one
  have he : Tendsto (fun n => (goal n).undecided (scene n).F t) atTop (nhds 1) := by
    simp_rw [fun n => (goal n).clique_probability (initial_A n) (clique n) ht]
    simpa only [zero_mul,neg_zero,Real.exp_zero] using (shrinking.mul_const t).neg.rexp
  exact le_antisymm (ciSup_le hb) (le_of_tendsto he (Eventually.of_forall fun n =>
    le_ciSup (f := fun n => (goal n).undecided (scene n).F t) ⟨1,by rintro _ ⟨k,rfl⟩; exact hb k⟩ n))

end Small

end Disk
end RsaFormal.ForceFront.Saturation
