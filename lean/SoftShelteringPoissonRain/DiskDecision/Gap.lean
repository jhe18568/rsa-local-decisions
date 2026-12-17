import SoftShelteringPoissonRain.DiskDecision.Balance

/-! # A common deterministic time grid for all nearby opportunities -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

variable {z : Point} {s b : ℝ} {X : Sky}

/-- All orientations are retained. This is a probe of the actual winners,
with no wall at the edge of the probe. -/
def field (z : Point) (X : Sky) :=
  ball z 6 \ belt (arena z) (positions (arena z) X)

theorem field_meas (z X) : MeasurableSet (field z X) :=
  (ball_meas z 6).diff (belt_open _ _).measurableSet

theorem field_joint (z : Point) :
    MeasurableSet {v : Sample × Pose | v.2 ∈ field z (raw v.1)} := by
  have hu : Measurable (fun v : Sample × Pose => (v.1,(v.2,(0:ℝ)))) :=
    measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
  have he : {v : Sample × Pose | v.2 ∈ field z (raw v.1)} =
      (Prod.snd ⁻¹' ball z 6) ∩ (fun v : Sample × Pose => (v.1,(v.2,(0:ℝ)))) ⁻¹'
        {w | w.2 ∈ legalFuture (arena z) (positions (arena z) (raw w.1))} := by
    ext v
    simp [field,belt,legalFuture]
  rw [he]
  exact ((ball_meas _ _).preimage measurable_snd).inter
    ((legalFuture_meas _).preimage hu)

theorem area_meas (z) :
    Measurable (fun x : Sample => poseMeasure.real (field z (raw x))) :=
  (measurable_measure_prodMk_left (ν := poseMeasure) (field_joint z)).ennreal_toReal

/-- The same packing bound works for every ground point and all times. -/
theorem pack {n : ℕ} (p : Fin n → Atom) (h : Function.Injective p)
    (hr : RegularRain (arena z) plane X)
    (hp : ∀ i, p i ∈ winnersAt (arena z) X) (hb : ∀ i, (p i).1 ∈ ball z 7) :
    n ≤ 256 := by
  let B (i : Fin n) := ball (p i).1.2 (1/2)
  have hd : Pairwise (Function.onFun Disjoint B) := by
    intro i j hij
    refine disjoint_left.mpr fun q hi hj => ?_
    apply winners_compatible hr.1 hr.2.1 (hp i) (hp j) (h.ne hij)
    apply (Disk.collision rfl _ _).mpr
    have he := euclid_tri (p i).1.2 q.2 (p j).1.2
    rw [euclid_sym (p i).1.2 q.2] at he
    linarith [hi.2,hj.2]
  have hu : (⋃ i, B i) ⊆ ball z 8 := by
    refine iUnion_subset fun i q hq => ⟨hq.1,?_⟩
    exact (euclid_tri _ (p i).1.2 _).trans_lt (by linarith [hq.2,(hb i).2])
  have hh := measureReal_mono (μ := poseMeasure) hu
    ((ball_mass _ (by norm_num)).trans_ne ENNReal.ofReal_ne_top)
  rw [measureReal_iUnion_fintype hd (fun i => ball_meas _ _) (fun _ =>
    (ball_mass _ (by norm_num)).trans_ne ENNReal.ofReal_ne_top),
    ball_real _ (by norm_num)] at hh
  simp only [B,ball_real _ (by norm_num : (0:ℝ) ≤ 1/2),Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at hh
  have hn : (n:ℝ) ≤ 256 := (mul_le_mul_iff_left₀ pi_pos).mp (by linarith)
  exact_mod_cast hn

def start (i : Fin 257) (b : ℝ) := (i.val:ℝ)*b

theorem start_bounds (i : Fin 257) (hb : 0 ≤ b) :
    0 ≤ start i b ∧ start i b + b ≤ 257*b := by
  have hi' : (i.val:ℝ) + 1 ≤ 257 := by exact_mod_cast i.isLt
  unfold start
  rw [← add_one_mul]
  exact ⟨by positivity,mul_le_mul_of_nonneg_right hi' hb⟩

theorem empty_slot (hr : RegularRain (arena z) plane X) (hb : 0 ≤ b) :
    ∃ i : Fin 257, ∀ p ∈ winnersAt (arena z) X, p.1 ∈ ball z 7 →
      p.2 ∉ Ico (start i b) (start i b + b) := by
  by_contra! hn
  choose p hp hd ht using hn
  have hlt (i j : Fin 257) (h : i < j) : (p i).2 < (p j).2 := by
    have he : (i.val:ℝ)+1 ≤ (j.val:ℝ) := by exact_mod_cast (show i.val+1 ≤ j.val from h)
    refine (ht i).2.trans_le (le_trans ?_ (ht j).1)
    rw [start,start,← add_one_mul]
    exact mul_le_mul_of_nonneg_right he hb
  have hin : Function.Injective p := by
    intro i j he
    exact le_antisymm (le_of_not_gt fun hl => (hlt j i hl).ne (by rw [he]))
      (le_of_not_gt fun hl => (hlt i j hl).ne (by rw [he]))
  exact (by norm_num : ¬ 257 ≤ (256:ℕ)) (pack p hin hr hp hd)

theorem no_newcomer (hr : RegularRain (arena z) plane X)
    (hn : ∀ p ∈ winnersAt (arena z) X, p.1 ∈ ball z 7 → p.2 ∉ Ico s (s+b)) :
    vacant (field z (past s X)) s (s+b) X := by
  rintro p hp ⟨⟨hd,hf⟩,hs,he⟩
  apply hn p _ ⟨hd.1,hd.2.trans (by norm_num)⟩ ⟨hs.le,he⟩
  refine ⟨hp,(decision hr.1 hp).mpr fun q hq hu hw => ?_⟩
  have hq' : q.1 ∈ ball z 7 := by
    refine ⟨(hr.2.2 hq).1,(euclid_tri _ p.1.2 _).trans_lt ?_⟩
    rw [euclid_sym q.1.2]
    linarith [hd.2,(Disk.collision (S := arena z) rfl _ _).mp hu.2]
  have hlt : q.2 < s := lt_of_not_ge fun hl =>
    hn q ⟨hq,hw⟩ hq' ⟨hl,hu.1.trans he⟩
  apply hf
  exact ⟨q.1,⟨q,by rw [winners_past hr.1]; exact ⟨⟨hq,hw⟩,hlt⟩,rfl⟩,hu.2⟩

end RsaFormal.ForceFront.DiskDecision
