import SoftShelteringPoissonRain.Pocket.Information

/-! # Unit rods from a two-mark unit rain on the whole real line -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Rods
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

/-- The auxiliary marks have total mass one. No restriction on the left endpoint. -/
def lane : Set Pose := Icc 0 (2*π) ×ˢ (univ ×ˢ Ioo 0 1)

def coord (p : Atom) := p.1.2.1

def pin (p : Atom) : Atom := ((0,(coord p,0)),p.2)

def line (X : Sky) := pin '' (X ∩ space lane)

abbrev model := Pocket.arena 0

def won (X : Sky) (p : Atom) :=
  p.1 ∈ lane ∧ chosen model (line X) (pin p)

def accepted (X : Sky) := {p ∈ X | won X p}

theorem lane_meas : MeasurableSet lane :=
  measurableSet_Icc.prod (MeasurableSet.univ.prod measurableSet_Ioo)

@[fun_prop] theorem coord_meas : Measurable coord := measurable_fst.snd.fst

@[fun_prop] theorem pin_meas : Measurable pin :=
  (measurable_const.prodMk (coord_meas.prodMk measurable_const)).prodMk measurable_snd

def trace (ω : Sample) : Sample :=
  fun k => applyRow pin (cut (space lane) ω k)

theorem raw_trace (ω) : raw (trace ω) = line (raw ω) := by
  rw [line,← raw_cut,raw,raw,image_iUnion]
  exact iUnion_congr fun k => Set.range_comp pin (cut (space lane) ω k).2

theorem trace_meas : Measurable trace :=
  Measurable.of_eval fun k => (applyRow_meas pin_meas).comp
    ((measurable_pi_apply k).comp (cut_meas (lane_meas.preimage measurable_fst)))

theorem won_meas : Measurable (fun v : Sample × Atom => won (raw v.1) v.2) := by
  simp only [won,← raw_trace]
  exact (lane_meas.mem.comp measurable_snd.fst).and ((chosen_meas model).comp
    ((trace_meas.comp measurable_fst).prodMk (pin_meas.comp measurable_snd)))

/-- Only a dominating graph to certify finite ancestors of the projection. -/
def guardScene : Scene :=
  ⟨roundDisk 0 2,disk_compact _ _,by
    rw [disk_int _ (by norm_num)]
    exact ⟨0,by simp [euclid]⟩,∅,MeasurableSet.empty,Bornology.isBounded_empty,
    1,zero_lt_one⟩

abbrev Good := RegularRain guardScene univ

theorem good : ∀ᵐ ω ∂storm, Good (raw ω) := regular _ MeasurableSet.univ

theorem good_meas : MeasurableSet {ω | Good (raw ω)} := regular_meas _ MeasurableSet.univ

variable {p q : Atom} {X Y : Sky}

theorem overlaps (p q : Atom) :
    model.collide (pin p).1 (pin q).1 ↔ |coord p - coord q| < 1 := by
  rw [Disk.collision rfl]
  have he : euclid (pin p).1.2 (pin q).1.2 = |coord p - coord q| := by
    rw [← sq_eq_sq₀ (euclid_nn _ _) (abs_nonneg _),euclid_sq,sq_abs]
    simp [pin]
  rw [he]

theorem dominates (hp : p.1 ∈ lane) (hq : q.1 ∈ lane) (hd : |coord p - coord q| < 1) :
    guardScene.collide p.1 q.1 := by
  have hc (r : Pose) (x : Point) (h : euclid x r.2 < 2) : x ∈ guardScene.material r := by
    have hm : (poseMotion r).apply 0 = r.2 := by simp [poseMotion,RigidMotion2D.apply]
    rw [Scene.material_iff]
    change _ ∈ interior (roundDisk 0 2)
    rw [disk_int _ (by norm_num),mem_ofPred_eq,← euclid_rigid (poseMotion r),
      RigidMotion2D.apply_apply_inv,hm]
    exact h
  refine not_disjoint_iff.mpr ⟨p.1.2,hc _ _ (by simp [euclid]),hc _ _ ?_⟩
  have hy : |p.1.2.2 - q.1.2.2| < 1 := abs_lt.mpr
    ⟨by linarith [hp.2.2.1,hq.2.2.2],by linarith [hp.2.2.2,hq.2.2.1]⟩
  have he := euclid_sq p.1.2 q.1.2
  change |p.1.2.1 - q.1.2.1| < 1 at hd
  nlinarith [sq_abs (p.1.2.1 - q.1.2.1),sq_abs (p.1.2.2 - q.1.2.2),
    abs_nonneg (p.1.2.1 - q.1.2.1),abs_nonneg (p.1.2.2 - q.1.2.2)]

theorem lift_chain (hp : p.1 ∈ lane) {n : ℕ} (hc : chain model (line X) n (pin p)) :
    chain guardScene X n p := by
  induction n generalizing p with
  | zero => trivial
  | succ n ih =>
    obtain ⟨_,⟨q,⟨hq,hq'⟩,rfl⟩,he,hm⟩ := hc
    exact ⟨q,hq,⟨he.1,dominates hp hq' ((overlaps _ _).mp he.2)⟩,ih hq' hm⟩

theorem causal_line (h : Good X) : Causal model (line X) := by
  rintro _ ⟨p,⟨hp,hd⟩,rfl⟩
  obtain ⟨n,hn⟩ := h.1 p hp
  exact ⟨n,fun hc => hn (lift_chain hd hc)⟩

/-- The genuine chronological greedy rule, with open interior conflict. -/
theorem rule (h : Good X) (hp : p ∈ X) (hd : p.1 ∈ lane) :
    won X p ↔ ∀ q ∈ accepted X, q.2 < p.2 → 1 ≤ |coord p - coord q| := by
  rw [won,and_iff_right hd,decision (causal_line h) (show pin p ∈ line X from ⟨p,⟨hp,hd⟩,rfl⟩)]
  constructor
  · exact fun hw q hq ht => le_of_not_gt fun hl =>
      hw _ ⟨q,⟨hq.1,hq.2.1⟩,rfl⟩ ⟨ht,(overlaps p q).mpr hl⟩ hq.2.2
  · rintro hw _ ⟨q,⟨hq,hq'⟩,rfl⟩ he ha
    exact (hw q ⟨hq,hq',ha⟩ he.1).not_gt ((overlaps p q).mp he.2)

theorem separated (h : Good X) (hp : p ∈ accepted X) (hq : q ∈ accepted X) (hn : p ≠ q) :
    1 ≤ |coord p - coord q| := by
  rcases lt_or_gt_of_ne (show p.2 ≠ q.2 from fun e => hn (h.2.1 hp.1 hq.1 e)) with ht|ht
  · rw [abs_sub_comm]
    exact (rule h hq.1 hq.2.1).mp hq.2 p hp ht
  · exact (rule h hp.1 hp.2.1).mp hp.2 q hq ht

theorem line_past (X : Sky) (t : ℝ) : line (past t X) = past t (line X) := by
  ext p
  exact ⟨by rintro ⟨q,⟨⟨hq,ht⟩,hd⟩,rfl⟩; exact ⟨⟨q,⟨hq,hd⟩,rfl⟩,ht⟩,
    by rintro ⟨⟨q,⟨hq,hd⟩,rfl⟩,ht⟩; exact ⟨q,⟨⟨hq,ht⟩,hd⟩,rfl⟩⟩

theorem accepted_past (h : Good X) (t : ℝ) :
    accepted (past t X) = past t (accepted X) := by
  ext p
  simp only [accepted,past,mem_ofPred_eq,mem_inter_iff,won]
  have he (hp : p ∈ X) (hd : p.1 ∈ lane) (ht : p.2 < t) :
      chosen model (line X) (pin p) ↔ chosen model (line (past t X)) (pin p) := by
    rw [line_past]
    exact earlier_eq (causal_line h) inter_subset_left (fun _ hx ht => ⟨hx,ht⟩)
      _ ⟨p,⟨hp,hd⟩,rfl⟩ ht
  exact ⟨fun h => ⟨⟨h.1.1,h.2.1,(he h.1.1 h.2.1 h.1.2).mpr h.2.2⟩,h.1.2⟩,
    fun h => ⟨⟨h.1.1,h.2⟩,h.1.2.1,(he h.1.1 h.1.2.1 h.2).mp h.1.2.2⟩⟩

end RsaFormal.ForceFront.Rods
