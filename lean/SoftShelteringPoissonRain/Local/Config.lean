import SoftShelteringPoissonRain.Midpoint.Error

/-! # Unordered states for the local midpoint estimate

A configuration is an actual finite set of poses. Measurability is tested
on every labelled layer, avoiding a choice of enumeration of a random set.
The finite set representation makes commuting insertions literal equalities.
-/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Local
open Window

abbrev State := Finset Pose
abbrev Test := State → ℝ
abbrev CloudP := Cloud Pose

def cfg (a : CloudP) : State := Finset.univ.image a.2

theorem cfg_mem (a : CloudP) (p : Pose) : p ∈ cfg a ↔ ∃ i, a.2 i = p := by
  simp [cfg]

theorem cfg_exists (Y : State) : ∃ a, cfg a = Y := by
  refine ⟨⟨Y.card,fun i => Y.equivFin.symm i⟩,?_⟩
  ext p
  rw [cfg_mem]
  exact ⟨by rintro ⟨i,rfl⟩; exact (Y.equivFin.symm i).property,
    fun hp => ⟨Y.equivFin ⟨p,hp⟩,congrArg Subtype.val (Y.equivFin.symm_apply_apply ⟨p,hp⟩)⟩⟩

/-- An observation is measurable on labelled arrays and uniformly bounded. -/
def Reads (f : Test) := Measurable fun a : CloudP => f (cfg a)

def Bdd (f : Test) (C : ℝ) := ∀ Y, |f Y| ≤ C

def Regular (f : Test) := Reads f ∧ ∃ C, Bdd f C

def inc (f : Test) (Y : State) (p : Pose) := f (insert p Y) - f Y

variable {f g : Test}

theorem Reads.const (c : ℝ) : Reads (fun _ => c) := measurable_const

theorem Reads.add (hf : Reads f) (hg : Reads g) : Reads (fun Y => f Y + g Y) :=
  Measurable.add hf hg

theorem Reads.sub (hf : Reads f) (hg : Reads g) : Reads (fun Y => f Y - g Y) :=
  Measurable.sub hf hg

theorem Reads.mul (hf : Reads f) (hg : Reads g) : Reads (fun Y => f Y * g Y) :=
  Measurable.mul hf hg

def push (p : Pose) (a : CloudP) : CloudP :=
  ⟨a.1+1,Fin.cons (α := fun _ => Pose) p a.2⟩

theorem push_meas : Measurable (fun z : Pose × CloudP => push z.1 z.2) := by
  intro t ht
  apply measurable_cloud_sections
  intro m
  refine (measurable_layer (m+1)).comp ?_ ht
  apply Measurable.of_eval
  intro j
  cases j using Fin.cases with
  | zero => exact measurable_fst
  | succ j => exact (measurable_pi_apply j).comp measurable_snd

theorem cfg_push (p : Pose) (a : CloudP) : cfg (push p a) = insert p (cfg a) := by
  ext z
  simp [cfg_mem,push,Fin.exists_fin_succ,eq_comm]

theorem Reads.add_one (hf : Reads f) :
    Measurable fun z : CloudP × Pose => f (insert z.2 (cfg z.1)) := by
  simp_rw [← cfg_push]
  exact Measurable.comp (g := fun a => f (cfg a)) hf (push_meas.comp measurable_swap)

theorem Reads.insert_at (hf : Reads f) (Y : State) :
    Measurable (fun q => f (insert q Y)) := by
  obtain ⟨a,rfl⟩ := cfg_exists Y
  exact hf.add_one.comp measurable_prodMk_left

theorem Reads.adjoin (hf : Reads f) (Y : State) :
    Reads (fun Z => f (Y ∪ Z)) := by
  induction Y using Finset.induction_on generalizing f with
  | empty => simpa using hf
  | @insert p Y _ ih =>
    simp only [Finset.insert_union]
    exact ih (f := fun Z => f (insert p Z)) (hf.add_one.comp measurable_prodMk_right)

theorem Reads.join (hf : Reads f) : Measurable (fun z : CloudP × CloudP =>
    f (cfg z.1 ∪ cfg z.2)) := by
  have aux {X : Type} [MeasurableSpace X] {a : X → CloudP} (ha : Measurable a)
      (n : ℕ) (v : X → Fin n → Pose) (hv : Measurable v) :
      Measurable (fun z => f (cfg (a z) ∪ cfg ⟨n,v z⟩)) := by
    -- Add the second row in a fixed order, preserving all parameters.
    have I (s : Finset (Fin n)) : ∃ b : X → CloudP, Measurable b ∧
        ∀ z, cfg (b z) = cfg (a z) ∪ s.image (v z) := by
      induction s using Finset.induction_on with
      | empty => exact ⟨a,ha,fun z => by simp⟩
      | @insert i s _ ih =>
        obtain ⟨b,hb,he⟩ := ih
        refine ⟨fun z => push (v z i) (b z),
          push_meas.comp (((measurable_pi_apply i).comp hv).prodMk hb),fun z => ?_⟩
        rw [cfg_push,Finset.image_insert,Finset.union_insert,he]
    obtain ⟨b,hb,he⟩ := I Finset.univ
    have hw : Measurable (fun z => f (cfg (b z))) := Measurable.comp (g := fun a => f (cfg a)) hf hb
    simp_rw [he] at hw
    exact hw
  intro s hs
  apply measurable_cloud_sections
  intro n
  exact aux measurable_fst n Prod.snd measurable_snd hs

theorem Reads.delta (hf : Reads f) (Y : State) : Measurable (inc f Y) :=
  (hf.insert_at Y).sub measurable_const

theorem Bdd.nonneg {C : ℝ} (hf : Bdd f C) : 0 ≤ C := (abs_nonneg _).trans (hf ∅)

theorem Bdd.diff {C : ℝ} (hf : Bdd f C) (Y : State) (p : Pose) :
    |inc f Y p| ≤ 2*C :=
  (abs_sub _ _).trans ((add_le_add (hf _) (hf _)).trans_eq (two_mul _).symm)

theorem Regular.const (c : ℝ) : Regular (fun _ => c) :=
  ⟨Reads.const c,|c|,fun _ => le_rfl⟩

theorem Regular.add (hf : Regular f) (hg : Regular g) : Regular (fun Y => f Y + g Y) := by
  obtain ⟨C,hC⟩ := hf.2
  obtain ⟨D,hD⟩ := hg.2
  exact ⟨hf.1.add hg.1,C+D,fun Y => (abs_add_le _ _).trans (add_le_add (hC Y) (hD Y))⟩

theorem Regular.sub (hf : Regular f) (hg : Regular g) : Regular (fun Y => f Y - g Y) := by
  obtain ⟨C,hC⟩ := hf.2
  obtain ⟨D,hD⟩ := hg.2
  exact ⟨hf.1.sub hg.1,C+D,fun Y => (abs_sub _ _).trans (add_le_add (hC Y) (hD Y))⟩

theorem Regular.scale (a : ℝ) (hf : Regular f) : Regular (fun Y => a * f Y) := by
  obtain ⟨C,hC⟩ := hf.2
  exact ⟨(Reads.const a).mul hf.1, |a| * C, fun Y => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hC Y) (abs_nonneg _)⟩

variable (S : Scene)

/-- A legal state and its remaining admissible poses. -/
def Legal (Y : State) := (∀ p ∈ Y, p ∈ S.F) ∧
  ∀ p ∈ Y, ∀ q ∈ Y, p ≠ q → ¬ S.collide p q

def free (Y : State) := {p ∈ S.F | ∀ q ∈ Y, ¬ S.collide p q}

def ban (p : Pose) := {q | S.collide q p}

def removed (Y : State) (p : Pose) := free S Y ∩ ban S p

def vol (Y : State) := S.window.μ.real (free S Y)
def degree (Y : State) (p : Pose) := S.window.μ.real (removed S Y p)
def total := S.window.μ.real univ

/-- E bounds the actual conflict masses in Ω. -/
def Ceiling (E : ℝ) := 0 < E ∧ ∀ p ∈ S.F, S.window.μ.real (ban S p) ≤ E

theorem total_nn : 0 ≤ total S := measureReal_nonneg

theorem hit_meas : MeasurableSet {z : Pose × Pose | S.collide z.1 z.2} :=
  S.open_collision.measurableSet

theorem sym {p q} : S.collide p q → S.collide q p := fun h d => h d.symm

theorem self_hit (p : Pose) : S.collide p p := by
  obtain ⟨z,hz⟩ := S.solid.image (SoftSheltering.poseMotion p).apply
  exact not_disjoint_iff.mpr ⟨z,hz,hz⟩

theorem hit_comp {X : Type*} [MeasurableSpace X] {u v : X → Pose}
    (hu : Measurable u) (hv : Measurable v) :
    MeasurableSet {z | S.collide (u z) (v z)} :=
  ((hit_meas S).mem.comp (hu.prodMk hv)).setOf

theorem ban_meas (p : Pose) : MeasurableSet (ban S p) :=
  hit_comp S (u := id) (v := fun _ => p) measurable_id measurable_const

theorem free_empty : free S ∅ = S.F := by ext; simp [free]

theorem free_add (Y : State) (p : Pose) :
    free S (insert p Y) = free S Y \ ban S p := by
  ext q
  simp [free,ban,and_comm,and_left_comm,and_assoc]

theorem free_subset (Y : State) (p : Pose) : free S (insert p Y) ⊆ free S Y := by
  rw [free_add]; exact sdiff_subset

theorem free_meas (Y : State) : MeasurableSet (free S Y) := by
  induction Y using Finset.induction_on with
  | empty => rw [free_empty]; exact S.borel
  | insert p Y _ ih => rw [free_add]; exact ih.diff (ban_meas S p)

theorem free_joint : MeasurableSet {z : CloudP × Pose | z.2 ∈ free S (cfg z.1)} := by
  have h : MeasurableSet {z : Pose × CloudP | ∀ i, ¬ S.collide z.1 (z.2.2 i)} := by
    apply measurable_cloud_sections
    intro n
    change MeasurableSet {z : Pose × (Fin n → Pose) | ∀ i, ¬ S.collide z.1 (z.2 i)}
    exact (Measurable.forall fun i => (hit_meas S).compl.mem.comp
      (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))).setOf
  have he (z : CloudP × Pose) : z.2 ∈ free S (cfg z.1) ↔
      z.2 ∈ S.F ∧ ∀ i, ¬ S.collide z.2 (z.1.2 i) := by
    simp [free,cfg_mem]
  simp only [he]
  exact (S.borel.preimage measurable_snd).inter (h.preimage measurable_swap)

theorem removed_meas (Y : State) (p : Pose) : MeasurableSet (removed S Y p) :=
  (free_meas S Y).inter (ban_meas S p)

theorem vol_meas : Reads (vol S) :=
  (measurable_measure_prodMk_left (ν := S.window.μ) (free_joint S)).ennreal_toReal

theorem degree_joint : Measurable (fun z : CloudP × Pose => degree S (cfg z.1) z.2) := by
  have hm : MeasurableSet {w : (CloudP × Pose) × Pose |
      w.2 ∈ removed S (cfg w.1.1) w.1.2} :=
    ((free_joint S).preimage (show Measurable (fun w : (CloudP × Pose) × Pose => (w.1.1,w.2))
      from measurable_fst.fst.prodMk measurable_snd)).inter
      (hit_comp S (u := fun w : (CloudP × Pose) × Pose => w.2) (v := fun w => w.1.2)
        measurable_snd measurable_fst.snd)
  exact (measurable_measure_prodMk_left (ν := S.window.μ) hm).ennreal_toReal

theorem degree_meas (Y) : Measurable (degree S Y) := by
  obtain ⟨a,rfl⟩ := cfg_exists Y
  have h := (degree_joint S).comp (measurable_prodMk_left (x := a))
  exact h

theorem vol_drop (Y : State) (p : Pose) :
    vol S (insert p Y) + degree S Y p = vol S Y := by
  rw [vol,vol,degree,free_add,removed]
  exact measureReal_sdiff_add_inter (ban_meas S p)

theorem degree_nn (Y p) : 0 ≤ degree S Y p := measureReal_nonneg

theorem vol_bounds (Y) : vol S Y ∈ Icc 0 (total S) :=
  ⟨measureReal_nonneg,measureReal_mono (subset_univ _)⟩

theorem degree_total (Y p) : degree S Y p ≤ total S := measureReal_mono (subset_univ _)

theorem degree_le {E} (hE : Ceiling S E) (Y) {p} (hp : p ∈ S.F) : degree S Y p ≤ E :=
  (measureReal_mono inter_subset_right).trans (hE.2 p hp)

theorem legal_nil : Legal S ∅ := by simp [Legal]

variable {S}

theorem Legal.ins {Y : State} {p} (h : Legal S Y) (hp : p ∈ free S Y) : Legal S (insert p Y) := by
  refine ⟨?_,?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact hp.1
    · exact h.1 _ hx
  · intro x hx y hy ne
    rcases Finset.mem_insert.mp hx with ex|hx' <;> rcases Finset.mem_insert.mp hy with ey|hy'
    · exact (ne (ex.trans ey.symm)).elim
    · subst x; exact hp.2 y hy'
    · subst y; exact fun hit => hp.2 x hx' (sym S hit)
    · exact h.2 _ hx' _ hy' ne

def Controls (S : Scene) (w : Pose → ℝ) (f : Test) :=
  ∀ Y, Legal S Y → ∀ p ∈ free S Y, |inc f Y p| ≤ w p

def Envelope (w : Pose → ℝ) :=
  Measurable w ∧ ∃ B, ∀ p, w p ∈ Icc 0 B

theorem Envelope.nonneg {w} (hw : Envelope w) (p) : 0 ≤ w p := (hw.2.choose_spec p).1

theorem Envelope.integrable {w} (hw : Envelope w) (S : Scene) : Integrable w S.window.μ :=
  Midpoint.bounded_integrable hw.1 hw.2.choose_spec

theorem int_abs {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {g : X → ℝ} (hm : Measurable g) {C : ℝ} (hb : ∀ p, |g p| ≤ C) : Integrable g μ :=
  (integrable_const C).mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => (Real.norm_eq_abs _).trans_le (hb p))

theorem int_set_bound {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {D : Set X} (hm : MeasurableSet D) {g : X → ℝ} {C : ℝ} (hb : ∀ p ∈ D, |g p| ≤ C) :
    |∫ p in D, g p ∂μ| ≤ C * μ.real D := by
  rw [← Real.norm_eq_abs,← measureReal_restrict_apply_univ]
  exact norm_integral_le_of_norm_le_const ((ae_restrict_mem hm).mono fun p hp =>
    (Real.norm_eq_abs _).trans_le (hb _ hp))

end RsaFormal.ForceFront.Local
