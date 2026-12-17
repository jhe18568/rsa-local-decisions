import Mathlib.Data.List.Pairwise
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Set
import Mathlib.Tactic.Push

/-! # Finite chronological acceptance and continuation -/
noncomputable section


namespace RsaFormal

/-- Single greedy RSA acceptance step for an arbitrary pairwise compatibility predicate `compat`:
appends proposal `x` to accepted list `acc` iff `x` is compatible with every already-accepted item. -/
noncomputable def rsaStep {α : Type*} (compat : α → α → Prop) (acc : List α) (x : α) : List α := by
  classical exact if ∀ y ∈ acc, compat x y then acc ++ [x] else acc

/-- Deterministic chronological RSA acceptance list on a finite proposal sequence `proposals`. -/
noncomputable def rsaAccept {α : Type*} (compat : α → α → Prop) (proposals : List α) : List α :=
  proposals.foldl (rsaStep compat) []

/-- Exact pathwise congruence: equivalent pairwise compatibility predicates yield the **identical**
accepted configuration on every proposal sequence. -/
theorem rsaAccept_congr {α : Type*} {compat₁ compat₂ : α → α → Prop}
    (heq : ∀ x y, compat₁ x y ↔ compat₂ x y) (proposals : List α) :
    rsaAccept compat₁ proposals = rsaAccept compat₂ proposals := by
  unfold rsaAccept
  have hstep : rsaStep compat₁ = rsaStep compat₂ := by
    funext acc x
    unfold rsaStep
    classical
    simp only [heq]
  rw [hstep]

/-- Chronological RSA acceptance starting from an existing accepted list `acc₀`. -/
noncomputable def rsaAcceptFrom {α : Type*} (compat : α → α → Prop)
    (acc₀ : List α) (post : List α) : List α :=
  post.foldl (rsaStep compat) acc₀

lemma rsaAccept_append {α : Type*} (compat : α → α → Prop) (pre post : List α) :
    rsaAccept compat (pre ++ post) = rsaAcceptFrom compat (rsaAccept compat pre) post := by
  unfold rsaAccept rsaAcceptFrom
  exact List.foldl_append

/-- A continuation appends a sublist of the new proposals, preserving order and
multiplicity without assuming symmetry, reflexivity or distinct proposals. -/
theorem rsaAcceptFrom_sublist {α : Type*} (compat : α → α → Prop) (acc post : List α) :
    ∃ δ : List α, δ.Sublist post ∧ rsaAcceptFrom compat acc post = acc ++ δ := by
  unfold rsaAcceptFrom
  induction post generalizing acc with
  | nil => exact ⟨[], .refl _, by simp⟩
  | cons x xs ih =>
    classical
    rw [List.foldl_cons, rsaStep]
    split
    · obtain ⟨δ, hδ, he⟩ := ih (acc ++ [x])
      exact ⟨x :: δ, hδ.cons_cons x, by simpa using he⟩
    · obtain ⟨δ, hδ, he⟩ := ih acc
      exact ⟨δ, hδ.cons x, he⟩

theorem rsaAccept_sublist {α : Type*} (compat : α → α → Prop) (ps : List α) :
    (rsaAccept compat ps).Sublist ps := by
  obtain ⟨δ, hδ, he⟩ := rsaAcceptFrom_sublist compat [] ps
  change (rsaAcceptFrom compat [] ps).Sublist ps
  rw [he, List.nil_append]
  exact hδ

/-- Any greedy RSA accepted list under a symmetric compatibility predicate is pairwise compatible. -/
theorem rsaAccept_pairwise {α : Type*} {compat : α → α → Prop}
    (hsym : ∀ x y, compat x y → compat y x) (proposals : List α) :
    (rsaAccept compat proposals).Pairwise compat := by
  have hfold : ∀ (ps acc : List α), acc.Pairwise compat →
      (ps.foldl (rsaStep compat) acc).Pairwise compat := by
    intro ps
    induction ps with
    | nil => intro acc hacc; exact hacc
    | cons x rest ih =>
      intro acc hacc
      apply ih
      unfold rsaStep
      classical
      split_ifs with hcompat
      · rw [List.pairwise_append]
        refine ⟨hacc, List.pairwise_singleton _ _, fun y hy z hz => ?_⟩
        rw [List.mem_singleton.mp hz]
        exact hsym x y (hcompat y hy)
      · exact hacc
  exact hfold proposals [] List.Pairwise.nil

/-- Helper: if every pose in `P` is already blocked by some obstacle in `acc₀`, then no
post-`J` proposal in `P` is ever accepted (even while external arrivals outside `P` may be
accepted), leaving the accepted poses in `P` identically frozen. -/
theorem rsaAcceptFrom_filter_eq_of_blocked {α : Type*} (compat : α → α → Prop)
    (P : α → Prop) [DecidablePred P] (acc₀ post : List α)
    (hblock : ∀ x, P x → ∃ h ∈ acc₀, ¬ compat x h) :
    (rsaAcceptFrom compat acc₀ post).filter (fun x => decide (P x)) =
      acc₀.filter (fun x => decide (P x)) := by
  classical
  induction post generalizing acc₀ with
  | nil => rfl
  | cons x xs ih =>
    change (rsaAcceptFrom compat (rsaStep compat acc₀ x) xs).filter (fun z => decide (P z)) = _
    rw [rsaStep]
    split
    · rename_i hall
      have hx : ¬ P x := by
        intro hp
        obtain ⟨y,hy,hno⟩ := hblock x hp
        exact hno (hall y hy)
      have hmore : ∀ z, P z → ∃ y ∈ acc₀ ++ [x], ¬ compat z y := by
        intro z hz
        obtain ⟨y,hy,hno⟩ := hblock z hz
        exact ⟨y, List.mem_append_left _ hy, hno⟩
      rw [ih _ hmore, List.filter_append]
      simp [hx]
    · exact ih _ hblock

/-- Chronological RSA continuation always preserves the initial accepted list `acc₀` as a
prefix: `rsaAcceptFrom compat acc₀ post = acc₀ ++ δ`. -/
theorem rsaAcceptFrom_prefix {α : Type*} (compat : α → α → Prop)
    (acc₀ post : List α) :
    ∃ δ : List α, rsaAcceptFrom compat acc₀ post = acc₀ ++ δ := by
  obtain ⟨δ, _, he⟩ := rsaAcceptFrom_sublist compat acc₀ post
  exact ⟨δ, he⟩

lemma rsaAcceptFrom_countP_mono {α : Type*} (compat : α → α → Prop)
    (p : α → Bool) (acc₀ post : List α) :
    acc₀.countP p ≤ (rsaAcceptFrom compat acc₀ post).countP p := by
  rcases rsaAcceptFrom_prefix compat acc₀ post with ⟨δ, hδ⟩
  rw [hδ, List.countP_append]
  exact Nat.le_add_right _ _

/-- **Cell-Counting Dichotomy Lemma ("Blocker arrives first OR pocket hit ⟹ ≥ +1 in cell D")**:
If a post-`T₀` proposal `p_hit ∈ post` lies in cell `D`, is compatible with every particle
in `acc₀`, and every potential future blocker (`¬ compat p_hit y`) also lies in `D`, then
the greedy RSA continuation accepts at least `+1` new particle inside cell `D`. -/
theorem rsaAcceptFrom_cell_gain_ge_one {α : Type*} (compat : α → α → Prop)
    (D : α → Prop) [DecidablePred D]
    (acc₀ post : List α) {p_hit : α}
    (hmem : p_hit ∈ post)
    (hinD : D p_hit)
    (hcompat₀ : ∀ y ∈ acc₀, compat p_hit y)
    (hblocker : ∀ y, ¬ compat p_hit y → D y) :
    acc₀.countP (fun x => decide (D x)) + 1 ≤
      (rsaAcceptFrom compat acc₀ post).countP (fun x => decide (D x)) := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hmem
  have hsplit : rsaAcceptFrom compat acc₀ (l₁ ++ p_hit :: l₂) =
      rsaAcceptFrom compat (rsaStep compat (rsaAcceptFrom compat acc₀ l₁) p_hit) l₂ := by
    unfold rsaAcceptFrom
    rw [List.foldl_append, List.foldl_cons]
  rw [hsplit]
  set acc₁ : List α := rsaAcceptFrom compat acc₀ l₁ with hacc₁
  refine Nat.le_trans ?_ (rsaAcceptFrom_countP_mono compat (fun x => decide (D x)) _ l₂)
  by_cases hall : ∀ y ∈ acc₁, compat p_hit y
  · have hstep : rsaStep compat acc₁ p_hit = acc₁ ++ [p_hit] := by
      unfold rsaStep
      classical
      exact ite_eq_left_iff.mpr fun hnot => False.elim (hnot hall)
    rw [hstep, List.countP_append]
    simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq, hinD, ↓reduceIte]
    have hmon := rsaAcceptFrom_countP_mono compat (fun x => decide (D x)) acc₀ l₁
    rw [← hacc₁] at hmon
    omega
  · push Not at hall
    rcases hall with ⟨y, hy_acc₁, hnc⟩
    rcases rsaAcceptFrom_prefix compat acc₀ l₁ with ⟨δ, hδ⟩
    rw [← hacc₁] at hδ
    have hyδ : y ∈ δ := by
      rw [hδ, List.mem_append] at hy_acc₁
      rcases hy_acc₁ with hy₀ | hyδ
      · exact False.elim (hnc (hcompat₀ y hy₀))
      · exact hyδ
    have hyD : D y := hblocker y hnc
    have hδ_pos : 1 ≤ δ.countP (fun x => decide (D x)) := by
      have hpos : 0 < δ.countP (fun x => decide (D x)) :=
        List.countP_pos_iff.mpr ⟨y, hyδ, decide_eq_true hyD⟩
      omega
    have hstep_le : acc₁.countP (fun x => decide (D x)) ≤
        (rsaStep compat acc₁ p_hit).countP (fun x => decide (D x)) := by
      unfold rsaStep
      classical
      split_ifs
      · rw [List.countP_append]; exact Nat.le_add_right _ _
      · exact Nat.le_refl _
    refine Nat.le_trans ?_ hstep_le
    rw [hδ, List.countP_append]
    omega

end RsaFormal
