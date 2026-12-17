import SoftShelteringPoissonRain.Late.Domain

/-! # Selecting labelled proposals without changing their order -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Saturation
open Local Midpoint Window Late

abbrev Atom := Drop Pose
abbrev Sky := Set Atom
abbrev Sample := ℕ → Rain

def pts (x : Rain) : Sky := range x.2

def slots (D : Sky) (x : Rain) := Finset.univ.filter fun i => x.2 i ∈ D

def keep (D : Sky) (x : Rain) := subrow (slots D x) x.2

theorem keep_joint {X : Type*} [MeasurableSpace X] {D : X → Sky}
    (hd : MeasurableSet {z : X × Atom | z.2 ∈ D z.1}) :
    Measurable (fun z : X × Rain => keep (D z.1) z.2) := by
  intro A hA
  apply measurable_cloud_sections
  intro n
  have hw (s : Finset (Fin n)) :
      MeasurableSet {z : X × Row Pose n | slots (D z.1) ⟨n,z.2⟩ = s} := by
    simp only [slots,Finset.ext_iff,Finset.mem_filter,Finset.mem_univ,true_and]
    exact (Measurable.forall fun i => Measurable.iff (hd.mem.comp
      (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))) measurable_const).setOf
  change MeasurableSet {z : X × Row Pose n | keep (D z.1) ⟨n,z.2⟩ ∈ A}
  have he : {z : X × Row Pose n | keep (D z.1) ⟨n,z.2⟩ ∈ A} =
      ⋃ s, {z | slots (D z.1) ⟨n,z.2⟩ = s} ∩ (subrow s ∘ Prod.snd) ⁻¹' A := by
    ext; simp [keep]
  rw [he]
  exact MeasurableSet.iUnion fun s => (hw s).inter ((measurable_subrow s).comp measurable_snd hA)

theorem keep_meas {D : Sky} (hd : MeasurableSet D) : Measurable (keep D) :=
  (keep_joint (D := fun _ : Unit => D) (hd.preimage measurable_snd)).comp
    (measurable_prodMk_left (x := ()))

theorem pts_subrow {n : ℕ} (s : Finset (Fin n)) (x : Row Pose n) (p : Atom) :
    p ∈ pts (subrow s x) ↔ ∃ i ∈ s, x i = p := by
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨_,row_mem s i,rfl⟩
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨j,rfl⟩ := row_surj hi
    exact ⟨j,rfl⟩

theorem pts_keep (D : Sky) (x : Rain) : pts (keep D x) = pts x ∩ D := by
  ext p
  rw [keep,pts_subrow]
  simp only [slots,Finset.mem_filter,Finset.mem_univ,true_and,mem_inter_iff,pts,mem_range]
  exact ⟨fun ⟨i,hi,e⟩ => ⟨⟨i,e⟩,e ▸ hi⟩,by rintro ⟨⟨i,rfl⟩,h⟩; exact ⟨i,h,rfl⟩⟩

theorem slots_compl (D : Sky) (x : Rain) : slots Dᶜ x = (slots D x)ᶜ := by
  ext; simp [slots]

private theorem subrow_map {n : ℕ} (x : Row Pose n) (s : Finset (Fin n))
    (u : Finset (Fin s.card)) :
    subrow u (fun i => x (s.orderEmbOfFin rfl i)) =
      subrow (u.map (s.orderEmbOfFin rfl).toEmbedding) x := by
  let r := u.map (s.orderEmbOfFin rfl).toEmbedding
  have h : r.card = u.card := Finset.card_map _
  have he : (fun i => s.orderEmbOfFin rfl (u.orderEmbOfFin rfl i)) = r.orderEmbOfFin h :=
    Finset.orderEmbOfFin_unique h (fun i =>
      Finset.mem_map.mpr ⟨_,u.orderEmbOfFin_mem rfl i,rfl⟩)
      ((s.orderEmbOfFin rfl).strictMono.comp (u.orderEmbOfFin rfl).strictMono)
  have eq (m : ℕ) (hm : r.card = m) :
      (⟨m,fun i => x (r.orderEmbOfFin hm i)⟩ : Rain) = subrow r x := by subst m; rfl
  refine Eq.trans ?_ (eq _ h)
  exact congrArg (Sigma.mk u.card) (funext fun i => congrArg x (congrFun he i))

theorem keep_keep (D E : Sky) (x : Rain) : keep E (keep D x) = keep (D ∩ E) x := by
  let s := slots D x
  let u : Finset (Fin s.card) := slots E (keep D x)
  have he : u.map (s.orderEmbOfFin rfl).toEmbedding = slots (D ∩ E) x := by
    ext i
    rw [Finset.mem_map]
    have hm (k) : k ∈ slots (D ∩ E) x ↔ k ∈ s ∧ x.2 k ∈ E := by simp [s,slots]
    rw [hm]
    constructor
    · rintro ⟨k,hk,rfl⟩
      exact ⟨row_mem _ _,(Finset.mem_filter.mp hk).2⟩
    · rintro ⟨hi,he⟩
      obtain ⟨k,rfl⟩ := row_surj hi
      exact ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩,rfl⟩
  exact (subrow_map x.2 s u).trans (congrArg (fun z => subrow z x.2) he)

def append (x y : Rain) : Rain := ⟨x.1+y.1,Fin.append x.2 y.2⟩

theorem pts_append (x y : Rain) : pts (append x y) = pts x ∪ pts y := by
  ext p
  change (∃ i, Fin.append x.2 y.2 i = p) ↔ _ ∨ _
  constructor
  · rintro ⟨i,rfl⟩
    cases i using Fin.addCases with
    | left j => exact .inl ⟨j,(Fin.append_left _ _ _).symm⟩
    | right j => exact .inr ⟨j,(Fin.append_right _ _ _).symm⟩
  · rintro (⟨j,rfl⟩|⟨j,rfl⟩)
    · exact ⟨_,Fin.append_left _ _ j⟩
    · exact ⟨_,Fin.append_right _ _ j⟩

theorem append_meas : Measurable (Function.uncurry append) := by
  intro A hA
  apply measurable_cloud_sections
  intro n
  have hm : MeasurableSet {z : Row Pose n × Rain | append z.2 ⟨n,z.1⟩ ∈ A} := by
    apply measurable_cloud_sections
    intro m
    have hv : Measurable (fun z : Row Pose n × Row Pose m => Fin.append z.2 z.1) := by
      apply Measurable.of_eval
      intro i
      cases i using Fin.addCases with
      | left j => simp only [Fin.append_left]; exact (measurable_pi_apply _).comp measurable_snd
      | right j => simp only [Fin.append_right]; exact (measurable_pi_apply _).comp measurable_fst
    exact ((measurable_layer (m+n)).comp hv) hA
  exact hm.preimage measurable_swap

end RsaFormal.ForceFront.Saturation
