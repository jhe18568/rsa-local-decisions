import SoftShelteringPoissonRain.DiskDecision.Stress

/-! # Independence for at most three heads, with every edge subset allowed -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

abbrev Edges (ι : Type) := Finset (ι × ι)

def rowRank {V : Type} [AddCommGroup V] [Module ℝ V] (A : Set V) :=
  Module.finrank ℝ (Submodule.span ℝ A)

section
variable {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  {A B : Set V} {u v : V}

theorem rank_mono (h : A ⊆ B) : rowRank A ≤ rowRank B :=
  Submodule.finrank_mono (Submodule.span_mono h)

theorem rank_step (h : u ∉ Submodule.span ℝ A) : rowRank A + 1 ≤ rowRank (insert u A) := by
  apply Submodule.finrank_lt_finrank_of_lt
  exact lt_of_le_not_ge (Submodule.span_mono (subset_insert u A))
    (fun he => h (he (Submodule.subset_span (mem_insert _ _))))

end

variable {ι : Type} [Fintype ι] {x : Table ι} {E : Edges ι} {H : Finset ι}

def rows (x : Table ι) (E : Edges ι) := edge x '' (↑E : Set (ι × ι))

def Carries (E : Edges ι) (f : Stress ι) :=
  (∀ i j, f i j = f j i) ∧
    ∀ i j, f i j ≠ 0 → (i,j) ∈ E ∨ (j,i) ∈ E

omit [Fintype ι] in
theorem link_carries {e : ι × ι} (he : e ∈ E) : Carries E (linkStress e.1 e.2) := by
  constructor
  · intro i j
    simp only [linkStress]
    grind
  · intro i j h
    unfold linkStress at h
    split at h
    · rename_i hm
      rcases hm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact .inl he
      · exact .inr he
    · contradiction

theorem stress_of_mem {u : Table ι} (hu : u ∈ Submodule.span ℝ (rows x E)) :
    ∃ f, Carries E f ∧ loads x f = u := by
  induction hu using Submodule.span_induction with
  | mem u h =>
    obtain ⟨e,he,rfl⟩ := h
    exact ⟨_,link_carries (E := E) he,rfl⟩
  | zero => exact ⟨0,⟨fun _ _ => rfl,fun _ _ h => (h rfl).elim⟩,by ext : 1; simp [loads]⟩
  | add u v _ _ ih ih' =>
    obtain ⟨f,hf,rfl⟩ := ih
    obtain ⟨g,hg,rfl⟩ := ih'
    refine ⟨f+g,⟨fun i j => ?_,fun i j h => ?_⟩,loads_add _ _ _⟩
    · simp only [Pi.add_apply,hf.1 i j,hg.1 i j]
    · by_cases he : f i j = 0
      · exact hg.2 i j (fun hh => h (by simp [he,hh]))
      · exact hf.2 i j he
  | smul t u _ ih =>
    obtain ⟨f,hf,rfl⟩ := ih
    refine ⟨t • f,⟨fun i j => ?_,fun i j h => ?_⟩,loads_mul _ _ _⟩
    · simp only [Pi.smul_apply,hf.1 i j]
    · exact hf.2 i j (fun he => h (by simp [he]))

variable [LinearOrder ι]

structure Contact (x : Table ι) (E : Edges ι) : Prop where
  inj : Function.Injective x
  time : ∀ e ∈ E, e.1 < e.2
  dist : ∀ e ∈ E, euclid (x e.1) (x e.2) = 1

omit [Fintype ι] in
theorem Contact.sub {F : Edges ι} (h : Contact x E) (hf : F ⊆ E) : Contact x F :=
  ⟨h.inj,fun e he => h.time e (hf he),fun e he => h.dist e (hf he)⟩

def heads (E : Edges ι) := E.image Prod.snd

omit [Fintype ι] in
theorem head_mem {e : ι × ι} (he : e ∈ E) : e.2 ∈ heads E :=
  Finset.mem_image_of_mem _ he

omit [Fintype ι] in
theorem supported_stress (h : Contact x E) {f : Stress ι} (hf : Carries E f) :
    Supported x (heads E) f := by
  refine ⟨hf.1,fun i j hij => ?_⟩
  rcases hf.2 i j hij with he|he
  · exact ⟨h.dist _ he,.inr (head_mem he)⟩
  · exact ⟨(euclid_sym _ _).trans (h.dist _ he),.inl (head_mem he)⟩

theorem stress_unique (h : Contact x E) (hc : (heads E).card ≤ 3)
    {f g : Stress ι} (hf : Carries E f) (hg : Carries E g) (he : loads x f = loads x g) :
    f = g := by
  have hs : Carries E (f-g) := by
    refine ⟨fun i j => ?_,fun i j hu => ?_⟩
    · simp only [Pi.sub_apply,hf.1 i j,hg.1 i j]
    · by_cases hi : f i j = 0
      · exact hg.2 i j (fun hj => hu (by simp [hi,hj]))
      · exact hf.2 i j hi
  exact sub_eq_zero.mp (zero_stress h.inj hc (supported_stress h hs)
    (by rw [loads_sub,he,sub_self]))

theorem star_independent (h : Contact x E) (hc : (heads E).card ≤ 3) :
    LinearIndependent ℝ (fun e : ↥E => edge x e.val) := by
  rw [linearIndependent_iff_notMem_span]
  intro e he
  have hs : (fun e : ↥E => edge x e.val) '' (univ \ {e}) ⊆ rows x (E.erase e.val) := by
    rintro _ ⟨i,hi,rfl⟩
    exact ⟨i.val,Finset.mem_erase.mpr ⟨fun hh => hi.2 (Subtype.ext hh),i.property⟩,rfl⟩
  obtain ⟨f,hf,heq⟩ := stress_of_mem (Submodule.span_mono hs he)
  have hh : Carries E f := ⟨hf.1,fun i j hn => (hf.2 i j hn).imp
    (fun h => (Finset.mem_erase.mp h).2) (fun h => (Finset.mem_erase.mp h).2)⟩
  have hu := stress_unique h hc hh (link_carries e.property) heq
  have hn : f e.val.1 e.val.2 ≠ 0 := by rw [hu]; simp [linkStress]
  rcases hf.2 _ _ hn with hm|hm
  · exact (Finset.mem_erase.mp hm).1 (Prod.eta _)
  · exact (h.time _ e.property).not_ge (h.time _ (Finset.mem_erase.mp hm).2).le

theorem star_rank (h : Contact x E) (hc : (heads E).card ≤ 3) :
    rowRank (rows x E) = E.card := by
  have he : rows x E = range (fun e : ↥E => edge x e.val) := by
    ext u
    exact ⟨by rintro ⟨e,he,rfl⟩; exact ⟨⟨e,he⟩,rfl⟩,by rintro ⟨e,rfl⟩; exact ⟨_,e.2,rfl⟩⟩
  rw [rowRank,he,finrank_span_eq_card (star_independent h hc),Fintype.card_coe]

end RsaFormal.ForceFront.DiskDecision
