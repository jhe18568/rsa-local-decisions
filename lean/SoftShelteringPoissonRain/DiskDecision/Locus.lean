import SoftShelteringPoissonRain.DiskDecision.Compact

/-! # Compact test loci for complete and partial empty-circle cuts -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

variable {X : Type} [TopologicalSpace X]

theorem closed_all {α : Type} {p : X → α → Prop} (h : ∀ i, IsClosed {x | p x i}) :
    IsClosed {x | ∀ i, p x i} := by
  have he : {x | ∀ i, p x i} = ⋂ i, {x | p x i} := by ext; simp
  rw [he]
  exact isClosed_iInter h

theorem closed_imp {P : Prop} {Q : X → Prop} (h : IsClosed {x | Q x}) :
    IsClosed {x | P → Q x} := by
  by_cases he : P
  · simpa [he] using h
  · simp [he]

@[fun_prop] theorem dist_cont {a b : X → Point} (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun x => euclid (a x) (b x)) := by
  let f := Complex.equivRealProdCLM.toHomeomorph.symm
  exact (f.continuous.comp ha).dist (f.continuous.comp hb)

variable {ι : Type}

abbrev WithTriangle (ι : Type) := Table ι × Point × ℝ × Weights

def configs (R : ℝ) : Set (Table ι) :=
  {x | ∀ i, euclid (x i) 0 ≤ R}

def regionTable (R : ℝ) : Set (WithTriangle ι) :=
  (configs R) ×ˢ (roundDisk 0 (R+2) ×ˢ
    (Icc (1/2:ℝ) (5/4) ×ˢ {w | ∀ i, w i ∈ Icc (0:ℝ) 1}))

def closedTest (l : Face ι) (J : Set ι) : Set (WithTriangle ι) :=
  {v | Spaced v.1 ∧ Support v.2.1 v.2.2.1 (v.1 ∘ l) v.2.2.2 ∧
    ∀ i ∈ J, v.2.2.1 ≤ euclid v.2.1 (v.1 i)}

/-- The tested circle is required empty only of the labels in J. -/
def locus (R : ℝ) (l : Face ι) (J : Set ι) :=
  Prod.fst '' (regionTable R ∩ closedTest l J)

theorem locus_iff {R : ℝ} {x : Table ι} {l : Face ι} {J : Set ι} :
    x ∈ locus R l J ↔ x ∈ configs R ∧ Spaced x ∧
      ∃ p r w, r ∈ Icc (1/2:ℝ) (5/4) ∧ Support p r (x ∘ l) w ∧
        ∀ i ∈ J, r ≤ euclid p (x i) := by
  constructor
  · rintro ⟨⟨x,p,r,w⟩,⟨⟨hx,_,hr,_⟩,hs,hw,he⟩,rfl⟩
    exact ⟨hx,hs,p,r,w,hr,hw,he⟩
  · rintro ⟨hx,hs,p,r,w,hr,hw,he⟩
    refine ⟨(x,p,r,w),⟨⟨hx,?_,hr,?_⟩,hs,hw,he⟩,rfl⟩
    · change euclid p 0 ≤ R+2
      have hd : euclid p (x (l 0)) = r := hw.radial 0
      exact (euclid_tri _ (x (l 0)) _).trans (by linarith [hr.2,hx (l 0)])
    · intro i
      exact ⟨hw.nn i,(Finset.single_le_sum (f := w)
        (fun j _ => hw.nn j) (Finset.mem_univ i)).trans_eq hw.mass⟩

theorem configs_compact (R : ℝ) : IsCompact (configs (ι := ι) R) :=
  isCompact_pi_infinite (s := fun _ : ι => roundDisk 0 R) fun _ => disk_compact _ _

theorem table_compact (R : ℝ) : IsCompact (regionTable (ι := ι) R) :=
  (configs_compact R).prod ((disk_compact _ _).prod
    (isCompact_Icc.prod (isCompact_pi_infinite fun _ => isCompact_Icc)))

theorem test_closed (l : Face ι) (J : Set ι) : IsClosed (closedTest l J) := by
  have he (v : WithTriangle ι) :
      v ∈ closedTest l J ↔
      (∀ i j, i ≠ j → 1 ≤ euclid (v.1 i) (v.1 j)) ∧
      (∀ i, euclid v.2.1 (v.1 (l i)) = v.2.2.1) ∧
      (∀ i j, i ≠ j → 1 ≤ euclid (v.1 (l i)) (v.1 (l j))) ∧
      (∀ i, 0 ≤ v.2.2.2 i) ∧ (∑ i, v.2.2.2 i) = 1 ∧
      (∑ i, v.2.2.2 i • v.1 (l i)) = v.2.1 ∧
      (∀ i ∈ J, v.2.2.1 ≤ euclid v.2.1 (v.1 i)) := by
    exact ⟨fun ⟨ha,hb,hc⟩ => ⟨ha,hb.radial,hb.sep,hb.nn,hb.mass,hb.center,hc⟩,
      fun ⟨ha,hb,hc,hd,he,hf,hg⟩ => ⟨ha,⟨hb,hc,hd,he,hf⟩,hg⟩⟩
  change IsClosed {v | v ∈ closedTest l J}
  simp only [he,ofPred_and]
  refine IsClosed.inter ?_ (.inter ?_ (.inter ?_ (.inter ?_ (.inter ?_ (.inter ?_ ?_)))))
  · exact closed_all fun _ => closed_all fun _ => closed_imp (isClosed_le
      continuous_const (dist_cont (by fun_prop) (by fun_prop)))
  · exact closed_all fun _ => isClosed_eq (dist_cont (by fun_prop) (by fun_prop)) (by fun_prop)
  · exact closed_all fun _ => closed_all fun _ => closed_imp (isClosed_le
      continuous_const (dist_cont (by fun_prop) (by fun_prop)))
  · exact closed_all fun _ => isClosed_le continuous_const (by fun_prop)
  · exact isClosed_eq (by fun_prop) continuous_const
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · exact closed_all fun _ => closed_imp (isClosed_le (by fun_prop)
      (dist_cont (by fun_prop) (by fun_prop)))

theorem locus_compact (R : ℝ) (l : Face ι) (J : Set ι) : IsCompact (locus R l J) :=
  ((table_compact R).inter_right (test_closed l J)).image continuous_fst

end RsaFormal.ForceFront.DiskDecision
