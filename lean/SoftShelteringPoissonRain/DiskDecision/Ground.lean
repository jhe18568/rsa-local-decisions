import SoftShelteringPoissonRain.DiskDecision.Height

/-! # Charging a ground annulus by common translation of the whole table -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

variable {ι : Type} {x : Table ι} {l m : Face ι}

def shiftAll (ι : Type) (p : Point) : Table ι := fun _ => p

def Invariant (f : Table ι → ℝ) := ∀ x p, f (x+shiftAll ι p) = f x

theorem energy_shift (p a b : Point) : energy (a+p) (b+p) = energy a b := by
  simp [energy]

theorem pole_shift (l : Face ι) (x : Table ι) (p : Point) :
    pole l (x+shiftAll ι p) = pole l x+p := by
  simp only [pole,circum,orient,Pi.add_apply,shiftAll,add_sub_add_right_eq_sub,energy_shift]
  abel

theorem contact_invariant (e : ι × ι) : Invariant (contactScore e) :=
  fun x p => energy_shift p (x e.1) (x e.2)

theorem radius_invariant (l : Face ι) : Invariant (radiusScore l) := by
  intro x p
  simp only [radiusScore,pole_shift,Pi.add_apply,shiftAll,energy_shift]

theorem height_invariant (l : Face ι) : Invariant (heightScore l) := by
  intro x p
  simp only [heightScore,pole_shift,Pi.add_apply,shiftAll,altitude,add_sub_add_right_eq_sub]

theorem sum_invariant (l m : Face ι) : Invariant (sumScore l m) :=
  fun x p => by rw [sumScore,height_invariant l,height_invariant m,sumScore]

variable [Fintype ι]

theorem along_path {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Table ι → F} (hf : DifferentiableAt ℝ f x) (u : Table ι) :
    HasDerivAt (fun t : ℝ => f (x+t • u)) (fderiv ℝ f x u) 0 := by
  have hh : HasDerivAt (fun t : ℝ => x+t • u) u 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const u).const_add x)
  have he : HasFDerivAt f (fderiv ℝ f x) (x+(0:ℝ) • u) := by
    simpa using hf.hasFDerivAt
  exact he.comp_hasDerivAt 0 hh

theorem Invariant.vanish {f : Table ι → ℝ} (hi : Invariant f) (hd : DifferentiableAt ℝ f x)
    (p : Point) : work (grad f x) (shiftAll ι p) = 0 := by
  rw [grad,work_toRow]
  apply (along_path hd _).unique
  refine (hasDerivAt_const (0:ℝ) (f x)).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  exact hi x (t • p)

theorem pole_transport (h : area2 l x ≠ 0) (p : Point) :
    fderiv ℝ (pole l) x (shiftAll ι p) = p := by
  apply (along_path ((pole_smooth h).differentiableAt one_ne_zero) _).unique
  have ht : HasDerivAt (fun t : ℝ => pole l x + t • p) p 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const p).const_add (pole l x))
  exact ht.congr_of_eventuallyEq (Eventually.of_forall fun t => pole_shift l x (t • p))

theorem ground_direction (h : area2 l x ≠ 0) (p : Point) :
    work (grad (groundScore l) x) (shiftAll ι p) = dot (pole l x) p := by
  rw [grad,work_toRow]
  unfold groundScore
  rw [energy_deriv ((pole_smooth h).differentiableAt one_ne_zero).hasFDerivAt
    (hasFDerivAt_const (0:Point) x),pole_transport h]
  simp

def stationary (A : Set (Table ι)) := ∀ a ∈ A, ∀ p, work a (shiftAll ι p) = 0

theorem stationary.insert {A : Set (Table ι)} (h : stationary A)
    {f : Table ι → ℝ} (hi : Invariant f) (hd : ContDiffAt ℝ 1 f x) :
    stationary (insert (grad f x) A) := by
  intro a ha p
  rcases ha with rfl|ha
  · exact hi.vanish (hd.differentiableAt one_ne_zero) p
  · exact h a ha p

theorem rows_stationary [LinearOrder ι] {E : Edges ι} (h : Contact x E) :
    stationary (rows x E) := by
  rintro _ ⟨⟨i,j⟩,he,rfl⟩ p
  rw [work_edge _ _ (show i ≠ j from (h.time _ he).ne)]
  simp [shiftAll,dot]

theorem ground_rank {A : Set (Table ι)} (ha : area2 l x ≠ 0)
    (hg : groundScore l x = 1/8) (hs : stationary A) :
    rowRank A + 1 ≤ rowRank (insert (grad (groundScore l) x) A) := by
  apply rank_step
  intro h
  have hv {b} (hb : b ∈ Submodule.span ℝ A) : work b (shiftAll ι (pole l x)) = 0 := by
    induction hb using Submodule.span_induction with
    | mem _ h => exact hs _ h _
    | zero => simp [work,dot]
    | add _ _ _ _ h h' => rw [work_add,h,h',zero_add]
    | smul _ _ _ h => rw [work_smul,h,mul_zero]
  have he := hv h
  rw [ground_direction ha,dot_self,len] at he
  rw [groundScore,energy_sq,he] at hg
  norm_num at hg

end RsaFormal.ForceFront.DiskDecision
