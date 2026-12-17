import SoftShelteringPoissonRain.Local.Config

/-! # Midpoint clocks as a measurable change of physical-time variables -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Local
open Window

variable {S : Scene}

open Midpoint
open scoped Topology

/-- A deterministic clock and a primitive of its displacement. The
hypotheses below concern scalar functions alone. -/
structure Clock (T h : ℝ) where
  slot : ℝ → ℝ
  R : ℝ → ℝ
  knots : Finset ℝ
  meas : Measurable slot
  mono : MonotoneOn slot (Ioo 0 T)
  mem : ∀ t ∈ Ioo 0 T, slot t ∈ Icc 0 T
  shift : ∀ t ∈ Ioo 0 T, |t - slot t| ≤ h/2
  Rmem : ∀ t ∈ Icc 0 T, R t ∈ Icc 0 (h^2/8)
  Rcont : ContinuousOn R (Icc 0 T)
  start : R 0 = 0
  finish : R T = 0
  smooth : ∀ t ∈ Ioo 0 T, t ∉ knots →
    ContinuousAt slot t ∧ HasDerivAt R (slot t - t) t

variable {h a b T : ℝ} {l : Cells}

def original (T : ℝ) : Clock T 0 where
  slot := id
  R := fun _ => 0
  knots := ∅
  meas := measurable_id
  mono := monotone_id.monotoneOn _
  mem _ ht := Ioo_subset_Icc_self ht
  shift _ _ := by simp
  Rmem _ _ := by simp
  Rcont := continuousOn_const
  start := rfl
  finish := rfl
  smooth t _ _ := ⟨continuousAt_id, by simpa using hasDerivAt_const t (0 : ℝ)⟩

def stamp : Cells → ℝ → ℝ
  | [], t => t
  | (a,b) :: l,t => if t ≤ b then (a+b)/2 else stamp l t

def prim : Cells → ℝ → ℝ
  | [], _ => 0
  | (a,b) :: l,t => if t ≤ b then (t-a)*(b-t)/2 else prim l t

theorem stamp_meas (l : Cells) : Measurable (stamp l) := by
  induction l with
  | nil => exact measurable_id
  | cons c l ih =>
    obtain ⟨x,y⟩ := c
    exact Measurable.ite measurableSet_Iic measurable_const ih

theorem stamp_bounds (hl : Mesh h a b l) {t} (ht : t ∈ Ioc a b) :
    stamp l t ∈ Icc a b ∧ |t - stamp l t| ≤ h/2 := by
  induction hl with
  | nil => exact (ht.1.not_ge ht.2).elim
  | @cons x y z l hxy hw tail ih =>
    rw [stamp]
    split
    · rename_i he
      have hz := tail.ordered
      rw [mem_Icc,abs_le]
      obtain ⟨h₀,_⟩ := ht
      exact ⟨⟨by linarith,by linarith⟩,by constructor <;> linarith⟩
    · rename_i he
      obtain ⟨⟨hm,hn⟩,hs⟩ := ih ⟨lt_of_not_ge he,ht.2⟩
      exact ⟨⟨hxy.le.trans hm,hn⟩,hs⟩

theorem stamp_mono (hl : Mesh h a b l) : MonotoneOn (stamp l) (Ioc a b) := by
  induction hl with
  | nil => exact monotone_id.monotoneOn _
  | @cons x y z l hxy _ tail ih =>
    intro s hs t ht hst
    rw [stamp,stamp]
    by_cases hty : t ≤ y
    · rw [ite_eq_left hty,ite_eq_left (hst.trans hty)]
    rw [ite_eq_right hty]
    have h₀ : t ∈ Ioc y z := ⟨lt_of_not_ge hty,ht.2⟩
    split
    · linarith [(stamp_bounds tail h₀).1.1]
    · rename_i hn
      exact ih ⟨lt_of_not_ge hn,hs.2⟩ h₀ hst

theorem prim_ends (hl : Mesh h a b l) : prim l a = 0 ∧ prim l b = 0 := by
  induction hl with
  | nil => exact ⟨rfl,rfl⟩
  | @cons x y z l hxy _ tail ih =>
    rw [prim,prim,ite_eq_left hxy.le]
    rcases tail.ordered.eq_or_lt with e|e
    · subst z; simp
    · simp [e.not_ge,ih.2]

theorem prim_mem (hl : Mesh h a b l) {t} (ht : t ∈ Icc a b) :
    prim l t ∈ Icc 0 (h^2/8) := by
  induction hl with
  | nil => exact ⟨le_rfl,by simp [prim]; positivity⟩
  | @cons x y z l hxy hw _ ih =>
    rw [prim]
    split
    · rename_i hty
      refine ⟨div_nonneg (mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr hty))
        (by norm_num),?_⟩
      nlinarith only [sq_nonneg (2*t-x-y),pow_le_pow_left₀ (sub_nonneg.mpr hxy.le) hw 2]
    · rename_i ht'
      exact ih ⟨le_of_not_ge ht',ht.2⟩

theorem prim_cont (hl : Mesh h a b l) : ContinuousOn (prim l) (Icc a b) := by
  induction hl with
  | nil => exact continuousOn_const
  | @cons x y z l hxy _ tail ih =>
    rw [← Icc_union_Icc_eq_Icc hxy.le tail.ordered]
    apply ContinuousOn.union_of_isClosed _ _ isClosed_Icc isClosed_Icc
    · exact (show Continuous (fun t : ℝ => (t-x)*(y-t)/2) from by fun_prop).continuousOn.congr
        fun t ht => by rw [prim,ite_eq_left ht.2]
    · apply ih.congr
      intro t ht
      rw [prim]
      split
      · rename_i hty
        rw [le_antisymm hty ht.1,(prim_ends tail).1]
        simp
      · rfl

def ends (l : Cells) : Finset ℝ := (l.map Prod.snd).toFinset

theorem prim_smooth (hl : Mesh h a b l) {t} (ht : t ∈ Ioo a b) (hn : t ∉ ends l) :
    ContinuousAt (stamp l) t ∧ HasDerivAt (prim l) (stamp l t - t) t := by
  induction hl with
  | nil => exact (ht.1.not_ge ht.2.le).elim
  | @cons x y z l hxy hw tail ih =>
    have hne : t ≠ y := fun e => hn (by simp [ends,e])
    rcases lt_or_gt_of_ne hne with e|e
    · have hs : stamp ((x,y)::l) =ᶠ[𝓝 t] fun _ => (x+y)/2 := by
        filter_upwards [gt_mem_nhds e] with u hu
        rw [stamp,ite_eq_left hu.le]
      refine ⟨(continuousAt_congr hs).mpr continuousAt_const,?_⟩
      rw [hs.eq_of_nhds]
      have hd : HasDerivAt (fun u => (u-x)*(y-u)/2) ((x+y)/2-t) t := by
        convert (((hasDerivAt_id' t).sub_const x).fun_mul
          ((hasDerivAt_id' t).const_sub y)).div_const 2 using 1
        ring
      apply hd.congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds e] with u hu
      rw [prim,ite_eq_left hu.le]
    · have hs : stamp ((x,y)::l) =ᶠ[𝓝 t] stamp l := by
        filter_upwards [lt_mem_nhds e] with u hu
        rw [stamp,ite_eq_right hu.not_ge]
      have h' := ih ⟨e,ht.2⟩ (fun h => hn (by simpa [ends,hne] using
        (show t ∈ ends l from h)))
      refine ⟨(continuousAt_congr hs).mpr h'.1,?_⟩
      rw [hs.eq_of_nhds]
      apply h'.2.congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds e] with u hu
      rw [prim,ite_eq_right hu.not_ge]

def rounded (hl : Mesh h 0 T l) : Clock T h where
  slot := stamp l
  R := prim l
  knots := ends l
  meas := stamp_meas l
  mono := (stamp_mono hl).mono Ioo_subset_Ioc_self
  mem _ ht := (stamp_bounds hl (Ioo_subset_Ioc_self ht)).1
  shift _ ht := (stamp_bounds hl (Ioo_subset_Ioc_self ht)).2
  Rmem _ ht := prim_mem hl ht
  Rcont := prim_cont hl
  start := (prim_ends hl).1
  finish := (prim_ends hl).2
  smooth _ ht hn := prim_smooth hl ht hn

theorem stamp_map (hl : Mesh h a b l) :
    (volume.restrict (Ioc a b)).map (stamp l) = nodes l := by
  induction hl with
  | nil => simp [nodes]
  | @cons x y z l hxy _ tail ih =>
    have he : Disjoint (Ioc x y) (Ioc y z) := disjoint_left.mpr fun _ hx hz => hz.1.not_ge hx.2
    have h₁ : stamp ((x,y)::l) =ᵐ[volume.restrict (Ioc x y)] fun _ => (x+y)/2 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [stamp,ite_eq_left ht.2]
    have h₂ : stamp ((x,y)::l) =ᵐ[volume.restrict (Ioc y z)] stamp l := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [stamp,ite_eq_right ht.1.not_ge]
    rw [← Ioc_union_Ioc_eq_Ioc hxy.le tail.ordered,Measure.restrict_union he measurableSet_Ioc,
      Measure.map_add _ _ (stamp_meas _),Measure.map_congr h₁,Measure.map_congr h₂,
      Measure.map_const,Measure.restrict_apply_univ,Real.volume_Ioc,ih,nodes]

theorem stamp_preserving (hl : Mesh h 0 S.T l) :
    MeasurePreserving (rounded hl).slot S.window.time (nodes l) :=
  ⟨stamp_meas _,by
    rw [time, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact stamp_map hl⟩

end RsaFormal.ForceFront.Local
