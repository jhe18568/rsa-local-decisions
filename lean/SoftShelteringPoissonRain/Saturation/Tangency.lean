import SoftShelteringPoissonRain.Saturation.Four

/-! # A blocking table exists but the conditional probability of a miss is zero -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Saturation
open Local Midpoint Window Late

open SoftSheltering
namespace Disk
variable {g : ℝ} {b : Bool} {p q : Pose}

theorem critical_mem : critical ∈ Icc critical limit :=
  ⟨le_rfl,by norm_num [critical,limit,r]⟩

theorem two (hg : g ∈ Icc critical limit) {x : Fin 2 → Pose}
    (h₀ : x 0 ∈ win (rival g false) r) (h₁ : x 1 ∈ win (rival g true) r)
    (hd : 1 ≤ euclid (x 0).2 (x 1).2) : x ∈ (task g).witness ∅ 2 := by
  refine ⟨?_,?_,?_⟩
  · rw [Zone.D_empty,H_eq hg,Fin.forall_fin_two]
    exact ⟨mem_iUnion.mpr ⟨false,h₀⟩,mem_iUnion.mpr ⟨true,h₁⟩⟩
  · have he : ¬(four g).collide (x 0) (x 1) := mt ((collision rfl _ _).mp) (not_lt.mpr hd)
    intro i j h
    fin_cases i <;> fin_cases j
    · exact (h rfl).elim
    · exact he
    · exact fun hh => he (sym _ hh)
    · exact (h rfl).elim
  · rw [Zone.v]
    apply measure_mono_null (t := ∅) _ measure_empty
    intro p hp
    have ha : p ∈ goals := C_eq g ▸ hp.1
    obtain ⟨b,hb⟩ := mem_iUnion.mp ha
    have hn (i : Fin 2) : ¬ (four g).collide (x i) p := fun hh =>
      hp.2.2 _ (Finset.mem_union_right _ ((cfg_mem _ _).mpr ⟨i,rfl⟩)) (sym _ hh)
    cases b
    · exact (hn _ (same_side hg h₀ hb)).elim
    · exact (hn _ (same_side hg h₁ hb)).elim

def endpoint (b : Bool) : Pose := (0,(if b then 1/2 else -(1/2),4/5))

theorem endpoint_mem (b : Bool) : endpoint b ∈ win (rival critical b) r := by
  refine ⟨⟨le_rfl,by positivity⟩,?_⟩
  change euclid _ _ ≤ r
  rw [← sq_le_sq₀ (euclid_nn _ _) rpos.le,euclid_sq]
  cases b <;> norm_num [endpoint,rival,critical,r]

theorem endpoints : euclid (endpoint false).2 (endpoint true).2 = 1 := by
  rw [← sq_eq_sq₀ (euclid_nn _ _) zero_le_one,euclid_sq]
  norm_num [endpoint]

theorem witness_exists : ((task critical).witness ∅ 2).Nonempty :=
  ⟨fun i => if i = 0 then endpoint false else endpoint true,
    two critical_mem (endpoint_mem false) (endpoint_mem true) endpoints.ge⟩

theorem boundary_only (hp : p ∈ win (rival critical b) r) (hq : q ∈ rivals critical)
    (hc : ¬ (four critical).collide p q) : euclid p.2 (rival critical b) = r := by
  obtain ⟨c,hq⟩ := mem_iUnion.mp hq
  have he : euclid (rival critical b) (rival critical c) ≤ critical := by
    rw [← sq_le_sq₀ (euclid_nn _ _) (by norm_num [critical,r]),euclid_sq]
    cases b <;> cases c <;> norm_num [rival,critical,r]
  have h₁ : euclid q.2 (rival critical c) ≤ r := hq.2
  have h₂ := euclid_tri p.2 (rival critical b) q.2
  have h₃ := euclid_tri (rival critical b) (rival critical c) q.2
  rw [euclid_sym (rival critical c) q.2] at h₃
  have h₄ := le_of_not_gt (mt ((collision (S := four critical) rfl p q).mpr) hc)
  exact le_antisymm hp.2 (by unfold critical at *; linarith)

theorem null_multiple (n : ℕ) (hn : 2 ≤ n) : (task critical).J ∅ n = 0 := by
  let A := ⋃ b : Bool, {p : Pose | euclid p.2 (rival critical b) = r}
  have hz : (four critical).window.μ A = 0 := by
    have h : poseMeasure A = 0 := measure_iUnion_null fun _ => tangent_null _ _
    exact le_bot_iff.mp ((Measure.restrict_le_self _).trans_eq h)
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have hs : (task critical).witness ∅ n ⊆ Function.eval i ⁻¹' A := by
    intro x hx
    have hm := hx.1
    rw [Zone.D_empty,H_eq critical_mem] at hm
    obtain ⟨b,hb⟩ := mem_iUnion.mp (hm i)
    exact mem_iUnion.mpr ⟨b,boundary_only hb (hm j) (hx.2.1 i j (by simp [i,j]))⟩
  exact measure_mono_null hs (Measure.pi_eval_preimage_null _ hz)

/-- A direct counterexample to using nonemptiness in place of J>0.
Both outsider windows have positive volume. The entire joint witness
set is null, and genuine RSA covers the origin almost surely. -/
theorem tangent_example :
    ((task critical).witness ∅ 2).Nonempty ∧
    (∀ n > 0, (task critical).J ∅ n = 0) ∧
    ∅ ∈ (task critical).G ∧ (task critical).terminal (four critical).F = 1 := by
  have h (n : ℕ) (hn : 0 < n) : (task critical).J ∅ n = 0 := by
    by_cases he : n = 1
    · exact he.symm ▸ no_single critical_mem
    · exact null_multiple n (by omega)
  have hg : ∅ ∈ (task critical).G := ⟨live _,fun ⟨n,hn,hp⟩ => hp.ne' (h n hn)⟩
  exact ⟨witness_exists,h,hg,((task critical).initial (four _).borel
    (task critical).encloses_self).2.1.mp hg⟩

end Disk
end RsaFormal.ForceFront.Saturation
