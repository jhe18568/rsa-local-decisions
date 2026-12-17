import SoftShelteringPoissonRain.Saturation.Fate

/-! # From the full-time construction to the finite-time RSA observable -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Saturation
open Local Midpoint Window Late

open SoftSheltering
variable {S U : Scene} {Ω B : Set Pose} {X : Sky} {f : Test}

/-- Equality of readouts only uses poses in B. A larger window can
supply the history, including winners entirely outside the observer. -/
def LocalOn (Ω B : Set Pose) (f : Test) :=
  ∀ Y Y', (∀ p ∈ Y, p ∈ Ω) → (∀ p ∈ Y', p ∈ Ω) →
    (∀ p ∈ B, p ∈ Y ↔ p ∈ Y') → f Y = f Y'

theorem LocalOn.root {D} (h : LocalOn Ω B f) (hs : S.F ⊆ Ω) (hb : B ⊆ D) : Rooted S D f :=
  fun _ _ hy hy' he => h _ _ (fun p hp => hs (hy.1 p hp))
    (fun p hp => hs (hy'.1 p hp)) (fun _ hp => he _ (hb hp))

theorem intensity_time (S : Scene) :
    (intensity S.F).restrict (earlier S.T) = S.window.spacetime := by
  have he : earlier S.T ∩ (S.F ×ˢ Ioi 0) = S.F ×ˢ Ioo 0 S.T := by
    ext p
    simp [earlier,and_comm,and_left_comm]
  rw [intensity,Measure.restrict_restrict (earlier_meas _),he,ambient,← Measure.prod_restrict]
  rfl

theorem collision_eq (hk : S.K = U.K) : S.window.C = U.window.C := by
  cases S; cases U
  dsimp at hk
  subst_vars
  rfl

theorem winners_eq (hk : S.K = U.K) (X : Sky) : winnersAt S X = winnersAt U X := by
  have ep (p q) : pred S p q = pred U p q := by simp only [pred,Scene.collide,Scene.material,hk]
  have ec (n p) : chain S X n p = chain U X n p := by
    induction n generalizing p with
    | zero => rfl
    | succ n ih => simp only [chain,ep,ih]
  have ed (n p) : decideAt S X n p = decideAt U X n p := by
    induction n generalizing p with
    | zero => rfl
    | succ n ih => simp only [decideAt,ep,ih]
  simp only [winnersAt,chosen,ec,ed]

theorem row_seen (hk : S.K = U.K) (a : Rain) (p : Pose) :
    p ∈ seen S (pts a) ↔ p ∈ S.F ∧ p ∈ out (U.rsa a) := by
  have he : held S (pts a) = S.F ∩ ↑(out (U.rsa a)) := by
    ext p
    rw [held,winners_eq hk,winnersAt_row]
    refine and_congr_right fun _ => ?_
    rw [Finset.mem_coe,out_mem]
    exact ⟨by rintro ⟨t,i,hi⟩; exact ⟨i,congrArg Prod.fst hi⟩,
      by rintro ⟨i,rfl⟩; exact ⟨_,i,rfl⟩⟩
  have hf : (held S (pts a)).Finite :=
    he.symm ▸ (Finset.finite_toSet _).subset inter_subset_right
  rw [seen_mem_finite hf,he]
  rfl

theorem finite_expect (S U : Scene) (hf : Reads f) :
    now S U.F U.T f = ∫ a, f (seen S (pts a)) ∂process U.window.spacetime := by
  have eh : old U.F U.T = spray U.window.spacetime := by simp only [old,intensity_time]
  rw [now,expect,eh,← (tag_law _).map_eq,
    integral_map tag_meas.aemeasurable (read_meas S hf).aestronglyMeasurable]
  simp only [raw_tag]

theorem original (S : Scene) (hf : Reads f) : now S S.F S.T f = P S f := by
  rw [finite_expect S S hf,P]
  apply integral_congr_ae
  filter_upwards [S.raw_support] with a ha
  congr 1
  ext p
  rw [row_seen (U := S) rfl]
  refine ⟨And.right,fun hp => ⟨?_,hp⟩⟩
  obtain ⟨i,rfl⟩ := (out_mem _ _).mp hp
  exact (accepted_inside S.window.C ha univ i).1

theorem projected (hk : S.K = U.K) (hU : U.F ⊆ Ω) (hB : B ⊆ S.F)
    (hf : Reads f) (hr : LocalOn Ω B f) :
    now S U.F U.T f = P U f := by
  rw [finite_expect S U hf,P]
  apply integral_congr_ae
  filter_upwards [U.raw_support] with a ha
  have hs (p) (hp : p ∈ out (U.rsa a)) : p ∈ Ω := by
    obtain ⟨i,rfl⟩ := (out_mem _ _).mp hp
    exact hU (accepted_inside U.window.C ha univ i).1
  exact hr _ _ (fun _ h => hs _ ((row_seen hk a _).mp h).2) hs fun p hp =>
    (row_seen hk a p).trans (and_iff_right (hB hp))

end RsaFormal.ForceFront.Saturation
