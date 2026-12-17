import SoftShelteringPoissonRain.Positive.Restart

/-! # Conditioning on old winners by deterministic thinning of the common rain -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

variable {S : Scene} {Ω C : Set Pose} {X Y : Sky} {t : ℝ≥0∞}
    {Q : Task} {k n : ℕ} {x : RowT (k+1)}

namespace Task

def thin (Q : Task) (B : Set Pose) : Task :=
  {Q with D := Q.D ∩ B, V := Q.V ∩ B, A := Q.A ∩ space B, mark := Q.mark ∩ space B}

theorem enough_thin {B : Set Pose} (hy : Y ⊆ space B) :
    (Q.thin B).enough S X Y ↔ Q.enough S (X ∩ space B) Y := by
  refine and_congr (or_congr Iff.rfl ?_) ?_
  · exact ⟨fun ⟨p,hp,h⟩ => ⟨p,hp,h.1⟩,fun ⟨p,hp,h⟩ => ⟨p,hp,h,hy hp⟩⟩
  · exact ⟨fun h p hp ha => h p hp.1 ⟨ha,hp.2⟩,fun h p hp ha => h p ⟨hp,ha.2⟩ ha.1⟩

theorem legal_thin {B : Set Pose} :
    (Q.thin B).legal S x ↔ Q.legal S x ∧ range x ⊆ space B := by
  exact ⟨fun h => ⟨⟨fun i => (h.1 i).1,h.2⟩,range_subset_iff.mpr fun i => (h.1 i).2⟩,
    fun ⟨h,hs⟩ => ⟨fun i => ⟨h.1 i,hs ⟨i,rfl⟩⟩,h.2⟩⟩

theorem gain_thin {B : Set Pose} (hs : range x ⊆ space B) :
    (Q.thin B).gain S x X ↔ Q.gain S x (X ∩ space B) :=
  and_congr (enough_thin hs) (not_congr (enough_thin (inter_subset_left.trans hs)))

theorem next_thin (Q : Task) (S : Scene) (B : Set Pose) (x : RowT (k+1)) :
    (Q.thin B).next S x = (Q.next S x).thin B := by
  have he : (Q.thin B).layer S x = Q.layer S x ∩ B := by
    ext; simp only [layer,thin,mem_union,mem_ofPred_eq,mem_inter_iff]; tauto
  have hd : (Q.D ∩ B) \ (Q.layer S x ∩ B) = (Q.D \ Q.layer S x) ∩ B := by
    ext; simp only [mem_inter_iff,Set.mem_sdiff]; tauto
  have ha : {p : Atom | p.1 ∈ Q.layer S x ∩ B ∧ p.2 < cutoff x ∧ ¬ stops S (range x) p} =
      {p : Atom | p.1 ∈ Q.layer S x ∧ p.2 < cutoff x ∧ ¬ stops S (range x) p} ∩ space B := by
    ext; simp only [space,mem_preimage,mem_ofPred_eq,mem_inter_iff]; tauto
  unfold next
  rw [he,ha]
  simp only [thin,hd,empty_inter]
  rw [inter_right_comm (Q.D \ Q.layer S x) B]

theorem cert_thin (Q : Task) (S : Scene) (B : Set Pose) (X : Sky) (n : ℕ) :
    (Q.thin B).cert S n X ↔ Q.cert S n (X ∩ space B) := by
  induction n using Nat.strong_induction_on generalizing Q with
  | h n ih =>
    rw [cert,cert.eq_1 (X := X ∩ space B)]
    refine or_congr (enough_thin (empty_subset _)) (exists_congr fun k => exists_congr fun hk =>
      exists_congr fun x => ?_)
    rw [legal_thin,next_thin,ih _ (show n-(k+1)<n by omega)]
    exact ⟨fun ⟨hx,⟨hl,hs⟩,hg,hc⟩ => ⟨subset_inter hx hs,hl,(gain_thin hs).mp hg,hc⟩,
      fun ⟨hx,hl,hg,hc⟩ =>
        ⟨hx.trans inter_subset_left,⟨hl,hx.trans inter_subset_right⟩,
          (gain_thin (hx.trans inter_subset_right)).mpr hg,hc⟩⟩

end Task

theorem hit_thin (Ω C t z r d B) :
    hit (Ω ∩ B) (C ∩ B) t z r d = (hit Ω C t z r d).thin B := by
  have he : space (C ∩ B) ∩ active t = space C ∩ active t ∩ space B := by
    ext; simp [space,and_assoc,and_left_comm,and_comm]
  simp only [hit,Task.thin,empty_inter,he]

theorem miss_thin (Ω C t z r d B) :
    miss (Ω ∩ B) (C ∩ B) t z r d = (miss Ω C t z r d).thin B := by
  have he : space (C ∩ B) ∩ active t = space C ∩ active t ∩ space B := by
    ext; simp [space,and_assoc,and_left_comm,and_comm]
  have hd : (Ω ∩ B) \ (C ∩ B) = (Ω \ C) ∩ B := by ext; simp; tauto
  simp only [miss,Task.thin,empty_inter,he,hd]
  rw [inter_right_comm (Ω \ C) B]

end RsaFormal.ForceFront.Positive
