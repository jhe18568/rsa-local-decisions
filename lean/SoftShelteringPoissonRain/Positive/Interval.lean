import SoftShelteringPoissonRain.Positive.PrefixMean
import SoftShelteringPoissonRain.Saturation.Schedule

/-! # The two unnormalised midpoint intervals and their exact common width -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Positive
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter

namespace Panel
variable (P : Panel) (n : ℕ) (U : Scene) (l : Cells) (e : ℝ)

def report : Report :=
  ⟨Qf U l (observe P.credit),Qf U l (observe (P.earn n)),Qf U l (observe (P.lose n))⟩

def leak := Qf U l (observe (P.unresolved n))

def encloses (t : ℝ) :=
  let terminal := hitProb P.S P.Ω P.C ⊤
  (P.report n U l).containsBoth e terminal (terminal - hitProb P.S P.Ω P.C (ENNReal.ofReal t)) ∧
  (P.report n U l).width e = (1 - Midpoint.Z U.window l) + P.leak n U l + 2*e ∧
  P.leak n U l ≤ P.unpaid t n + e

theorem top_eq : Qf U l (observe (P.topHit n)) =
    (P.report n U l).i + (P.report n U l).g :=
  value_add _ _ P.unit_credit.regular (P.unit_earn n).regular

theorem other_eq : Qf U l (observe (P.other n)) =
    (P.report n U l).i + (P.report n U l).l :=
  value_add _ _ P.unit_credit.regular (P.unit_lose n).regular

theorem width :
    (P.report n U l).width e = (1 - Midpoint.Z U.window l) + P.leak n U l + 2*e := by
  have hf := (P.unit_top n).regular
  have hg := (P.unit_lose n).regular
  have hh := (P.unit_unresolved n).regular
  have hw : (fun _ : State => (1:ℝ)) = fun Y =>
      observe (P.topHit n) Y + observe (P.lose n) Y + observe (P.unresolved n) Y :=
    funext fun _ => (P.partition n _).symm
  have he := Qf_one U l
  rw [hw,Qf,value_add _ _ (hf.add hg) hh,value_add _ _ hf hg] at he
  change Qf U l (observe (P.topHit n)) + (P.report n U l).l + P.leak n U l = _ at he
  rw [P.top_eq] at he
  unfold Report.width
  linarith only [he]

variable {t s a ε : ℝ} {j : Frame.Index} {F : Late.Frame} {l : Cells}

theorem interval (ht : 0 < t) (hf : F.Fits P.S.K)
    (hw : P.region n ⊆ disk F P.Ω j s) (hl : Mesh a 0 t l) (k : ℕ) :
    P.encloses n (site P.S hf P.ok.domain P.ok.turns ht j (reach F s k))
      l (errorAt P.S F t s k) t := by
  let W := site P.S hf P.ok.domain P.ok.turns ht j (reach F s k)
  let δ := errorAt P.S F t s k
  have hle (f : Test) (hu : UnitTest f) (hr : LocalOn P.Ω (P.region n) f) :
      Qf W l f - δ ≤ now (P.observer n) P.Ω t f :=
    local_comparison (S := P.observer n) hf P.ok.domain P.ok.turns ht Subset.rfl hw hu hr hl k
  obtain ⟨hg,hl',hu,hs,hb⟩ := P.local_readouts n
  obtain ⟨h₁,h₂,h₃,h₄⟩ := P.actual n ht
  have ha := (hle _ (P.unit_top n) hs).trans h₁
  have hc := (hle _ (P.unit_other n) hb).trans h₄
  rw [P.top_eq] at ha
  rw [P.other_eq] at hc
  have hd := (hle _ (P.unit_lose n) hl').trans h₂
  change (P.report n W l).l - δ ≤ _ at hd
  have he : (P.report n W l).g - δ ≤ _ := (hle _ (P.unit_earn n) hg).trans h₃
  change P.encloses n W l δ t
  exact ⟨⟨⟨ha,by linarith only [hd]⟩,⟨he,by linarith only [hc]⟩⟩,P.width _ _ _ _,
    sub_le_iff_le_add.mp (hle _ (P.unit_unresolved n) hu)⟩

/-- The center of the material frame need not be the origin used to
give reference positions in the target. -/
def size (F : Late.Frame) := P.extent n + euclid 0 F.c + Real.sqrt 2 * F.ℓ

theorem covers_root (hf : F.Fits P.S.K) :
    P.region n ⊆ disk F P.Ω (F.key P.z) (P.size n F) := by
  intro p hp
  refine ⟨hp.1,?_⟩
  have h₁ := Frame.within_tile (F := F) hf.step (z := F.center p) rfl
  have h₂ := Frame.within_tile (F := F) hf.step (z := P.z) rfl
  have h₃ : euclid (F.center p) P.z ≤ euclid 0 F.c + P.extent n := by
    refine (euclid_tri _ p.2 _).trans ?_
    rw [euclid_sym _ p.2,center_offset]
    exact add_le_add le_rfl hp.2
  refine (euclid_tri _ (F.center p) _).trans ?_
  rw [euclid_sym _ (F.center p)]
  exact (add_le_add h₁ ((euclid_tri _ P.z _).trans (add_le_add h₃ h₂))).trans_eq
    (by unfold size; ring)

end Panel

end RsaFormal.ForceFront.Positive
