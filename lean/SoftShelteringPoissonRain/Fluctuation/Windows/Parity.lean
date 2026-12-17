import SoftShelteringPoissonRain.Fluctuation.Windows.Separate

/-! # Agreement probabilities on the two probability spaces -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

def matchMass (s : Bool) (p q : ℝ) :=
  if s then p*q+(1-p)*(1-q) else p*(1-q)+(1-p)*q

def delta (s : Bool) (x : ℝ) := if s then 2*x else -(2*x)

namespace Probe

variable {S : Scene} (a b : Probe S)

def commonSign (s : Bool) := {ω | ((ω ∈ a.event ↔ ω ∈ b.event) ↔ s = true)}

def twins (s : Bool) :=
  {ω : Sample × Sample | ((ω.1 ∈ a.event ↔ ω.2 ∈ b.event) ↔ s = true)}

def signs (s : Bool) := {i | sign i s}

theorem commonSign_mass (s) : storm.real (a.commonSign b s) =
    matchMass s (storm.real a.event) (storm.real b.event) + delta s (cov a.event b.event) := by
  have hp : a.commonSign b true = (a.event ∩ b.event) ∪ (a.event ∪ b.event)ᶜ := by
    ext ω; simp only [commonSign,mem_ofPred_eq,mem_union,mem_inter_iff,mem_compl_iff]; tauto
  have hd : Disjoint (a.event ∩ b.event) (a.event ∪ b.event)ᶜ :=
    disjoint_left.mpr fun _ hw h => h (.inl hw.1)
  have hh := measureReal_union_add_inter (μ := storm) (s := a.event) b.meas
  have hk := a.meas.union b.meas
  have he : storm.real (a.commonSign b true) =
      matchMass true (storm.real a.event) (storm.real b.event) + delta true (cov a.event b.event) := by
    rw [hp,measureReal_union hd hk.compl,measureReal_compl hk,probReal_univ]
    simp only [matchMass,ite_true,delta,cov]
    linarith only [hh]
  cases s
  · have hn : a.commonSign b false = (a.commonSign b true)ᶜ := by ext; simp [commonSign]
    rw [hn,measureReal_compl (hp.symm ▸ (a.meas.inter b.meas).union hk.compl),probReal_univ,he]
    simp only [matchMass,Bool.false_eq_true,ite_false,ite_true,delta]
    ring
  · exact he

theorem twins_mass (s) : (storm.prod storm).real (a.twins b s) =
    matchMass s (storm.real a.event) (storm.real b.event) := by
  have hp : a.twins b true = (a.event ×ˢ b.event) ∪ (a.eventᶜ ×ˢ b.eventᶜ) := by
    ext ω; simp only [twins,mem_ofPred_eq,mem_union,mem_prod,mem_compl_iff]; tauto
  have hd : Disjoint (a.event ×ˢ b.event) (a.eventᶜ ×ˢ b.eventᶜ) :=
    disjoint_left.mpr fun _ hw h => h.1 hw.1
  have hk := a.meas.compl.prod b.meas.compl
  have he : (storm.prod storm).real (a.twins b true) =
      matchMass true (storm.real a.event) (storm.real b.event) := by
    rw [hp,measureReal_union hd hk,measureReal_prod_prod,measureReal_prod_prod,
      measureReal_compl a.meas,measureReal_compl b.meas,probReal_univ]; rfl
  cases s
  · have hn : a.twins b false = (a.twins b true)ᶜ := by ext; simp [twins]
    rw [hn,measureReal_compl (hp.symm ▸ (a.meas.prod b.meas).union hk),probReal_univ,he]
    simp only [matchMass,Bool.false_eq_true,ite_false,ite_true]
    ring
  · exact he

theorem membership {α : Type} {f : Pair → Set α} {ω s} {p q : Prop}
    (hx : ∃ i, ω ∈ f i)
    (he : ∀ i, ω ∈ f i → (i.1.1 = true ↔ p) ∧ (i.2.1 = true ↔ q)) :
    ω ∈ group f (signs s) ↔ ((p ↔ q) ↔ s = true) := by
  have h (i) (hi : ω ∈ f i) : i ∈ signs s ↔ ((p ↔ q) ↔ s = true) :=
    iff_congr (Bool.eq_iff_iff.trans (iff_congr (he i hi).1 (he i hi).2)) Iff.rfl
  rw [group,mem_iUnion]
  obtain ⟨i,hi⟩ := hx
  exact ⟨fun ⟨j,hj⟩ => (h _ hj).mp j.property,fun u => ⟨⟨i,(h i hi).mpr u⟩,hi⟩⟩

theorem full_joint (s) : storm.real (group (a.joint b) (signs s)) =
    matchMass s (storm.real a.event) (storm.real b.event) + delta s (cov a.event b.event) := by
  rw [← commonSign_mass]
  apply measureReal_congr
  filter_upwards [a.complete,b.complete] with ω ha hb
  obtain ⟨i,hi⟩ := ha.1
  obtain ⟨j,hj⟩ := hb.1
  exact propext (membership (f := a.joint b) (ω := ω) ⟨(i,j),hi,hj⟩
    (fun k h => ⟨ha.2.1 _ h.1,hb.2.1 _ h.2⟩))

theorem full_copies (s) : (storm.prod storm).real (group (a.copies b) (signs s)) =
    matchMass s (storm.real a.event) (storm.real b.event) := by
  rw [← twins_mass]
  apply measureReal_congr
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae a.complete,
    measurePreserving_snd.quasiMeasurePreserving.ae b.complete] with ω ha hb
  obtain ⟨i,hi⟩ := ha.1
  obtain ⟨j,hj⟩ := hb.1
  exact propext (membership (f := a.copies b) (ω := ω) ⟨(i,j),hi,hj⟩
    (fun k h => ⟨ha.2.1 _ h.1,hb.2.1 _ h.2⟩))

end Probe

end RsaFormal.ForceFront.Fluctuation
