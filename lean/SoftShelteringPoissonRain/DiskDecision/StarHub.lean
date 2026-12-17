import SoftShelteringPoissonRain.DiskDecision.StarGeometry

/-! # No external hub can balance a three-star stress -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

variable {ι : Type} {H : Finset ι} {x : ι → Point} {R : ι → ι → Prop}
  {o i j k l : ι}

namespace StarNet

def Hub (H : Finset ι) (R : ι → ι → Prop) (o : ι) := ∀ i ∈ H, R o i

theorem hub_of_three (g : StarNet x H R) (ho : o ∉ H)
    (hi : R o i) (hj : R o j) (hk : R o k) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Hub H R o := by
  intro l hl
  rcases cover_three g.card (g.outer hi ho) (g.outer hj ho) (g.outer hk ho)
    hij hik hjk hl with rfl|rfl|rfl <;> assumption

theorem unique_hub (g : StarNet x H R) (hu : Hub H R o) (hl : l ∉ H)
    (hi : R l i) (hj : R l j) (hk : R l k) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    l = o := by
  by_contra hn
  have hh := no_three (g.inj.ne hn) ((g.unit hi).trans (g.unit hj).symm)
    ((g.unit hi).trans (g.unit hk).symm) ((g.unit (hu _ (g.outer hi hl))).trans
      (g.unit (hu _ (g.outer hj hl))).symm)
    ((g.unit (hu _ (g.outer hi hl))).trans (g.unit (hu _ (g.outer hk hl))).symm)
  exact hh.elim (g.inj.ne hij) (fun h => h.elim (g.inj.ne hik) (g.inj.ne hjk))

theorem hub_only (g : StarNet x H R) (hu : Hub H R o) (hl : l ∉ H)
    (hi : R l i) : l = o := by
  rcases g.balance hi with ⟨j,hj,h⟩|⟨j,k,hj,hk,hij,hik,hjk⟩
  · exact g.inj (h.unique (g.unit hi) (g.unit (hu _ (g.outer hi hl)))
      (g.unit (hu _ (g.outer hj hl)))).symm
  · exact g.unique_hub hu hl hi hj hk hij hik hjk

theorem hub_triangle (g : StarNet x H R) (hu : Hub H R o) (hi : i ∈ H) (hj : j ∈ H)
    (hij : i ≠ j) : R i j := by
  have hio := g.symm (hu i hi)
  have hs {k} (hk : R i k) (hn : o ≠ k) : k ∈ H :=
    by_contra fun h => hn (g.hub_only hu h (g.symm hk)).symm
  rcases g.balance hio with ⟨k,hk,h⟩|⟨k,l,hk,hl,hok,hol,hkl⟩
  · have he := h.distance (g.unit hio)
    have hn : o ≠ k := by rintro rfl; simp at he
    have hm := g.unit (hu k (hs hk hn))
    linarith
  · rcases cover_three g.card hi (hs hk hok) (hs hl hol) (g.ne hk) (g.ne hl) hkl hj
      with e|e|e
    · exact (hij e.symm).elim
    · rwa [e]
    · rwa [e]

theorem exterior_pair (g : StarNet x H R) (ho : o ∉ H) (hi : R o i) :
    ∃ j, R o j ∧ Opp (x o) (x i) (x j) := by
  rcases g.balance hi with h|⟨j,k,hj,hk,hij,hik,hjk⟩
  · exact h
  have hu := g.hub_of_three ho hi hj hk hij hik hjk
  have ha := g.outer hi ho
  have hb := g.outer hj ho
  have hc := g.outer hk ho
  exact (no_unit_four (g.unit hi) (g.unit (g.hub_triangle hu hb hc hjk))
    (g.unit hj) (g.unit hk) (g.unit (g.hub_triangle hu ha hb hij))
    (g.unit (g.hub_triangle hu ha hc hik))).elim

end StarNet

end RsaFormal.ForceFront.DiskDecision
