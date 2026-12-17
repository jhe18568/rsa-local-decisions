import SoftShelteringPoissonRain.Pocket.Measure

/-! # The two families of circumcenters and their different area factors -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Pocket
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real

/-- The true branch straddles the boundary of the cover disk. -/
def region (z : Point) (cross : Bool) (s : ℝ) :=
  if cross then {o | |euclid o z - 1/2| < s/4} else {o | euclid o z < 1/8}

def weight (cross : Bool) (s : ℝ) := if cross then π*s/2 else π/64

def slit := Ioo (-(1/100):ℝ) (1/100)

def tile := slit ×ˢ slit

def block : Set (Fin 4 → Point) := univ.pi fun _ => tile

def chart (z : Point) (cross : Bool) (H : ℝ) : Set Box :=
  {a | a 0 ∈ region z cross (a 1).1 ∧ (a 1).1 ∈ Ioo 0 H ∧ (a 1).2 ∈ slit ∧
    ∀ i : Fin 4, a i.succ.succ ∈ tile}

variable {z : Point} {cross : Bool} {s H : ℝ} {a : Box}

theorem region_joint (z : Point) (cross) :
    Measurable (fun x : Point × ℝ => x.1 ∈ region z cross x.2) := by
  cases cross
  · exact (measurableSet_lt ((euclid_cont z).measurable.comp measurable_fst) measurable_const).mem
  · exact (measurableSet_lt (((euclid_cont z).comp continuous_fst).sub continuous_const).abs.measurable
      (measurable_snd.div_const _)).mem

theorem region_meas (z cross s) : MeasurableSet (region z cross s) :=
  ((region_joint z cross).comp (f := fun o => (o,s)) measurable_prodMk_right).setOf

theorem chart_meas (z cross H) : MeasurableSet (chart z cross H) :=
  by
  have hh (i : Fin 6) : Measurable (fun a : Box => a i) := measurable_pi_apply _
  have h₀ : MeasurableSet slit := measurableSet_Ioo
  have hb : MeasurableSet tile := h₀.prod h₀
  exact (((region_joint z cross).comp ((hh 0).prodMk (hh 1).fst)).and
    (((measurableSet_Ioo (a := 0) (b := H)).mem.comp (hh 1).fst).and
      ((h₀.mem.comp (hh 1).snd).and
        (Measurable.forall fun i : Fin 4 => hb.mem.comp (hh i.succ.succ))))).setOf

theorem slit_small (h : s ∈ slit) : |s| ≤ 1/100 := abs_le.mpr ⟨h.1.le,h.2.le⟩

theorem chart_valid (hH : H ≤ 1/48) (h : a ∈ chart z cross H) : Valid a := by
  obtain ⟨_,hs,ha,hp⟩ := h
  refine ⟨⟨hs.1,hs.2.trans_le hH⟩,?_,?_,?_⟩
  · intro i; fin_cases i
    · exact slit_small ha
    · exact slit_small (hp 0).1
    · exact slit_small (hp 0).2
  · intro i; fin_cases i
    · exact slit_small (hp 1).1
    · exact slit_small (hp 2).1
    · exact slit_small (hp 3).1
  · intro i; fin_cases i
    · exact slit_small (hp 1).2
    · exact slit_small (hp 2).2
    · exact slit_small (hp 3).2

theorem near (hs : 0 < s) {o : Point} (ho : o ∈ region z cross s) :
    euclid o z < 1/2+s/4 := by
  cases cross
  · linarith [show euclid o z < 1/8 from ho]
  · linarith [(abs_lt.mp (show |euclid o z - 1/2| < s/4 from ho)).2]

theorem open_area (z : Point) {r} (hr : 0 ≤ r) :
    volume {o | euclid o z < r} = ENNReal.ofReal (π*r^2) := by
  refine (measure_congr ?_).trans (disk_mass z hr)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (disk_boundary z r)] with x hx
  exact propext (lt_iff_le_and_ne.trans (and_iff_left (show euclid x z ≠ r from hx)))

theorem region_area (z : Point) (cross) (hs : s ∈ Ioo (0:ℝ) (1/48)) :
    volume (region z cross s) = ENNReal.ofReal (weight cross s) := by
  cases cross
  · refine (open_area z (show (0:ℝ) ≤ 1/8 by norm_num)).trans ?_
    simp only [weight,Bool.false_eq_true,ite_false]; congr 1; ring
  · have h₁ : 0 ≤ 1/2-s/4 := by linarith [hs.2]
    have h₂ : 0 ≤ 1/2+s/4 := by linarith [hs.1]
    have hh : region z true s = {o | euclid o z < 1/2+s/4} \ roundDisk z (1/2-s/4) := by
      ext o
      change |euclid o z - 1/2| < s/4 ↔ euclid o z < 1/2+s/4 ∧ ¬ euclid o z ≤ 1/2-s/4
      rw [abs_lt,not_le]; constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
    have hi : roundDisk z (1/2-s/4) ⊆ {o | euclid o z < 1/2+s/4} :=
      fun _ h => lt_of_le_of_lt h (show 1/2-s/4 < 1/2+s/4 by linarith [hs.1])
    rw [hh,measure_sdiff hi (disk_compact _ _).measurableSet.nullMeasurableSet
      (disk_compact _ _).measure_lt_top.ne,open_area z h₂,disk_mass z h₁,
      ← ENNReal.ofReal_sub _ (by positivity)]
    simp only [weight,ite_true]
    congr 1
    ring

theorem slit_measure : volume slit = ENNReal.ofReal (1/50) := by
  rw [slit,Real.volume_Ioo]; norm_num

theorem tile_measure : volume tile = ENNReal.ofReal (1/50) ^ 2 := by
  rw [tile,show (volume : Measure Point) = volume.prod volume from rfl,Measure.prod_prod,
    slit_measure,pow_two]

theorem block_measure : volume block = ENNReal.ofReal (1/50) ^ 8 := by
  rw [volume_pi,block,Measure.pi_pi]
  simp only [tile_measure,Finset.prod_const,Finset.card_univ,Fintype.card_fin,← pow_mul]

end RsaFormal.ForceFront.Pocket
