import SoftShelteringPoissonRain.DiskDecision.FillGeometry

/-! # Positive pose-time volume for every prescribed narrow band above radius one -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket


namespace Filled
open scoped Topology

theorem fills_open (v : ℝ) : IsOpen {x | Fills v x} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  change Fills v x at hx
  have hp := (pole_smooth hx.triangle).continuousAt
  have hm (i) : ContinuousAt (fun y : Table (Fin 5) => euclid (pole face y) (y i)) x :=
    (dist_cont (X := Point × Point) continuous_fst continuous_snd).continuousAt.comp
      (hp.prodMk_nhds (continuousAt_apply i x))
  have hs (i j) : ContinuousAt (fun y : Table (Fin 5) =>
      share (pole face y) (y i) (y j)) x := by
    have hi := (continuousAt_apply i x).sub hp
    have hj := (continuousAt_apply j x).sub hp
    exact (hi.fst.mul hj.snd).sub (hi.snd.mul hj.fst)
  have h₁ : ∀ᶠ y in 𝓝 x, ∀ j, euclid (y j) 0 < 5 :=
    eventually_all.mpr fun i =>
      ((euclid_cont 0).comp (continuous_apply i)).continuousAt.eventually_lt
        continuousAt_const (hx.locations i)
  have h₂ : ∀ᶠ y in 𝓝 x, separatedTable y := by
    exact eventually_all.mpr fun i => eventually_all.mpr fun j =>
      eventually_all.mpr fun hn => continuousAt_const.eventually_lt
        (dist_cont (continuous_apply i) (continuous_apply j)).continuousAt (hx.clear i j hn)
  have h₃ := (area2_smooth face).continuous.continuousAt.eventually_ne hx.triangle
  have h₄ := continuousAt_const.eventually_lt (hs (face 1) (face 2)) hx.weights.1
  have h₅ := continuousAt_const.eventually_lt (hs (face 2) (face 0)) hx.weights.2.1
  have h₆ := continuousAt_const.eventually_lt (hs (face 0) (face 1)) hx.weights.2.2
  have h₇ := ((euclid_cont 0).continuousAt.comp hp).eventually_lt continuousAt_const hx.center
  have h₈ := continuousAt_const.eventually_lt (hm 0) hx.large
  have h₉ := (hm 0).eventually_lt continuousAt_const hx.band
  have h₁₀ := (hm 3).eventually_lt continuousAt_const hx.enters
  have h₁₁ := (hm 0).eventually_lt (hm 4) hx.leaves.1
  have h₁₂ := (hm 4).eventually_lt continuousAt_const hx.leaves.2
  filter_upwards [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂]
    with y ha hb hc hd he hf hg hh hi hj hk hl
  exact ⟨ha,hb,hc,⟨hd,he,hf⟩,hg,hh,hi,hj,hk,hl⟩

def stations := univ.pi fun i : Fin 5 => Ioo (i.val:ℝ) (i.val+1)

theorem stations_meas : MeasurableSet stations :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioo

theorem stations_mass : iidArray times 5 stations = 1 := by
  have he (i : Fin 5) : times (Ioo (i.val:ℝ) (i.val+1)) = 1 := by
    rw [times,Measure.restrict_apply measurableSet_Ioo,
      inter_eq_self_of_subset_left (Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi (Nat.cast_nonneg _))),
      volume_Ioo]
    simp
  rw [iidArray,stations,Measure.pi_pi]
  exact Finset.prod_eq_one fun _ _ => he _

def layouts (v : ℝ) : Set (RowT 5) :=
  (fun q => (coords 0 q,stamps q)) ⁻¹' ({x | Fills v x} ×ˢ stations) ∩ oriented 5

theorem layouts_meas (v) : MeasurableSet (layouts v) :=
  (((fills_open v).measurableSet.prod stations_meas).preimage
    ((coords_meas 0).prodMk stamps_meas)).inter (oriented_meas _)

theorem layouts_positive {v : ℝ} (hv : 0 < v) :
    0 < iidArray base 5 (layouts v) := by
  obtain ⟨r,hr,hh⟩ := exists_between (lt_min (show 1 < 1+v by linarith)
    (by norm_num : (1:ℝ) < 5/4))
  have hn : {x | Fills v x}.Nonempty := ⟨_,scaled_fills hr hh⟩
  have he := (project_row 0 5).measure_preimage
    ((fills_open v).measurableSet.prod stations_meas).nullMeasurableSet
  rw [Measure.restrict_apply (((fills_open v).measurableSet.prod stations_meas).preimage
    ((coords_meas 0).prodMk stamps_meas)),Measure.prod_prod,stations_mass,mul_one] at he
  exact ((fills_open v).measure_pos volume hn).trans_eq he.symm

end Filled

end RsaFormal.ForceFront.DiskDecision
