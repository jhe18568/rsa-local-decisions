import SoftShelteringPoissonRain.Pocket.Main

/-! # Decomposing the missing coverage on the full plane -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.DiskDecision
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive RsaFormal.ForceFront.Positive.Round Real Pocket

variable {T : ℝ}

def liveAt (z : Point) (T : ℝ) :=
  {ω | 0 < (query z).v (snapshot z T (raw ω))}

/-- The actual area increment, per unit area. -/
def deficit (z : Point) (T : ℝ) := (query z).terminal plane - (query z).θ plane T

theorem deficit_area (z : Point) (hT : 0 < T) {W : Set Point} (hW : 0 < volume.real W) :
    deficit z T =
      areaMean (arena z) (law plane) W - areaMean (arena z) (old plane T) W := by
  rw [deficit,terminal_area z hW,current_area z hT hW]

theorem live_split (z : Point) (T : ℝ) :
    liveAt z T = promised z T ∪ pending z T ∧ Disjoint (promised z T) (pending z T) := by
  refine ⟨?_,disjoint_left.mpr fun _ hg ha => hg.2 ha.2⟩
  ext ω
  exact ⟨fun h => (em ((query z).threat (snapshot z T (raw ω)))).elim
    (fun ht => .inr ⟨h,ht⟩) (fun ht => .inl ⟨h,ht⟩),
    fun h => h.elim And.left And.left⟩

theorem live_mass (z : Point) (T : ℝ) :
    (law plane).real (liveAt z T) =
      (law plane).real (promised z T) + (law plane).real (pending z T) := by
  rw [(live_split z T).1,measureReal_union (live_split z T).2 (pending_meas _ _)]

def covered (z : Point) (T : ℝ) := {ω | snapshot z T (raw ω) ∈ (query z).I}

theorem covered_mass (z : Point) (T : ℝ) :
    (query z).θ plane T = (law plane).real (covered z T) := by
  rw [Zone.θ_probability _ plane_meas]
  exact measureReal_congr ((regular (arena z) plane_meas).mono fun _ h =>
    propext ((query z).hit_seen (h.sub inter_subset_left)).symm)

theorem final_split (z : Point) (hT : 0 ≤ T) :
    finalHit z =ᵐ[law plane] covered z T ∪ (promised z T ∪ (pending z T ∩ finalHit z)) := by
  let Z := query z
  filter_upwards [regular (arena z) plane_meas,Z.pathwise plane_meas (enclosing_query z),
    finite_on_promise z hT] with ω hr hp hg
  have hi : ω ∈ covered z T → ω ∈ finalHit z := by
    intro hh
    obtain ⟨p,hw,hc⟩ := (Z.hit_seen (hr.sub inter_subset_left)).mp hh
    change p ∈ winnersAt (arena z) (past T (raw ω)) at hw
    rw [winners_past hr.1] at hw
    exact (finalHit_iff hr).mpr ⟨p,hw.1,hc⟩
  apply propext
  refine ⟨fun hf => ?_,fun h => h.elim hi (fun h' => h'.elim (fun h'' =>
    (hg h'').lt_top) And.right)⟩
  by_cases hh : ω ∈ covered z T
  · exact .inl hh
  have hv : 0 < Z.v (snapshot z T (raw ω)) := by
    by_contra! hn
    have hl : snapshot z T (raw ω) ∈ Z.L := ⟨hh,nonpos_iff_eq_zero.mp hn⟩
    obtain ⟨u,hu,_,he⟩ := ((eventually_ge_atTop T).and hp.2.2).exists
    have h₁ := (hp.2.1 hT (hT.trans hu) hu).trans' (le_of_eq he.symm)
    have ht : seen (arena z) (raw ω) ∈ Z.I :=
      (Z.hit_seen hr).mpr ((finalHit_iff hr).mp hf)
    change Zone.event Z.I _ ≤ Z.upper (snapshot z T (raw ω)) at h₁
    rw [Zone.upper,Zone.event,Zone.event,indicator_of_mem ht,indicator_of_mem hl] at h₁
    norm_num at h₁
  exact .inr (((live_split z T).1.subset (show ω ∈ liveAt z T from hv)).imp id
    fun ha => ⟨ha,hf⟩)

/-- No ambiguity about which paths account for either remainder. -/
theorem residuals (z : Point) (hT : 0 ≤ T) :
    deficit z T - (law plane).real (promised z T) =
      (law plane).real (pending z T ∩ finalHit z) ∧
    (law plane).real (liveAt z T) - deficit z T =
      (law plane).real (pending z T \ finalHit z) := by
  have hd : Disjoint (covered z T) (promised z T ∪ (pending z T ∩ finalHit z)) := by
    refine disjoint_left.mpr fun ω hh he => ?_
    have hn := (query z).hit_closed hh
    exact he.elim (fun hg => hg.1.ne' hn) (fun h => h.1.1.ne' hn)
  have hm := (pending_meas z T).inter (finalHit_meas z)
  have hf : (query z).terminal plane =
      (law plane).real (covered z T) + ((law plane).real (promised z T) +
        (law plane).real (pending z T ∩ finalHit z)) := by
    rw [Zone.terminal_probability _ plane_meas,← measureReal_congr
      (show finalHit z =ᵐ[law plane] {ω | struck (arena z) (query z).C (raw ω)} from
         (regular (arena z) plane_meas).mono
        fun _ h => propext (finalHit_iff h)),measureReal_congr (final_split z hT),
      measureReal_union hd ((promised_meas z T).union hm),
      measureReal_union ((live_split z T).2.mono_right inter_subset_left) hm]
  rw [deficit,covered_mass,hf,live_mass]
  constructor
  · ring
  · linarith only [measureReal_inter_add_sdiff (μ := law plane) (s := pending z T) (finalHit_meas z)]

end RsaFormal.ForceFront.DiskDecision
