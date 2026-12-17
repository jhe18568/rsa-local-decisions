import SoftShelteringPoissonRain.Fluctuation.Modulus.Price

/-! # One mesh and one order for all observation areas, with exact local integration -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

open Grid

variable {S : Scene} {d t ε : ℝ} {m : ℕ}

/-- Exact integration in the finite positive sums. m and the mesh can be
chosen before the horizon. For each horizon the order then works for all
Borel observation windows, including the infinite-window readout. -/
theorem precision (hd : 0 < d) (hr : enclosing S (d/2)) (he : 0 < ε) :
    ∃ (m : ℕ) (u : ℝ) (M : Mesh (near (radius d m))), 0 < u ∧ M.fine u ∧
      ∀ T, ∀ᶠ n in atTop, ∀ w, Weight w → |M.quote S T d n w - weighted S T w| < ε := by
  obtain ⟨m,hm⟩ := (uniform_tail hd hr (show 0 < ε/2 by positivity)).exists
  let b := radius d m
  have hb : 0 < b := by unfold b radius; positivity
  let η := ε/(20*b^2)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨u,hu,hv⟩ := uniform_modulus S hη
  let M := tiles b hu
  refine ⟨m,u,M,hu,tiles_fine b hu,fun T => ?_⟩
  filter_upwards [mesh_prefixes M hr T hη] with n hn w hw
  have hl (i : M.ι) (x) (hx : x ∈ M.tile i) : |kernel S T (M.tag i) - kernel S T x| ≤ η :=
    hv T _ _ ((euclid_sym _ _).trans_le (tiles_fine _ hu i x hx))
  refine (M.global hw (hw.near_le hb.le) (by positivity) hη.le hn hl).trans_lt ?_
  have ha : (3/2*η+η)*(4*b^2) = ε/2 := by unfold η; field_simp; ring
  rw [ha]
  linarith only [hm T]

theorem windows_precision (hd : 0 < d) (hr : enclosing S (d/2)) (he : 0 < ε) :
    ∃ (m : ℕ) (M : Mesh (near (radius d m))), ∀ T, ∀ᶠ n in atTop,
      |M.quote S T d n (fun _ => 1) - fluct S T| < ε ∧
      ∀ W, MeasurableSet W → 0 < volume.real W →
        |M.quote S T d n (alpha W) - unitVariance S T W| < ε := by
  obtain ⟨m,_,M,_,_,h⟩ := precision hd hr he
  refine ⟨m,M,fun T => ?_⟩
  filter_upwards [h T] with n hn
  refine ⟨by rw [← one_eq]; exact hn _ one_weight,fun W hw hp => ?_⟩
  rw [unit_eq S T hw hp]
  exact hn _ (alpha_weight hw hp)

/-- A directly checkable conditional error bound using the analytic
tail certificate, given individual enclosures at the nodes. -/
theorem quote_bound (hd : 0 < d) (hr : enclosing S (d/2)) (ha : start S d t m)
    {P : ℝ} (hp : PerimeterLE (interior S.K) P)
    {u η : ℝ} (hu : 0 < u) (hη : 0 ≤ η)
    (M : Mesh (near (radius d m))) (hf : M.fine u)
    {T : ℝ≥0∞} (q : M.ι → Quotes)
    (hq : ∀ i, (q i).valid S T (ground S plane 0) (ground S plane (M.tag i)) η)
    {W : Set Point} (hw : MeasurableSet W) (hv : 0 < volume.real W) :
    |M.quad (alpha W) (fun i => (q i).mid) - unitVariance S T W| ≤
      3/2*η*min (volume.real W) (4*(radius d m)^2) +
      4*(radius d m)^2*P*u/(Real.pi*area S) + d^2*R m := by
  rw [unit_eq _ _ hw hv]
  refine le_trans ?_ (add_le_add le_rfl (eq77 hd hr ha T).2)
  refine price_near hp hd M hu.le hf (alpha_weight hw hv) hη
    (window_near hw hv (by unfold radius; positivity)) ?_
  intro i
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hq i
  exact three_windows plane_meas (ground_meas _ plane_meas _) (ground_meas _ plane_meas _)
    h₁ h₂ h₃ h₄ h₅ h₆

end RsaFormal.ForceFront.Fluctuation
