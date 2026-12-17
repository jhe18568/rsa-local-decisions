import SoftShelteringPoissonRain.Fluctuation.Modulus.Inner

/-! # Explicit three-window prefix orders for a finite mesh -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

open Grid

variable {S : Scene} {T : ℝ≥0∞} {η d : ℝ}

def prefixes (S : Scene) (T : ℝ≥0∞) (d : ℝ) (h : Point) (n : ℕ) : Quotes :=
  ⟨voidBand S plane (ground S plane 0) T 0 (d/2) d n,
    voidBand S plane (ground S plane h) T h (d/2) d n,
    voidBand S plane (ground S plane 0 ∪ ground S plane h) T 0 (d/2+euclid h 0) d n⟩

def Quotes.mid (q : Quotes) := (subtract q.a q.b q.u).mid

theorem one_setup (hr : enclosing S (d/2)) (x : Point) :
    Setup S plane (ground S plane x) x (d/2) d := by
  simpa only [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] using
    ground_setup hr plane_meas plane_turns x

theorem pair_setup (hr : enclosing S (d/2)) (h : Point) :
    Setup S plane (ground S plane 0 ∪ ground S plane h) 0 (d/2+euclid h 0) d := by
  have h₁ := one_setup hr 0
  have h₂ := one_setup hr h
  refine ⟨plane_meas,plane_turns,h₁.target.union h₂.target,union_subset h₁.subset h₂.subset,
    union_subset (h₁.encloses.trans (around_mono (le_add_of_nonneg_right (euclid_nn _ _))))
      ?_,h₁.reach,add_nonneg h₁.radius (euclid_nn _ _),h₁.distance⟩
  exact fun p hp => (euclid_tri p.2 h 0).trans (add_le_add (h₂.encloses hp) le_rfl)

theorem prefix_valid (hr : enclosing S (d/2)) (T h) (he : 0 < η) :
    ∀ᶠ n in atTop, (prefixes S T d h n).valid S T (ground S plane 0) (ground S plane h) η := by
  have a := one_setup hr 0
  have b := one_setup hr h
  have u := pair_setup hr h
  filter_upwards [(void_limit a T).eventually (ge_mem_nhds he),
    (void_limit b T).eventually (ge_mem_nhds he),(void_limit u T).eventually (ge_mem_nhds he)]
    with n h₁ h₂ h₃
  exact ⟨void_valid a T n,void_valid b T n,void_valid u T n,h₁,h₂,h₃⟩

theorem mesh_prefixes {B : Set Point} (M : Mesh B) (hr : enclosing S (d/2)) (T) (he : 0 < η) :
    ∀ᶠ n in atTop, ∀ i,
      |(prefixes S T d (M.tag i) n).mid-kernel S T (M.tag i)| ≤ 3/2*η := by
  rw [eventually_all]
  intro i
  filter_upwards [prefix_valid hr T (M.tag i) he] with n h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  exact three_windows plane_meas (ground_meas _ plane_meas _) (ground_meas _ plane_meas _)
    h₁ h₂ h₃ h₄ h₅ h₆

def Mesh.quote {B : Set Point} (M : Mesh B) (S : Scene) (T d n) (w : Point → ℝ) :=
  M.quad w fun i => (prefixes S T d (M.tag i) n).mid

end RsaFormal.ForceFront.Fluctuation
