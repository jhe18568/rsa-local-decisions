import SoftShelteringPoissonRain.Fluctuation.Certificates.Enclosures

/-! # Finite search over the order and spatial refinement without a common convergence rate -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Fluctuation
open Local hiding raw
open Midpoint Window Late Saturation SoftSheltering Filter
open RsaFormal.ForceFront.Positive

namespace Certified
open Grid

variable {S : Scene} {T : ℝ≥0∞} {d η P : ℝ} {B : Set Point}

def accepted (M : Mesh B) (e : M.ι → ℕ → ℕ → Quotes) (η : ℝ) (n k : ℕ) :=
  ∀ i, tight (e i n k) η

theorem sound (hr : enclosing S (d/2)) (M : Mesh B)
    {e : M.ι → ℕ → ℕ → Quotes} (h : ∀ i, quotes (e i) (prefixes S T d (M.tag i)))
    {n k} (he : accepted M e η n k) (i) :
    |(e i n k).mid - kernel S T (M.tag i)| ≤ 3/2*η := by
  let p := prefixes S T d (M.tag i) n
  let r := max (max p.a.width p.b.width) p.u.width
  have hv : p.valid S T (ground S plane 0) (ground S plane (M.tag i)) r :=
    ⟨void_valid (one_setup hr 0) _ _,void_valid (one_setup hr (M.tag i)) _ _,
      void_valid (pair_setup hr (M.tag i)) _ _,le_max_of_le_left (le_max_left _ _),
      le_max_of_le_left (le_max_right _ _),le_max_right _ _⟩
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := reliable (h i) hv (he i)
  exact three_windows plane_meas (ground_meas _ plane_meas _) (ground_meas _ plane_meas _)
    h₁ h₂ h₃ h₄ h₅ h₆

def done (M : Mesh B) (e : M.ι → ℕ → ℕ → Quotes) (η : ℝ) (j : ℕ) :=
  ∃ n ≤ j, ∃ k ≤ j, accepted M e η n k

theorem completes (hr : enclosing S (d/2)) (M : Mesh B)
    {e : M.ι → ℕ → ℕ → Quotes} (h : ∀ i, quotes (e i) (prefixes S T d (M.tag i)))
    (hη : 0 < η) : ∃ j, done M e η j ∧ ∀ i < j, ¬done M e η i := by
  have h₁ := eventually_all.mpr fun i => prefix_valid hr T (M.tag i) (half_pos hη)
  obtain ⟨n,hn⟩ := h₁.exists
  have h₂ := eventually_all.mpr fun i => refine_fixed (h i) (half_lt_self hη) (hn i)
  obtain ⟨k,hk⟩ := h₂.exists
  have he : ∃ j, done M e η j := ⟨n+k,n,by omega,k,by omega,fun i => (hk i).1⟩
  exact ⟨Nat.find he,Nat.find_spec he,fun _ => Nat.find_min he⟩

theorem price_width (hp : PerimeterLE (interior S.K) P) (hη : 0 < η) :
    0 < η/(slope S P + 1) ∧ slope S P * (η/(slope S P + 1)) ≤ η := by
  have hn := slope_nonneg hp
  refine ⟨by positivity,?_⟩
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith

end Certified

end RsaFormal.ForceFront.Fluctuation
