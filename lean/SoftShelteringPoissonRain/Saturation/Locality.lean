import SoftShelteringPoissonRain.Saturation.Projection

/-! # The four readouts only use accepted positions in two layers -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Saturation
open Local Midpoint Window Late

namespace Zone
variable {S : Scene} (Z : Zone S) {Y U : State} {n : ℕ}

variable {Ω : Set Pose}

theorem free_on (he : Z.Encloses Ω) (hy : ∀ p ∈ Y, p ∈ Ω) (hu : ∀ p ∈ U, p ∈ Ω)
    (hw : ∀ p ∈ Z.W, p ∈ Y ↔ p ∈ U) {p} (hp : p ∈ Z.C ∪ Z.H) :
    p ∈ free S Y ↔ p ∈ free S U :=
  and_congr_right fun _ => ⟨fun h q hq hc =>
    h q ((hw _ (he.neighbor hp (hu _ hq) hc)).mpr hq) hc,fun h q hq hc =>
    h q ((hw _ (he.neighbor hp (hy _ hq) hc)).mp hq) hc⟩

theorem compare_on (he : Z.Encloses Ω) (hy : ∀ p ∈ Y, p ∈ Ω) (hu : ∀ p ∈ U, p ∈ Ω)
    (hw : ∀ p ∈ Z.W, p ∈ Y ↔ p ∈ U) :
    (Z.hit Y ↔ Z.hit U) ∧ Z.v Y = Z.v U ∧ (Z.threat Y ↔ Z.threat U) := by
  have hv : Z.V Y = Z.V U := Set.ext fun _ => and_congr_right fun hp =>
    Z.free_on he hy hu hw (.inl hp)
  have hd : Z.D Y = Z.D U := Set.ext fun _ => and_congr_right fun hp =>
    Z.free_on he hy hu hw (.inr hp)
  exact ⟨Z.hit_local hw,by rw [v,v,hv],by simp only [threat,Z.J_congr hv hd]⟩

theorem local_tests (he : Z.Encloses Ω) :
    LocalOn Ω Z.W (event Z.I) ∧ LocalOn Ω Z.W (event Z.G) ∧
    LocalOn Ω Z.W (event Z.L) ∧ LocalOn Ω Z.W (event Z.A) := by
  have h {U Y} (hy : ∀ p ∈ Y, p ∈ Ω) (hu : ∀ p ∈ U, p ∈ Ω)
      (hw : ∀ p ∈ Z.W, p ∈ Y ↔ p ∈ U) :
      event Z.I Y = event Z.I U ∧ event Z.G Y = event Z.G U ∧
      event Z.L Y = event Z.L U ∧ event Z.A Y = event Z.A U := by
    obtain ⟨hi,hv,ht⟩ := Z.compare_on he hy hu hw
    have eq (B : Set State) (h : Y ∈ B ↔ U ∈ B) : event B Y = event B U :=
      if_congr h rfl rfl
    exact ⟨eq _ hi,eq _ (by simp [G,hv,ht]),eq _ (by simp [L,hi,hv]),
      eq _ (by simp [A,hv,ht])⟩
  exact ⟨fun _ _ hy hu hw => (h hy hu hw).1,fun _ _ hy hu hw => (h hy hu hw).2.1,
    fun _ _ hy hu hw => (h hy hu hw).2.2.1, fun _ _ hy hu hw => (h hy hu hw).2.2.2⟩

theorem local_combined (he : Z.Encloses Ω) :
    LocalOn Ω Z.W Z.sure ∧ LocalOn Ω Z.W Z.fixed := by
  obtain ⟨hi,hg,hl,_⟩ := Z.local_tests he
  exact ⟨fun _ _ hy hu hw => congrArg₂ (· + ·) (hi _ _ hy hu hw) (hg _ _ hy hu hw),
    fun _ _ hy hu hw => congrArg₂ (· + ·) (hi _ _ hy hu hw) (hl _ _ hy hu hw)⟩

theorem Q_sure (U : Scene) (l : Cells) :
    Qf U l Z.sure = Qf U l (event Z.I) + Qf U l (event Z.G) :=
  value_add _ _ (event_unit Z.I_meas).regular (event_unit Z.G_meas).regular

theorem Q_fixed (U : Scene) (l : Cells) :
    Qf U l Z.fixed = Qf U l (event Z.I) + Qf U l (event Z.L) :=
  value_add _ _ (event_unit Z.I_meas).regular (event_unit Z.L_meas).regular

theorem Q_total (U : Scene) (l : Cells) :
    Qf U l (event Z.I) + Qf U l (event Z.G) +
      Qf U l (event Z.L) + Qf U l (event Z.A) = Midpoint.Z U.window l := by
  have hi := (event_unit Z.I_meas).regular
  have hg := (event_unit Z.G_meas).regular
  have hl := (event_unit Z.L_meas).regular
  have ha := (event_unit Z.A_meas).regular
  rw [← Qf_one,show (fun _ : State => (1:ℝ)) = fun Y =>
    event Z.I Y + event Z.G Y + event Z.L Y + event Z.A Y from (funext Z.sum_one).symm,Qf,
    value_add _ _ ((hi.add hg).add hl) ha,value_add _ _ (hi.add hg) hl,
    value_add _ _ hi hg]

end Zone
end RsaFormal.ForceFront.Saturation
