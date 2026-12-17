import SoftShelteringPoissonRain.Saturation.Selection

/-! # Poisson restrictions on complementary regions are independent labelled rows -/

noncomputable section
open MeasureTheory Set SoftShelteringPoissonRain
open scoped ENNReal Classical
namespace RsaFormal.ForceFront.Saturation
open Local Midpoint Window Late

variable {D : Sky} (μ : Measure Atom) [IsFiniteMeasure μ]

def split (D : Sky) (x : Rain) := (keep D x,keep Dᶜ x)

theorem split_meas (hd : MeasurableSet D) : Measurable (split D) :=
  (keep_meas hd).prodMk (keep_meas hd.compl)

theorem split_indicator (D : Sky) (f : Rain × Rain → ℝ≥0∞) (a : Rain) :
    (∑ s : Finset (Fin a.1), (({x | inside D x} ×ˢ {x | inside Dᶜ x}) : Set (Rain × Rain)).indicator
      f (subrow s a.2,subrow sᶜ a.2)) = f (split D a) := by
  have he (s : Finset (Fin a.1)) :
      (subrow s a.2,subrow sᶜ a.2) ∈ ({x | inside D x} ×ˢ {x | inside Dᶜ x} : Set (Rain × Rain))
        ↔ s = slots D a := by
    change inside D (subrow s a.2) ∧ inside Dᶜ (subrow sᶜ a.2) ↔ _
    rw [inside,inside,subrow_all _ _ (· ∈ D),subrow_all _ _ (· ∈ Dᶜ)]
    simp only [slots,Finset.ext_iff,Finset.mem_compl,mem_compl_iff,Finset.mem_filter,
      Finset.mem_univ,true_and]
    grind
  rw [Finset.sum_eq_single_of_mem (slots D a) (Finset.mem_univ _),
    indicator_of_mem ((he _).mpr rfl),split,keep,keep,slots_compl]
  exact fun s _ h => indicator_of_notMem (mt (he _).mp h) _

theorem split_tables (hd : MeasurableSet D) :
    (tables μ).map (split D) = (tables (μ.restrict D)).prod (tables (μ.restrict Dᶜ)) := by
  let A := {x | inside D x} ×ˢ {x | inside Dᶜ x}
  have ha : MeasurableSet A := (inside_meas _ hd).prod (inside_meas _ hd.compl)
  apply Measure.ext_of_lintegral
  intro f hf
  have hs := tables_split μ (hf.indicator ha)
  rw [lintegral_map hf (split_meas hd),tables_cut μ hd,tables_cut μ hd.compl,
    Measure.prod_restrict,← lintegral_indicator ha,lintegral_prod _ (hf.indicator ha).aemeasurable,
    ← hs]
  exact lintegral_congr fun a => (split_indicator D f a).symm

/-- The conditional input law used at a deterministic time cut follows
from the factorial table identity, including windows of zero intensity. -/
theorem split_law (hd : MeasurableSet D) :
    MeasurePreserving (split D) (process μ)
      ((process (μ.restrict D)).prod (process (μ.restrict Dᶜ))) := by
  refine ⟨split_meas hd,?_⟩
  rw [process_eq,process_eq,process_eq,Measure.map_smul _ (split_meas hd).aemeasurable,
    split_tables μ hd,Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,
    measureReal_restrict_apply_univ,measureReal_restrict_apply_univ,← neg_add,
    measureReal_add_measureReal_compl hd]

theorem keep_law (hd : MeasurableSet D) :
    MeasurePreserving (keep D) (process μ) (process (μ.restrict D)) :=
  measurePreserving_fst.comp (split_law μ hd)

end RsaFormal.ForceFront.Saturation
