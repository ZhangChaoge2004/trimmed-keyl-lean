import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.Polish.Basic

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace TrimmedKeyl487
noncomputable section

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] (b : ℕ)
    (K : Kernel X Y) [IsMarkovKernel K]

theorem productKernelMeas :
    Measurable (fun x : Fin b → X => Measure.pi (fun i => K (x i))) := by
  apply Measure.measurable_of_measurable_coe
  intro S hs
  refine MeasurableSpace.induction_on_inter
    (C := fun S _ => Measurable (fun x : Fin b → X => Measure.pi (fun i => K (x i)) S))
    generateFrom_pi.symm (IsPiSystem.pi fun _ => MeasurableSpace.isPiSystem_measurableSet)
    ?_ ?_ ?_ ?_ S hs
  · simp
  · rintro _ ⟨s,hs,rfl⟩
    rw [mem_univ_pi] at hs
    simp only [Measure.pi_pi]
    exact Finset.measurable_prod _ fun i _ =>
      (K.measurable_coe (hs i)).comp (measurable_pi_apply i)
  · intro S hs ih
    simp only [prob_compl_eq_one_sub hs]
    exact measurable_const.sub ih
  · intro f hd hf ih
    simp only [measure_iUnion hd hf]
    exact Measurable.tsum ih

def productKernel : Kernel (Fin b → X) (Fin b → Y) :=
  ⟨fun x => Measure.pi (fun i => K (x i)),productKernelMeas b K⟩

theorem productMarkov : IsMarkovKernel (productKernel b K) :=
  ⟨fun x => inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun i => K (x i))))⟩

attribute [instance] productMarkov

end
end TrimmedKeyl487
