import Papers.TrimmedKeyl487.OUTimeDiff
import Papers.TrimmedKeyl487.SteinEntropy

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace TrimmedKeyl487
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {h : E → ℝ} {B c D s t : ℝ}

def ouEntropyRate (h : E → ℝ) (t : ℝ) (x : E) :=
  entropySlope (timeOU t h) x * timeSlope h t x

theorem timeOUPositive (hh : PositiveC1 h B c D) (t : ℝ) (x : E) :
    0 < timeOU t h x := hh.pos.trans_le (timeOUFloor hh.bounded hh.floor t x)

theorem ouEntropyRateMeas (hh : PositiveC1 h B c D) (t : ℝ) :
    Measurable (ouEntropyRate h t) :=
  (measurable_const.add (timeOUBounded hh.bounded t).meas.log).mul (timeSlopeMeas hh t)

theorem ouEntropyRateBound (hh : PositiveC1 h B c D) (hs : s ∈ ouWindow t) (x : E) :
    ‖ouEntropyRate h s x‖ ≤ slopeBound B c * slopeMajorant E t D x := by
  have hb := (entropySteinTest (evolvedPositiveC1 hh hs.1)).bound x
  rw [ouEntropyRate,norm_mul]
  exact mul_le_mul hb (timeSlopeBound hh hs x) (norm_nonneg _) ((norm_nonneg _).trans hb)

theorem ouEntropyRateDiff (hh : PositiveC1 h B c D) (ht : 0 < t) (x : E) :
    HasDerivAt (fun s => entropyIntegrand (timeOU s h x)) (ouEntropyRate h t x) t := by
  have hd := (Real.hasDerivAt_mul_log (timeOUPositive hh t x).ne').comp t (ouTimeDiff hh ht x).2
  rw [add_comm (Real.log _) 1] at hd
  exact hd

theorem ouEntropyTimeDiff (hh : PositiveC1 h B c D) (ht : 0 < t) :
    Integrable (ouEntropyRate h t) (stdGaussian E) ∧
      HasDerivAt (fun s => weightEntropy (stdGaussian E) (timeOU s h))
        (∫ x, ouEntropyRate h t x ∂stdGaussian E) t := by
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s x => entropyIntegrand (timeOU s h x)) (F' := ouEntropyRate h)
    (bound := fun x => slopeBound B c * slopeMajorant E t D x)
    (ouWindowMem ht) (Eventually.of_forall fun s =>
      (weightEntropyIntegrable (timeOUBounded hh.bounded s) (stdGaussian E)).aestronglyMeasurable)
    (weightEntropyIntegrable (timeOUBounded hh.bounded t) _)
    (ouEntropyRateMeas hh t).aestronglyMeasurable
    (Eventually.of_forall fun x _ hs => ouEntropyRateBound hh hs x)
    ((slopeMajorantIntegrable E t D).const_mul _)
    (Eventually.of_forall fun x _ hs => ouEntropyRateDiff hh hs.1 x)

end
end TrimmedKeyl487
