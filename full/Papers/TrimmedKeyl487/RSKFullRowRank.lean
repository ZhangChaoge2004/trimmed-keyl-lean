import Papers.TrimmedKeyl487.RSKRowKernel

open QIT Matrix
open scoped Classical ComplexOrder
namespace TrimmedKeyl487
variable {d n : ℕ} {a : Diagram d n}

theorem rskRowGram (a : Diagram d n) :
    (rskSelectRows a * (rskSelectRows a)ᴴ).PosDef :=
  Matrix.PosDef.mul_conjTranspose_self _ (rskFullRowRank a)

theorem rskRowUnit (a : Diagram d n) :
    IsUnit (rskSelectRows a * (rskSelectRows a)ᴴ) :=
  (rskRowGram a).isUnit

end TrimmedKeyl487
