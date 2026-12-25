import Papers.TrimmedKeyl487.ZeroBoxModel

open QIT Matrix
open scoped ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {d k n : ℕ} (h : Fin k → Fin (d+1))

theorem zeroBoxDensity (hz : ∑ i, (h i).val = 0) (U : FlagUnitary d) :
    keylDensity h U = 1 := by
  rw [keylDensity,zeroBoxModel h hz,Nat.cast_one,one_smul,zeroBoxProjector h hz]

theorem zeroBoxTrim (K : ℕ) (hz : ∑ i, (shortCols h K i).val = 0) (U : FlagUnitary d) :
    trimEffect h K U = 1 := by
  rw [trimEffect,zeroBoxDensity _ hz,cutEffectOne]

theorem zeroBoxFull (a : Diagram d n)
    (hz : ∑ i, (shortCols (heights a) (cutoff d n) i).val = 0) (U : FlagUnitary d) :
    fullEffect a U = schurProjector a := by
  rw [fullEffect,zeroBoxTrim _ _ hz,sectorLiftOne]

end
end TrimmedKeyl487
