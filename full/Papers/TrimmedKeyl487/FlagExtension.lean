import Papers.TrimmedKeyl487.FlagRegular

open QIT Matrix
open scoped Topology Matrix.Norms.L2Operator Manifold
namespace TrimmedKeyl487
noncomputable section
variable {d : ℕ}

theorem flagExtension {g : FlagUnitary d → ℂ} (hg : flagRegular g) :
    ∃ f : CMatrix (Fin d) → ℂ, ContDiff ℝ 1 f ∧ ∀ U : FlagUnitary d, f U.val = g U := by
  let t := fun X : CMatrix (Fin d) => {z : ℂ | ∀ hx : X ∈ unitary (CMatrix (Fin d)),
    z = g ⟨X,hx⟩}
  have ht (X : CMatrix (Fin d)) : Convex ℝ (t X) := by
    intro a ha b hb u v _ _ huv hx
    rw [ha hx,hb hx,← add_smul,huv,one_smul]
  have he := exists_contMDiffMap_forall_mem_convex_of_local
    (n:=1) 𝓘(ℝ, CMatrix (Fin d)) ht
  have hl : ∀ X : CMatrix (Fin d), ∃ S ∈ 𝓝 X, ∃ f : CMatrix (Fin d) → ℂ,
      ContDiffOn ℝ 1 f S ∧ ∀ Y ∈ S, f Y ∈ t Y := by
    intro X
    by_cases hx : X ∈ unitary (CMatrix (Fin d))
    · obtain ⟨S,hs,f,hf,hg'⟩ := hg ⟨X,hx⟩
      exact ⟨S,hs,f,hf,fun Y hy hy' => hg' ⟨Y,hy'⟩ hy⟩
    · refine ⟨(unitary (CMatrix (Fin d)) : Set (CMatrix (Fin d)))ᶜ,
        isClosed_unitary.isOpen_compl.mem_nhds hx,fun _ => 0,contDiffOn_const,?_⟩
      exact fun Y hy hy' => (hy hy').elim
  obtain ⟨f,hf⟩ := he (by simpa [contMDiffOn_iff_contDiffOn] using hl)
  exact ⟨f,by simpa [contMDiff_iff_contDiff] using f.contMDiff,fun U => hf U.val U.property⟩

end
end TrimmedKeyl487
