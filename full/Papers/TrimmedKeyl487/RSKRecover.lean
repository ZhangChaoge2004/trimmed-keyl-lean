import Papers.TrimmedKeyl487.RSKRecording

open QIT QIT.TensorPower
namespace TrimmedKeyl487
open List
variable {d n : ℕ}

theorem rskRecover : ∀ (n : ℕ) (w v : Fin n → Fin d),
    rskTable (ofFn w) = rskTable (ofFn v) →
    rskRecord n w = rskRecord n v → w = v
  | 0, w, v, _, _ => funext fun i => Fin.elim0 i
  | n+1, w, v, he, hr => by
    change (rskNewRow w,rskRecord n (rskPrior w)) =
      (rskNewRow v,rskRecord n (rskPrior v)) at hr
    obtain ⟨hd,hp⟩ := Prod.mk.inj hr
    rw [rskLastInsert w,rskLastInsert v] at he
    obtain ⟨hl,ht⟩ := rskInsertRestore (rskTableColumns _) (rskTableColumns _)
      (rskTableOrder _) (rskTableOrder _) (congrArg Fin.val hd) he
    have hu := rskRecover n (rskPrior w) (rskPrior v) ht hp
    apply List.ofFn_injective
    rw [ofFn_succ_last,ofFn_succ_last (f := v),hl]
    exact congrArg (fun q => ofFn q ++ [v (Fin.last n)]) hu

end TrimmedKeyl487
