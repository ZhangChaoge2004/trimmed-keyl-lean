import Papers.TrimmedKeyl487.RSKStandardize

namespace TrimmedKeyl487
open List
variable {α : Type} [LinearOrder α]

theorem rskStandardTable (w : List α) :
    (rskWord (rskTable (rskStandardize w))).Pairwise rskEarlier ∧
    rskForget (rskTable (rskStandardize w)) = rskTable w := by
  have he := rskTimeInduction ((rskStampTime w).imp (S:=rskEarlier) (fun h _ => h))
  rw [rskStampLetters] at he
  exact he

theorem rskStandardShape (w : List α) :
    (rskTable (rskStandardize w)).map List.length = (rskTable w).map List.length := by
  have he := congrArg (List.map List.length) (rskStandardTable w).2
  simpa only [rskForget,map_map,Function.comp_def,length_map] using he

end TrimmedKeyl487
