import Solution.Cover
import Solution.Finite
import Solution.Tail
import Solution.Results
import Solution.Border

namespace Spike

/-- Direct arithmetic where the bounds agree, on the small-parameter
    range, and on two certified counterexample branches. -/
def answer (m a : Nat) : Nat :=
  let s := (m-15)/70
  if m = 70*s+15 ∧ a = 630*s+145 then 172*s+40
  else if m = 24 ∧ a = 175 then 66
  else if m ≤ 5 ∨ (a+m+1)/(2*m+3) ≤ 2 ∨ meets m a then value (2*m+1) (a+m+1)
  else
    let n := a+m+1
    let q := n/(2*m+3)
    let P := Rectangle.boxPeriod (2*m+1) n q
    let B := Rectangle.boxCount q
    let k := 2*((P-1)/(2*B)+1+1)
    if n+2 = q*(2*m+3)+(2*m+1) ∧ k < value (2*m+1) n then
      if (k-1)*(4*q) < 4*n-(2*m+1) then k else tighten m a k
    else classify m a

/-- A total algorithm. The residual branch can be prohibitively large. -/
theorem answer_exact {m a : Nat} (hm : 2 ≤ m) (ha : m < a) :
    SquareExact m a (answer m a) := by
  unfold answer
  dsimp only
  split
  next e =>
    have h := (progression ((m-15)/70)).1
    rwa [← e.1, ← e.2] at h
  split
  next e =>
    rw [e.1,e.2]
    exact exact_24.1
  split
  next e =>
    rcases e with h|h|h
    · exact small hm h ha
    · exact early hm ha h
    · exact rounded hm ha h
  next bound =>
    let n := a+m+1
    let q := n/(2*m+3)
    have hq : 2 ≤ q := by unfold q n; omega
    split
    next ok =>
      have hu := Rectangle.cover_ceiling hm ha hq ok.1
      split
      next matchBound =>
        refine ⟨hu,fun j hj => ?_⟩
        have hb := square_border hm ha (by omega : 0 < q) ok.1
          ((fold_bridge hm ha).mpr (one_iff.mp ((square_can_iff hm ha).mp hj)))
        rw [Nat.mul_one] at hb
        apply Nat.le_of_not_gt
        intro hlt
        have le := Nat.mul_le_mul_right (4*q) (Nat.le_sub_one_of_lt hlt)
        unfold q n at *
        omega
      exact tighten_exact hm ha hu
    exact square_classify hm ha

end Spike
