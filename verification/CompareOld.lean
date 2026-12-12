import Spike
import Solution.Table
namespace Spike
theorem same_old_branches (m a : Nat) :
    legacyNone m a = true ↔ answer m a = none := by
  unfold legacyNone answer Good
  dsimp only
  repeat' first | split | simp
#print axioms same_old_branches
end Spike
