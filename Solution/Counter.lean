import Spike.Graph
import Solution.Rectangle

namespace Spike

/- The two coordinates recover the input modulo 2780. The first uses
   11 * 291 ≡ 1 (mod 20), the second 53 * 21 ≡ 1 (mod 139). -/
private def col (x : Int) := (11*x) % 20

private def row (x : Int) := (53*((x-291*col x)/20)) % 139

private theorem lift_point (x : Int) :
    ∃ t : Int, 291*col x + 420*row x = x + 2780*t := by
  let z := (x-291*col x)/20
  have hz : x = 291*col x + 20*z := by
    have he : x-291*col x = 20*(291*(11*x/20)-160*x) := by
      unfold col
      omega
    unfold z
    omega
  refine ⟨8*z - 21*(53*z/139), ?_⟩
  change 291*col x + 420*((53*z)%139) = _
  omega

private theorem ranges (x : Int) :
    0 ≤ col x ∧ col x < 20 ∧ 0 ≤ row x ∧ row x < 139 := by
  unfold col row
  omega

/-- A coloring with forty colors of the square on steps 1 through 15 and 145.
    Each color uses a subrectangle of at most ten by seven coordinate pairs. -/
theorem counter : SquareCan 15 145 40 := by
  apply (square_can_iff (by decide) (by decide)).mpr
  change Can 31 161 40
  refine ⟨fun x => (20*(col x/10)+row x/7).toNat, ?_, ?_⟩
  · intro x
    have := ranges x
    change (20*(col x/10)+row x/7).toNat < 40
    omega
  intro x d hd he
  let y := x+d
  let i := col y-col x
  let j := row y-row x
  have hbox : -10 < i ∧ i < 10 ∧ -7 < j ∧ j < 7 := by
    have := ranges x
    have hy := ranges y
    unfold i j
    change (20*(col x/10)+row x/7).toNat = (20*(col y/10)+row y/7).toNat at he
    omega
  obtain ⟨a,ha⟩ := lift_point x
  obtain ⟨b,hb⟩ := lift_point y
  have e : 291*i + 420*j = d + 2780*(b-a) := by
    unfold i j
    unfold y at *
    omega
  have h := (Rectangle.ordinary i j hbox.1 hbox.2.1 hbox.2.2.1 hbox.2.2.2).2
  change ¬ Ban 31 161 ((291*i+420*j)%2780).toNat at h
  rw [e, Int.add_mul_emod_self_left] at h
  have hs : ((d : Int) % 2780).toNat = d := by
    unfold Ban at hd
    omega
  exact h (hs.symm ▸ hd)

end Spike
