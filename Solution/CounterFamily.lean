import Spike.Graph
import Solution.Rectangle
import Solution.Formula

namespace Spike.Family

/- A linear change of scale preserves all exclusions in the small rectangle.
   For t = 0 the certificate is Rectangle.ordinary. -/
private def linear (t : Nat) (i j w : Int) :=
  291*i + 420*j - 2780*w + ↑t * (20*(9*i + 13*j - 86*w))

private theorem avoid (t d : Nat) (i j w : Int) (hi : -10 < i) (hi' : i < 10)
    (hj : -7 < j) (hj' : j < 7)
    (hd : Ban (20*t+31) (100*t+161) d) (he : linear t i j w = d) : False := by
  let z := 291*i+420*j-2780*w
  let c := 9*i+13*j-86*w
  have h0 : z ≤ 0 ∨ (31 ≤ z ∧ z ≤ 129) ∨ (161 ≤ z ∧ z ≤ 289) ∨ 291 ≤ z := by
    have h := (Rectangle.ordinary i j hi hi' hj hj').2
    change ¬ Ban 31 161 ((291*i+420*j)%2780).toNat at h
    rw [show 291*i+420*j = z + 2780*w by unfold z; omega,
      Int.add_mul_emod_self_left] at h
    by_cases hz : 0 < z ∧ z < 291
    · rw [Int.emod_eq_of_lt (by omega : 0 ≤ z) (by omega : z < 2780)] at h
      unfold Ban at h
      omega
    omega
  have hc : -174 ≤ 86*z-2780*c ∧ 86*z-2780*c ≤ 174 := by
    unfold z c
    omega
  change z + (t : Int)*(20*c) = d at he
  have ht : 0 ≤ (t : Int) := by omega
  unfold Ban at hd
  rcases h0 with h|h|h|h
  · have h₁ := Int.mul_le_mul_of_nonneg_left (show 20*c ≤ 0 by omega) ht
    omega
  · have h₁ := Int.mul_le_mul_of_nonneg_left (show 20 ≤ 20*c by omega) ht
    have h₂ := Int.mul_le_mul_of_nonneg_left (show 20*c ≤ 80 by omega) ht
    omega
  · have h₁ := Int.mul_le_mul_of_nonneg_left (show 100 ≤ 20*c by omega) ht
    have h₂ := Int.mul_le_mul_of_nonneg_left (show 20*c ≤ 180 by omega) ht
    omega
  · have h₁ := Int.mul_le_mul_of_nonneg_left (show 180 ≤ 20*c by omega) ht
    omega

private def col (x : Int) := 11*x % 20
private def ht (t : Nat) : Int := 139+86*(t : Int)
private def offset (t : Nat) (x : Int) := (x-291*col x)/20 - 9*(t : Int)*col x
private def row (t : Nat) (x : Int) := (-86*offset t x)%ht t

private theorem coord (t : Nat) (x : Int) :
    ∃ w : Int, linear t (col x) (row t x) w = x := by
  let s := offset t x
  let u := (-86*s)/ht t
  have hs : x = 291*col x + 20*s + 180*(t : Int)*col x := by
    have he : x-291*col x = 20*(291*(11*x/20)-160*x) := by unfold col; omega
    have hz : 20*((x-291*col x)/20) = x-291*col x := by omega
    unfold s offset
    grind
  have hj : row t x = -86*s-ht t*u := by
    unfold row u s
    exact Int.emod_def _ _
  refine ⟨-13*s-(13*(t : Int)+21)*u, ?_⟩
  unfold linear
  rw [hj]
  unfold ht
  grind

private theorem ranges (t : Nat) (x : Int) :
    0 ≤ col x ∧ col x < 20 ∧ 0 ≤ row t x ∧ row t x < 139 + 86*(t : Int) := by
  have hp : 0 < ht t := by unfold ht; omega
  have h₁ := Int.emod_nonneg (-86*offset t x) (show ht t ≠ 0 by omega)
  have h₂ := Int.emod_lt_of_pos (-86*offset t x) hp
  unfold col row
  unfold ht at *
  omega

/-- An infinite family of rectangular colorings on the entire integer line. -/
theorem upper (t : Nat) :
    SquareCan (10*t+15) (90*t+145) (2*((86*t+145)/7)) := by
  apply (square_can_iff (by omega) (by omega)).mpr
  rw [show 2*(10*t+15)+1 = 20*t+31 by omega,
      show 90*t+145+(10*t+15)+1 = 100*t+161 by omega]
  refine ⟨fun x => (2*(row t x/7)+col x/10).toNat, ?_, ?_⟩
  · intro x
    have := ranges t x
    change (2*(row t x/7)+col x/10).toNat < _
    omega
  intro x d hd he
  let y := x+d
  have hbox : -10 < col y-col x ∧ col y-col x < 10 ∧
      -7 < row t y-row t x ∧ row t y-row t x < 7 := by
    have := ranges t x
    have hy := ranges t y
    change (2*(row t x/7)+col x/10).toNat = (2*(row t y/7)+col y/10).toNat at he
    omega
  obtain ⟨a,ha⟩ := coord t x
  obtain ⟨b,hb⟩ := coord t y
  refine avoid t d _ _ (b-a) hbox.1 hbox.2.1 hbox.2.2.1 hbox.2.2.2 hd ?_
  unfold linear at *
  have : y = x+d := rfl
  grind

/-- The palette bound is strictly smaller than 25t + 41 for t = 0 or t ≥ 2. -/
theorem strict_bound (t : Nat) (ht : t ≠ 1) :
    2*((86*t+145)/7) < 25*t+41 := by omega

/-- All members of the family are in the exceptional residue, with quotient four. -/
theorem parameters (t : Nat) :
    (100*t+161)/(20*t+33) = 4 ∧ (100*t+161)%(20*t+33) = 20*t+29 := by
  have h : (100*t+161)/(20*t+33) = 4 :=
    Nat.div_eq_of_lt_le (by omega) (by omega)
  have := Nat.mod_add_div (100*t+161) (20*t+33)
  rw [h] at this
  omega

/-- The candidate value on the family. -/
theorem candidate (t : Nat) : value (20*t+31) (100*t+161) = 25*t+41 := by
  obtain ⟨hq,hr⟩ := parameters t
  have he : ratio (20*t+31) (100*t+161) = (100*t+161,4) := by
    unfold ratio
    dsimp only
    rw [show 20*t+31+2 = 20*t+33 by omega, hr, hq]
    repeat' first | split | omega | rfl
  unfold value
  rw [he]
  dsimp only
  omega

/-- The proposed four-branch value can exceed the true minimum by an
    arbitrarily large additive amount. -/
theorem unbounded_gap (b : Nat) :
    ∃ m a k : Nat, 2 ≤ m ∧ m < a ∧ SquareCan m a k ∧ k+b < value (2*m+1) (a+m+1) := by
  let t := 7*b + 7
  refine ⟨10*t+15,90*t+145,2*((86*t+145)/7),by omega,by omega,upper t,?_⟩
  rw [show 2*(10*t+15)+1 = 20*t+31 by omega,
    show 90*t+145+(10*t+15)+1 = 100*t+161 by omega, candidate]
  unfold t
  omega

end Spike.Family
