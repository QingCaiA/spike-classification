import Spike.Double
import Spike.Windows
import Solution.Formula
import Solution.Rectangle

namespace Spike

/-- The proposed ordinary value is exact through quotient two,
    including the residue L-2. -/
theorem early {m a : Nat} (hm : 2 ≤ m) (ha : m < a)
    (hq : (a+m+1)/(2*m+3) ≤ 2) :
    SquareExact m a (value (2*m+1) (a+m+1)) := by
  apply square_finish hm ha
  intro hr _ k hc
  rw [square_can_iff hm ha] at hc
  have he := Nat.mod_add_div (a+m+1) (2*m+3)
  rw [hr] at he
  have h0 := Nat.zero_le ((a+m+1)/(2*m+3))
  rcases (show (a+m+1)/(2*m+3) = 0 ∨ (a+m+1)/(2*m+3) = 1 ∨
    (a+m+1)/(2*m+3) = 2 by omega) with h|h|h
  · rw [h, Nat.mul_zero] at he
    omega
  · rw [h, Nat.mul_one] at he ⊢
    have hw := multi_lower (by omega) (by omega) (one_iff.mp hc)
    have hd : (a+m+1-1)/(2*m+1) = 1 := by
      apply Nat.div_eq_of_lt_le
      · rw [Nat.one_mul]; omega
      · rw [show 1+1=2 by rfl]; omega
    rw [hd, Nat.mul_one, Nat.mul_one] at hw
    exact hw
  · rw [h] at he ⊢
    have hn : a+m+1 = 3*(2*m+1)+2 := by omega
    rw [hn] at hc ⊢
    exact double_lower (by omega) hc

/- Multiplication by 985 is inverse to 501 modulo 2306.
   Splitting the residue in base 165 uses 165*501 ≡ -351. -/
private def index3 (x : Int) := (985*x)%2306
private def col3 (x : Int) := index3 x / 165
private def row3 (x : Int) := index3 x % 165

private theorem lift3 (x : Int) :
    ∃ t : Int, -351*col3 x + 501*row3 x = x + 2306*t := by
  refine ⟨214*x - 501*(985*x/2306) - 36*col3 x, ?_⟩
  unfold col3 row3 index3
  omega

private theorem range3 (x : Int) :
    0 ≤ col3 x ∧ col3 x < 14 ∧ 0 ≤ row3 x ∧ row3 x < 165 := by
  unfold col3 row3 index3
  omega

/-- A quotient-three example improving the proposed 67 colors to at most 66. -/
theorem first_upper : SquareCan 24 175 66 := by
  apply (square_can_iff (by decide) (by decide)).mpr
  change Can 49 200 66
  refine ⟨fun x => (2*(row3 x/5)+col3 x/7).toNat, ?_, ?_⟩
  · intro x
    have := range3 x
    change (2*(row3 x/5)+col3 x/7).toNat < 66
    omega
  intro x d hd eq
  let y := x+d
  let i := col3 x-col3 y
  let j := row3 y-row3 x
  have hbox : -7 < i ∧ i < 7 ∧ -5 < j ∧ j < 5 := by
    have := range3 x
    have hy := range3 y
    change (2*(row3 x/5)+col3 x/7).toNat = (2*(row3 y/5)+col3 y/7).toNat at eq
    unfold i j
    omega
  obtain ⟨a,ha⟩ := lift3 x
  obtain ⟨b,hb⟩ := lift3 y
  have e : 351*i + 501*j = d + 2306*(b-a) := by
    unfold i j
    unfold y at *
    omega
  have h := (Rectangle.firstBox i j hbox.1 hbox.2.1 hbox.2.2.1 hbox.2.2.2).2
  change ¬ Ban 49 200 ((351*i+501*j)%2306).toNat at h
  rw [e, Int.add_mul_emod_self_left] at h
  have hs : ((d : Int) % 2306).toNat = d := by unfold Ban at hd; omega
  exact h (hs.symm ▸ hd)

/-- The first quotient at which a proper coloring can improve the formula. -/
theorem first_quotient :
    (∀ m a k : Nat, 2 ≤ m → m < a → SquareCan m a k →
      k < value (2*m+1) (a+m+1) → 3 ≤ (a+m+1)/(2*m+3)) ∧
    (175+24+1)/(2*24+3) = 3 ∧ value (2*24+1) (175+24+1) = 67 ∧
      SquareCan 24 175 66 := by
  refine ⟨?_,by decide,by decide,first_upper⟩
  intro m a k hm ha hc hk
  by_cases hq : (a+m+1)/(2*m+3) ≤ 2
  · exact False.elim (Nat.not_lt_of_ge ((early hm ha hq).2 k hc) hk)
  omega

end Spike
