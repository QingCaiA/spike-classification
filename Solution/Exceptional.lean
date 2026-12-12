import Std

namespace Spike

/-- Half the surplus from each neighbouring long window covers the
short window's deficit. A and B indicate long neighbours, X and Y
are their excess spans, and n is the scale factor (2 or 3). -/
theorem exception_charge {L d s b c e A B X Y P n : Nat}
    (hL : 5 ≤ L) (hd : d = 1 ∨ d = 2) (hD : d+s ≤ A+B+c+e+2*b)
    (hb : L*b ≤ s) (ha : A ≤ 1) (ha' : B ≤ 1)
    (hX : L*c ≤ X) (hY : L*e ≤ Y)
    (hx : s=0 → A ≤ X) (hy : s=0 → B ≤ Y)
    (hp : (d=2 ∧ P=L ∧ n=2) ∨ (d=1 ∧ P=2*L+1 ∧ n=3)) :
    2*(n*(L+1+s)) ≤ 2*P + (A+B)*P + n*(X+Y) := by
  have hb' : 5*b ≤ s := Nat.le_trans (Nat.mul_le_mul_right b hL) hb
  have hz : L*(c+e) ≤ X+Y := by
    rw [Nat.mul_add]
    exact Nat.add_le_add hX hY
  have hz' : 5*(c+e) ≤ X+Y := Nat.le_trans (Nat.mul_le_mul_right _ hL) hz
  have hpay (r : Nat) (hr : r ≤ c+e) : L*r + 5*(c+e-r) ≤ X+Y := by
    refine Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right (c+e-r) hL) _) ?_
    rw [← Nat.mul_add, Nat.add_sub_of_le hr]
    exact hz
  have hcases : A+B = 0 ∨ A+B = 1 ∨ A+B = 2 := by omega
  rcases hp with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · rcases hcases with h | h | h
    · have h2 := hpay 2 (by omega)
      rw [h, Nat.zero_mul]
      omega
    · have h1 := hpay 1 (by omega)
      rw [h, Nat.one_mul]
      omega
    · rw [h]
      by_cases hs : s = 0
      · have := hx hs
        have := hy hs
        omega
      · omega
  · rcases hcases with h | h | h
    · have h1 := hpay 1 (by omega)
      rw [h, Nat.zero_mul]
      omega
    · rw [h, Nat.one_mul]
      by_cases hs : s = 0
      · have := hx hs
        have := hy hs
        omega
      · omega
    · rw [h]
      by_cases hzero : b = 0 <;> omega

end Spike
