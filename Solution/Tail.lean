import Solution.Formula

namespace Spike

private theorem late_div {L n : Nat} (hL : 5 ≤ L)
    (h : (L-2)*(L+2)-4 < n) :
    L-2 ≤ n/(L+2) ∨ (L-3 = n/(L+2) ∧ L-1 ≤ n%(L+2)) := by
  have e : (L-2)*(L+2) = (L-3)*(L+2) + (L+2) := by
    rw [show L-2 = L-3+1 by omega, Nat.succ_mul]
  have lo : L-3 ≤ n/(L+2) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  by_cases hi : L-2 ≤ n/(L+2)
  · exact .inl hi
  have hq : L-3 = n/(L+2) := by omega
  have := Nat.mod_add_div n (L+2)
  rw [← hq, Nat.mul_comm (L+2)] at this
  exact .inr ⟨hq,by omega⟩

private theorem late_value {L n : Nat} (hL : 5 ≤ L)
    (h : (L-2)*(L+2)-4 < n) :
    value L n = if n%(L+2)=0 ∨ n%(L+2)=L+1 then L+2 else L+3 := by
  have hq := late_div hL h
  have hr := Nat.mod_lt n (show 0 < L+2 by omega)
  have he := Nat.mod_add_div n (L+2)
  unfold value ratio
  dsimp only
  split
  · simp
  split
  · dsimp only
    have hd : (2*n-L-1)/(2*(n/(L+2))) = L+2 := by
      apply Nat.div_eq_of_lt_le
      · rw [Nat.mul_left_comm]
        omega
      · rw [Nat.succ_mul (L+2), Nat.mul_left_comm]
        omega
    omega
  split
  · dsimp only
    have hd : (3*n-2*L-1-1)/(3*(n/(L+2))) = L+2 := by
      apply Nat.div_eq_of_lt_le
      · rw [Nat.mul_left_comm]
        omega
      · rw [Nat.succ_mul (L+2), Nat.mul_left_comm]
        omega
    omega
  dsimp only
  have hd : (n-1)/(n/(L+2)) = L+2 := by
    apply Nat.div_eq_of_lt_le
    · omega
    · rw [Nat.succ_mul]
      omega
  omega

/-- Strictly past the last candidate for a second extra color,
    only the two minimum residues and the one-extra-color case remain. -/
theorem square_late {m a : Nat} (hm : 2 ≤ m) (ha : m < a)
    (h : (2*m-1)*(2*m+3)-4 < a+m+1) :
    SquareExact m a
      (if (a+m+1)%(2*m+3)=0 ∨ (a+m+1)%(2*m+3)=2*m+2 then 2*m+3 else 2*m+4) := by
  have ht : (2*m+1-2)*(2*m+1+2)-4 < a+m+1 := by
    rw [show 2*m+1-2 = 2*m-1 by omega]
    exact h
  have hq := late_div (L := 2*m+1) (by omega) ht
  have hs := square_except hm ha (by
    rw [show 2*m+1+2 = 2*m+3 by omega] at hq
    omega)
  rw [late_value (by omega) ht] at hs
  exact hs

/-- At the endpoint the proposed bound gives two extra colors.
    This is only an upper bound. -/
theorem square_endpoint_upper {m a : Nat} (hm : 2 ≤ m) (ha : m < a)
    (h : (2*m-1)*(2*m+3)-4 = a+m+1) : SquareCan m a (2*m+5) := by
  let L := 2*m+1
  let n := a+m+1
  have hL : 5 ≤ L := by unfold L; omega
  have he : n = (L-3)*(L+2) + (L-2) := by
    have hf : (L-2)*(L+2) = (L-3)*(L+2)+(L+2) := by
      rw [show L-2 = L-3+1 by omega, Nat.succ_mul]
    rw [show 2*m-1 = L-2 by unfold L; omega, show 2*m+3=L+2 by unfold L; omega] at h
    unfold n
    omega
  have hq : n/(L+2) = L-3 := by
    apply Nat.div_eq_of_lt_le
    · omega
    · rw [Nat.succ_mul]
      omega
  have hr := Nat.mod_add_div n (L+2)
  rw [hq, Nat.mul_comm (L+2)] at hr
  have hb : ratio L n = (n,L-3) := by
    unfold ratio
    dsimp only
    rw [hq]
    repeat' first | split | omega | rfl
  have hd : (n-1)/(L-3) = L+3 := by
    apply Nat.div_eq_of_lt_le
    · rw [Nat.succ_mul, Nat.mul_comm (L+2)]
      omega
    · rw [Nat.succ_mul, Nat.succ_mul, Nat.mul_comm (L+2)]
      omega
  have hs : SquareCan m a (value L n) := square_upper hm ha
  unfold value at hs
  rw [hb] at hs
  dsimp only at hs
  rw [hd] at hs
  exact hs

end Spike
