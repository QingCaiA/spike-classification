import Solution.Obstruction

namespace Spike.Rectangle

/- K = L+2, R = n+1, A = 2R-K and B = 3R-2K. -/
private theorem extent {q R K A B P : Int} (hq : 2 ≤ q) (hk : 7 ≤ K)
    (hr : R = (q+1)*K-3) (ha : A = 2*R-K) (hb : B = 3*R-2*K)
    (hp : P = (3*q-1)*A-B-1) :
    0 < A ∧ 0 < B ∧ 2*R ≤ P ∧ (3*q-3)*A + (2*q-2)*B < 2*P := by
  have h := Int.mul_le_mul_of_nonneg_right hq (show 0 ≤ K by omega)
  have ha' : 0 < A := by grind
  have hb' : 0 < B := by grind
  have hh : 2*P = (3*q-3)*A + (2*q-2)*B + B + 1 := by grind
  have := Int.mul_le_mul_of_nonneg_right (show 5 ≤ 3*q-1 by omega) (show 0 ≤ A by omega)
  have hr' : R = q*K+K-3 := by grind
  omega

private theorem bounded {d a b : Int} (lo : -d ≤ a) (hi : a ≤ d)
    (hb : 0 ≤ b) : -(d*b) ≤ a*b ∧ a*b ≤ d*b := by
  have := Int.mul_le_mul_of_nonneg_right lo hb
  rw [Int.neg_mul] at this
  exact ⟨this,Int.mul_le_mul_of_nonneg_right hi hb⟩

private theorem small_quotient {q R K A B P i j : Int} (hq : 2 ≤ q) (hk : 7 ≤ K)
    (hr : R = (q+1)*K-3) (ha : A = 2*R-K) (hb : B = 3*R-2*K)
    (hp : P = (3*q-1)*A-B-1)
    (hi : -(3*q-2) < i) (hi' : i < 3*q-2)
    (hj : -(2*q-1) < j) (hj' : j < 2*q-1) :
    -2 ≤ (A*i+B*j)/P ∧ (A*i+B*j)/P ≤ 1 := by
  obtain ⟨ha',hb',hp',he⟩ := extent hq hk hr ha hb hp
  have hu := bounded (d := 3*q-3) (a := i) (by omega) (by omega)
    (show 0 ≤ A by omega)
  have hv := bounded (d := 2*q-2) (a := j) (by omega) (by omega)
    (show 0 ≤ B by omega)
  rw [Int.mul_comm A i,Int.mul_comm B j]
  have pos : 0 < P := by omega
  constructor
  · exact (Int.le_ediv_iff_mul_le pos).mpr (by omega)
  · have : (i*A+j*B)/P < 2 := (Int.ediv_lt_iff_lt_mul pos).mpr (by omega)
    omega

/- H records the coefficient of R after the period has been subtracted.
   Only three levels can meet zero or a forbidden distance. -/
private theorem levels {q R K A H w j k : Int} (hk : 7 ≤ K)
    (hr : R = (q+1)*K-3) (ha : A = 2*R-K)
    (hj : -(2*q-1) < j) (hj' : j < 2*q-1) (hklo : -2 ≤ k) (hkhi : k ≤ 1)
    (hw : 0 ≤ w) (hw' : w < A) (he : 2*w = H*A-j*K-k*(K-2)) :
    H = 0 ∨ H = 1 ∨ H = 2 := by
  have hu := bounded (d := 2*q-2) (a := j) (by omega) (by omega)
    (show 0 ≤ K by omega)
  have hv := bounded (d := 2) (a := k) (by omega) (by omega)
    (show 0 ≤ K-2 by omega)
  have hz : (2*q-2)*K + 2*(K-2) = A - (K-2) := by grind
  have hh : -A < H*A ∧ H*A < 3*A := by omega
  by_cases h : H ≤ -1
  · have := Int.mul_le_mul_of_nonneg_right h (show 0 ≤ A by omega)
    omega
  by_cases h' : 3 ≤ H
  · have := Int.mul_le_mul_of_nonneg_right h' (show 0 ≤ A by omega)
    omega
  omega

private theorem solve_level {q R K H J i j k w : Int}
    (hq : 2 ≤ q) (hk : 7 ≤ K) (hr : R = (q+1)*K-3)
    (hi : -(3*q-2) < i) (hi' : i < 3*q-2)
    (hj : -(2*q-1) < j) (hj' : j < 2*q-1)
    (hklo : -2 ≤ k) (hkhi : k ≤ 1) (hH : H = 0 ∨ H = 1 ∨ H = 2)
    (hi_eq : i = 2*H-3*J+(3*q-1)*k) (hj_eq : j = 2*J-H-k)
    (hw : w = H*R-J*K+k) (h0 : 0 ≤ w)
    (hban : w < K-2 ∨ (R-K+1 ≤ w ∧ w < R-1) ∨ w = 2*R-K-1) :
    w = 0 ∧ i = 0 ∧ j = 0 := by
  have hm {x y : Int} (h : x ≤ y) := Int.mul_le_mul_of_nonneg_right h (show 0 ≤ K by omega)
  have hr' : R = q*K + K-3 := by grind
  have kcases : k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 := by omega
  rcases hH with h|h|h
  · subst H
    rcases hban with hb|hb|hb
    · have hz : J = 0 := by
        by_cases h : J ≤ -1
        · have := hm h; omega
        by_cases h' : 1 ≤ J
        · have := hm h'; omega
        omega
      subst J
      rcases kcases with h|h|h|h <;> subst k <;> omega
    · have h : J ≤ -q := by
        by_cases h : -q+1 ≤ J
        · have := hm h
          rw [Int.add_mul,Int.neg_mul] at this
          omega
        omega
      have : k = -2 := by omega
      subst k
      omega
    · have := hm (show -q ≤ J by omega)
      rw [Int.neg_mul] at this
      have := hm hq
      omega
  · subst H
    rcases hban with hb|hb|hb
    · have h : q ≤ J := by
        by_cases h : J ≤ q-1
        · have := hm h
          rw [Int.sub_mul] at this
          omega
        omega
      have h' : q = J := by omega
      subst J
      omega
    · have hz : J = 0 ∨ J = 1 := by
        by_cases h : J ≤ -1
        · have := hm h; omega
        by_cases h' : 2 ≤ J
        · have := hm h'; omega
        omega
      rcases hz with h|h <;> subst J <;> rcases kcases with h|h|h|h <;> subst k <;> omega
    · by_cases h : J ≤ -q
      · have := hm h
        rw [Int.neg_mul] at this
        omega
      have := hm (show -q+1 ≤ J by omega)
      rw [Int.add_mul,Int.neg_mul] at this
      omega
  · subst H
    have := hm (show J ≤ q by omega)
    have := hm hq
    have h : w = 2*R-K-1 := by omega
    have hz : J = 1 := by
      by_cases h : J ≤ 0
      · have := hm h; omega
      by_cases h' : 2 ≤ J
      · have := hm h'; omega
      omega
    subst J
    have : k = -1 := by omega
    subst k
    omega


private theorem intrinsic {q R K A B P i j : Int} (hq : 2 ≤ q) (hk : 7 ≤ K)
    (hr : R = (q+1)*K-3) (ha : A = 2*R-K) (hb : B = 3*R-2*K)
    (hp : P = (3*q-1)*A-B-1)
    (hi : -(3*q-2) < i) (hi' : i < 3*q-2)
    (hj : -(2*q-1) < j) (hj' : j < 2*q-1) :
    let w := (A*i+B*j)%P
    (w = 0 → i = 0 ∧ j = 0) ∧
      ¬ ((0 < w ∧ w < K-2) ∨ (R-K+1 ≤ w ∧ w < R-1) ∨ w = 2*R-K-1) := by
  let k := (A*i+B*j)/P
  let w := (A*i+B*j)%P
  let t := i-(3*q-1)*k
  let H := 2*t+3*(j+k)
  let J := t+2*(j+k)
  have sk : -2 ≤ k ∧ k ≤ 1 := small_quotient hq hk hr ha hb hp hi hi' hj hj'
  have hc := extent hq hk hr ha hb hp
  have hw : 0 ≤ w := Int.emod_nonneg _ (by omega)
  have he : w = A*i+B*j-P*k := Int.emod_def _ _
  have sol (h : w < K-2 ∨ (R-K+1 ≤ w ∧ w < R-1) ∨ w = 2*R-K-1) :
      w = 0 ∧ i = 0 ∧ j = 0 := by
    have hir := Int.mul_le_mul_of_nonneg_right hq (show 0 ≤ K by omega)
    have hr' : R = q*K+K-3 := by grind
    have hH : H = 0 ∨ H = 1 ∨ H = 2 := by
      apply levels hk hr ha hj hj' sk.1 sk.2 hw (by omega)
      unfold H t
      grind
    apply solve_level (J := J) hq hk hr hi hi' hj hj' sk.1 sk.2 hH _ _ _ hw h
    · unfold H J t; omega
    · unfold H J t; omega
    · unfold H J t; grind
  refine ⟨fun hw0 => (sol (.inl (by change w = 0 at hw0; omega))).2, ?_⟩
  intro h
  change (0 < w ∧ w < K-2) ∨ (R-K+1 ≤ w ∧ w < R-1) ∨ w = 2*R-K-1 at h
  have := (sol (by omega)).1
  have hir := Int.mul_le_mul_of_nonneg_right hq (show 0 ≤ K by omega)
  have hr' : R = q*K+K-3 := by grind
  omega

private theorem cast_data {L n q : Nat} (hq : 2 ≤ q) (hL : 5 ≤ L)
    (hn : n+2 = q*(L+2)+L) :
    (n : Int)+1 = ((q : Int)+1)*((L : Int)+2)-3 ∧
    ↑((3*q-1)*(2*n-L)-(3*n-2*L-1)-1 : Nat) =
      (3*(q : Int)-1)*(2*(n : Int)-L) - (3*(n : Int)-2*L-1)-1 := by
  have hn' : (n : Int)+2 = (q : Int)*((L : Int)+2)+L := by
    have e : (n : Int)+2 = ↑(q*(L+2)+L : Nat) := by omega
    rw [e,Int.natCast_add,Int.natCast_mul,Int.natCast_add]
    rfl
  have hr : (n : Int)+1 = ((q : Int)+1)*((L : Int)+2)-3 := by
    rw [Int.add_mul,Int.one_mul]
    omega
  have hp := extent (q := q) (R := (n : Int)+1) (K := (L : Int)+2)
    (A := 2*(n : Int)-L) (B := 3*(n : Int)-2*L-1)
    (P := (3*(q : Int)-1)*(2*(n : Int)-L)-(3*(n : Int)-2*L-1)-1)
    (by omega) (by omega) hr (by omega) (by omega) rfl
  have hp' : ↑((3*q-1)*(2*n-L) : Nat) = (3*(q : Int)-1)*(2*(n : Int)-L) := by
    rw [Int.natCast_mul,show ↑(3*q-1 : Nat) = 3*(q : Int)-1 by omega,
      show ↑(2*n-L : Nat) = 2*(n : Int)-L by omega]
  exact ⟨hr,by omega⟩

/-- The rectangle has positive side lengths and the period exceeds every ban. -/
theorem general_size {L n q : Nat} (hq : 2 ≤ q) (hL : 5 ≤ L)
    (hn : n+2 = q*(L+2)+L) :
    0 < 3*q-2 ∧ 0 < 2*q-1 ∧ 2*n ≤ (3*q-1)*(2*n-L)-(3*n-2*L-1)-1 := by
  obtain ⟨hr,hp⟩ := cast_data hq hL hn
  have he := extent (q := q) (R := (n : Int)+1) (K := (L : Int)+2)
    (A := 2*(n : Int)-L) (B := 3*(n : Int)-2*L-1)
    (by omega) (by omega) hr (by omega) (by omega) hp
  omega

/-- A two-dimensional independent set certificate throughout residue L-2. -/
theorem general {L n q : Nat} (hq : 2 ≤ q) (hL : 5 ≤ L)
    (hn : n+2 = q*(L+2)+L) :
    certified L n (3*q-2) (2*q-1) ((3*q-1)*(2*n-L)-(3*n-2*L-1)-1)
      (2*(n : Int)-L) (3*(n : Int)-2*L-1) := by
  obtain ⟨hr,hp⟩ := cast_data hq hL hn
  intro i j hi hi' hj hj'
  have he := intrinsic (q := q) (R := (n : Int)+1) (K := (L : Int)+2)
    (A := 2*(n : Int)-L) (B := 3*(n : Int)-2*L-1) (i := i) (j := j)
    (by omega) (by omega) hr (by omega) (by omega) hp
    (by omega) (by omega) (by omega) (by omega)
  dsimp only at he
  have := Nat.mul_le_mul_right (L+2) hq
  exact ⟨he.1,by unfold Ban; omega⟩

/-- Every translate of this rectangle can be used as a color class.
    The construction has (3q-2)(2q-1) slots per vertex. -/
theorem general_multi {m a q : Nat} (hm : 2 ≤ m) (ha : m < a) (hq : 2 ≤ q)
    (hn : (a+m+1)+2 = q*(2*m+3)+(2*m+1)) :
    SquareMulti m a ((3*q-2)*(2*q-1))
      ((3*q-1)*(2*(a+m+1)-(2*m+1))-(3*(a+m+1)-2*(2*m+1)-1)-1) := by
  have hL : 5 ≤ 2*m+1 := by omega
  obtain ⟨hu,_,hp⟩ := general_size (n := a+m+1) hq hL hn
  exact square_of_certified hm ha hu hp (general (n := a+m+1) hq hL hn)

end Spike.Rectangle
