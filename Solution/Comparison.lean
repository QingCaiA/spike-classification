import Solution.General

namespace Spike.Rectangle

/-- The period of the general rectangle. -/
def boxPeriod (L n q : Nat) : Nat :=
  (3*q-1)*(2*n-L) - (3*n-2*L-1) - 1

def boxCount (q : Nat) : Nat := (3*q-2)*(2*q-1)

private theorem parameters {L n q : Nat} (hq : 2 ≤ q) (hL : 5 ≤ L)
    (hn : n+2 = q*(L+2)+L) :
    (n : Int) = q*(L+2)+L-2 ∧
    (boxPeriod L n q : Int) = (3*(q : Int)-1)*(2*n-L) - (3*n-2*L-1) - 1 ∧
    (boxCount q : Int) = (3*(q : Int)-2)*(2*q-1) := by
  have a := Nat.mul_le_mul_right (L+2) hq
  have b := Nat.mul_le_mul_right (2*n-L) (show 5 ≤ 3*q-1 by omega)
  have c : 3*n-2*L ≤ (3*q-1)*(2*n-L) := by omega
  unfold boxPeriod boxCount
  refine ⟨?_,?_,?_⟩
  · have eq : ((n+2 : Nat) : Int) = ↑(q*(L+2)+L : Nat) := by rw [hn]
    simp only [Int.natCast_mul, Int.natCast_add, Int.cast_ofNat_Int] at eq
    omega
  · rw [Int.ofNat_sub (by omega), Int.ofNat_sub (by omega),
      Int.natCast_mul, Int.ofNat_sub (by omega), Int.ofNat_sub (by omega),
      Int.ofNat_sub (by omega), Int.ofNat_sub (by omega)]
    simp
  · rw [Int.natCast_mul, Int.ofNat_sub (by omega), Int.ofNat_sub (by omega)]
    simp

/-- Exact gain over n/q, as an identity including negative and zero gains. -/
theorem comparison_identity {L n q : Nat} (hq : 2 ≤ q) (hL : 5 ≤ L)
    (hn : n+2 = q*(L+2)+L) :
    n*boxCount q + (q-1)*4 =
      q*boxPeriod L n q + (q-1)*((q-2)*(L-4)) := by
  obtain ⟨h₁,h₂,h₃⟩ := parameters hq hL hn
  apply Int.ofNat_inj.mp
  simp only [Int.natCast_add, Int.natCast_mul, Int.ofNat_sub (show 1 ≤ q by omega),
    Int.ofNat_sub hq, Int.ofNat_sub (show 4 ≤ L by omega), Int.cast_ofNat_Int, h₂, h₃]
  grind

/-- Strict improvement over n/q occurs exactly on this domain. -/
theorem strict_comparison {L n q : Nat} (hq : 2 ≤ q) (hL : 5 ≤ L)
    (hn : n+2 = q*(L+2)+L) :
    q*boxPeriod L n q < n*boxCount q ↔ 4 < (q-2)*(L-4) := by
  have he := comparison_identity hq hL hn
  constructor
  · intro h
    have hi : (q-1)*4 < (q-1)*((q-2)*(L-4)) := by omega
    exact Nat.lt_of_mul_lt_mul_left hi
  · intro h
    have hi := Nat.mul_lt_mul_of_pos_left h (show 0 < q-1 by omega)
    omega

/-- The last residue before the stable tail has q = L-3.
The gap to the one-extra-color ratio is a quadratic polynomial. -/
theorem endpoint_identity {L n q : Nat} (hq : 2 ≤ q) (hL : 5 ≤ L)
    (hn : n+2 = q*(L+2)+L) (he : L = q+3) :
    (L+3)*boxCount q + 10*q = boxPeriod L n q + q*q + 8 := by
  obtain ⟨h₁,h₂,h₃⟩ := parameters hq hL hn
  have h₄ : (L : Int) = q+3 := by omega
  apply Int.ofNat_inj.mp
  simp only [Int.natCast_add, Int.natCast_mul, Int.cast_ofNat_Int, h₂, h₃]
  grind

/-- On this line the rectangle beats the one-extra-color ratio
precisely from q = 10 onwards. -/
theorem endpoint_comparison {L n q : Nat} (hq : 2 ≤ q) (hL : 5 ≤ L)
    (hn : n+2 = q*(L+2)+L) (he : L = q+3) :
    boxPeriod L n q < (L+3)*boxCount q ↔ 10 ≤ q := by
  have h := endpoint_identity hq hL hn he
  by_cases hq' : 10 ≤ q
  · have := Nat.mul_le_mul_right q hq'
    omega
  · have hr : (q : Int)*q + 9 ≤ 10*(q : Int) := by
      have hp := Int.mul_nonneg (show 0 ≤ (q : Int)-1 by omega)
        (show 0 ≤ 9-(q : Int) by omega)
      grind
    omega

/-- At the endpoint the general rectangle supplies a periodic independent
set and a multicoloring. The comparison is for this particular rectangle. -/
theorem endpoint_rectangle {m a : Nat} (hm : 2 ≤ m) (ha : m < a)
    (he : (2*m-1)*(2*m+3)-4 = a+m+1) :
    let b := boxCount (2*m-2)
    let k := boxPeriod (2*m+1) (a+m+1) (2*m-2)
    0 < b ∧ 0 < k ∧ SquareMulti m a b k ∧ (k < (2*m+4)*b ↔ 6 ≤ m) ∧
    ∃ S : Int → Prop, (∀ x : Int, S (x+k) ↔ S x) ∧
      (∀ x y t : Int, SquareAdj m a x y → S (x+t) → ¬ S (y+t)) ∧
      ∀ z : Int, ∃ l : List Nat, l.Nodup ∧ l.length = b ∧
        ∀ r : Nat, r ∈ l ↔ r < k ∧ S (z+r) := by
  let L := 2*m+1
  let n := a+m+1
  let q := 2*m-2
  have hq : 2 ≤ q := by unfold q; omega
  have hL : 5 ≤ L := by unfold L; omega
  have hqL : L = q+3 := by unfold L q; omega
  have hn : n+2 = q*(L+2)+L := by
    rw [show 2*m-1 = q+1 by unfold q; omega, show 2*m+3 = L+2 by unfold L; omega,
      Nat.succ_mul] at he
    unfold n
    omega
  obtain ⟨hu,hv,hp⟩ := general_size hq hL hn
  have hc := general hq hL hn
  have hcmp := endpoint_comparison hq hL hn hqL
  have hk : 0 < boxPeriod L n q := Nat.lt_of_lt_of_le
    (show 0 < 2*n by unfold n; omega) hp
  refine ⟨Nat.mul_pos hu hv,hk,square_of_certified hm ha hu hp hc,?_,?_⟩
  · change boxPeriod L n q < (L+3)*boxCount q ↔ 6 ≤ m
    rw [hcmp]
    unfold q
    omega
  · obtain ⟨h₁,h₂,h₃⟩ := square_independent hm ha hu hp hc
    exact ⟨_,h₁,h₂,fun z => ⟨_,h₃ z⟩⟩

/-- Thus from m=6 on, the endpoint admits a periodic independent set
strictly denser than 1/(2m+4), even if ordinary coloring is harder. -/
theorem endpoint_obstruction {m a : Nat} (hm : 6 ≤ m) (ha : m < a)
    (he : (2*m-1)*(2*m+3)-4 = a+m+1) :
    ∃ b k : Nat, 0 < b ∧ 0 < k ∧ SquareMulti m a b k ∧ k < (2*m+4)*b ∧
      ∃ S : Int → Prop, (∀ x : Int, S (x+k) ↔ S x) ∧
        (∀ x y t : Int, SquareAdj m a x y → S (x+t) → ¬ S (y+t)) ∧
        ∀ z : Int, ∃ l : List Nat, l.Nodup ∧ l.length = b ∧
          ∀ r : Nat, r ∈ l ↔ r < k ∧ S (z+r) := by
  obtain ⟨hb,hk,hf,hc,hs⟩ := endpoint_rectangle (by omega) ha he
  exact ⟨_,_,hb,hk,hf,hc.mpr hm,hs⟩

end Spike.Rectangle
