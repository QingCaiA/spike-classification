import Solution.Edge
import Solution.Body
import Solution.Upper
import Spike.SquareFold
import Spike.Cycle
import Spike.Rigid

namespace Spike

/-- Numerator and denominator of the four-branch bound, before rounding. -/
def ratio (L n : Nat) : Nat × Nat :=
  let q := n / (L+2)
  let r := n % (L+2)
  if r = 0 ∨ r = L+1 then (L+2,1)
  else if r = L-1 then (2*n-L,2*q)
  else if r = L then (3*n-2*L-1,3*q)
  else (n,q)

/-- Ceiling of the positive ratio, for L ≥ 5 and n > L. -/
def value (L n : Nat) : Nat :=
  ((ratio L n).1-1)/(ratio L n).2+1

private theorem quotient_data {L n : Nat} (hn : L < n) :
    n = n/(L+2)*(L+2) + n%(L+2) ∧ n%(L+2) < L+2 ∧
    (n%(L+2) ≠ L+1 → 0 < n/(L+2)) := by
  have e := Nat.mod_add_div n (L+2)
  rw [Nat.mul_comm (L+2)] at e
  have lt := Nat.mod_lt n (show 0 < L+2 by omega)
  refine ⟨by omega, lt, ?_⟩
  intro h
  by_cases z : n/(L+2)=0
  · rw [z, Nat.zero_mul] at e; omega
  · exact Nat.pos_of_ne_zero z

private theorem ceiling_test {L n k : Nat} (hL : 5 ≤ L) (hn : L < n) :
    value L n ≤ k ↔ (ratio L n).1 ≤ k*(ratio L n).2 := by
  obtain ⟨_,_,hq⟩ := quotient_data hn
  have pos : 0 < (ratio L n).1 ∧ 0 < (ratio L n).2 := by
    unfold ratio
    dsimp only
    repeat' first | split | omega
  change ((ratio L n).1-1)/(ratio L n).2 < k ↔ _
  rw [Nat.div_lt_iff_lt_mul pos.2]
  omega

/- Every period contains N disjoint translated copies of the original
   closed neighbourhood. The inequalities at the two cuts suffice. -/
private theorem packed_lower {L n b k : Nat} (hL : 5 ≤ L) (hn : L < n)
    (hc : Multi L n b k) : (L+2)*b ≤ k*1 := by
  apply density_transfer hn hc
  intro N T x _ hper hsep
  have r : Row L n x := ⟨hL, hn, hsep⟩
  obtain ⟨f,g,c⟩ := r.cuts
  have main := r.pack c 0 N
  have right : f 0 + N ≤ f (0+N) := by
    have h := r.nearR c (show f 0 - 1 < f 0 by omega)
    have h' := c.right (0+N) (f 0 - 1 + N)
    rw [hper, hper] at h'
    omega
  have left : g 0 + N ≤ g (0+N) := by
    apply (c.left _ _).mpr
    rw [hper, hper]
    have := (Row.far c 0).2
    omega
  rw [hper] at main
  rw [Nat.add_mul, Nat.mul_comm L N]
  have hmul : ↑(N*L : Nat) = (N : Int)*L := Int.natCast_mul _ _
  omega

private theorem expand_palette {L n b j k : Nat} (hc : Can L n j)
    (size : j*b ≤ k) : Multi L n b k := by
  obtain ⟨c,hc,proper⟩ := hc
  have lt {x y i l : Nat} (h : x < y) (hi : i < b) : x*b+i < y*b+l := by
    have := Nat.mul_le_mul_right b (show x+1 ≤ y from h)
    rw [Nat.succ_mul] at this
    omega
  refine ⟨fun x i => c x*b+i, ?_, ?_, ?_⟩
  · intro x i hi
    dsimp only
    have := lt (l := 0) (hc x) hi
    omega
  · intro x i l hi hl eq
    dsimp only at eq
    omega
  intro x d i l hd hi hl
  rcases Nat.lt_or_gt_of_ne (proper x d hd) with h|h
  · exact Nat.ne_of_lt (lt h hi)
  · exact Ne.symm (Nat.ne_of_lt (lt h hl))

private theorem bound_multi {L n b k : Nat} (hL : 5 ≤ L) (ho : L%2=1) (hn : L < n)
    (h : (ratio L n).1*b ≤ k*(ratio L n).2) : Multi L n b k := by
  obtain ⟨he,_,hpos⟩ := quotient_data hn
  unfold ratio at h
  dsimp only at h
  split at h
  next good =>
    apply expand_palette (residue_upper (by omega) hn good)
    simpa using h
  next bad =>
    have hq := hpos (fun e => bad (.inr e))
    split at h
    next hh => exact half_multi hL ho hq (by omega) h
    split at h
    next ht => exact third_multi hL hq (by omega) h
    exact scale_upper (by omega) hq (by omega) h

private theorem bound_necessary {L n b k : Nat} (hL : 5 ≤ L) (hn : L < n)
    (outside : n%(L+2) ≠ L-2) (hc : Multi L n b k) :
    (ratio L n).1*b ≤ k*(ratio L n).2 := by
  obtain ⟨he,hr,hpos⟩ := quotient_data hn
  unfold ratio
  dsimp only
  split
  · exact packed_lower hL hn hc
  next bad =>
    have hq := hpos (fun e => bad (.inr e))
    split
    next hh =>
      exact edge_lower (d := 2) (m := 2) (P := L) hL hq (by omega)
        (.inl ⟨rfl,rfl,rfl⟩) hc
    split
    next ht =>
      rw [show 3*n-2*L-1 = 3*n-(2*L+1) by omega]
      exact edge_lower (d := 1) (m := 3) (P := 2*L+1) hL hq (by omega)
        (.inr ⟨rfl,rfl,rfl⟩) hc
    exact body_lower (q := n/(L+2)) hL hq (by omega) (by omega) hc

/-- Sufficient condition at every multiplicity and every valid input. -/
theorem square_multi_upper {m a b k : Nat} (hm : 2 ≤ m) (ha : m < a)
    (h : (ratio (2*m+1) (a+m+1)).1*b ≤ k*(ratio (2*m+1) (a+m+1)).2) :
    SquareMulti m a b k := by
  rw [fold_bridge hm ha]
  exact bound_multi (by omega) (by omega) (by omega) h

/-- Exact criterion at every multiplicity outside residue L-2. -/
theorem square_multi_except {m a b k : Nat} (hm : 2 ≤ m) (ha : m < a)
    (h : (a+m+1)%(2*m+3) ≠ 2*m-1) :
    SquareMulti m a b k ↔ (ratio (2*m+1) (a+m+1)).1*b ≤ k*(ratio (2*m+1) (a+m+1)).2 := by
  refine ⟨fun hc => ?_, square_multi_upper hm ha⟩
  apply bound_necessary (by omega) (by omega) _ ((fold_bridge hm ha).mp hc)
  change (a+m+1)%(2*m+3) ≠ 2*m+1-2
  omega

/-- Coloring on all integers at the stated upper bound. -/
theorem square_upper {m a : Nat} (hm : 2 ≤ m) (ha : m < a) :
    SquareCan m a (value (2*m+1) (a+m+1)) := by
  rw [square_can_iff hm ha, one_iff]
  apply bound_multi (by omega) (by omega) (by omega)
  rw [Nat.mul_one]
  exact (ceiling_test (by omega) (by omega)).mp (Nat.le_refl _)

private theorem mid_ratio {m a : Nat} (hm : 2 ≤ m)
    (h : (a+m+1)%(2*m+3) = 2*m-1) :
    ratio (2*m+1) (a+m+1) = (a+m+1,(a+m+1)/(2*m+3)) := by
  unfold ratio
  dsimp only
  rw [show 2*m+1+2=2*m+3 by omega, h]
  repeat' first | split | omega | rfl

/-- Ordinary classification outside the short-quotient portion of L-2. -/
theorem square_except {m a : Nat} (hm : 2 ≤ m) (ha : m < a)
    (h : (a+m+1)%(2*m+3) ≠ 2*m-1 ∨ 2*m-1 ≤ (a+m+1)/(2*m+3)) :
    SquareExact m a (value (2*m+1) (a+m+1)) := by
  refine ⟨square_upper hm ha, ?_⟩
  intro k hc
  rw [square_can_iff hm ha] at hc
  rw [ceiling_test (by omega) (by omega)]
  by_cases he : (a+m+1)%(2*m+3) = 2*m-1
  · rw [mid_ratio hm he]
    dsimp only
    have hk := clique_bound (by omega) (by omega) hc
    have hk' : 2*m+3+1 ≤ k := by
      by_cases hk'' : k = 2*m+1+2
      · subst k
        have bad := necessary (by omega) (by omega) hc
        change (a+m+1)%(2*m+3)=0 ∨ (a+m+1)%(2*m+3)=2*m+1+1 at bad
        omega
      omega
    have hb := Nat.mul_le_mul_right ((a+m+1)/(2*m+3)) hk'
    rw [Nat.succ_mul] at hb
    have := Nat.mod_add_div (a+m+1) (2*m+3)
    omega
  · have hs : (a+m+1)%(2*m+1+2) ≠ 2*m+1-2 := by
      change (a+m+1)%(2*m+3) ≠ 2*m+1-2
      omega
    simpa only [Nat.mul_one] using
      bound_necessary (by omega) (by omega) hs (one_iff.mp hc)

/-- Reduce the remaining ordinary case to a bound on a single palette. -/
theorem square_finish {m a : Nat} (hm : 2 ≤ m) (ha : m < a)
    (h : (a+m+1)%(2*m+3) = 2*m-1 → (a+m+1)/(2*m+3) < 2*m-1 →
      ∀ k, SquareCan m a k → a+m+1 ≤ k*((a+m+1)/(2*m+3))) :
    SquareExact m a (value (2*m+1) (a+m+1)) := by
  by_cases he : (a+m+1)%(2*m+3) = 2*m-1
  · by_cases hs : (a+m+1)/(2*m+3) < 2*m-1
    · refine ⟨square_upper hm ha, fun k hk => ?_⟩
      rw [ceiling_test (by omega) (by omega), mid_ratio hm he]
      exact h he hs k hk
    · exact square_except hm ha (.inr (by omega))
  · exact square_except hm ha (.inl he)

/-- Reduce the remaining multiple case to the unrounded density bound. -/
theorem square_finish_multi {m a b k : Nat} (hm : 2 ≤ m) (ha : m < a)
    (h : (a+m+1)%(2*m+3) = 2*m-1 → SquareMulti m a b k →
      (a+m+1)*b ≤ k*((a+m+1)/(2*m+3))) :
    SquareMulti m a b k ↔ (ratio (2*m+1) (a+m+1)).1*b ≤ k*(ratio (2*m+1) (a+m+1)).2 := by
  by_cases he : (a+m+1)%(2*m+3) = 2*m-1
  · refine ⟨fun hc => ?_, square_multi_upper hm ha⟩
    rw [mid_ratio hm he]
    exact h he hc
  · exact square_multi_except hm ha he

end Spike
