import Solution.Density
import Solution.Formula
import Solution.Packing
import Solution.Sums

namespace Spike

/- A negative index difference still gives a valid lower bound
for the nonnegative part of the surplus. -/
private theorem border_side {a s X L : Int} (hl : 5 ≤ L)
    (h : 0 ≤ a → a*L ≤ X ∧ (s=0 → a*L+1 ≤ X)) :
    4*(a*L)+L ≤ max (4*X+L) 0 ∧ (s=0 → 4*(a*L+1)+L ≤ max (4*X+L) 0) := by
  by_cases ha : 0 ≤ a
  · have := h ha
    omega
  · have z := Int.mul_le_mul_of_nonneg_right (show a ≤ -1 by omega)
      (show 0 ≤ L by omega)
    rw [Int.neg_mul, Int.one_mul] at z
    omega

private theorem border_count {u v a l s X Y L : Int} (hl : 5 ≤ L)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hu' : u*L ≤ s) (hv' : v*L ≤ s)
    (h : s+1 ≤ l+a+u+v)
    (hx : 4*(l*L)+L ≤ X ∧ (s=0 → 4*(l*L+1)+L ≤ X))
    (hy : 4*(a*L)+L ≤ Y ∧ (s=0 → 4*(a*L+1)+L ≤ Y)) :
    6*L+8+8*s ≤ X+Y := by
  have h₁ := Int.mul_le_mul_of_nonneg_left hl hu
  have h₂ := Int.mul_le_mul_of_nonneg_left hl hv
  have h₃ := Int.mul_le_mul_of_nonneg_left hl (show 0 ≤ l+a-1 by omega)
  simp only [Int.sub_mul, Int.add_mul] at h₃
  by_cases hs : s = 0
  · have := hx.2 hs
    have := hy.2 hs
    omega
  · by_cases he : s = 1 <;> omega

/- In a short window the index deficits at its two neighbours must
cover the missing span. For s=0 the isolated forbidden distance adds
one unit to the contribution from each side. -/
private theorem border_short {L n q : Nat} {x f g : Int → Int}
    (r : Row L n x) (c : Row.Cuts n x f g) (hq : 0 < q)
    (he : n+2 ≤ q*(L+2)+L) (i : Int) (hs : x (i+q)-x i < n) :
    2*(4*(n : Int)-L) ≤ 8*(x (i+q)-x i) +
      max (4*(x i-x (i-q)-n)+L) 0 + max (4*(x (i+q+q)-x (i+q)-n)+L) 0 := by
  let s := x i+n-x (i+q)-L-1
  let u := f i-1-(i+q)
  let v := i-(g (i+q)+1)
  let l := g i - (i-q)
  let a := i+q+q - f (i+q)
  have hl : 5 ≤ (L : Int) := by have := r.size; omega
  have hu : 0 ≤ u := by unfold u; have := c.right i (i+q); omega
  have hv : 0 ≤ v := by unfold v; have := c.left (i+q) i; omega
  have hu' : u*L ≤ s := by
    unfold u at *
    have := r.span (show i+q ≤ f i-1 by omega)
    have := r.nearR c (show f i-1 < f i by omega)
    unfold s
    omega
  have hv' : v*L ≤ s := by
    unfold v at *
    have := r.span (show g (i+q)+1 ≤ i by omega)
    have := r.nearL c (show g (i+q) < g (i+q)+1 by omega)
    unfold s
    omega
  have h : s+1 ≤ l+a+u+v := by
    have he' : (n : Int)+2 ≤ ↑(q*(L+2) : Nat)+L := by omega
    rw [Int.natCast_mul, Int.natCast_add, Int.mul_add,
      Int.mul_comm (q : Int) ↑(2:Nat)] at he'
    have := r.pack c i q
    unfold s l a u v
    omega
  have hx := border_side (a := l) (s := s) (X := x i-x (i-q)-n) hl (by
    intro hleft
    unfold l at *
    have := r.span (show i-q ≤ g i by omega)
    have := (Row.far c i).2
    have := (r.bounds c i).1
    have := (r.pair (show g i < i+q by omega)).2.2
    unfold s
    omega)
  have hy := border_side (a := a) (s := s) (X := x (i+q+q)-x (i+q)-n) hl (by
    intro hright
    unfold a at *
    have := r.span (show f (i+q) ≤ i+q+q by omega)
    have := (Row.far c (i+q)).1
    have := (r.bounds c (i+q)).2
    have := (r.pair (show i < f (i+q) by omega)).2.2
    unfold s
    omega)
  have hb := border_count hl hu hv hu' hv' h hx hy
  unfold s at hb
  omega

/-- A common lower bound including the difficult residue K-4. -/
theorem border_lower {L n q b k : Nat} (hL : 5 ≤ L) (hq : 0 < q)
    (he : n+2 ≤ q*(L+2)+L) (hn : q*(L+2) ≤ n)
    (hc : Multi L n b k) : (4*n-L)*b ≤ k*(4*q) := by
  have hn' : L < n := by
    have hm := Nat.mul_le_mul_right (L+2) (show 1 ≤ q by omega)
    rw [Nat.one_mul] at hm
    omega
  apply density_transfer hn' hc
  intro N T x _ hper hsep
  have r : Row L n x := ⟨hL,hn',hsep⟩
  obtain ⟨f,g,c⟩ := r.cuts
  let R (i : Int) := max (4*(x (i+q)-x i-n)+L) 0
  have hr (i : Int) : R (i+N) = R i := by
    unfold R
    rw [show i+N+q = i+q+N by omega, hper, hper, Int.add_sub_add_right]
  apply cyclic_charge hper hr
  intro i
  unfold R
  rw [Int.sub_add_cancel]
  by_cases hs : x (i+q)-x i < n
  · have := (r.pair (show i < i+q by omega)).2.1
    have := border_short r c hq he i hs
    omega
  · omega



/-- Additional necessary condition in the exceptional residue, valid
    for arbitrary b-fold colorings of the original square. -/
theorem square_border {m a q b k : Nat} (hm : 2 ≤ m) (ha : m < a) (hq : 0 < q)
    (hn : a+m+1+2 = q*(2*m+3)+(2*m+1)) (hc : SquareMulti m a b k) :
    (4*(a+m+1)-(2*m+1))*b ≤ k*(4*q) :=
  border_lower (by omega) hq (by rw [show 2*m+1+2=2*m+3 by omega]; omega) (by rw [show 2*m+1+2=2*m+3 by omega]; omega) ((fold_bridge hm ha).mp hc)

def meets (m a : Nat) : Bool :=
  decide ((value (2*m+1) (a+m+1)-1)*(4*((a+m+1)/(2*m+3))) < 4*(a+m+1)-(2*m+1))

theorem rounded {m a : Nat} (hm : 2 ≤ m) (ha : m < a) (h : meets m a = true) :
    SquareExact m a (value (2*m+1) (a+m+1)) := by
  by_cases hr : (a+m+1)%(2*m+3) = 2*m-1
  · let q := (a+m+1)/(2*m+3)
    have hn := Nat.mod_add_div (a+m+1) (2*m+3)
    rw [hr, Nat.mul_comm (2*m+3)] at hn
    have hq : 0 < q := by
      by_cases hz : q = 0
      · unfold q at hz
        rw [hz,Nat.zero_mul] at hn
        omega
      exact Nat.pos_of_ne_zero hz
    refine ⟨square_upper hm ha,fun k hc => ?_⟩
    have hb := border_lower (L := 2*m+1) (n := a+m+1) (by omega) hq
        (by rw [show 2*m+1+2=2*m+3 by omega]; unfold q; omega) (by rw [show 2*m+1+2=2*m+3 by omega]; unfold q; omega) (one_iff.mp ((square_can_iff hm ha).mp hc))
    apply Nat.le_of_not_gt
    intro hlt
    have u := Nat.mul_le_mul_right (4*q)
      (show k ≤ value (2*m+1) (a+m+1)-1 by omega)
    simp only [meets,decide_eq_true_eq] at h
    rw [Nat.mul_one] at hb
    unfold q at *
    omega
  · exact square_except hm ha (.inl hr)

end Spike
