import Solution.Density
import Solution.Packing
import Solution.Sums

namespace Spike

/- A negative index difference still gives a valid lower bound
for the nonnegative part of the surplus. -/
private theorem body_side {a s X L : Int} (hl : 5 ≤ L)
    (h : 0 ≤ a → a*L ≤ X ∧ (s=0 → a*L+1 ≤ X)) :
    a*L ≤ max X 0 ∧ (s=0 → a*L+1 ≤ max X 0) := by
  by_cases ha : 0 ≤ a
  · have := h ha
    omega
  · have z := Int.mul_le_mul_of_nonneg_right (show a ≤ -1 by omega)
      (show 0 ≤ L by omega)
    rw [Int.neg_mul, Int.one_mul] at z
    omega

private theorem body_count {u v a l s X Y L : Int} (hl : 5 ≤ L)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hu' : u*L ≤ s) (hv' : v*L ≤ s)
    (h : s+2 ≤ l+a+u+v)
    (hx : l*L ≤ X ∧ (s=0 → l*L+1 ≤ X))
    (hy : a*L ≤ Y ∧ (s=0 → a*L+1 ≤ Y)) :
    2*(L+1+s) ≤ X+Y := by
  have h₁ := Int.mul_le_mul_of_nonneg_left hl hu
  have h₂ := Int.mul_le_mul_of_nonneg_left hl hv
  have h₃ := Int.mul_le_mul_of_nonneg_left hl (show 0 ≤ l+a-2 by omega)
  simp only [Int.sub_mul, Int.add_mul] at h₃
  by_cases hs : s = 0
  · have := hx.2 hs
    have := hy.2 hs
    omega
  · by_cases he : s = 1 <;> omega

/- In a short window the index deficits at its two neighbours must
cover the missing span. For s=0 the isolated forbidden distance adds
one unit to the contribution from each side. -/
private theorem body_short {L n q : Nat} {x f g : Int → Int}
    (r : Row L n x) (c : Row.Cuts n x f g) (hq : 0 < q)
    (he : n+3 ≤ q*(L+2)+L) (i : Int) (hs : x (i+q)-x i < n) :
    2*(n : Int) ≤ 2*(x (i+q)-x i) +
      max (x i-x (i-q)-n) 0 + max (x (i+q+q)-x (i+q)-n) 0 := by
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
  have h : s+2 ≤ l+a+u+v := by
    have he' : (n : Int)+3 ≤ ↑(q*(L+2) : Nat)+L := by omega
    rw [Int.natCast_mul, Int.natCast_add, Int.mul_add,
      Int.mul_comm (q : Int) ↑(2:Nat)] at he'
    have := r.pack c i q
    unfold s l a u v
    omega
  have hx := body_side (a := l) (s := s) (X := x i-x (i-q)-n) hl (by
    intro hleft
    unfold l at *
    have := r.span (show i-q ≤ g i by omega)
    have := (Row.far c i).2
    have := (r.bounds c i).1
    have := (r.pair (show g i < i+q by omega)).2.2
    unfold s
    omega)
  have hy := body_side (a := a) (s := s) (X := x (i+q+q)-x (i+q)-n) hl (by
    intro hright
    unfold a at *
    have := r.span (show f (i+q) ≤ i+q+q by omega)
    have := (Row.far c (i+q)).1
    have := (r.bounds c (i+q)).2
    have := (r.pair (show i < f (i+q) by omega)).2.2
    unfold s
    omega)
  have hb := body_count hl hu hv hu' hv' h hx hy
  unfold s at hb
  omega

/-- The q-window density bound up to and including residue K-5. -/
theorem body_lower {L n q b k : Nat} (hL : 5 ≤ L) (hq : 0 < q)
    (he : n+3 ≤ q*(L+2)+L) (hn : q*(L+2) ≤ n)
    (hc : Multi L n b k) : n*b ≤ k*q := by
  have hn' : L < n := by
    have hm := Nat.mul_le_mul_right (L+2) (show 1 ≤ q by omega)
    rw [Nat.one_mul] at hm
    omega
  apply density_transfer hn' hc
  intro N T x _ hper hsep
  have r : Row L n x := ⟨hL,hn',hsep⟩
  obtain ⟨f,g,c⟩ := r.cuts
  let R (i : Int) := max (x (i+q)-x i-n) 0
  have hr (i : Int) : R (i+N) = R i := by
    unfold R
    rw [show i+N+q = i+q+N by omega, hper, hper, Int.add_sub_add_right]
  rw [← Nat.one_mul q]
  apply cyclic_charge hper hr
  intro i
  unfold R
  rw [Int.sub_add_cancel]
  by_cases hs : x (i+q)-x i < n
  · have := body_short r c hq he i hs
    omega
  · omega

end Spike
