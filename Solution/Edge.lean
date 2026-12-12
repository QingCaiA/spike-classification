import Solution.Density
import Solution.Packing
import Solution.Exceptional
import Solution.Sums

namespace Spike

/- A long q-window has excess t ≥ 0 and lends the surplus P + m*t.
   Every short window has t = -L-1-s for some s ≥ 0. -/
private def mark (t : Int) : Nat := if 0 ≤ t then 1 else 0

private def surplus (P m : Nat) (t : Int) : Int :=
  ↑(mark t * P + m * t.toNat : Nat)

private theorem side_mark {t v : Int} (h : 0 ≤ v ↔ 0 ≤ t) :
    v + 1 ≤ (mark t : Int) + v.toNat := by
  unfold mark
  split <;> omega

private theorem side_positive {t : Int} (ne : t ≠ 0) : mark t ≤ t.toNat := by
  unfold mark
  split <;> omega

private theorem nat_mul_bound {t : Int} {L s : Nat}
    (ht : t*L ≤ s) : L*t.toNat ≤ s := by
  by_cases h : 0 ≤ t
  · have h' : ↑(L*t.toNat : Nat) ≤ (s : Int) := by
      rw [Int.natCast_mul, Int.toNat_of_nonneg h, Int.mul_comm]
      exact ht
    omega
  · rw [show t.toNat = 0 by omega, Nat.mul_zero]
    omega

private theorem side_span {t v : Int} {L : Nat} (h : 0 ≤ v → v*L ≤ t) :
    L*v.toNat ≤ t.toNat := by
  by_cases hv : 0 ≤ v
  · apply nat_mul_bound
    have := h hv
    omega
  · rw [show v.toNat = 0 by omega, Nat.mul_zero]
    omega

private theorem pay_short {L n s d P m : Nat} {t X Y : Int}
    (hn : L < n) (es : (s : Int) = n - t - L - 1)
    (hp : (d=2 ∧ P=L ∧ m=2) ∨ (d=1 ∧ P=2*L+1 ∧ m=3))
    (pay : 2*(m*(L+1+s)) ≤ 2*P + (mark X+mark Y)*P + m*(X.toNat+Y.toNat)) :
    2*↑(m*n-P : Nat) ≤ 2*(m : Int)*t + surplus P m X + surplus P m Y := by
  rw [Nat.add_mul, Nat.mul_add m X.toNat] at pay
  unfold surplus
  rcases hp with ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ <;> omega

private theorem short_surplus {L n q d P m : Nat} {x f g : Int → Int}
    (r : Row L n x) (c : Row.Cuts n x f g) (hq : 0 < q)
    (he : n+d=q*(L+2)+L+1) (hp : (d=2 ∧ P=L ∧ m=2) ∨ (d=1 ∧ P=2*L+1 ∧ m=3))
    (i : Int) (hs : x (i+q)-x i < n) :
    2*↑(m*n-P : Nat) ≤ 2*(m : Int)*(x (i+q)-x i) +
      surplus P m (x i-x (i-q)-n) + surplus P m (x (i+q+q)-x (i+q)-n) := by
  let s := (x i+n-x (i+q)-L-1).toNat
  have hq' : i < i+q := by omega
  have hsep := (r.pair hq').2.1
  have es : (s : Int) = x i+n-x (i+q)-L-1 := by unfold s; omega
  have hi := c.right i (i+q)
  have hj := c.left (i+q) i
  let u := f i-1-(i+q)
  let v := i-(g (i+q)+1)
  let b := max u.toNat v.toNat
  have hb : L*b ≤ s := by
    have hu := r.span (show i+q ≤ f i-1 by omega)
    have hv := r.span (show g (i+q)+1 ≤ i by omega)
    have := r.nearR c (show f i-1 < f i by omega)
    have := r.nearL c (show g (i+q) < g (i+q)+1 by omega)
    have u' : L*u.toNat ≤ s := nat_mul_bound (by unfold u; omega)
    have v' : L*v.toNat ≤ s := nat_mul_bound (by unfold v; omega)
    unfold b
    rcases Nat.le_total u.toNat v.toNat with le|le
    · rw [Nat.max_eq_right le]; exact v'
    · rw [Nat.max_eq_left le]; exact u'
  let l := g i - (i-q)
  let a := i+q+q - f (i+q)
  let X := x i-x (i-q)-n
  let Y := x (i+q+q)-x (i+q)-n
  have hX : L*l.toNat ≤ X.toNat := by
    apply side_span
    intro hl
    unfold l at *
    have := r.span (show i-q ≤ g i by omega)
    have := (Row.far c i).2
    unfold X
    omega
  have hY : L*a.toNat ≤ Y.toNat := by
    apply side_span
    intro ha
    unfold a at *
    have := r.span (show f (i+q) ≤ i+q+q by omega)
    have := (Row.far c (i+q)).1
    unfold Y
    omega
  have hd : d+s ≤ mark X+mark Y+l.toNat+a.toNat+2*b := by
    have hl : 0 ≤ l ↔ 0 ≤ X := by
      have := c.left i (i-q)
      unfold l X
      omega
    have ha : 0 ≤ a ↔ 0 ≤ Y := by
      have := c.right (i+q) (i+q+q)
      unfold a Y
      omega
    have hl' := side_mark hl
    have ha' := side_mark ha
    have hu : u ≤ (b : Int) := by unfold b; omega
    have hv : v ≤ (b : Int) := by unfold b; omega
    have hw := r.pack c i q
    have he' : (n : Int)+d = (q : Int)*L+2*q+L+1 := by
      have he'' : (n : Int)+d = ↑(q*(L+2) : Nat)+L+1 := by omega
      rw [he'', Int.natCast_mul, Int.natCast_add, Int.mul_add, Int.mul_comm (q : Int) ↑(2:Nat)]
      rfl
    unfold l at hl'
    unfold a at ha'
    unfold u at hu
    unfold v at hv
    omega
  have hx : s = 0 → mark X ≤ X.toNat := by
    intro h
    apply side_positive
    have := (r.pair (show i-q < i+q by omega)).2.2
    unfold X
    omega
  have hy : s = 0 → mark Y ≤ Y.toNat := by
    intro h
    apply side_positive
    have := (r.pair (show i < i+q+q by omega)).2.2
    unfold Y
    omega
  have pay := exception_charge r.size (by rcases hp with h|h; exact .inr h.1; exact .inl h.1) hd hb
    (by unfold mark; split <;> omega) (by unfold mark; split <;> omega)
    hX hY hx hy hp
  exact pay_short r.pos (by omega) hp pay

private theorem local_surplus {L n q d P m : Nat} {x f g : Int → Int}
    (r : Row L n x) (c : Row.Cuts n x f g) (hq : 0 < q)
    (he : n+d=q*(L+2)+L+1) (hp : (d=2 ∧ P=L ∧ m=2) ∨ (d=1 ∧ P=2*L+1 ∧ m=3))
    (i : Int) :
    2*↑(m*n-P : Nat) + 2*surplus P m (x (i+q)-x i-n) ≤
      2*(m : Int)*(x (i+q)-x i) +
      surplus P m (x i-x (i-q)-n) + surplus P m (x (i+q+q)-x (i+q)-n) := by
  by_cases hs : x (i+q)-x i < n
  · have hz : surplus P m (x (i+q)-x i-n) = 0 := by
      unfold surplus mark
      rw [ite_eq_right (by omega), show (x (i+q)-x i-n).toNat = 0 by omega]
      simp
    rw [hz, Int.mul_zero, Int.add_zero]
    exact short_surplus r c hq he hp i hs
  · have hn := r.pos
    have h1 : 0 ≤ surplus P m (x i-x (i-q)-n) := by unfold surplus; omega
    have h2 : 0 ≤ surplus P m (x (i+q+q)-x (i+q)-n) := by unfold surplus; omega
    have hs' : surplus P m (x (i+q)-x i-n) = ↑(P + m*(x (i+q)-x i-n).toNat : Nat) := by
      unfold surplus mark
      rw [ite_eq_left (by omega), Nat.one_mul]
    rw [hs']
    rcases hp with ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ <;> omega

/-- Exact density obstruction for the two uppermost nontrivial residues.
    No periodicity is imposed on the multicoloring. -/
theorem edge_lower {L n q b k d P m : Nat} (hL : 5 ≤ L) (hq : 0 < q)
    (he : n+d=q*(L+2)+L+1) (hp : (d=2 ∧ P=L ∧ m=2) ∨ (d=1 ∧ P=2*L+1 ∧ m=3))
    (hc : Multi L n b k) : (m*n-P)*b ≤ k*(m*q) := by
  have hn : L < n := by
    have hm := Nat.mul_le_mul_right (L+2) (show 1 ≤ q by omega)
    rw [Nat.one_mul] at hm
    omega
  apply density_transfer hn hc
  intro N T x _ hper hsep
  have r : Row L n x := ⟨hL,hn,hsep⟩
  obtain ⟨f,g,c⟩ := r.cuts
  let R (i : Int) := surplus P m (x (i+q)-x i-n)
  have hr (i : Int) : R (i+N) = R i := by
    unfold R
    rw [show i+N+q = i+q+N by omega, hper, hper, Int.add_sub_add_right]
  apply cyclic_charge hper hr
  intro i
  unfold R
  rw [Int.sub_add_cancel]
  exact local_surplus r c hq he hp i

end Spike
