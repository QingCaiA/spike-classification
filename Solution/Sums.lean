import Std

namespace Spike

/-- Sum on a complete block of N consecutive indices, starting at zero. -/
def isum : Nat → (Int → Int) → Int
  | 0, _ => 0
  | N+1, f => isum N f + f N

private theorem sum_le {f g : Int → Int} (h : ∀ i, f i ≤ g i) (N : Nat) :
    isum N f ≤ isum N g := by
  induction N with
  | zero => simp [isum]
  | succ N ih =>
    rw [isum, isum]
    exact Int.add_le_add ih (h N)

private theorem sum_add (N : Nat) (f g : Int → Int) :
    isum N (fun i => f i + g i) = isum N f + isum N g := by
  induction N with
  | zero => simp [isum]
  | succ N ih =>
    rw [isum, ih, isum, isum]
    omega

private theorem sum_mul (N : Nat) (a : Int) (f : Int → Int) :
    isum N (fun i => a * f i) = a * isum N f := by
  induction N with
  | zero => simp [isum]
  | succ N ih => rw [isum, ih, isum, Int.mul_add]

private theorem sum_const (N : Nat) (a : Int) :
    isum N (fun _ => a) = a*N := by
  induction N with
  | zero => simp [isum]
  | succ N ih => rw [isum, ih, Int.natCast_succ, Int.mul_add, Int.mul_one]

private theorem telescope (N : Nat) (x : Int → Int) :
    isum N (fun i => x (i+1) - x i) = x N - x 0 := by
  induction N with
  | zero => simp [isum]
  | succ N ih =>
    rw [isum, ih, Int.natCast_succ]
    omega

/- A shift by q crosses the period boundary q times, with multiplicity. -/
private theorem sum_shift {N : Nat} {T : Int} {x : Int → Int}
    (hper : ∀ i : Int, x (i+N) = x i + T) (q : Nat) :
    isum N (fun i => x (i+q)-x i) = q*T := by
  induction q with
  | zero => simp [sum_const]
  | succ q ih =>
    have step := telescope N (fun i => x (i+q))
    rw [Int.add_comm (N : Int), hper, Int.zero_add] at step
    have h : (fun i => x (i+(q.succ : Int))-x i) =
        (fun i => (x (i+1+q)-x (i+q)) + (x (i+q)-x i)) := by
      funext i
      rw [show i+(q.succ : Int) = i+1+q by omega]
      omega
    rw [h, sum_add, step, ih, Int.natCast_succ, Int.add_mul, Int.one_mul]
    omega

private theorem periodic_sum {N : Nat} {R : Int → Int}
    (hr : ∀ i : Int, R (i+N) = R i) (q : Nat) :
    isum N (fun i => R (i+q)) = isum N R := by
  have hz := sum_shift (T := 0) (x := R) (N := N) (by simpa using hr) q
  have e : (fun i => R (i+q)) = (fun i => (R (i+q) - R i) + R i) := by
    funext i
    omega
  rw [e, sum_add, hz, Int.mul_zero, Int.zero_add]

private theorem periodic_sum_neg {N : Nat} {R : Int → Int}
    (hr : ∀ i : Int, R (i+N) = R i) (q : Nat) :
    isum N (fun i => R (i-q)) = isum N R := by
  have h : ∀ i : Int, R (i+N-q) = R (i-q) := by
    intro i
    rw [show i+N-q = i-q+N by omega, hr]
  have e := periodic_sum (N := N) (R := fun i => R (i-q)) h q
  simpa using e.symm

/-- Sum a two-sided local inequality over a period of the index sequence. -/
theorem cyclic_charge {N T q P m : Nat} {x R : Int → Int}
    (hper : ∀ i : Int, x (i+N) = x i + T)
    (hr : ∀ i : Int, R (i+N) = R i)
    (h : ∀ i : Int, 2*(P : Int) + 2*R i ≤
      2*(m : Int)*(x (i+q)-x i) + R (i-q) + R (i+q)) :
    P*N ≤ (m*q)*T := by
  have ht := sum_le h N
  rw [sum_add, sum_const, sum_mul N 2 R, sum_add, sum_add, sum_mul,
      sum_shift hper, periodic_sum_neg hr, periodic_sum hr,
      Int.mul_assoc 2 (P : Int), Int.mul_assoc 2 (m : Int),
      ← Int.mul_assoc (m : Int)] at ht
  have hh : ((P*N : Nat) : Int) ≤ (((m*q)*T : Nat) : Int) := by
    simp only [Int.natCast_mul]
    omega
  omega

end Spike
