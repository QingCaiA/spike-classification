import Solution.Checker
namespace Spike.Line
open Spike.Trace

/- Edge constants are drawn from {0,129,161,289,291}. The slopes
   make one tree apply to every nonnegative parameter. -/
def rate (w : Nat) : Nat := if w=0 then 0 else if w=129 then 560 else if w=161 then 700 else 1260

def Stored (u M s : Nat) (x : Nat → Nat) :=
  ∀ r, let e := read s r
       dst e ≤ M ∧ src e ≤ M ∧ x (src e) + gain e + rate (gain e)*u ≤ x (dst e) + cost e + rate (cost e)*u

def Bad (M s : Nat) :=
  ∀ u : Nat,
  ∀ x, Valid (31+140*u) (161+700*u) (39+172*u) M x → Stored u M s x → False

private theorem push {x : Nat → Nat} {u M s a b c d : Nat} (z : Stored u M s x)
    (hm : M < 256) (ha : a ≤ M) (hb : b ≤ M) (hc : c < 1024) (hd : d < 1024)
    (he : x a+c+rate c*u ≤ x b+d+rate d*u) :
    Stored u M (68719476736*s + (a+256*b+65536*c+67108864*d)) x := by
  have limit : a+256*b+65536*c+67108864*d < 68719476736 := by omega
  intro r
  dsimp only
  cases r with
  | zero =>
    simp only [Trace.read, Nat.mul_zero, Nat.shiftRight_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt limit]
    rw [show src (a+256*b+65536*c+67108864*d) = a by unfold src; omega,
        show dst (a+256*b+65536*c+67108864*d) = b by unfold dst; omega,
        show gain (a+256*b+65536*c+67108864*d) = c by unfold gain; omega,
        show cost (a+256*b+65536*c+67108864*d) = d by unfold cost; omega]
    exact ⟨hb,ha,he⟩
  | succ r =>
    have hh : (68719476736*s + (a+256*b+65536*c+67108864*d)) >>> 36 = s := by
      rw [Nat.shiftRight_eq_div_pow, show (2:Nat)^36 = 68719476736 by decide,
        Nat.mul_add_div (by decide), Nat.div_eq_of_lt limit, Nat.add_zero]
    unfold Trace.read
    rw [Nat.mul_succ, Nat.add_comm (36*r), Nat.shiftRight_add, hh]
    exact z r


theorem fork {M s : Nat} (i j t : Nat)
    (ok : M < 256 ∧ i < j ∧ j ≤ M)
    (left : Bad M (plus 31 161 s i j t)) (right : Bad M (minus 31 161 s i j t)) :
    Bad M s := by
  intro u x v z
  have hgap := v.2.2 i j ok.2.1 ok.2.2
  have q : x i ≤ x j := by omega
  let c := upper 31 161 t
  let d := lower 31 161 t
  have bounds : c < 1024 ∧ d < 1024 ∧
      (x i + c + rate c*u ≤ x j ∨ x j ≤ x i + d + rate d*u) := by
    unfold Ban at hgap
    by_cases b : t = 0
    · have ec : c = 161 := by simp [c, upper, b]
      have ed : d = 129 := by simp [d, lower, b]
      rw [ec, ed, show rate 161 = 700 by decide, show rate 129 = 560 by decide]
      omega
    · have ec : c = 291 := by simp [c, upper, b]
      have ed : d = 289 := by simp [d, lower, b]
      rw [ec, ed, show rate 291 = 1260 by decide, show rate 289 = 1260 by decide]
      omega
  rcases bounds.2.2 with a|a
  · exact left u x v (push (d := 0) z ok.1 (by omega : i ≤ M) (by omega : j ≤ M)
      bounds.1 (by decide) (by simpa [rate] using a))
  · exact right u x v (push (c := 0) z ok.1 (by omega : j ≤ M) (by omega : i ≤ M)
      (by decide) bounds.2.1 (by simpa [rate] using a))

def walkTest (s start : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, i, a, b, c, d =>
    if start = 0 then decide (39*i+b < a ∧ 172*i+d ≤ c)
    else decide (start=i ∧ b<a ∧ d≤c)
  | k+1, w, i, a, b, c, d =>
    let e := read s (w%512)
    decide (i ≤ src e) &&
      walkTest s start k (w >>> 9) (dst e) (a + 31*(src e-i) + gain e) (b + cost e)
        (c + 140*(src e-i) + rate (gain e)) (d + rate (cost e))


private theorem walk {x : Nat → Nat} {u M s : Nat}
    (v : Valid (31+140*u) (161+700*u) (39+172*u) M x)
    (z : Stored u M s x) (start k w i a b c d : Nat) (hi : i ≤ M)
    (ha : x start + a + c*u ≤ x i + b + d*u)
    (p : walkTest s start k w i a b c d = true) : False := by
  induction k generalizing w i a b c d with
  | zero =>
    rw [walkTest] at p
    split at p
    · simp only [decide_eq_true_eq] at p
      have h := Nat.mul_le_mul_right u p.2
      rw [Nat.add_mul,Nat.mul_assoc, Nat.mul_comm i u, ← Nat.mul_assoc] at h
      have hi' := v.2.1 i hi
      rw [Nat.add_mul] at hi'
      omega
    · simp only [decide_eq_true_eq] at p
      have h := Nat.mul_le_mul_right u p.2.2
      rw [p.1] at ha
      omega
  | succ k ih =>
    simp only [walkTest,Bool.and_eq_true,decide_eq_true_eq] at p
    let e := Trace.read s (w%512)
    have he : dst e ≤ M ∧ src e ≤ M ∧
        x (src e)+gain e+rate (gain e)*u ≤ x (dst e)+cost e+rate (cost e)*u := z _
    have gap : x i + (31+140*u)*(src e-i) ≤ x (src e) := by
      by_cases hj : i = src e
      · simp [hj]
      exact (v.2.2 i _ (Nat.lt_of_le_of_ne p.1 hj) he.2.1).1
    rw [Nat.add_mul,Nat.mul_assoc, Nat.mul_comm u, ← Nat.mul_assoc] at gap
    apply ih _ _ (a+31*(src e-i)+gain e) (b+cost e) (c+140*(src e-i)+rate (gain e))
      (d+rate (cost e)) he.1 _ p.2
    simp only [Nat.add_mul]
    omega

def test (M : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | fuel+1, s, w =>
    let k := w / 131072 % 1048576
    if k = 0 then decide (w%256 ≤ M) && walkTest s (w%256) (w/256%512) (w >>> 37) (w%256) 0 0 0 0
    else
      let i := w%256
      let j := w/256%256
      let t := w/65536%2
      decide (M < 256 ∧ i < j ∧ j ≤ M) &&
        test M fuel (plus 31 161 s i j t) (w >>> 37) &&
        test M fuel (minus 31 161 s i j t) (w >>> k)

theorem verify {M s : Nat} (fuel data : Nat)
    (hpass : test M fuel s data = true) : Bad M s := by
  induction fuel generalizing s data with
  | zero => contradiction
  | succ k ih =>
    rw [test] at hpass
    dsimp only at hpass
    split at hpass
    · intro u x v z
      simp only [Bool.and_eq_true,decide_eq_true_eq] at hpass
      exact walk v z _ _ _ _ 0 0 0 0 hpass.1 (by simp) hpass.2
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hpass
      exact fork _ _ _ hpass.1.1 (ih _ hpass.1.2) (ih _ hpass.2)

theorem empty {M : Nat} (bad : Bad M 0) (u : Nat) (x : Nat → Nat)
    (v : Valid (31+140*u) (161+700*u) (39+172*u) M x) : False := by
  apply bad u x v
  intro r
  simp [Trace.read, src, dst, gain, cost]

end Spike.Line
