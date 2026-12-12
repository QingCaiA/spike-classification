import Spike.Basic
namespace Spike.Trace

/- The forest is untrusted data. Every split is a forbidden interval,
   every leaf a positive weighted path contradicting the prefix bound. -/
def Valid (L n h M : Nat) (x : Nat → Nat) :=
  x 0 = 0 ∧ (∀ i, i ≤ M → x i ≤ h*i) ∧
    ∀ i j, i < j → j ≤ M → x i + L*(j-i) ≤ x j ∧ ¬ Ban L n (x j-x i)

def read (s r : Nat) := (s >>> (36*r)) % 68719476736

def src (e : Nat) := e % 256
def dst (e : Nat) := e / 256 % 256
def gain (e : Nat) := e / 65536 % 1024
def cost (e : Nat) := e / 67108864

def Stored (M s : Nat) (x : Nat → Nat) :=
  ∀ r, let e := read s r
       dst e ≤ M ∧ src e ≤ M ∧ x (src e) + gain e ≤ x (dst e) + cost e

def Bad (L n h M s : Nat) :=
  ∀ x, Valid L n h M x → Stored M s x → False

private theorem push {x : Nat → Nat} {M s a b c d : Nat} (z : Stored M s x)
    (hm : M < 256) (ha : a ≤ M) (hb : b ≤ M) (hc : c < 1024) (hd : d < 1024)
    (he : x a+c ≤ x b+d) :
    Stored M (68719476736*s + (a+256*b+65536*c+67108864*d)) x := by
  have limit : a+256*b+65536*c+67108864*d < 68719476736 := by omega
  intro r
  dsimp only
  cases r with
  | zero =>
    simp only [read, Nat.mul_zero, Nat.shiftRight_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt limit]
    rw [show src (a+256*b+65536*c+67108864*d) = a by unfold src; omega,
        show dst (a+256*b+65536*c+67108864*d) = b by unfold dst; omega,
        show gain (a+256*b+65536*c+67108864*d) = c by unfold gain; omega,
        show cost (a+256*b+65536*c+67108864*d) = d by unfold cost; omega]
    exact ⟨hb,ha,he⟩
  | succ r =>
    have hh : (68719476736*s + (a+256*b+65536*c+67108864*d)) >>> 36 = s := by
      rw [Nat.shiftRight_eq_div_pow, show (2:Nat)^36 = 68719476736 by decide,
        Nat.mul_add_div (by decide), Nat.div_eq_of_lt limit, Nat.add_zero]
    unfold read
    rw [Nat.mul_succ, Nat.add_comm (36*r), Nat.shiftRight_add, hh]
    exact z r

def upper (L n t : Nat) := if t = 0 then n else 2*n-L
def lower (L n t : Nat) := if t = 0 then n-L-1 else 2*n-L-2
def plus (L n s i j t : Nat) := 68719476736*s + (i+256*j+65536*upper L n t)
def minus (L n s i j t : Nat) := 68719476736*s + (j+256*i+67108864*lower L n t)

theorem fork {L n h M s : Nat} (i j t : Nat)
    (ok : L < n ∧ 2*n < 1024 ∧ M < 256 ∧ i < j ∧ j ≤ M)
    (left : Bad L n h M (plus L n s i j t)) (right : Bad L n h M (minus L n s i j t)) :
    Bad L n h M s := by
  intro x v z
  have hgap := v.2.2 i j ok.2.2.2.1 ok.2.2.2.2
  have q : x i ≤ x j := by omega
  have test : x i + upper L n t ≤ x j ∨ x j ≤ x i + lower L n t := by
    unfold Ban at hgap
    unfold upper lower
    split <;> omega
  rcases test with a|a
  · exact left x v (push (d := 0) (c := upper L n t) z ok.2.2.1
      (by omega : i ≤ M) (by omega : j ≤ M) (by unfold upper; split <;> omega) (by decide) a)
  · exact right x v (push (d := lower L n t) (c := 0) z ok.2.2.1
      (by omega : j ≤ M) (by omega : i ≤ M) (by decide) (by unfold lower; split <;> omega) a)


def path (L h s : Nat) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, i, a, b => decide (h*i+b < a)
  | k+1, w, i, a, b =>
    let e := read s (w%512)
    decide (i ≤ src e) &&
      path L h s k (w >>> 9) (dst e) (a + L*(src e-i) + gain e) (b + cost e)

private theorem walk {x : Nat → Nat} {L n h M s : Nat} (v : Valid L n h M x)
    (z : Stored M s x) (k w i a b : Nat) (hi : i ≤ M) (ha : a ≤ x i+b)
    (p : path L h s k w i a b = true) : False := by
  induction k generalizing w i a b with
  | zero =>
    simp only [path, decide_eq_true_eq] at p
    have := v.2.1 i hi
    omega
  | succ k ih =>
    simp only [path,Bool.and_eq_true,decide_eq_true_eq] at p
    let e := read s (w%512)
    have he : dst e ≤ M ∧ src e ≤ M ∧ x (src e) + gain e ≤ x (dst e) + cost e := z _
    have gap : x i + L*(src e-i) ≤ x (src e) := by
      by_cases h : i = src e
      · simp [h]
      exact (v.2.2 i _ (Nat.lt_of_le_of_ne p.1 h) he.2.1).1
    exact ih _ _ (a+L*(src e-i)+gain e) (b+cost e) he.1 (by omega) p.2


/- Nonzero high field gives the bit offset of the right child.
   Otherwise the low field encodes a path length. -/
def test (L n h M : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | fuel+1, s, w =>
    let k := w / 131072 % 1048576
    if k = 0 then path L h s (w%131072) (w >>> 37) 0 0 0
    else
      let i := w%256
      let j := w/256%256
      let t := w/65536%2
      decide (L < n ∧ 2*n < 1024 ∧ M < 256 ∧ i < j ∧ j ≤ M) &&
        test L n h M fuel (plus L n s i j t) (w >>> 37) &&
        test L n h M fuel (minus L n s i j t) (w >>> k)

theorem verify {L n h M s : Nat} (fuel data : Nat)
    (hpass : test L n h M fuel s data = true) : Bad L n h M s := by
  induction fuel generalizing s data with
  | zero => contradiction
  | succ k ih =>
    rw [test] at hpass
    dsimp only at hpass
    split at hpass
    · intro x v z
      exact walk v z _ _ 0 0 0 (by omega) (by omega) hpass
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hpass
      exact fork _ _ _ hpass.1.1 (ih _ hpass.1.2) (ih _ hpass.2)

theorem empty {L n h M : Nat} (bad : Bad L n h M 0) (x : Nat → Nat) (v : Valid L n h M x) :
    False := by
  apply bad x v
  intro r
  simp [read, src, dst, gain, cost]

end Spike.Trace
