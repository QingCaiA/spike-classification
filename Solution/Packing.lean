import Spike.Basic

namespace Spike

/-- Indices enumerate independent points in both directions. -/
structure Row (L n : Nat) (x : Int → Int) : Prop where
  size : 5 ≤ L
  pos : L < n
  sep : ∀ i j : Int, i < j → x i < x j ∧ ¬ Ban L n (x j - x i).toNat

namespace Row

variable {L n : Nat} {x : Int → Int} (h : Row L n x)
include h

theorem pair {i j : Int} (lt : i < j) :
    x i + L ≤ x j ∧ (x j + L < x i + n ∨ x i + n ≤ x j) ∧
    x j - x i + L + 1 ≠ 2*(n : Int) := by
  obtain ⟨a,b⟩ := h.sep i j lt
  unfold Ban at b
  omega

theorem span {i j : Int} (le : i ≤ j) : x i + (j-i)*L ≤ x j := by
  suffices ∀ k : Nat, x i + (k : Int)*L ≤ x (i+k) by
    simpa only [Int.toNat_of_nonneg (show 0 ≤ j-i by omega),
       show i+(j-i)=j by omega] using this (j-i).toNat
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have := (h.pair (show i+(k : Int) < i+(k.succ : Int) by omega)).1
    rw [Int.natCast_succ] at this
    rw [Int.natCast_succ, Int.add_mul, Int.one_mul]
    omega

/-- The first point at least n away on each side. -/
structure Cuts (n : Nat) (x : Int → Int) (f g : Int → Int) : Prop where
  right : ∀ i j, f i ≤ j ↔ x i + n ≤ x j
  left : ∀ i j, j ≤ g i ↔ x j + n ≤ x i

omit h in
private theorem crossing (y : Int → Int) (hs : ∀ i j, i < j → y i < y j)
    (i : Int) (N : Nat) (hp : 0 < N) :
    ∃ a, ∀ j, a ≤ j ↔ y i + N ≤ y j := by
  have ex (k : Nat) : y i + k ≤ y (i+k) := by
    induction k with
    | zero => simp
    | succ k ih => have := hs (i+k) (i+↑(k+1)) (by omega); omega
  suffices ∀ k : Nat, y i + N ≤ y (i+k) → ∃ a, ∀ j, a ≤ j ↔ y i + N ≤ y j from
    this N (ex N)
  intro k hk
  induction k with
  | zero => simp at hk; omega
  | succ k ih =>
    by_cases ht : y i + N ≤ y (i+k)
    · exact ih ht
    refine ⟨i+k.succ, fun j => ⟨fun hj => ?_,fun hj => ?_⟩⟩
    · by_cases e : i+(k.succ : Int) = j
      · rwa [← e]
      have := hs (i+↑(k+1)) j (by omega)
      omega
    · by_cases e : i+(k : Int) = j
      · rw [← e] at hj; contradiction
      by_cases hl : j < i+(k : Int)
      · have := hs j (i+k) hl; omega
      omega

theorem cuts : ∃ f g, Cuts n x f g := by
  have hp := h.pos
  have r (i : Int) := crossing x (fun a b ab => (h.sep a b ab).1) i n (by omega)
  have l (i : Int) := crossing (fun j => -x (-j)) (by
    intro a b ab
    have := (h.sep (-b) (-a) (by omega)).1
    omega) (-i) n (by omega)
  refine ⟨fun i => (r i).choose, fun i => -(l i).choose, fun i => (r i).choose_spec, ?_⟩
  intro i j
  have := (l i).choose_spec (-j)
  rw [show j ≤ -(l i).choose ↔ (l i).choose ≤ -j by omega, this]
  simp only [Int.neg_neg]
  omega

variable {f g : Int → Int} (c : Cuts n x f g)

omit h in
theorem far (c : Cuts n x f g) (i : Int) :
    x i + n ≤ x (f i) ∧ x (g i) + n ≤ x i :=
  ⟨(c.right i _).mp (Int.le_refl _), (c.left i _).mp (Int.le_refl _)⟩

include c

theorem bounds (i : Int) : g i < i ∧ i < f i := by
  have hp := h.pos
  have := c.right i i
  have := c.left i i
  omega

theorem nearR {i j : Int} (a : j < f i) : x j + L < x i + n := by
  have := c.right i j
  have hp := h.pos
  rcases Int.lt_trichotomy i j with b|b|b
  · have := (h.pair b).2.1; omega
  · subst j; omega
  · have := (h.sep _ _ b).1; omega

theorem nearL {i j : Int} (a : g i < j) : x i + L < x j + n := by
  have := c.left i j
  have hp := h.pos
  rcases Int.lt_trichotomy i j with b|b|b
  · have := (h.sep _ _ b).1; omega
  · subst j; omega
  · have := (h.pair b).2.1; omega

private theorem step (i : Int) :
    x i + L + (f (i+1)-f i) + (g (i+1)-g i) ≤ x (i+1) := by
  have hL := h.size
  have hn := h.pos
  have h₁ := (h.pair (show i < i+1 by omega)).1
  have h₂ := far c i
  have h₃ := far c (i+1)
  have h₄ := h.nearR c (show f (i+1)-1 < f (i+1) by omega)
  have h₅ := h.nearL c (show g i < g i+1 by omega)
  have hf : f (i+1) - f i > 0 → 4*(f (i+1)-f i-1) ≤ x (f (i+1)-1) - x (f i) := by
    intro p
    have a := h.span (show f i ≤ f (i+1)-1 by omega)
    have b := Int.mul_le_mul_of_nonneg_left (show (4:Int) ≤ L by omega)
      (show 0 ≤ f (i+1)-1-f i by omega)
    rw [Int.mul_comm _ 4] at b
    omega
  have hg : g (i+1) - g i > 0 → 4*(g (i+1)-g i-1) ≤ x (g (i+1)) - x (g i+1) := by
    intro p
    have a := h.span (show g i+1 ≤ g (i+1) by omega)
    have b := Int.mul_le_mul_of_nonneg_left (show (4:Int) ≤ L by omega)
      (show 0 ≤ g (i+1)-(g i+1) by omega)
    rw [Int.mul_comm _ 4] at b
    omega
  have ub : x i + L + 1 = x (i+1) → 0 < f (i+1)-f i → 0 < g (i+1)-g i → False := by
    intro he pf pg
    have := hf pf
    have := hg pg
    have lt : g (i+1) < f i := by have := h.bounds c i; have := h.bounds c (i+1); omega
    have := (h.pair lt).2.2
    omega
  have both : f (i+1) = f i+1 → g (i+1) = g i+1 → x i + L + 2 ≤ x (i+1) := by
    intro a b
    have := hf (by omega)
    have no : x i + L + 1 ≠ x (i+1) := fun e => ub e (by omega) (by omega)
    omega
  have af : f (i+1) ≤ f i ∨ f (i+1) = f i+1 ∨ f i+2 ≤ f (i+1) := by omega
  have ag : g (i+1) ≤ g i ∨ g (i+1) = g i+1 ∨ g i+2 ≤ g (i+1) := by omega
  rcases af with a|a|a <;> rcases ag with b|b|b <;> omega

theorem pack (i : Int) (q : Nat) :
    x i + (q:Int)*L + (f (i+q)-f i) + (g (i+q)-g i) ≤ x (i+q) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have := h.step c (i+q)
    rw [Int.natCast_succ, Int.add_mul, Int.one_mul, ← Int.add_assoc i]
    omega
end Row
end Spike
