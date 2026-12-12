import Solution.Rectangle
import Spike.SquareFold

namespace Spike.Rectangle

def point (U : Nat) (A B : Int) (i : Nat) : Int :=
  A*↑(i%U) + B*↑(i/U)

def member (U V P : Nat) (A B x : Int) : Prop :=
  ∃ i : Nat, i < U*V ∧ x%P = point U A B i % P

def offset (U P : Nat) (A B z : Int) (i : Nat) : Nat :=
  ((point U A B i - z) % P).toNat

def offsets (U V P : Nat) (A B z : Int) : List Nat :=
  (List.range (U*V)).map (offset U P A B z)

variable {L n U V P : Nat} {A B : Int}

theorem periodic (U V P : Nat) (A B x : Int) :
    member U V P A B (x+P) ↔ member U V P A B x := by
  simp only [member, Int.add_emod_right]

private theorem diff (hc : certified L n U V P A B) (hu : 0 < U)
    {i j : Nat} (hi : i < U*V) (hj : j < U*V) :
    let d := (point U A B j - point U A B i) % P
    (d=0 → i=j) ∧ ¬ Ban L n d.toNat := by
  rw [Nat.mul_comm] at hi hj
  have hi₁ := Nat.mod_lt i hu
  have hj₁ := Nat.mod_lt j hu
  have hi₂ := (Nat.div_lt_iff_lt_mul hu).mpr hi
  have hj₂ := (Nat.div_lt_iff_lt_mul hu).mpr hj
  have ci : 0 ≤ ((i/U : Nat) : Int) := Int.natCast_nonneg _
  have cj : 0 ≤ ((j/U : Nat) : Int) := Int.natCast_nonneg _
  have h := hc (↑(j%U) - ↑(i%U)) (↑(j/U) - ↑(i/U)) (by omega) (by omega)
    (by omega) (by omega)
  have e : point U A B j - point U A B i =
      A*(↑(j%U) - ↑(i%U)) + B*(↑(j/U) - ↑(i/U)) := by
    unfold point
    rw [Int.mul_sub, Int.mul_sub]
    omega
  rw [← e] at h
  refine ⟨fun he => ?_, h.2⟩
  obtain ⟨h₁,h₂⟩ := h.1 he
  have eq := Nat.mod_add_div j U
  rw [show j%U = i%U by omega, show j/U = i/U by omega, Nat.mod_add_div] at eq
  exact eq

private theorem sub_eq {x y z t : Int} (hx : x%P = z%P) (hy : y%P = t%P) :
    (y-x)%P = (t-z)%P := by
  rw [Int.sub_emod, hy, hx, ← Int.sub_emod]

theorem independent (hc : certified L n U V P A B) (hu : 0 < U) (hl : L < n)
    (hp : 2*n ≤ P) {x : Int} {d : Nat} (hd : Ban L n d) :
    member U V P A B x → ¬ member U V P A B (x+d) := by
  rintro ⟨i,hi,he⟩ ⟨j,hj,he'⟩
  have h := (diff hc hu hi hj).2
  have hd' : (d : Int) < P := by unfold Ban at hd; omega
  rw [← sub_eq he he', show x+d-x = (d : Int) by omega,
    Int.emod_eq_of_lt (by omega) hd', Int.toNat_natCast] at h
  exact h hd

private theorem offset_spec (hp : 0 < P) (U : Nat) (A B z : Int) (i : Nat) :
    offset U P A B z i < P ∧ (z+offset U P A B z i)%P = point U A B i % P := by
  unfold offset
  have h₁ := Int.emod_nonneg (point U A B i-z) (show (P : Int) ≠ 0 by omega)
  have h₂ := Int.emod_lt_of_pos (point U A B i-z) (show 0 < (P : Int) by omega)
  refine ⟨by omega, ?_⟩
  rw [Int.toNat_of_nonneg h₁, Int.add_emod_emod, show z+(point U A B i-z) = point U A B i by omega]

private theorem injective (hc : certified L n U V P A B) (hu : 0 < U)
    (hp : 0 < P) (z : Int) {i j : Nat} (hi : i < U*V) (hj : j < U*V)
    (he : offset U P A B z i = offset U P A B z j) : i=j := by
  apply (diff hc hu hi hj).1
  rw [← sub_eq (offset_spec hp U A B z i).2 (offset_spec hp U A B z j).2, he]
  simp

/-- In every period starting at z the displayed list enumerates the
occupied offsets exactly once. -/
theorem count (hc : certified L n U V P A B) (hu : 0 < U)
    (hp : 0 < P) (z : Int) :
    let l := offsets U V P A B z
    l.Nodup ∧ l.length = U*V ∧
      ∀ r : Nat, r ∈ l ↔ r < P ∧ member U V P A B (z+r) := by
  dsimp only [offsets]
  refine ⟨?_, by simp, ?_⟩
  · unfold List.Nodup
    rw [List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ List.nodup_range
    intro i j hi hj hne he
    exact hne (injective hc hu hp z (List.mem_range.mp hi) (List.mem_range.mp hj) he)
  · intro r
    rw [List.mem_map]
    constructor
    · rintro ⟨i,hi,rfl⟩
      have h := offset_spec hp U A B z i
      exact ⟨h.1, i, List.mem_range.mp hi, h.2⟩
    · rintro ⟨hr,i,hi,he⟩
      refine ⟨i,List.mem_range.mpr hi,?_⟩
      unfold offset
      rw [← sub_eq (show z%P = z%P from rfl) he, show z+r-z = (r : Int) by omega,
        Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]

/-- Use every translate as a color. -/
theorem multi (hc : certified L n U V P A B) (hu : 0 < U) (hl : L < n)
    (hp : 0 < P) (hn : 2*n ≤ P) : Multi L n (U*V) P := by
  refine ⟨offset U P A B, fun x i _ => (offset_spec hp U A B x i).1,
    fun x _ _ hi hj => injective hc hu hp x hi hj, ?_⟩
  intro x d i j hd hi hj he
  have h := (offset_spec hp U A B (x+d) j).2
  rw [← he, show x+d+offset U P A B x i = x+offset U P A B x i+d by omega] at h
  exact independent hc hu hl hn hd ⟨i,hi,(offset_spec hp U A B x i).2⟩ ⟨j,hj,h⟩

/-- Translating the rectangle yields a fold coloring of the actual square. -/
theorem square_of_certified {m a : Nat} (hm : 2 ≤ m) (ha : m < a)
    (hu : 0 < U) (hp : 2*(a+m+1) ≤ P)
    (hc : certified (2*m+1) (a+m+1) U V P A B) :
    SquareMulti m a (U*V) P :=
  (fold_bridge hm ha).mpr (multi hc hu (by omega) (by omega) hp)

/-- The periodic lift and every translate of it are independent in the
actual square. Each period contains exactly U times V occupied positions. -/
theorem square_independent {m a : Nat} (hm : 2 ≤ m) (ha : m < a)
    (hu : 0 < U) (hp : 2*(a+m+1) ≤ P)
    (hc : certified (2*m+1) (a+m+1) U V P A B) :
    let S := member U V P A B
    (∀ x : Int, S (x+P) ↔ S x) ∧
    (∀ x y t : Int, SquareAdj m a x y → S (x+t) → ¬ S (y+t)) ∧
    (∀ z : Int, let l := offsets U V P A B z
       l.Nodup ∧ l.length = U*V ∧
       ∀ r : Nat, r ∈ l ↔ r < P ∧ S (z+r)) := by
  refine ⟨periodic U V P A B, ?_, count hc hu (by omega)⟩
  intro x y t hadj hx hy
  have hd := (square_adj_iff hm ha x y).mp hadj
  by_cases hxy : x ≤ y
  · have h := independent hc hu (by omega) hp hd hx
    rw [show x+t+((x-y).natAbs : Int) = y+t by omega] at h
    exact h hy
  · have h := independent hc hu (by omega) hp hd hy
    rw [show y+t+((x-y).natAbs : Int) = x+t by omega] at h
    exact h hx

/-- A periodic independent set with more than 1/16 of the positions. -/
theorem obstruction :
    let S := member 28 19 8504 309 456
    (∀ x : Int, S (x+8504) ↔ S x) ∧
    (∀ (x : Int) (d : Nat), Ban 13 161 d → S x → ¬ S (x+d)) ∧
    (∀ z : Int, let l := offsets 28 19 8504 309 456 z
       l.Nodup ∧ l.length = 532 ∧ 8504 < 16*l.length ∧
       ∀ r : Nat, r ∈ l ↔ r < 8504 ∧ S (z+r)) := by
  refine ⟨periodic 28 19 8504 309 456, fun _ _ hd =>
    independent density (by decide) (by decide) (by decide) hd, ?_⟩
  intro z
  obtain ⟨a,b,c⟩ := count density (by decide) (by decide) z
  exact ⟨a,b,by rw [b]; decide,c⟩

/-- On the original graph, folding beats the proposed density obstruction. -/
theorem folded_counterexample :
    SquareMulti 6 154 532 8504 ∧ 0 < (532 : Nat) ∧
    8504 < (16 : Nat)*532 ∧ 10*8504 < (161 : Nat)*532 := by
  refine ⟨?_, by decide⟩
  apply (fold_bridge (by decide) (by decide)).mpr
  exact multi density (by decide) (by decide) (by decide) (by decide)

end Spike.Rectangle
