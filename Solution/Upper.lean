import Spike.Arc
import Spike.Fold

namespace Spike

/- Choose the multiple of P by parity before dividing the increment by two. -/
private theorem half_arc {P s d u q : Int} (hs : 2*s = P-u) (a : Int)
    (ha : (d-a) % 2 = 0) (lo : 4*q ≤ a*P - u*d) (hi : a*P - u*d + 4*q ≤ 2*P) :
    ∃ e z : Int, d*s = e + P*z ∧ 2*q ≤ e ∧ e+2*q ≤ P := by
  let z := (d-a)/2
  have hz : 2*z = d-a := by unfold z; omega
  have he : 2*(d*s - P*z) = a*P - u*d := by
    rw [show 2*(d*s - P*z) = d*(2*s) - P*(2*z) by grind, hs, hz]
    grind
  exact ⟨d*s - P*z, z, by omega, by omega, by omega⟩

private theorem half_steps {L P q E d : Int}
    (hL : 5 ≤ L) (ho : L % 2 = 1) (hq : 0 < q)
    (hE : E = q*(L+2)) (hP : P = 2*E + L-2)
    (hd : (0 < d ∧ d < L) ∨ (E-1 ≤ d ∧ d ≤ E+L-2) ∨ d = P-1) :
    ∃ e z : Int, d*((P-(2*q+1))/2) = e + P*z ∧ 2*q ≤ e ∧ e+2*q ≤ P := by
  let u := 2*q+1
  let s := (P-u)/2
  have hu : u = 2*q+1 := rfl
  have hp : 0 ≤ u := by omega
  have hs : 2*s = P-u := by unfold s; omega
  have hpp : u*(L+2) = P+4 := by rw [hu, hP, hE]; grind
  have hl := Int.mul_le_mul_of_nonneg_left (show 7 ≤ L+2 by omega) hp
  rw [hpp, Int.mul_comm u 7] at hl
  rcases hd with h|h|h
  · have hlo := Int.mul_le_mul_of_nonneg_left (show 1 ≤ d by omega) hp
    rw [Int.mul_one] at hlo
    by_cases hh : d % 2 = 0
    · have hlo' := Int.mul_le_mul_of_nonneg_left (show 2 ≤ d by omega) hp
      rw [Int.mul_comm u 2] at hlo'
      have hhi := Int.mul_le_mul_of_nonneg_left (show d+3 ≤ L+2 by omega) hp
      rw [Int.mul_add, Int.mul_comm u 3, hpp] at hhi
      exact half_arc hs 2 (by omega) (by omega) (by omega)
    · have hhi := Int.mul_le_mul_of_nonneg_left (show d+4 ≤ L+2 by omega) hp
      rw [Int.mul_add, Int.mul_comm u 4, hpp] at hhi
      exact half_arc hs 1 (by omega) (by omega) (by omega)
  · have shift : u*E = q*P + 4*q := by rw [hu, hP, hE]; grind
    have hhi := Int.mul_le_mul_of_nonneg_left (show d+4 ≤ E+(L+2) by omega) hp
    rw [Int.mul_add, Int.mul_comm u 4, Int.mul_add u E, shift, hpp] at hhi
    by_cases hh : (d-q) % 2 = 0
    · have hpar : E % 2 = q % 2 := by
        rw [hE, Int.mul_emod, show (L+2) % 2 = 1 by omega, Int.mul_one]
        omega
      have hlo := Int.mul_le_mul_of_nonneg_left (show E ≤ d by omega) hp
      rw [shift] at hlo
      apply half_arc hs (q+2) (by omega) <;> rw [Int.add_mul] <;> omega
    · have hlo := Int.mul_le_mul_of_nonneg_left (show E ≤ d+1 by omega) hp
      rw [shift, Int.mul_add, Int.mul_one] at hlo
      apply half_arc hs (q+1) (by omega) <;> rw [Int.add_mul] <;> omega
  · refine ⟨P-s, s-1, ?_, by omega, by omega⟩
    change d*s = _
    rw [h]
    grind

/-- The penultimate nontrivial residue. The multiplier is (P-2q-1)/2. -/
theorem half_upper {L n q k : Nat} (hL : 5 ≤ L) (ho : L % 2 = 1)
    (hq : 0 < q) (he : n = q*(L+2)+(L-1)) (hk : 2*n-L ≤ k*(2*q)) : Can L n k := by
  let P := 2*n-L
  let E := q*(L+2)
  have hn : n = E+(L-1) := he
  have hp : (P : Int) = 2*E + L-2 := by unfold P; omega
  have hE : (E : Int) = (q : Int)*(L+2) := by
    unfold E
    rw [Int.natCast_mul, Int.natCast_add]
    rfl
  apply arc_bins (((P : Int)-(2*q+1))/2) (by omega) (by omega) hk
  intro d hd
  rw [Int.natCast_mul]
  exact half_steps (by omega) (by omega) (by omega) hE hp (by unfold Ban at hd; omega)

private theorem third_steps {L P q E d : Int}
    (hL : 5 ≤ L) (hq : 0 < q) (hE : E = q*(L+2)) (hP : P = 3*E + L-1)
    (hd : (0 < d ∧ d < L) ∨ (E ≤ d ∧ d ≤ E+L-1) ∨ d = P-E) :
    ∃ e z : Int, d*(3*q+1) = e + P*z ∧ 3*q ≤ e ∧ e+3*q ≤ P := by
  let s := 3*q+1
  have hs : s = 3*q+1 := rfl
  have hpos : 0 ≤ s := by omega
  have hpp : s*(L+2) = P+3 := by rw [hs, hP, hE]; grind
  have hl := Int.mul_le_mul_of_nonneg_left (show 7 ≤ L+2 by omega) hpos
  rw [hpp, Int.mul_comm s 7] at hl
  have shift : s*E = q*P + 3*q := by rw [hs, hP, hE]; grind
  change ∃ e z : Int, d*s = e + P*z ∧ _
  rw [Int.mul_comm d s]
  rcases hd with h|h|h
  · have hlo := Int.mul_le_mul_of_nonneg_left (show 1 ≤ d by omega) hpos
    rw [Int.mul_one] at hlo
    have hhi := Int.mul_le_mul_of_nonneg_left (show d+3 ≤ L+2 by omega) hpos
    rw [Int.mul_add, Int.mul_comm s 3, hpp] at hhi
    exact ⟨s*d, 0, by simp, by omega, by omega⟩
  · have hlo := Int.mul_le_mul_of_nonneg_left h.1 hpos
    rw [shift] at hlo
    have hhi := Int.mul_le_mul_of_nonneg_left (show d+3 ≤ E+(L+2) by omega) hpos
    rw [Int.mul_add, Int.mul_comm s 3, Int.mul_add s E, shift, hpp] at hhi
    exact ⟨s*d-q*P, q, by rw [Int.mul_comm P q]; omega, by omega, by omega⟩
  · refine ⟨P-3*q, s-q-1, ?_, by omega, by omega⟩
    rw [h, Int.mul_sub, shift]
    grind

/-- The last nontrivial residue. The multiplier is 3q+1. -/
theorem third_upper {L n q k : Nat} (hL : 5 ≤ L) (hq : 0 < q)
    (he : n = q*(L+2)+L) (hk : 3*n-2*L-1 ≤ k*(3*q)) : Can L n k := by
  let P := 3*n-2*L-1
  let E := q*(L+2)
  have hn : n = E+L := he
  have hp : (P : Int) = 3*E + L-1 := by unfold P; omega
  have hE : (E : Int) = (q : Int)*(L+2) := by
    unfold E
    rw [Int.natCast_mul, Int.natCast_add]
    rfl
  apply arc_bins (3*q+1) (by omega) (by omega) hk
  intro d hd
  rw [Int.natCast_mul]
  exact third_steps (by omega) (by omega) hE hp (by unfold Ban at hd; omega)

/- The scaling argument is adapted from Spike.Scale. Here the modulus
   and multiplier are independent of the forbidden interval endpoints. -/
private theorem both_arcs {P t d : Nat} {s : Int}
    (ht : 0 < t) (hstep : ∃ e z : Int,
      d*s = e + P*z ∧ (t : Int) ≤ e ∧ e+t ≤ P) (x : Int) :
    let u := (x*s % P).toNat
    let v := ((x+d)*s % P).toNat
    (u+t ≤ v ∧ v+t ≤ u+P) ∨ (v+t ≤ u ∧ u+t ≤ v+P) := by
  obtain ⟨e, z, h, he, he'⟩ := hstep
  have hn : (0 : Int) < P := by omega
  have hlo := Int.emod_nonneg (x*s) (show (P : Int) ≠ 0 by omega)
  have hhi := Int.emod_lt_of_pos (x*s) hn
  have hv : (x+d)*s % P = (x*s % P + e) % P := by
    rw [Int.add_mul, h, ← Int.add_assoc, Int.add_mul_emod_self_left]
    rw [Int.add_emod (x*s % P), Int.emod_emod, ← Int.add_emod]
  dsimp only
  rw [hv]
  by_cases hw : x*s % P + e < P
  · rw [Int.emod_eq_of_lt (by omega) hw]
    omega
  · rw [← Int.sub_emod_right (x*s % P + e) P,
        Int.emod_eq_of_lt (a := x*s % P + e - P) (by omega) (by omega)]
    omega

/- Rounding a scaled arc preserves the two required inequalities. -/
private theorem rescale_arcs {u v n t b k : Nat} (ht : 0 < t) (hsize : n*b ≤ k*t)
    (ha : u+t ≤ v) (hb : v+t ≤ u+n) :
    u*b/t+b ≤ v*b/t ∧ v*b/t+b ≤ u*b/t+k := by
  constructor
  · rw [← Nat.add_mul_div_left (u*b) b ht]
    exact Nat.div_le_div_right (by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right b ha)
  · rw [← Nat.add_mul_div_left (v*b) b ht, ← Nat.add_mul_div_right (u*b) k ht]
    apply Nat.div_le_div_right
    have hs := Nat.mul_le_mul_right b hb
    rw [Nat.add_mul, Nat.add_mul] at hs
    omega

private theorem apart_modulo {a b k : Nat} (ha : a < b) (hb : b < a+k) :
    a % k ≠ b % k := by
  have hk : 0 < k := by omega
  have hm := Nat.mod_lt a hk
  have e : b % k = (a % k + (b-a)) % k := by
    rw [Nat.mod_add_mod, Nat.add_sub_of_le (by omega)]
  rw [e]
  by_cases h : a % k + (b-a) < k
  · rw [Nat.mod_eq_of_lt h]
    omega
  · rw [Nat.mod_eq_sub_mod (show a % k + (b-a) ≥ k by omega),
        Nat.mod_eq_of_lt (a := a % k + (b-a) - k) (by omega)]
    omega

private theorem scale_bins {L n P t b k : Nat} (s : Int) (ht : 0 < t)
    (hL : 5 ≤ L) (hsize : P*b ≤ k*t)
    (hstep : ∀ d : Nat, Ban L n d → ∃ e z : Int,
      d*s = e + P*z ∧ (t : Int) ≤ e ∧ e+t ≤ P) :
    Multi L n b k := by
  have htn : t ≤ P := by
    obtain ⟨_,_,_,hl,hh⟩ := hstep 1 (.inl ⟨by omega, by omega⟩)
    omega
  have hbk : b ≤ k := by
    have h := Nat.mul_le_mul_right b htn
    rw [Nat.mul_comm t b] at h
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans h hsize) ht
  let g (x : Int) := (x*s % P).toNat * b / t
  refine ⟨fun x i => (g x + i) % k, ?_, ?_, ?_⟩
  · intro x i hi
    exact Nat.mod_lt _ (by omega)
  · intro x i j hi hj he
    rcases Nat.lt_trichotomy i j with h | h | h
    · exact False.elim (apart_modulo (a := g x + i) (b := g x + j)
        (by omega) (by omega) he)
    · exact h
    · exact False.elim (apart_modulo (a := g x + j) (b := g x + i)
        (by omega) (by omega) he.symm)
  · intro x d i j hd hi hj
    dsimp only
    rcases both_arcs ht (hstep d hd) x with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · have h : g x + b ≤ g (x+d) ∧ g (x+d) + b ≤ g x + k :=
        rescale_arcs ht hsize h₁ h₂
      exact apart_modulo (by omega) (by omega)
    · have h : g (x+d) + b ≤ g x ∧ g x + b ≤ g (x+d) + k :=
        rescale_arcs ht hsize h₁ h₂
      exact (apart_modulo (by omega) (by omega)).symm

/-- The penultimate nontrivial residue. For multicolorings the multiplier is (P-2q-1)/2. -/
theorem half_multi {L n q b k : Nat} (hL : 5 ≤ L) (ho : L % 2 = 1)
    (hq : 0 < q) (he : n = q*(L+2)+(L-1)) (hk : (2*n-L)*b ≤ k*(2*q)) : Multi L n b k := by
  let P := 2*n-L
  let E := q*(L+2)
  have hn : n = E+(L-1) := he
  have hp : (P : Int) = 2*E + L-2 := by unfold P; omega
  have hE : (E : Int) = (q : Int)*(L+2) := by
    unfold E
    rw [Int.natCast_mul, Int.natCast_add]
    rfl
  apply scale_bins (((P : Int)-(2*q+1))/2) (by omega) hL hk
  intro d hd
  rw [Int.natCast_mul]
  exact half_steps (by omega) (by omega) (by omega) hE hp (by unfold Ban at hd; omega)

/-- The last nontrivial residue. For multicolorings the multiplier is 3q+1. -/
theorem third_multi {L n q b k : Nat} (hL : 5 ≤ L) (hq : 0 < q)
    (he : n = q*(L+2)+L) (hk : (3*n-2*L-1)*b ≤ k*(3*q)) : Multi L n b k := by
  let P := 3*n-2*L-1
  let E := q*(L+2)
  have hn : n = E+L := he
  have hp : (P : Int) = 3*E + L-1 := by unfold P; omega
  have hE : (E : Int) = (q : Int)*(L+2) := by
    unfold E
    rw [Int.natCast_mul, Int.natCast_add]
    rfl
  apply scale_bins (3*q+1) (by omega) hL hk
  intro d hd
  rw [Int.natCast_mul]
  exact third_steps (by omega) (by omega) hE hp (by unfold Ban at hd; omega)

end Spike
