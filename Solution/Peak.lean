import Solution.Density

namespace Spike

private theorem finite_peak (w : Nat → Int) (N : Nat) :
    ∃ a, ∀ i, i ≤ N → w i ≤ w a := by
  induction N with
  | zero =>
    refine ⟨0, fun i hi => ?_⟩
    rw [show i = 0 by omega]
    omega
  | succ N ih =>
    obtain ⟨a,ha⟩ := ih
    by_cases h : w (N+1) ≤ w a
    · refine ⟨a, fun i hi => ?_⟩
      by_cases hs : i = N+1
      · rwa [hs]
      · exact ha i (by omega)
    · refine ⟨N+1, fun i hi => ?_⟩
      by_cases hs : i = N+1
      · rw [hs]; omega
      · have := ha i (by omega); omega

private theorem periodic_peak {N : Nat} {w : Nat → Int}
    (hn : 0 < N) (hp : ∀ i, w (i+N) = w i) :
    ∃ a, ∀ i, w i ≤ w a := by
  obtain ⟨a,ha⟩ := finite_peak w N
  refine ⟨a, ?_⟩
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases hi : i ≤ N
    · exact ha i hi
    · have h := hp (i-N)
      rw [Nat.sub_add_cancel (by omega)] at h
      rw [h]
      exact ih _ (by omega)

private theorem short_block {h M N T : Nat} {x : Int → Int}
    (hn : 0 < N) (hp : ∀ i : Int, x (i+N) = x i + T)
    (ht : M*T < (h*M+1)*N) :
    ∃ a : Int, ∀ i : Nat, i ≤ M → x (a+i) - x a ≤ ↑(h*i : Nat) := by
  let w (i : Nat) := x i * N - (i : Int)*T
  have hw (i : Nat) : w (i+N) = w i := by
    unfold w
    rw [Int.natCast_add, hp, Int.add_mul, Int.add_mul, Int.mul_comm (T : Int) (N : Int)]
    omega
  obtain ⟨a,ha⟩ := periodic_peak hn hw
  refine ⟨a, ?_⟩
  intro i hi
  have hpeak := ha (a+i)
  unfold w at hpeak
  rw [Int.natCast_add, Int.add_mul] at hpeak
  have hlt : i*T < (h*i+1)*N := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_right_comm] at ht ⊢
    by_cases hb : T ≤ h*N
    · have := Nat.mul_le_mul_left i hb
      rw [Nat.mul_comm i (h*N)] at this
      omega
    · have h₁ := Nat.mul_le_mul_right ((T-h*N)) hi
      rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_comm i (h*N), Nat.mul_comm M (h*N)] at h₁
      omega
  apply Int.le_of_not_gt
  intro hbad
  have hle := Int.mul_le_mul_of_nonneg_right
    (show ↑(h*i : Nat) + (1:Int) ≤ x (a+i) - x a by omega)
    (show 0 ≤ (N : Int) by omega)
  rw [Int.sub_mul] at hle
  have hc : ↑(i*T : Nat) < (↑((h*i+1)*N : Nat) : Int) := by omega
  rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_add, Int.natCast_one] at hc
  omega

/-- Every finite depth admits a monochromatic-spacing witness.
No periodicity of the given coloring is required. -/
theorem peak {L n k h : Nat} (hn : L < n) (hc : Can L n k) (hk : k ≤ h) (M : Nat) :
    ∃ x : Nat → Nat, x 0 = 0 ∧ (∀ i, i ≤ M → x i ≤ h*i) ∧
      ∀ i j, i < j → j ≤ M → x i + L*(j-i) ≤ x j ∧ ¬ Ban L n (x j-x i) := by
  apply Classical.byContradiction
  intro hbad
  suffices hgap : (h*M+1)*1 ≤ k*M by
    have := Nat.mul_le_mul_right M hk
    omega
  apply density_transfer hn (one_iff.mp hc)
  intro N T x hN hp hs
  apply Nat.le_of_not_gt
  intro ht
  obtain ⟨a,ha⟩ := short_block hN hp ht
  let y (i : Nat) := (x (a+i) - x a).toNat
  have hy (i : Nat) : (y i : Int) = x (a+i) - x a := by
    unfold y
    by_cases h : i=0
    · simp [h]
    · have := (hs a (a+i) (by omega)).1
      omega
  have pair (i j : Nat) (hij : i < j) :
      y i + L ≤ y j ∧ ¬ Ban L n (y j-y i) := by
    obtain ⟨hlt,hne⟩ := hs (a+i) (a+j) (by omega)
    have := hy i
    have := hy j
    unfold Ban at *
    omega
  apply hbad
  refine ⟨y, by simp [y], ?_, ?_⟩
  · intro i hi
    have := hy i
    have := ha i hi
    omega
  · intro i j hij _
    refine ⟨?_, (pair i j hij).2⟩
    have hstep (t : Nat) : y i + L*t ≤ y (i+t) := by
      induction t with
      | zero => simp
      | succ t ih =>
        have := (pair (i+t) (i+(t+1)) (by omega)).1
        rw [Nat.mul_succ]
        omega
    simpa only [Nat.add_sub_of_le (Nat.le_of_lt hij)] using hstep (j-i)

end Spike
