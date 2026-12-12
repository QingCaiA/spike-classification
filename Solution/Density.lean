import Spike.Windows

namespace Spike

private theorem enumerate_column {L n : Nat} {w : Nat → Nat}
    (hw : Col L n w) (M : Nat) :
    ∃ y : Nat → Nat, (∀ i, i < total M w → y i < M ∧ 0 < w (y i)) ∧
      ∀ i j, i < j → j < total M w → y i < y j := by
  induction M with
  | zero =>
    simp only [total_zero]
    exact ⟨fun _ => 0, by intros; omega, by intros; omega⟩
  | succ M ih =>
    obtain ⟨y,hy,hs⟩ := ih
    rw [total_step]
    have hm := hw.1 M
    refine ⟨fun i => if i < total M w then y i else M, ?_, ?_⟩
    · intro i hi
      by_cases hi' : i < total M w
      · simp only [ite_eq_left hi']
        exact ⟨Nat.lt_succ_of_lt (hy i hi').1, (hy i hi').2⟩
      · simp only [ite_eq_right hi']
        omega
    · intro i j hij hj
      have hi : i < total M w := by omega
      simp only [ite_eq_left hi]
      by_cases hj' : j < total M w
      · simpa only [ite_eq_left hj'] using hs i j hij hj'
      · simpa only [ite_eq_right hj'] using (hy i hi).1

private theorem periodize_column {L n M N : Nat} {w : Nat → Nat}
    (hn : L < n) (hw : Col L n w) (hN : 0 < N) (he : total M w = N) :
    ∃ x : Int → Int, (∀ i : Int, x (i + N) = x i + ↑(M+2*n : Nat)) ∧
      ∀ i j : Int, i < j → x i < x j ∧ ¬ Ban L n (x j - x i).toNat := by
  obtain ⟨y,hy,hs⟩ := enumerate_column hw M
  rw [he] at hy hs
  have hp : 0 < (N : Int) := by omega
  have hnz : (N : Int) ≠ 0 := by omega
  have hr (i : Int) : (i % (N : Int)).toNat < N := by
    have := Int.emod_lt_of_pos i hp
    omega
  let T : Int := ↑(M+2*n : Nat)
  refine ⟨fun i => ↑(y (i % N).toNat) + i / N * T, ?_, ?_⟩
  · intro i
    have he' : (i + N) / N = i / N + 1 := by
      simpa using Int.add_mul_ediv_right i 1 hnz
    dsimp only
    rw [Int.add_emod_right, he', Int.add_mul, Int.one_mul, Int.add_assoc]
  · intro i j hij
    dsimp only
    obtain ⟨hyi,hwi⟩ := hy _ (hr i)
    obtain ⟨hyj,hwj⟩ := hy _ (hr j)
    by_cases hq : i / (N : Int) = j / (N : Int)
    · have hr' : (i % (N : Int)).toNat < (j % (N : Int)).toNat := by
        have hi := Int.emod_add_mul_ediv i (N : Int)
        have hj := Int.emod_add_mul_ediv j (N : Int)
        have := Int.emod_nonneg i hnz
        rw [hq] at hi
        omega
      have hlt := hs _ _ hr' (hr j)
      have hban := hw.2 _ _ hlt hwi hwj
      rw [hq]
      unfold Ban at *
      omega
    · have hle := Int.ediv_le_ediv hp (Int.le_of_lt hij)
      have ht : 0 ≤ T := by unfold T; omega
      have hgap := Int.mul_le_mul_of_nonneg_right
        (show i / (N : Int) + 1 ≤ j / (N : Int) by omega) ht
      rw [Int.add_mul, Int.one_mul] at hgap
      have hT : T = ↑(M+2*n : Nat) := rfl
      unfold Ban
      omega

private theorem total_scale (P m : Nat) (w : Nat → Nat) :
    total m (fun i => P * w i) = P * total m w := by
  induction m with
  | zero => simp [total_zero]
  | succ m ih => rw [total_step, ih, total_step, Nat.mul_add]

/-- A spacing bound for periodic independent sets implies a bound for
arbitrary multicolorings of the whole integer line. Each finite column
is repeated with a buffer of 2n unused vertices. -/
theorem density_transfer {L n b k P Q : Nat} (hn : L < n) (hc : Multi L n b k)
    (h : ∀ (N T : Nat) (x : Int → Int), 0 < N →
      (∀ i : Int, x (i + N) = x i + T) →
      (∀ i j : Int, i < j → x i < x j ∧ ¬ Ban L n (x j - x i).toNat) →
      P*N ≤ Q*T) : P*b ≤ k*Q := by
  obtain ⟨f,hf⟩ := hc
  let M := k*Q*(2*n)+1
  have bound (a : Nat) (_ : a < k) :
      P * total M (column b f a) ≤ Q*(M+2*n) := by
    by_cases hN : 0 < total M (column b f a)
    · obtain ⟨x,hx,hsep⟩ := periodize_column hn (cl_ok hf a) hN rfl
      exact h _ _ x hN hx hsep
    · rw [show total M (column b f a) = 0 by omega, Nat.mul_zero]
      omega
  have hh := (tot_bound bound).1
  rw [total_scale P k (fun a => total M (column b f a)),
      tot_swap k M (fun a i => column b f a i),
      tot_eq (a := b) (fun i _ => cl_sum hf i),
      Nat.mul_left_comm P, ← Nat.mul_assoc k, Nat.mul_add (k*Q), Nat.mul_comm (k*Q) M] at hh
  apply Nat.le_of_not_gt
  intro hbad
  have hgt := Nat.mul_le_mul_left M (show k*Q+1 ≤ P*b by omega)
  rw [Nat.mul_add, Nat.mul_one] at hgt
  have hM : M = k*Q*(2*n)+1 := rfl
  omega

end Spike
