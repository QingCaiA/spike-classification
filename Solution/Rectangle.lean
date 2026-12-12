import Spike.Basic

namespace Spike.Rectangle

/-- Check the linear map on the full difference rectangle. -/
def certified (L n U V P : Nat) (A B : Int) : Prop :=
  ∀ i j : Int, -(U : Int) < i → i < U → -(V : Int) < j → j < V →
    (((A*i+B*j)%P=0 → i=0 ∧ j=0) ∧ ¬ Ban L n ((A*i+B*j)%P).toNat)

private def cell (L n P : Nat) (A B i j : Int) : Bool :=
  let d := ((A*i+B*j)%P).toNat
  decide ((d=0 → i=0 ∧ j=0) ∧
    ¬ ((0 < d ∧ d < L) ∨ (n ≤ d + L ∧ d < n) ∨ d + L + 1 = 2*n))

private def check (L n U V P : Nat) (A B : Int) : Bool :=
  (List.range (2*U-1)).all fun i =>
    (List.range (2*V-1)).all fun j =>
      cell L n P A B (i+1-(U : Int)) (j+1-(V : Int))

private theorem sound {L n U V P : Nat} {A B : Int}
    (hc : check L n U V P A B = true) : certified L n U V P A B := by
  intro i j hi hi' hj hj'
  simp only [check, List.all_eq_true, List.mem_range] at hc
  have h := hc (i+U-1).toNat (by omega) (j+V-1).toNat (by omega)
  rw [show ((i+U-1).toNat : Int)+1-U = i by omega,
    show ((j+V-1).toNat : Int)+1-V = j by omega] at h
  simp only [cell,decide_eq_true_eq] at h
  exact ⟨fun e => h.1 (by rw [e]; rfl), h.2⟩

theorem firstBox : certified 49 200 7 5 2306 351 501 := by
  apply sound
  decide +kernel

theorem ordinary : certified 31 161 10 7 2780 291 420 := by
  apply sound
  decide +kernel

theorem density : certified 13 161 28 19 8504 309 456 := by
  apply sound
  decide +kernel

end Spike.Rectangle
