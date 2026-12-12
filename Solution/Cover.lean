import Solution.Comparison
import Solution.Formula

namespace Spike.Rectangle

/- Reduce first by the determinant and then by the width. The two lattice
   translations (2U,V-1) and (-VB,VA-P) have determinant P. -/
private theorem strip {A B U V P h : Int} (hu : 0 < U) (hv : 0 < V)
    (hp : 0 < P) (hc : P ≤ 2*U*V*(h-1))
    (ha : (U+1)*A-B = P+1) (hb : 2*U*A+(V-1)*B = 3*P)
    (hd : 3*V-2*U = 1) (x : Int) :
    ∃ i j k : Int, 0 ≤ i ∧ i < 2*U ∧ 0 ≤ j ∧ j < h*V ∧ A*i+B*j = x+P*k := by
  let f := (U+1)*x
  let g := -x
  let t := 2*U*g-(V-1)*f
  let r := t/P
  let s := (f+r*V*B)/(2*U)
  let i := f+r*V*B-2*U*s
  let j := g-r*(V*A-P)-(V-1)*s
  have hi : i = (f+r*V*B)%(2*U) := (Int.emod_def _ _).symm
  have ht : 2*U*j-(V-1)*i = t%P := by
    have hv' : 2*U*(V*A-P)+(V-1)*V*B = P := by grind
    rw [Int.emod_def]
    change 2*U*j-(V-1)*i = t-P*r
    unfold i j t
    grind
  have hx : A*i+B*j = x + P*(x+B*r-3*s) := by
    unfold i j f g
    have aux (c d : Int) :
        A*((U+1)*x+c*V*B-2*U*d)+B*(-x-c*(V*A-P)-(V-1)*d) =
        ((U+1)*A-B)*x+P*B*c-(2*U*A+(V-1)*B)*d := by grind
    rw [aux,ha,hb]
    grind
  have hi₀ : 0 ≤ i := by rw [hi]; exact Int.emod_nonneg _ (by have := hu; omega)
  have hi₁ : i < 2*U := by rw [hi]; exact Int.emod_lt_of_pos _ (by omega)
  have hp₀ := Int.emod_nonneg t (show P ≠ 0 by omega)
  have hp₁ := Int.emod_lt_of_pos t hp
  have hv₀ := Int.mul_nonneg (show 0 ≤ V-1 by omega) hi₀
  have hv₁ := Int.mul_le_mul_of_nonneg_left (show i ≤ 2*U by omega)
    (show 0 ≤ V-1 by omega)
  have hj₀ : 0 ≤ j := by
    by_cases h' : j < 0
    · have := Int.mul_neg_of_pos_of_neg (show 0 < 2*U by omega) h'
      omega
    omega
  have hj₁ : j < h*V := by
    have he : (V-1)*(2*U)+2*U*V*(h-1) = 2*U*(h*V)-2*U := by grind
    by_cases h' : h*V ≤ j
    · have := Int.mul_le_mul_of_nonneg_left h' (show 0 ≤ 2*U by omega)
      omega
    omega
  exact ⟨i,j,_,hi₀,hi₁,hj₀,hj₁,hx⟩

private theorem digit {i U h : Int} (hu : 0 < U) (hi : 0 ≤ i) (hi' : i < h*U) :
    0 ≤ i/U ∧ i/U < h := by
  exact ⟨Int.ediv_nonneg hi (by omega), (Int.ediv_lt_iff_lt_mul hu).mpr hi'⟩

private theorem same_digit {i j U : Int} (hu : 0 < U) (he : i/U = j/U) :
    -U < i-j ∧ i-j < U := by
  have hi := Int.emod_lt_of_pos i hu
  have hj := Int.emod_lt_of_pos j hu
  have hi' := Int.emod_nonneg i (show U ≠ 0 by omega)
  have hj' := Int.emod_nonneg j (show U ≠ 0 by omega)
  rw [Int.emod_def,he] at hi hi'
  rw [Int.emod_def] at hj hj'
  omega


private theorem cover {L n U V P h : Nat} {A B : Int}
    (hu : 0 < U) (hv : 0 < V) (hn : L < n) (hp : 2*n ≤ P)
    (hc : P ≤ 2*(U*V)*h) (cf : certified L n U V P A B)
    (ha : (↑U+1)*A-B = (P : Int)+1) (hb : 2*↑U*A+(↑V-1)*B = 3*(P : Int))
    (hd : 3*(V : Int)-2*↑U = 1) : Can L n (2*(h+1)) := by
  have hu' : 0 < (U : Int) := by omega
  have hv' : 0 < (V : Int) := by simpa using hv
  have hc' : (P : Int) ≤ 2*↑U*↑V*((↑h+1)-1) := by
    have he : (P : Int) ≤ ↑(2*(U*V)*h : Nat) := by omega
    simp only [Int.natCast_mul,Int.cast_ofNat_Int] at he
    rw [Int.mul_assoc 2 (U : Int),Int.add_sub_cancel]
    exact he
  let rep := strip hu' hv' (by omega) hc' ha hb hd
  let i := fun x => Classical.choose (rep x)
  let j := fun x => Classical.choose (Classical.choose_spec (rep x))
  have data (x : Int) : 0 ≤ i x/U ∧ i x/U < 2 ∧ 0 ≤ j x/V ∧ j x/V < (h : Int)+1 ∧
      ∃ k : Int, A*i x+B*j x = x+P*k := by
    obtain ⟨k,hi,hi',hj,hj',he⟩ := Classical.choose_spec (Classical.choose_spec (rep x))
    exact ⟨(digit hu' hi hi').1,(digit hu' hi hi').2,(digit hv' hj hj').1,
      (digit hv' hj hj').2,k,he⟩
  refine ⟨fun x => (2*(j x/V)+i x/U).toNat, ?_, ?_⟩
  · intro x
    change (2*(j x/V)+i x/U).toNat < _
    have := data x
    omega
  intro x d hban eq
  let y := x+d
  change (2*(j x/V)+i x/U).toNat = (2*(j y/V)+i y/U).toNat at eq
  obtain ⟨a,b,c,e,k,hx⟩ := data x
  obtain ⟨f,g,l,t,r,hy⟩ := data y
  have hi := same_digit hu' (show i y/U = i x/U by omega)
  have hj := same_digit hv' (show j y/V = j x/V by omega)
  have he : A*(i y-i x)+B*(j y-j x) = d+(P : Int)*(r-k) := by
    rw [Int.mul_sub,Int.mul_sub,Int.mul_sub]
    have : y = x+d := rfl
    omega
  have hbad := (cf _ _ hi.1 hi.2 hj.1 hj.2).2
  have hlt : (d : Int) < P := by unfold Ban at hban; omega
  rw [he,Int.add_mul_emod_self_left,Int.emod_eq_of_lt (by omega) hlt,Int.toNat_natCast] at hbad
  exact hbad hban

/-- On the exceptional residue, any h with 2h times the area at least
    the period gives a proper ordinary coloring with 2h+2 colors. -/
theorem cover_upper {m a q h : Nat} (hm : 2 ≤ m) (ha : m < a) (hq : 2 ≤ q)
    (hn : (a+m+1)+2 = q*(2*m+3)+(2*m+1))
    (hc : boxPeriod (2*m+1) (a+m+1) q ≤ 2*boxCount q*h) :
    SquareCan m a (2*(h+1)) := by
  let L := 2*m+1
  let n := a+m+1
  have hL : 5 ≤ L := by unfold L; omega
  have hn' : n+2 = q*(L+2)+L := hn
  obtain ⟨hu,hv,hp⟩ := general_size hq hL hn'
  apply (square_can_iff hm ha).mpr
  refine cover hu hv (by omega) hp hc (general hq hL hn') ?_ ?_ ?_
  all_goals
    have h₁ := Nat.mul_le_mul_right (L+2) hq
    have h₂ := Nat.mul_le_mul_right (2*n-L) (show 5 ≤ 3*q-1 by omega)
    have h₃ : ((n+2 : Nat) : Int) = ↑(q*(L+2)+L : Nat) := by rw [hn']
    simp only [Int.natCast_mul,Int.natCast_add,Int.cast_ofNat_Int] at h₃
    simp only [Int.ofNat_sub (show 2 ≤ 3*q by omega),Int.ofNat_sub (show 1 ≤ 2*q by omega),
      Int.ofNat_sub (show 1 ≤ (3*q-1)*(2*n-L)-(3*n-2*L-1) by omega),
      Int.ofNat_sub (show 3*n-2*L-1 ≤ (3*q-1)*(2*n-L) by omega),
      Int.ofNat_sub (show 1 ≤ 3*q by omega),Int.ofNat_sub (show L ≤ 2*n by omega),
      Int.ofNat_sub (show 1 ≤ 3*n-2*L by omega),Int.ofNat_sub (show 2*L ≤ 3*n by omega),
      Int.natCast_mul,Int.cast_ofNat_Int]
    grind


/-- The explicit even palette 2 ceil(P/(2UV)) + 2. -/
theorem cover_ceiling {m a q : Nat} (hm : 2 ≤ m) (ha : m < a) (hq : 2 ≤ q)
    (hn : (a+m+1)+2 = q*(2*m+3)+(2*m+1)) :
    let P := boxPeriod (2*m+1) (a+m+1) q
    let N := boxCount q
    SquareCan m a (2*((P-1)/(2*N)+1+1)) := by
  dsimp only
  apply cover_upper hm ha hq hn
  let P := boxPeriod (2*m+1) (a+m+1) q
  let N := boxCount q
  have pos : 0 < N := Nat.mul_pos (by omega : 0 < 3*q-2) (by omega : 0 < 2*q-1)
  change P ≤ 2*N*((P-1)/(2*N)+1)
  have := Nat.mod_add_div (P-1) (2*N)
  have := Nat.mod_lt (P-1) (show 0 < 2*N by omega)
  rw [Nat.mul_succ]
  omega

private theorem gap_arithmetic {q n P N b c : Nat} (hq : 0 < q) (hn : 0 < N)
    (hc : n ≤ c*q) (hs : q*P + q*N*(b+4) ≤ n*N) :
    P ≤ 2*N*((c-b-3)/2) ∧ 2*((c-b-3)/2+1)+b < c := by
  have e : q*P + q*N*(b+4) ≤ q*(c*N) := by
    rw [← Nat.mul_assoc, Nat.mul_comm q c]
    exact Nat.le_trans hs (Nat.mul_le_mul_right N hc)
  rw [Nat.mul_assoc q N, ← Nat.mul_add] at e
  have h : P + N*(b+4) ≤ c*N := Nat.le_of_mul_le_mul_left e hq
  have hb : b+4 ≤ c := by
    apply Nat.le_of_mul_le_mul_right _ hn
    rw [Nat.mul_comm (b+4)]
    omega
  have hm := Nat.mul_le_mul_left N (show c ≤ 2*((c-b-3)/2) + (b+4) by omega)
  rw [Nat.mul_add,Nat.mul_left_comm N 2,← Nat.mul_assoc 2 N,Nat.mul_comm N c] at hm
  omega

/-- Every fixed quotient from three onward admits arbitrarily large
    overestimates of the ordinary chromatic number by the proposed value. -/
theorem fixed_quotient_gap (q b : Nat) (hq : 3 ≤ q) :
    ∃ m a k : Nat, 2 ≤ m ∧ m < a ∧ (a+m+1)/(2*m+3) = q ∧
      (a+m+1)%(2*m+3) = 2*m-1 ∧ SquareCan m a k ∧
      k+b < value (2*m+1) (a+m+1) := by
  let m := q*boxCount q*(b+4)+10
  let L := 2*m+1
  let a := q*(2*m+3)+m-2
  let n := a+m+1
  have hm : 2 ≤ m := by unfold m; omega
  have hL : 5 ≤ L := by unfold L; omega
  have hx := Nat.mul_le_mul_right (2*m+3) hq
  have ha : m < a := by unfold a; omega
  have he : n = q*(L+2)+(L-2) := by
    unfold n a L
    rw [show 2*m+1+2 = 2*m+3 by omega]
    omega
  have hn : n+2 = q*(L+2)+L := by omega
  have hd : n/(L+2) = q := by
    apply Nat.div_eq_of_lt_le
    · omega
    · rw [Nat.succ_mul]; omega
  have hr : n%(L+2) = L-2 := by
    have := Nat.mod_add_div n (L+2)
    rw [hd,Nat.mul_comm (L+2)] at this
    omega
  have hv : value L n = (n-1)/q+1 := by
    unfold value ratio
    dsimp only
    rw [hd,hr]
    repeat' first | split | omega | rfl
  have hn' : 0 < n := by unfold n; omega
  have hc : n ≤ value L n*q := by
    rw [hv,Nat.succ_mul,Nat.mul_comm ((n-1)/q)]
    have := Nat.mod_add_div (n-1) q
    have := Nat.mod_lt (n-1) (show 0 < q by omega)
    omega
  have hs : q*boxPeriod L n q + q*boxCount q*(b+4) ≤ n*boxCount q := by
    have hi := comparison_identity (by omega : 2 ≤ q) hL hn
    have hj := Nat.mul_le_mul_right (L-4) (show 1 ≤ q-2 by omega)
    rw [Nat.one_mul] at hj
    have ht : q*boxCount q*(b+4)+4 ≤ L-4 := by unfold L m; omega
    have hu := Nat.mul_le_mul_left (q-1) (Nat.le_trans ht hj)
    rw [Nat.mul_add] at hu
    have hw := Nat.mul_le_mul_right (q*boxCount q*(b+4)) (show 1 ≤ q-1 by omega)
    rw [Nat.one_mul] at hw
    omega
  have pos : 0 < boxCount q := Nat.mul_pos (by omega : 0 < 3*q-2) (by omega : 0 < 2*q-1)
  obtain ⟨hcov,hgap⟩ := gap_arithmetic (by omega : 0 < q) pos hc hs
  have hc' := cover_upper hm ha (by omega : 2 ≤ q) hn hcov
  refine ⟨m,a,_,hm,ha,hd,?_,hc',hgap⟩
  rw [show 2*m-1=L-2 by unfold L; omega]
  exact hr

end Spike.Rectangle
