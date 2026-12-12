import Solution.Formula

namespace Spike

/- Finite words are represented by functions. Only the first t entries
   of a t-word matter. Histories extend to the left, so checking a new
   color only requires scanning distances from the new first vertex. -/
private def WordOK (L n k t : Nat) (w : Nat → Nat) : Prop :=
  (∀ i, i < t → w i < k) ∧
  ∀ i d, i+d < t → Ban L n d → w i ≠ w (i+d)

private def prepend (c : Nat) (w : Nat → Nat) : Nat → Nat
  | 0 => c
  | i+1 => w i

private def fits (L n t : Nat) (w : Nat → Nat) (c : Nat) : Bool :=
  (List.range t).all fun j =>
    let d := j+1
    decide (((0 < d ∧ d < L) ∨ (n ≤ d+L ∧ d < n) ∨ d+L+1 = 2*n) → c ≠ w j)

private theorem fits_iff {L n t c : Nat} {w : Nat → Nat} :
    fits L n t w c = true ↔ ∀ j, j < t → Ban L n (j+1) → c ≠ w j := by
  simp only [fits, List.all_eq_true, List.mem_range, decide_eq_true_eq, Ban]

private theorem prepend_ok {L n k t c : Nat} {w : Nat → Nat} (hn : L < n)
    (hw : WordOK L n k t w) (hc : c < k) (fit : fits L n t w c = true) :
    WordOK L n k (t+1) (prepend c w) := by
  constructor
  · rintro (_|i) hi
    · exact hc
    · exact hw.1 i (by omega)
  · rintro (_|i) d hd hb
    · cases d with
      | zero => unfold Ban at hb; omega
      | succ d =>
        rw [Nat.zero_add]
        exact fits_iff.mp fit d (by omega) hb
    · rw [Nat.succ_add]
      exact hw.2 i d (by omega) hb

private def histories (L n k : Nat) : Nat → List (Nat → Nat)
  | 0 => [fun _ => 0]
  | t+1 => (histories L n k t).flatMap fun w =>
      ((List.range k).filter (fits L n t w)).map fun c => prepend c w

private theorem flat_length {α β : Type} (l : List α) (f : α → List β)
    (k : Nat) (h : ∀ a, (f a).length ≤ k) :
    (l.flatMap f).length ≤ l.length * k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have := h a
    omega

private theorem histories_le (L n k t : Nat) : (histories L n k t).length ≤ k^t := by
  induction t with
  | zero => simp [histories]
  | succ t ih =>
    rw [histories, Nat.pow_succ]
    apply Nat.le_trans _ (Nat.mul_le_mul_right k ih)
    apply flat_length
    intro w
    rw [List.length_map]
    exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_range)

private def clip (t : Nat) (w : Nat → Nat) (i : Nat) : Nat := if i < t then w i else 0

private theorem mem_histories {L n k t : Nat} {w : Nat → Nat} (hw : WordOK L n k t w) :
    clip t w ∈ histories L n k t := by
  induction t generalizing w with
  | zero =>
    simp only [histories, List.mem_singleton]
    funext i
    simp [clip]
  | succ t ih =>
    let u := fun i => w (i+1)
    have hu : WordOK L n k t u := by
      refine ⟨fun i hi => hw.1 _ (by omega), ?_⟩
      intro i d hd hb
      unfold u
      rw [show i+d+1=i+1+d by omega]
      exact hw.2 _ d (by omega) hb
    rw [histories, List.mem_flatMap]
    refine ⟨clip t u, ih hu, List.mem_map.mpr ⟨w 0, ?_, ?_⟩⟩
    · apply List.mem_filter.mpr
      refine ⟨List.mem_range.mpr (hw.1 0 (by omega)), fits_iff.mpr ?_⟩
      intro j hj hb
      rw [clip, ite_eq_left hj]
      simpa only [Nat.zero_add] using hw.2 0 (j+1) (by omega) hb
    · funext i
      cases i <;> simp [clip, prepend, u]

/-- Count histories after pruning forbidden pairs. -/
def stateCount (m a k : Nat) : Nat :=
  (histories (2*m+1) (a+m+1) k (2*a)).length

theorem stateCount_le (m a k : Nat) : stateCount m a k ≤ k^(2*a) :=
  histories_le _ _ _ _

private theorem repetition {α : Type} {l : List α} (f : Nat → α) (N : Nat)
    (hsize : l.length = N) (hm : ∀ i, i ≤ N → f i ∈ l) :
    ∃ i j, i < j ∧ j ≤ N ∧ f i = f j := by
  induction N generalizing l f with
  | zero =>
    obtain ⟨s,t,h⟩ := List.mem_iff_append.mp (hm 0 (by omega))
    rw [h, List.length_append, List.length_cons] at hsize
    omega
  | succ N ih =>
    by_cases h : ∃ j, 0 < j ∧ j ≤ N+1 ∧ f 0 = f j
    · exact ⟨0,h⟩
    obtain ⟨s,t,hst⟩ := List.mem_iff_append.mp (hm 0 (by omega))
    rw [hst, List.length_append, List.length_cons] at hsize
    have sub (i : Nat) (hi : i ≤ N) : f (i+1) ∈ s ++ t := by
      have mem := hm (i+1) (by omega)
      rw [hst, List.mem_append, List.mem_cons] at mem
      rw [List.mem_append]
      rcases mem with a | e | a
      · exact .inl a
      · exact False.elim (h ⟨i+1,by omega,by omega,e.symm⟩)
      · exact .inr a
    obtain ⟨i,j,hij,hj,e⟩ := ih (l := s ++ t) (fun i => f (i+1))
      (by rw [List.length_append]; omega) sub
    exact ⟨i+1,j+1,by omega,by omega,e⟩

/- When the repeated histories overlap, one subtraction of p might not
   get back inside the period. Reduce all offsets below p+D by induction. -/
private theorem fold_back {p D : Nat} {w : Nat → Nat}
    (hp : 0 < p) (hr : ∀ i, i < D → w (p+i) = w i)
    (u : Nat) (hu : u < p+D) : w (u%p) = w u := by
  induction u using Nat.strongRecOn with
  | ind u ih =>
    by_cases h : u < p
    · rw [Nat.mod_eq_of_lt h]
    rw [Nat.mod_eq_sub_mod (by omega), ih (u-p) (by omega) (by omega)]
    have := hr (u-p) (by omega)
    rw [Nat.add_sub_of_le (by omega : p ≤ u)] at this
    exact this.symm

private theorem close_word {L n k D p : Nat} {w : Nat → Nat}
    (bound : ∀ d, Ban L n d → d ≤ D) (hp : 0 < p)
    (hw : WordOK L n k (p+D) w) (hr : ∀ i, i < D → w (p+i) = w i) :
    ∃ c, Proper L n k c ∧ Period p c := by
  have hp' : (0 : Int) < p := by omega
  let idx (x : Int) := (x % p).toNat
  have lt (x : Int) : idx x < p := by
    have := Int.emod_lt_of_pos x hp'
    unfold idx
    omega
  refine ⟨fun x => w (idx x), ⟨fun x => hw.1 _ (Nat.lt_of_lt_of_le (lt x) (by omega)), ?_⟩, ?_⟩
  · intro x d hd
    have eq : idx (x+d) = (idx x+d)%p := by
      unfold idx
      rw [← Int.emod_add_emod x p d, Int.toNat_emod (by
        have := Int.emod_nonneg x (show (p : Int) ≠ 0 by omega)
        omega) (by omega)]
      have := Int.emod_nonneg x (show (p : Int) ≠ 0 by omega)
      rw [Int.toNat_natCast]
      congr 1
      omega
    have hu : idx x+d < p+D := by have := lt x; have := bound d hd; omega
    dsimp only
    rw [eq, fold_back hp hr _ hu]
    exact hw.2 _ _ hu hd
  · intro x
    simp only [idx, Int.add_emod_right]

private theorem get_period {L n k D N : Nat} {w : Nat → Nat}
    (bound : ∀ d, Ban L n d → d ≤ D)
    (size : (histories L n k D).length = N) (hw : WordOK L n k (D+N) w) :
    ∃ p, 0 < p ∧ p ≤ N ∧ ∃ c, Proper L n k c ∧ Period p c := by
  have block (j t : Nat) (h : j+t ≤ D+N) :
      WordOK L n k t (fun i => w (j+i)) := by
    refine ⟨fun i hi => hw.1 _ (by omega), ?_⟩
    intro i d hd hb
    dsimp only
    rw [← Nat.add_assoc]
    exact hw.2 _ d (by omega) hb
  let f (j : Nat) := clip D (fun i => w (j+i))
  obtain ⟨i,j,hij,hj,e⟩ := repetition f N size
    (fun i hi => mem_histories (block i D (by omega)))
  refine ⟨j-i,by omega,by omega,close_word bound (by omega)
    (block i (j-i+D) (by omega)) ?_⟩
  intro u hu
  have ee := congrFun e u
  simp only [f,clip,ite_eq_left hu] at ee
  rw [show i+(j-i+u)=j+u by omega]
  exact ee.symm

private def grow (L n k : Nat) : Nat → Nat → (Nat → Nat) → Bool
  | 0, _, _ => true
  | r+1, t, w => (List.range k).any fun c =>
      fits L n t w c && grow L n k r (t+1) (prepend c w)

private theorem grow_sound {L n k r t : Nat} {w : Nat → Nat} (hn : L < n)
    (hw : WordOK L n k t w) (h : grow L n k r t w = true) :
    ∃ v, WordOK L n k (r+t) v := by
  induction r generalizing t w with
  | zero => simpa using (show ∃ v, WordOK L n k t v from ⟨w,hw⟩)
  | succ r ih =>
    rw [grow, List.any_eq_true] at h
    obtain ⟨c,hc,ok⟩ := h
    rw [Bool.and_eq_true] at ok
    rw [show r+1+t = r+(t+1) by omega]
    exact ih (prepend_ok hn hw (List.mem_range.mp hc) ok.1) ok.2

private theorem grow_complete {L n k : Nat} {c : Int → Nat} (hc : Proper L n k c)
    (r t : Nat) (w : Nat → Nat) (x : Int)
    (h : ∀ i, i < t → w i = c (x+i)) : grow L n k r t w = true := by
  induction r generalizing w t x with
  | zero => rfl
  | succ r ih =>
    rw [grow, List.any_eq_true]
    refine ⟨c (x-1), List.mem_range.mpr (hc.1 _), ?_⟩
    rw [Bool.and_eq_true]
    constructor
    · apply fits_iff.mpr
      intro j hj hb
      have := hc.2 (x-1) (j+1) hb
      rw [h _ hj, show x+j = x-1+↑(j+1 : Nat) by omega]
      exact this
    · apply ih _ _ (x-1)
      rintro (_|i) hi
      · simp [prepend]
      · rw [prepend, h i (by omega), show x-1+↑(i+1 : Nat) = x+i by omega]

/-- Depth-first finite test. Seek a proper word of length D + stateCount,
    where D = 2a is the greatest forbidden distance. -/
def finiteTest (m a k : Nat) : Bool :=
  grow (2*m+1) (a+m+1) k (2*a + stateCount m a k) 0 (fun _ => 0)

private theorem test_period {m a k : Nat} (ha : m < a) (h : finiteTest m a k = true) :
    ∃ p, 0 < p ∧ p ≤ stateCount m a k ∧
      ∃ c, Proper (2*m+1) (a+m+1) k c ∧ Period p c := by
  have empty : WordOK (2*m+1) (a+m+1) k 0 (fun _ => 0) :=
    ⟨by intros; omega,by intros; omega⟩
  obtain ⟨w,hw⟩ := grow_sound (by omega) empty h
  exact get_period (D := 2*a) (by intro d hd; unfold Ban at hd; omega) rfl hw

/-- The finite test is equivalent to colorability of the original square. -/
theorem square_finite_iff {m a k : Nat} (hm : 2 ≤ m) (ha : m < a) :
    finiteTest m a k = true ↔ SquareCan m a k := by
  rw [square_can_iff hm ha]
  constructor
  · intro h
    obtain ⟨_,_,_,c,hc,_⟩ := test_period ha h
    exact ⟨c,hc⟩
  · rintro ⟨c,hc⟩
    exact grow_complete hc _ _ _ 0 (by intros; omega)

/-- Arbitrary colorability is equivalent to the existence of a periodic
    coloring of the original square with a bounded positive period. -/
theorem square_period_iff {m a k : Nat} (hm : 2 ≤ m) (ha : m < a) :
    SquareCan m a k ↔ ∃ p, 0 < p ∧ p ≤ stateCount m a k ∧
      ∃ c : Int → Nat, (∀ x, c x < k) ∧
        (∀ x y, SquareAdj m a x y → c x ≠ c y) ∧ Period p c := by
  constructor
  · intro h
    obtain ⟨p,hp,hs,c,hc,per⟩ := test_period ha ((square_finite_iff hm ha).mpr h)
    refine ⟨p,hp,hs,c,hc.1,?_,per⟩
    intro x y hxy
    have hd := (square_adj_iff hm ha x y).mp hxy
    by_cases hle : x ≤ y
    · have := hc.2 x _ hd
      rwa [show x + ((x-y).natAbs : Int) = y by omega] at this
    · have := hc.2 y _ hd
      rw [show y + ((x-y).natAbs : Int) = x by omega] at this
      exact this.symm
  · rintro ⟨_,_,_,c,hc,hs,_⟩
    exact ⟨c,hc,hs⟩

def tighten (m a : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => if finiteTest m a j then tighten m a j else j+1

theorem tighten_exact {m a k : Nat} (hm : 2 ≤ m) (ha : m < a)
    (hc : SquareCan m a k) : SquareExact m a (tighten m a k) := by
  induction k with
  | zero => exact ⟨hc, fun _ _ => Nat.zero_le _⟩
  | succ k ih =>
    rw [tighten]
    split
    next ok => exact ih ((square_finite_iff hm ha).mp ok)
    next no =>
      refine ⟨hc, ?_⟩
      rintro j ⟨c,hj,hproper⟩
      by_cases le : j ≤ k
      · exact False.elim (no ((square_finite_iff hm ha).mpr
          ⟨c,fun x => Nat.lt_of_lt_of_le (hj x) le,hproper⟩))
      · omega

/-- Use the formula directly where it is exact. On the remaining residue
    with small quotient, search downwards from the certified upper bound. -/
def classify (m a : Nat) : Nat :=
  let n := a+m+1
  let K := 2*m+3
  let k := value (2*m+1) n
  if n%K = 2*m-1 ∧ n/K < 2*m-1 then tighten m a k else k

/-- Total classification, including the finite-search branch. -/
theorem square_classify {m a : Nat} (hm : 2 ≤ m) (ha : m < a) :
    SquareExact m a (classify m a) := by
  unfold classify
  dsimp only
  split
  · exact tighten_exact hm ha (square_upper hm ha)
  · exact square_except hm ha (by omega)

end Spike
