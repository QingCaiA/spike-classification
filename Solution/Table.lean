import Solution.Formula

namespace Spike

/-- Truth value of returning none in the earlier classifier.
    This follows the branches of Spike.answer at commit
    21b14ea1ce39cfebfb960d97af740a47cae97c4a of interval-spike-squares.
    The two residue tests expand the earlier definition of Good. -/
def legacyNone (m a : Nat) : Bool :=
  let L := 2*m+1
  let n := a+m+1
  let t := (n-1)/L
  if m < 2 ∨ a ≤ m then true
  else if m = 2 then false
  else if n ≤ 4*L+1 then false
  else if (n%(L+2) = 0 ∨ n%(L+2) = L+1) ∨ n%(L+2) ≤ n/(L+2) then false
  else if t*(L+2) ≤ n then false
  else if 3 ≤ t ∧ n = t*L+1 ∧ (t-1)*(L+2) ≤ n then false
  else true

def gaps3 : List (Nat × Nat × Nat) :=
  [(3,27,11), (3,28,11), (3,29,10), (3,30,10), (3,37,11),
   (3,38,10), (3,39,10), (3,47,10), (3,48,10), (3,57,10)]

def gaps4 : List (Nat × Nat × Nat) :=
  [(4,33,13), (4,34,13), (4,35,14), (4,36,13), (4,37,12),
   (4,44,13), (4,45,13), (4,46,13), (4,47,12), (4,48,12),
   (4,56,13), (4,57,13), (4,58,12), (4,59,12), (4,68,13),
   (4,69,12), (4,70,12), (4,80,12), (4,81,12), (4,92,12)]

def gaps5 : List (Nat × Nat × Nat) :=
  [(5,40,16), (5,41,16), (5,42,16), (5,43,15), (5,44,15),
   (5,51,15), (5,52,15), (5,53,15), (5,54,15), (5,55,16),
   (5,56,15), (5,57,14), (5,65,15), (5,66,15), (5,67,15),
   (5,68,15), (5,69,14), (5,70,14), (5,79,15), (5,80,15),
   (5,81,15), (5,82,14), (5,83,14), (5,93,15), (5,94,15),
   (5,95,14), (5,96,14), (5,107,15), (5,108,14), (5,109,14),
   (5,121,14), (5,122,14), (5,135,14)]


/-- All triples (m,a,k) in the three lists. -/
def gaps : List (Nat × Nat × Nat) := gaps3 ++ gaps4 ++ gaps5

theorem gap_counts :
    gaps3.length = 10 ∧ gaps4.length = 20 ∧ gaps5.length = 33 ∧
    gaps.length = 63 := by decide

/-- No input pair appears twice. -/
theorem gap_unique : (gaps.map (fun t => (t.1,t.2.1))).Nodup := by decide

private def missingRows (m : Nat) : List (Nat × Nat × Nat) :=
  ((List.range 143).filter fun a => decide (m < a) && legacyNone m a).map
    fun a => (m,a,value (2*m+1) (a+m+1))

private theorem rows3 : gaps3 = missingRows 3 := by decide
private theorem rows4 : gaps4 = missingRows 4 := by decide
private theorem rows5 : gaps5 = missingRows 5 := by decide

/- No cutoff is assumed. The stable branch in the old classifier gives
   a uniform bound for all valid inputs in the three rows. -/
private theorem legacy_bound {m a : Nat} (hm : 3 ≤ m) (hm' : m ≤ 5) (ha : m < a)
    (h : legacyNone m a = true) : a < 143 := by
  unfold legacyNone at h
  dsimp only at h
  split at h
  · omega
  split at h
  · contradiction
  split at h
  · contradiction
  split at h
  · contradiction
  next bad =>
    let n := a+m+1
    let K := 2*m+1+2
    have hk : K ≤ 13 := by unfold K; omega
    have hr : n%K < K := Nat.mod_lt n (by unfold K; omega)
    have he : n%K ≠ 2*m+1+1 := fun e => bad (.inl (.inr e))
    have hq : n/K < n%K := Nat.lt_of_not_ge (fun e => bad (.inr e))
    have ht : n/K+1 ≤ 11 := by unfold K at *; omega
    have hp := Nat.mul_le_mul ht hk
    rw [Nat.succ_mul, Nat.mul_comm (n/K)] at hp
    have := Nat.mod_add_div n K
    have hn : n = a+m+1 := rfl
    omega

private theorem row_iff {m a k j : Nat} :
    (m,a,k) ∈ missingRows j ↔
      m=j ∧ a<143 ∧ m<a ∧ legacyNone m a = true ∧ k=value (2*m+1) (a+m+1) := by
  simp only [missingRows, List.mem_map, List.mem_filter, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨u,⟨hr,ha,h⟩,rfl,rfl,rfl⟩
    exact ⟨rfl,hr,ha,h,rfl⟩
  · rintro ⟨rfl,hr,ha,h,rfl⟩
    exact ⟨a,⟨hr,ha,h⟩,rfl,rfl,rfl⟩

/-- Simultaneous completeness, validity and color-count check.
    Both the parameter a and the proposed color count k are unrestricted. -/
theorem gaps_iff {m a k : Nat} :
    (m,a,k) ∈ gaps ↔
      3 ≤ m ∧ m ≤ 5 ∧ m < a ∧ legacyNone m a = true ∧ k=value (2*m+1) (a+m+1) := by
  rw [gaps,rows3,rows4,rows5,List.mem_append,List.mem_append,row_iff,row_iff,row_iff]
  constructor
  · intro h
    rcases h with (h|h)|h <;> exact ⟨by omega,by omega,h.2.2⟩
  · rintro ⟨hm,hm',ha,old,hk⟩
    have hr := legacy_bound hm hm' ha old
    rcases (show m=3 ∨ m=4 ∨ m=5 by omega) with h|h|h
    · exact .inl (.inl ⟨h,hr,ha,old,hk⟩)
    · exact .inl (.inr ⟨h,hr,ha,old,hk⟩)
    · exact .inr ⟨h,hr,ha,old,hk⟩

/-- Every table entry inherits exactness from the small-parameter theorem. -/
theorem gaps_exact (small : ∀ {m a : Nat}, 2 ≤ m → m ≤ 5 → m < a →
    SquareExact m a (value (2*m+1) (a+m+1))) :
    ∀ {m a k : Nat}, (m,a,k) ∈ gaps → SquareExact m a k := by
  intro m a k h
  obtain ⟨hm,hm',ha,_,rfl⟩ := gaps_iff.mp h
  exact small (by omega) hm' ha

end Spike
