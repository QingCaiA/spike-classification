import Solution.Peak
import Solution.Table
import Solution.First
import Solution.Counter
import Solution.CounterFamily
import Solution.AllQ4
import Solution.C5_10
import Solution.C5_17
import Solution.C7_14
import Solution.C7_23
import Solution.C7_32
import Solution.C7_41
import Solution.C9_18
import Solution.C9_29
import Solution.C9_40
import Solution.C9_51
import Solution.C9_62
import Solution.C9_73
import Solution.C11_22
import Solution.C11_35
import Solution.C11_48
import Solution.C11_61
import Solution.C11_74
import Solution.C11_87
import Solution.C11_100
import Solution.C11_113
import Solution.C31_161
import Solution.C49_200

namespace Spike

private theorem exclude {L n h M k : Nat} (hn : L < n)
    (bad : Trace.Bad L n h M 0) (hc : Can L n k) : h < k := by
  apply Nat.lt_of_not_ge
  intro hle
  obtain ⟨x,v⟩ := peak hn hc hle M
  exact Trace.empty bad x v

private theorem middleSmall {m a k : Nat} (hm : 2 ≤ m) (hm' : m ≤ 5) (ha : m < a)
    (hr : (a+m+1)%(2*m+3) = 2*m-1)
    (hq : (a+m+1)/(2*m+3) < 2*m-1) (hc : SquareCan m a k) :
    a+m+1 ≤ k*((a+m+1)/(2*m+3)) := by
  rw [square_can_iff hm ha] at hc
  rcases (show m=2 ∨ m=3 ∨ m=4 ∨ m=5 by omega) with rfl|rfl|rfl|rfl
  · rcases (show a=7 ∨ a=14 by omega) with rfl|rfl
    · have h := exclude (by decide) Trace.cert_5_10 hc
      omega
    · have h := exclude (by decide) Trace.cert_5_17 hc
      omega
  · rcases (show a=10 ∨ a=19 ∨ a=28 ∨ a=37 by omega) with rfl|rfl|rfl|rfl
    · have h := exclude (by decide) Trace.cert_7_14 hc
      omega
    · have h := exclude (by decide) Trace.cert_7_23 hc
      omega
    · have h := exclude (by decide) Trace.cert_7_32 hc
      omega
    · have h := exclude (by decide) Trace.cert_7_41 hc
      omega
  · rcases (show a=13 ∨ a=24 ∨ a=35 ∨ a=46 ∨ a=57 ∨ a=68 by omega) with rfl|rfl|rfl|rfl|rfl|rfl
    · have h := exclude (by decide) Trace.cert_9_18 hc
      omega
    · have h := exclude (by decide) Trace.cert_9_29 hc
      omega
    · have h := exclude (by decide) Trace.cert_9_40 hc
      omega
    · have h := exclude (by decide) Trace.cert_9_51 hc
      omega
    · have h := exclude (by decide) Trace.cert_9_62 hc
      omega
    · have h := exclude (by decide) Trace.cert_9_73 hc
      omega
  · rcases (show a=16 ∨ a=29 ∨ a=42 ∨ a=55 ∨ a=68 ∨ a=81 ∨ a=94 ∨ a=107 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · have h := exclude (by decide) Trace.cert_11_22 hc
      omega
    · have h := exclude (by decide) Trace.cert_11_35 hc
      omega
    · have h := exclude (by decide) Trace.cert_11_48 hc
      omega
    · have h := exclude (by decide) Trace.cert_11_61 hc
      omega
    · have h := exclude (by decide) Trace.cert_11_74 hc
      omega
    · have h := exclude (by decide) Trace.cert_11_87 hc
      omega
    · have h := exclude (by decide) Trace.cert_11_100 hc
      omega
    · have h := exclude (by decide) Trace.cert_11_113 hc
      omega

/-- Closed formula for every a when 2 ≤ m ≤ 5. -/
theorem small {m a : Nat} (hm : 2 ≤ m) (hm' : m ≤ 5) (ha : m < a) :
    SquareExact m a (value (2*m+1) (a+m+1)) :=
  square_finish hm ha (fun hr hq _ hc => middleSmall hm hm' ha hr hq hc)

/-- No assumption of periodicity for any of the 63 lower bounds. -/
theorem all_gaps {m a k : Nat} (ht : (m,a,k) ∈ gaps) : SquareExact m a k :=
  gaps_exact small ht

theorem example_28 : SquareExact 3 28 11 := all_gaps (by decide)

theorem critical_small : SquareExact 3 37 11 ∧ SquareExact 4 68 13 ∧ SquareExact 5 107 15 :=
  ⟨all_gaps (by decide), all_gaps (by decide), all_gaps (by decide)⟩

theorem exact_15 : SquareExact 15 145 40 ∧ value 31 161 = 41 := by
  refine ⟨⟨counter, fun k hc => ?_⟩,by decide⟩
  exact exclude (by decide) Trace.cert_31_161 ((square_can_iff (by decide) (by decide)).mp hc)

theorem exact_24 : SquareExact 24 175 66 ∧ value 49 200 = 67 := by
  refine ⟨⟨first_upper, fun k hc => ?_⟩,by decide⟩
  exact exclude (by decide) Trace.cert_49_200 ((square_can_iff (by decide) (by decide)).mp hc)

/-- Exact values on an infinite family where the proposed formula fails. -/
theorem progression (s : Nat) :
    SquareExact (70*s+15) (630*s+145) (172*s+40) ∧
    value (2*(70*s+15)+1) ((630*s+145)+(70*s+15)+1) = 175*s+41 := by
  constructor
  · constructor
    · simpa only [show 10*(7*s)+15 = 70*s+15 by omega,
        show 90*(7*s)+145 = 630*s+145 by omega,
        show 2*((86*(7*s)+145)/7) = 172*s+40 by omega] using Family.upper (7*s)
    · intro k hc
      rw [square_can_iff (by omega) (by omega),
          show 2*(70*s+15)+1 = 31+140*s by omega,
          show 630*s+145+(70*s+15)+1 = 161+700*s by omega] at hc
      apply Nat.le_of_not_gt
      intro hlt
      obtain ⟨x,v⟩ := peak (by omega) hc (by omega : k ≤ 39+172*s) 100
      exact Line.empty Line.cert_31_161 s x v
  · rw [show 2*(70*s+15)+1 = 20*(7*s)+31 by omega,
        show 630*s+145+(70*s+15)+1 = 100*(7*s)+161 by omega,
        Family.candidate]
    omega

end Spike
