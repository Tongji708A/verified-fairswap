import Mathlib.Tactic.Ring

namespace VerifiedFairSwap.LogarithmicDisputeGas

/-!
FairSwap (Dziembowski, Eckey, Faust, CCS 2018) keeps the optimistic path
constant and confines a dispute to three Merkle openings of the circuit depth.
A naive judge instead evaluates every gate on chain.
-/

/-- Optimistic acceptance: one constant on-chain check. -/
def happyGas : Nat := 1

/-- Dispute: three Merkle openings of the given depth, plus the gate check. -/
def disputeGas (depth : Nat) : Nat := 3 * depth + 1

/-- Naive on-chain predicate: one unit per gate. -/
def naiveGas (numGates : Nat) : Nat := numGates

/-- The happy path is strictly cheaper than any positive-depth dispute. -/
theorem optimistic_happy_path_constant (d : Nat) (hd : 1 ≤ d) :
    happyGas < disputeGas d := by
  unfold happyGas disputeGas
  omega

/-- Depth 20 costs 61 hash openings against `2 ^ 20 = 1_048_576` naive gates. -/
theorem logarithmic_dispute_beats_million_gates :
    disputeGas 20 < naiveGas (2 ^ 20) := by
  decide

/-- Shifted form of the depth bound, so the inductive step has no extra hypothesis. -/
private theorem three_openings_lt_pow (k : Nat) :
    3 * (5 + k) + 1 < 2 ^ (5 + k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hpow : 3 < 2 ^ (5 + k) := by
      have hbase : (4 : Nat) ≤ 2 ^ (5 + k) := by
        have h22 : 2 ^ 2 ≤ 2 ^ (5 + k) :=
          Nat.pow_le_pow_right (by decide : (1 : Nat) ≤ 2) (by omega : 2 ≤ 5 + k)
        simpa using h22
      omega
    calc
      3 * (5 + (k + 1)) + 1
          = 3 * (5 + k) + 1 + 3 := by ring
      _ < 2 ^ (5 + k) + 3 := Nat.add_lt_add_right ih 3
      _ < 2 ^ (5 + k) + 2 ^ (5 + k) := Nat.add_lt_add_left hpow _
      _ = 2 * 2 ^ (5 + k) := by ring
      _ = 2 ^ (5 + (k + 1)) := by
          rw [show 5 + (k + 1) = (5 + k) + 1 by ring, Nat.pow_succ]
          ring

/-- From depth 5 (`16 < 32`) onward, three openings beat a full `2 ^ d` circuit. -/
theorem dispute_strictly_beats_2pow_depth (d : Nat) (hd : 5 ≤ d) :
    3 * d + 1 < 2 ^ d := by
  rcases Nat.exists_eq_add_of_le hd with ⟨k, rfl⟩
  exact three_openings_lt_pow k

/-- Deeper Merkle paths never get cheaper. -/
theorem dispute_monotone_in_depth (d1 d2 : Nat) (h : d1 ≤ d2) :
    disputeGas d1 ≤ disputeGas d2 := by
  unfold disputeGas
  omega

/-- With no disputes, `n` trades cost exactly `n` happy-path units. -/
theorem amortized_expected_gas_bound (n disputes : Nat) (h : disputes = 0) :
    n * happyGas = n + disputes := by
  simp [happyGas, h]

end VerifiedFairSwap.LogarithmicDisputeGas
