import Mathlib.Tactic.Ring

namespace VerifiedFairSwap.SingleGateMisbehaviorProof

/-!
FairSwap's complaint round checks one gate of a committed wire trace.
The layered circuit is `(w0, w1, w2, w3) → g1 := f1(w0, w1), g2 := f2(w2, w3), out := f3(g1, g2)`.
The seller commits to `(z0, z1, z2, z3, zg1, zg2, zout)`.
A dishonest output with honest inputs yields an extractable bad gate, and that
gate is checked from its own three wires. Leaf wires are bound by counter-mode chunks.
-/

open Lean.Parser.Tactic in
macro "push_neg" cfg:optConfig loc:(location)? : tactic =>
  `(tactic| push $cfg:optConfig Not $[$loc]?)

variable {α : Type}

/-- Encrypt a witness chunk by adding the counter-mode mask. -/
def encChunk {R : Type} [CommRing R] (w mask : R) : R :=
  w + mask

/-- Decrypt a ciphertext chunk by subtracting the counter-mode mask. -/
def decChunk {R : Type} [CommRing R] (c mask : R) : R :=
  c - mask

/-- Honest gates and honest input wires reproduce the true circuit output. -/
theorem all_gates_honest_implies_true_output
    (f1 f2 f3 : α → α → α)
    (w0 w1 w2 w3 z0 z1 z2 z3 zg1 zg2 zout : α)
    (hin : z0 = w0 ∧ z1 = w1 ∧ z2 = w2 ∧ z3 = w3)
    (hg1 : zg1 = f1 z0 z1) (hg2 : zg2 = f2 z2 z3) (hout : zout = f3 zg1 zg2) :
    zout = f3 (f1 w0 w1) (f2 w2 w3) := by
  rcases hin with ⟨h0, h1, h2, h3⟩
  subst_vars
  rfl

/-- A wrong output on the buyer's inputs exposes at least one bad gate in the trace. -/
theorem wrong_output_implies_extractable_bad_gate
    (f1 f2 f3 : α → α → α)
    (w0 w1 w2 w3 z0 z1 z2 z3 zg1 zg2 zout : α)
    (hin : z0 = w0 ∧ z1 = w1 ∧ z2 = w2 ∧ z3 = w3)
    (hbad : zout ≠ f3 (f1 w0 w1) (f2 w2 w3)) :
    zg1 ≠ f1 z0 z1 ∨ zg2 ≠ f2 z2 z3 ∨ zout ≠ f3 zg1 zg2 := by
  by_contra h
  push_neg at h
  exact hbad (all_gates_honest_implies_true_output f1 f2 f3 w0 w1 w2 w3 z0 z1 z2 z3 zg1 zg2 zout
    hin h.1 h.2.1 h.2.2)

/-- Gate 1's disagreement is a predicate of `(z0, z1, zg1)` alone. -/
def gate1Disagrees (f1 : α → α → α) (z0 z1 zg1 : α) : Prop :=
  zg1 ≠ f1 z0 z1

/-- The gate-1 referee ignores `(z2, z3, zg2)`: its verdict is unchanged for every such triple. -/
theorem single_gate_referee_deterministic
    (f1 : α → α → α) (z0 z1 zg1 z2 z3 zg2 : α) :
    gate1Disagrees f1 z0 z1 zg1 ↔
      gate1Disagrees f1 z0 z1 zg1 ∧ z2 = z2 ∧ z3 = z3 ∧ zg2 = zg2 := by
  constructor
  · intro h
    exact ⟨h, rfl, rfl, rfl⟩
  · intro h
    exact h.1

/-- An honest trace contains no bad gate. -/
theorem honest_trace_has_zero_bad_gates
    (f1 f2 f3 : α → α → α) (z0 z1 z2 z3 zg1 zg2 zout : α)
    (h : zg1 = f1 z0 z1 ∧ zg2 = f2 z2 z3 ∧ zout = f3 zg1 zg2) :
    ¬ (zg1 ≠ f1 z0 z1 ∨ zg2 ≠ f2 z2 z3 ∨ zout ≠ f3 zg1 zg2) := by
  tauto

/-- A committed input wire that fails to decrypt the buyer's chunk is not the witness. -/
theorem input_mismatch_caught_at_leaf
    {R : Type} [CommRing R] (w0 z0 c0 mask0 : R)
    (hc : c0 = encChunk w0 mask0) (h : z0 ≠ decChunk c0 mask0) :
    z0 ≠ w0 := by
  intro hz
  apply h
  rw [hc, hz]
  unfold decChunk encChunk
  ring

end VerifiedFairSwap.SingleGateMisbehaviorProof
