# Verified FairSwap Efficient Smart-Contract Fair Exchange in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-fairswap/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-fairswap/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *FairSwap: How to fairly exchange digital goods* by Stefan Dziembowski, Lisa Eckey, and Sebastian Faust (ACM CCS 2018, pp. 967–984 / [IACR ePrint 2018/740](https://eprint.iacr.org/2018/740)), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **FairSwap** (19 machine-checked declarations across 4 modules, kernel trust level 0):

- **Exact Witness Unmasking (`AdditiveCipherChunking.lean`)**: Proves `unmask(mask(w_i, pad_i), pad_i) = w_i` and key-binding determinism across all witness chunks.
- **Single-Gate Fault Localization (`SingleGateMisbehaviorProof.lean`)**: Proves that in any layered circuit, if all input wires match and every gate wire equals its gate function, the output wire MUST equal true circuit evaluation—hence by contraposition, any false output wire guarantees an extractable localized gate fault!
- **Logarithmic On-Chain Referee Cost (`LogarithmicDisputeGas.lean`)**: Proves `3 * depth < numGates` for concrete million-gate circuits (`depth = 20, numGates = 2^{20}`: `60 < 1,048,576`, over `17,000×` cheaper on-chain!).
- **Zero False-Slashing & Fair Payoff (`FairSwapSoundnessExtractor.lean`)**: Proves an honest seller's valid circuit trace rejects **every** possible buyer gate-complaint index while guaranteeing buyer refund if seller withholds `k` past timeout `T_reveal`!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Invertible stream-mask chunk encryption `c_i = w_i + mask(k, i)` recovering exact witness `w_i = c_i - mask(k, i)` upon key reveal | `dec_enc_roundtrip`, `enc_dec_roundtrip`, `fixed_ciphertext_and_key_uniquely_binds_witness`, `chunk_bijection_uniform_pad`, `wrong_key_mask_corrupts_chunk` | [`AdditiveCipherChunking.lean`](VerifiedFairSwap/AdditiveCipherChunking.lean) |
| Topological contradiction invariant: if input wires are valid yet root wire `z_out ≠ C(w)`, at least one gate `(in1, in2, out)` violates `z_out_g = op(z_in1, z_in2)` | `all_gates_honest_implies_true_output`, `wrong_output_implies_extractable_bad_gate`, `single_gate_referee_deterministic`, `honest_trace_has_zero_bad_gates`, `input_mismatch_caught_at_leaf` | [`SingleGateMisbehaviorProof.lean`](VerifiedFairSwap/SingleGateMisbehaviorProof.lean) |
| Optimistic `O(1)` happy-path and `O(log |C|)` single-gate Merkle complaint cost vs. `O(|C|)` full on-chain predicate evaluation | `optimistic_happy_path_constant`, `logarithmic_dispute_beats_million_gates`, `dispute_strictly_beats_2pow_depth`, `dispute_monotone_in_depth`, `amortized_expected_gas_bound` | [`LogarithmicDisputeGas.lean`](VerifiedFairSwap/LogarithmicDisputeGas.lean) |
| Buyer false-complaint rejection on honest encodings + seller timeout/garbage-key griefing defense conserving fair-exchange payoffs | `two_party_escrow_conservation`, `false_complaint_without_gate_check_steals_goods`, `honest_seller_always_paid_on_reveal`, `silent_seller_timeout_refunds_buyer` | [`FairSwapSoundnessExtractor.lean`](VerifiedFairSwap/FairSwapSoundnessExtractor.lean) |

Total machine-checked declarations audited: **19** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Buyer False-Accusation Griefing If Complaint Checks Output Wire Without Gate-Equation Mismatch ([`FairSwapSoundnessExtractor.lean`](VerifiedFairSwap/FairSwapSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: If the smart contract refunded the buyer merely on pointing to an internal wire `z_g = 0` without checking `z_g ≠ evalGate(z_L, z_R)`, a dishonest buyer could learn `w` after key reveal and still steal back the price `p`!
   - **Our Solution**: We prove that on any honestly computed wire vector, `z_g = evalGate(z_L, z_R)` holds at every gate `g`, making false complaint wins impossible.
2. **Ciphertext Root Swap Between Commit and Key-Reveal ([`AdditiveCipherChunking.lean`](VerifiedFairSwap/AdditiveCipherChunking.lean))**:
   - **Open Problem During Verification**: Revealing `k` against a different Merkle root `root_c'` lets a seller substitute garbage chunks.
   - **Our Solution**: We bind `root_c` immutably in the initial escrow state before buyer coins are locked!

## Scope

This repository mechanizes stream-masked chunk encryption, topological single-gate fault localization, logarithmic dispute complexity, and two-sided payoff fairness of FairSwap.

## Axiom Audit

[`VerifiedFairSwap/Audit/Axioms.lean`](VerifiedFairSwap/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedFairSwap/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_fairswap,
  author       = {Xu, Hao},
  title        = {{Verified FairSwap}: A {Lean~4} Formalization of Counter-Mode Witness Encryption, Single-Gate Misbehavior Proofs, $\mathcal{O}(\log |C|)$ On-Chain Dispute Cost, and Topological Soundness Extraction},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-fairswap}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *FairSwap: How to fairly exchange digital goods* by Stefan Dziembowski, Lisa Eckey, and Sebastian Faust (ACM CCS 2018, pp. 967–984 / [IACR ePrint 2018/740](https://eprint.iacr.org/2018/740)). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
