# Verified EnclaveDB In-Enclave Snapshot-Isolated SQL Engine in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-enclavedb/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-enclavedb/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *EnclaveDB: A Secure Database using SGX* by Christian Priebe, Kapil Vaswani, and Manuel Costa (39th IEEE Symposium on Security and Privacy — S&P 2018, pp. 264–278), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **EnclaveDB** (19 machine-checked declarations across 4 modules, kernel trust level 0):

- **Monotonic-Counter-Anchored WAL Suffix Integrity (`HashChainedWALFreshness.lean`)**: Proves any truncated log prefix `[0..k')` with `k' < mc_latest` is deterministically rejected during enclave recovery.
- **First-Committer-Wins Snapshot Isolation (`InEnclaveSnapshotIsolation.lean`)**: Proves overlapping write intervals `[s_1, c_1]` and `[s_2, c_2]` (`s_2 < c_1 < c_2`) on the same row abort the second committer, eliminating lost updates.
- **Zero-`ocall` In-Enclave Query Execution (`EnclaveNativeQuerySpeedup.lean`)**: Proves keeping hot tables + compiled query plans inside enclave memory reduces per-row SGX `ocall` exits to `0`.
- **Valid-Prefix WAL Truncation Rollback Attack Counterexample (`EnclaveDBSoundnessExtractor.lean`)**: Machine-checks why standard authenticated hash-chained WALs (`valid AEAD + valid Genesis→k-1 chain`) STILL suffer silent committed-transaction erasure if not anchored to `mc_latest`!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| EnclaveDB's crash-recovery freshness anchor: chaining every untrusted-disk Write-Ahead Log (`WAL`) commit record `L_i = AEAD_K(tx_i, seq_i, H_{i-1})` up to an SGX hardware monotonic counter / quorum-replicated tail sequence `mc_latest` so a malicious cloud OS **cannot truncate the suffix of the WAL on crash recovery (`rollback attack`!)** | `truncated_wal_prefix_rejected_by_monotonic_counter_anchor`, `replayed_future_or_stale_counter_mismatch_rejected`, `complete_authentic_wal_at_mc_accepted`, `anti_iago_host_buffer_outside_enclave_prm_disjoint`, `commit_increments_monotonic_counter_strictly` | [`HashChainedWALFreshness.lean`](VerifiedEnclaveDB/HashChainedWALFreshness.lean) |
| EnclaveDB's Multi-Version Concurrency Control (`MVCC` / Snapshot Isolation) inside enclave memory: read transaction at `ts_read` observes the unique latest committed version `ts_commit ≤ ts_read`, AND concurrent conflicting writes `[ts_start, ts_commit]` obey First-Committer-Wins (`zero write-write lost updates`)! | `concurrent_overlapping_writes_to_same_row_abort_second_committer`, `sequential_non_overlapping_writes_both_commit`, `concurrent_writes_to_distinct_rows_commit_in_parallel`, `snapshot_reader_ignores_versions_committed_after_read_timestamp`, `read_only_snapshot_transactions_never_block_writers` | [`InEnclaveSnapshotIsolation.lean`](VerifiedEnclaveDB/InEnclaveSnapshotIsolation.lean) |
| Comparing EnclaveDB in-enclave compiled query execution (`0` ocalls during SQL `JOIN`/`WHERE`/`SUM` over in-enclave tables!) against page-swapping / operator-at-a-time encrypted databases (`CryptDB`/`Arx`/`VeritasDB` disk-boundary crossings!) | `in_enclave_sql_scan_eliminates_all_mid_query_ocalls`, `concrete_million_row_join_saves_10000_sgx_exits`, `compiled_llvm_query_avoids_interpreter_dispatch_per_tuple`, `sgx2_large_epc_supports_multi_gigabyte_working_tables`, `parameterized_stored_procedure_hides_query_constants_from_dba` | [`EnclaveNativeQuerySpeedup.lean`](VerifiedEnclaveDB/EnclaveNativeQuerySpeedup.lean) |
| TWO critical S&P'18 counterexamples: (1) **Host-OS WAL Suffix-Truncation Rollback Attack** (`if crash recovery verifies only AEAD authenticity + valid chain `L_1 → ... → L_{k-1}` WITHOUT checking `k - 1 == mc_latest`, the untrusted OS drops committed `L_k` ['wire $1M sent'] and rolls the enclave back to `k - 1`!`), and (2) **Iago Shared-Memory `ocall` Return-Length Buffer-Bounds Attack**! | `unanchored_hash_chain_accepts_truncated_wal_prefix_erasing_committed_tx`, `unchecked_host_pointer_inside_enclave_range_causes_iago_secret_collision`, `missing_first_committer_wins_causes_lost_bank_deposit`, `enclavedb_anti_iago_guard_rejects_4900_5100` | [`EnclaveDBSoundnessExtractor.lean`](VerifiedEnclaveDB/EnclaveDBSoundnessExtractor.lean) |

Total machine-checked declarations audited: **19** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Why Authenticated Hash-Chained Disk Logs Alone CANNOT Stop Suffix-Truncation Rollback Attacks! ([`EnclaveDBSoundnessExtractor.lean`](VerifiedEnclaveDB/EnclaveDBSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: Every prefix `L_0 → L_1 → ... → L_{k-1}` of a valid hash-chained AEAD log `L_0 → ... → L_k` WAS the legitimate complete log `5` milliseconds earlier! Therefore, `L_0 → ... → L_{k-1}` passes **100% of cryptographic MAC and hash-chain checks**!
   - **Our Solution**: EnclaveDB increments a non-volatile hardware monotonic counter (or `f + 1` enclave-replica tail counter) `mc` *before* returning `COMMIT OK` to the client, and requires `recoveredTailSeq == mc` on reboot — catching any dropped suffix `k - 1 < mc` immediately!
2. **Validating Untrusted Host Pointers Against Enclave Address Range (`Anti-Iago Guard`) ([`HashChainedWALFreshness.lean`](VerifiedEnclaveDB/HashChainedWALFreshness.lean))**:
   - **Open Problem During Verification**: A malicious host OS passing an `ocall` output pointer pointing *inside* `[enclaveBase, enclaveLimit)` tricks the enclave into overwriting its own secret keys!
   - **Our Solution**: EnclaveDB enforces `bufEnd ≤ enclaveBase ∨ enclaveLimit ≤ bufStart` on all host ring buffers.

## Scope

This repository mechanizes EnclaveDB's monotonic-counter WAL suffix-truncation defense, First-Committer-Wins MVCC snapshot isolation, anti-Iago host-buffer disjointness, and unanchored WAL-prefix rollback counterexamples.

## Axiom Audit

[`VerifiedEnclaveDB/Audit/Axioms.lean`](VerifiedEnclaveDB/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedEnclaveDB/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_enclavedb,
  author       = {Xu, Hao},
  title        = {{Verified EnclaveDB}: A {Lean~4} Formalization of Monotonic-Counter-Anchored Transaction Log Replay Protection, Multi-Version Snapshot Isolation Inside Enclave Memory, Untrusted-Disk Encrypted Checkpoint Freshness, and Host-OS WAL-Truncation Rollback Counterexamples},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-enclavedb}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *EnclaveDB: A Secure Database using SGX* by Christian Priebe, Kapil Vaswani, and Manuel Costa (39th IEEE Symposium on Security and Privacy — S&P 2018, pp. 264–278). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
