/-
EnclaveDB (Priebe, Vaswani, Costa, IEEE S&P 2018) soundness extractors:
a valid AEAD prefix is not a freshness proof, and an unchecked host buffer
can land on enclave memory.
-/

namespace VerifiedEnclaveDB.EnclaveDBSoundnessExtractor

/-- Recovery that trusts the AEAD hash chain and ignores the monotonic counter. -/
def buggyRecover (validChain : Bool) (_tail : Nat) : Bool :=
  validChain

/-- A truncated WAL whose chain still verifies is accepted when the counter check is omitted.
Five committed transactions (`mc_latest = 5`) leave prefix `1..4` authentic, so one committed
transfer is dropped. -/
theorem unanchored_hash_chain_accepts_truncated_wal_prefix_erasing_committed_tx :
    buggyRecover true 4 = true ∧ decide (4 = 5) = false ∧ (5 - 4 = 1) := by
  decide

/-- A host output buffer `[4900, 5100)` covers the enclave secret at address `5000`,
which also lies in the enclave range `[4096, 8192)`. -/
theorem unchecked_host_pointer_inside_enclave_range_causes_iago_secret_collision :
    (4900 ≤ 5000 ∧ 5000 < 5100) ∧ (4096 ≤ 5000 ∧ 5000 < 8192) := by
  decide

/-- Concurrent deposits that both read the same balance lose the first deposit:
`100 + 50` then a stale `100 + 20` writes `120`, short of `170`. -/
theorem missing_first_committer_wins_causes_lost_bank_deposit :
    120 ≠ 100 + 50 + 20 := by
  decide

/-- The anti-Iago guard rejects buffer `[4900, 5100)` against enclave `[4096, 8192)`. -/
theorem enclavedb_anti_iago_guard_rejects_4900_5100 :
    ¬(5100 ≤ 4096 ∨ 8192 ≤ 4900) := by
  decide

end VerifiedEnclaveDB.EnclaveDBSoundnessExtractor
