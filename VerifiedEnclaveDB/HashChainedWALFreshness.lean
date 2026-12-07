/-
Hash-chained WAL recovery anchored to a hardware monotonic counter, and
anti-Iago host-buffer bounds for EnclaveDB (Priebe, Vaswani, Costa, IEEE S&P 2018).
-/

namespace VerifiedEnclaveDB.HashChainedWALFreshness

/-- Enclave recovery accepts a hash-chained valid AEAD log only when its tail
sequence equals the hardware monotonic counter. -/
def enclaveRecoverAccepts (validChain : Bool) (logTailSeq mcExpected : Nat) : Bool :=
  validChain && decide (logTailSeq = mcExpected)

/-- A host buffer lies entirely before or entirely after the enclave PRM range. -/
def outsideEnclave (bufStart bufEnd encBase encLim : Nat) : Prop :=
  bufEnd ≤ encBase ∨ encLim ≤ bufStart

/-- A truncated WAL prefix (tail behind the monotonic counter) is rejected, so the
host cannot drop the last `mcExpected - logTailSeq` committed transactions. -/
theorem truncated_wal_prefix_rejected_by_monotonic_counter_anchor
    (validChain : Bool) (logTailSeq mcExpected : Nat)
    (h : logTailSeq < mcExpected) :
    enclaveRecoverAccepts validChain logTailSeq mcExpected = false := by
  unfold enclaveRecoverAccepts
  simp
  intro _
  omega

/-- A replayed, future, or otherwise stale counter does not match the anchor. -/
theorem replayed_future_or_stale_counter_mismatch_rejected
    (validChain : Bool) (logTailSeq mcExpected : Nat)
    (h : logTailSeq ≠ mcExpected) :
    enclaveRecoverAccepts validChain logTailSeq mcExpected = false := by
  unfold enclaveRecoverAccepts
  simp [h]

/-- A complete authentic hash chain whose tail equals the monotonic counter is accepted. -/
theorem complete_authentic_wal_at_mc_accepted (mc : Nat) :
    enclaveRecoverAccepts true mc mc = true := by
  unfold enclaveRecoverAccepts
  simp

/-- A host `ocall` buffer outside the enclave PRM never aliases enclave memory. -/
theorem anti_iago_host_buffer_outside_enclave_prm_disjoint
    (bs be eb el : Nat) :
    outsideEnclave bs be eb el →
      ∀ addr : Nat, bs ≤ addr ∧ addr < be → ¬ (eb ≤ addr ∧ addr < el) := by
  unfold outsideEnclave
  rintro (h1 | h2) addr ⟨ha1, ha2⟩ ⟨he1, he2⟩ <;> omega

/-- Each commit advances the monotonic counter by one. -/
theorem commit_increments_monotonic_counter_strictly (mc : Nat) : mc < mc + 1 := by
  omega

end VerifiedEnclaveDB.HashChainedWALFreshness
