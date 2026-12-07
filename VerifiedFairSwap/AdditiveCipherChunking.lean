import Mathlib.Tactic.Ring

namespace VerifiedFairSwap.AdditiveCipherChunking

/-!
FairSwap (Dziembowski, Eckey, Faust, CCS 2018) models counter-mode chunk
encryption as addition of a one-time pad mask in a commutative ring.
`ℤ` is the canonical instance of `[CommRing R]`.
-/

variable {R : Type*} [CommRing R]

/-- Encrypt a witness chunk by adding the counter-mode mask. -/
def encChunk (w mask : R) : R :=
  w + mask

/-- Decrypt a ciphertext chunk by subtracting the counter-mode mask. -/
def decChunk (c mask : R) : R :=
  c - mask

theorem dec_enc_roundtrip (w mask : R) : decChunk (encChunk w mask) mask = w := by
  unfold decChunk encChunk
  ring

theorem enc_dec_roundtrip (c mask : R) : encChunk (decChunk c mask) mask = c := by
  unfold decChunk encChunk
  ring

/-- A ciphertext and its mask determine the witness chunk. -/
theorem fixed_ciphertext_and_key_uniquely_binds_witness (w1 w2 mask : R)
    (h : encChunk w1 mask = encChunk w2 mask) : w1 = w2 := by
  unfold encChunk at h
  calc
    w1 = w1 + mask - mask := by ring
    _ = w2 + mask - mask := by rw [h]
    _ = w2 := by ring

/-- For a fixed witness, encryption is a bijection on the pad (one-time pad chunk hiding). -/
theorem chunk_bijection_uniform_pad (w mask1 mask2 : R) :
    mask1 = mask2 ↔ encChunk w mask1 = encChunk w mask2 := by
  constructor
  · intro h
    rw [h]
  · intro h
    unfold encChunk at h
    calc
      mask1 = w + mask1 - w := by ring
      _ = w + mask2 - w := by rw [h]
      _ = mask2 := by ring

/-- Decrypting under a different mask does not recover the witness. -/
theorem wrong_key_mask_corrupts_chunk (w mask mask' : R) (h_ne : mask' ≠ mask) :
    decChunk (encChunk w mask) mask' ≠ w := by
  unfold decChunk encChunk
  intro h
  apply h_ne
  calc
    mask' = mask + w - (w + mask - mask') := by ring
    _ = mask + w - w := by rw [h]
    _ = mask := by ring

end VerifiedFairSwap.AdditiveCipherChunking
