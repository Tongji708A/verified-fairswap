import Mathlib.Tactic.Ring

namespace VerifiedFairSwap.FairSwapSoundnessExtractor

/-!
FairSwap locks a non-negative `price` in escrow between two parties.
An honest reveal with no valid gate complaint pays the seller
`(buyerBal - price, sellerBal + price)`.
A valid gate complaint or a seller timeout returns `(buyerBal, sellerBal)`.
-/

/-- Balances after the escrow releases or refunds. -/
def resolve (buyerBal sellerBal price : Int) (refund : Bool) : Int × Int :=
  if refund then (buyerBal, sellerBal) else (buyerBal - price, sellerBal + price)

/-- Refund when the reveal window is missed or a gate complaint is valid. -/
def refundBit (revealedInTime hasBadGate : Bool) : Bool :=
  !revealedInTime || hasBadGate

/-- Buyer balance selected by the refund bit. -/
def buyerFinal (buyerBal price : Int) (refund : Bool) : Int :=
  if refund then buyerBal else buyerBal - price

/-- Seller balance selected by the refund bit. -/
def sellerFinal (sellerBal price : Int) (refund : Bool) : Int :=
  if refund then sellerBal else sellerBal + price

/-- The multiplication gate used by an honest seller: `f zL zR = zL * zR`. -/
def mulGate (zL zR : Int) : Int :=
  zL * zR

/-- Buggy complaint: refund whenever the output wire is zero, ignoring the gate equation. -/
def buggyZeroWire (zg : Int) : Bool :=
  decide (zg = 0)

/-- The sum of the two balances is invariant for every refund bit. -/
theorem two_party_escrow_conservation
    (buyerBal sellerBal price : Int) (refund : Bool) :
    (if refund then buyerBal else buyerBal - price) +
        (if refund then sellerBal else sellerBal + price) =
      buyerBal + sellerBal := by
  cases refund with
  | false =>
    rw [if_neg (by decide : (false : Bool) ≠ true)]
    rw [if_neg (by decide : (false : Bool) ≠ true)]
    ring
  | true =>
    rw [if_pos (rfl : (true : Bool) = true)]
    rw [if_pos (rfl : (true : Bool) = true)]

/-- A contract that refunds on `zg = 0` without checking `zg ≠ f zL zR`
pays the buyer `buyerBal` even though the seller's goods satisfy `0 = 0 * 1`.
The seller therefore loses the positive price that an honest reveal would have paid. -/
theorem false_complaint_without_gate_check_steals_goods
    (buyerBal sellerBal price : Int) (hprice : price > 0) :
    let zL : Int := 0
    let zR : Int := 1
    let zg : Int := 0
    zg = mulGate zL zR ∧
      buggyZeroWire zg = true ∧
      buyerFinal buyerBal price (buggyZeroWire zg) = buyerBal ∧
      sellerFinal sellerBal price (buggyZeroWire zg) = sellerBal ∧
      (sellerBal + price) - sellerFinal sellerBal price (buggyZeroWire zg) = price ∧
      price > 0 := by
  intro zL zR zg
  refine ⟨?goods, ?wire, ?buyer, ?seller, ?loss, hprice⟩
  · simp [zL, zR, zg, mulGate]
  · simp [zg, buggyZeroWire]
  · simp [zg, buggyZeroWire, buyerFinal]
  · simp [zg, buggyZeroWire, sellerFinal]
  · simp [zg, buggyZeroWire, sellerFinal]

/-- An in-time reveal with no bad gate clears the refund bit and pays the seller. -/
theorem honest_seller_always_paid_on_reveal
    (sellerBal price : Int) (revealedInTime hasBadGate : Bool)
    (ht : revealedInTime = true) (hb : hasBadGate = false) :
    let refund := !revealedInTime || hasBadGate
    refund = false ∧ sellerFinal sellerBal price refund = sellerBal + price := by
  intro refund
  simp [refund, sellerFinal, ht, hb]

/-- A silent seller (`revealedInTime = false`) refunds the full buyer balance. -/
theorem silent_seller_timeout_refunds_buyer
    (buyerBal price : Int) (revealedInTime hasBadGate : Bool)
    (ht : revealedInTime = false) :
    (!revealedInTime || hasBadGate) = true ∧
      buyerFinal buyerBal price (!revealedInTime || hasBadGate) = buyerBal := by
  simp [buyerFinal, ht]

end VerifiedFairSwap.FairSwapSoundnessExtractor
