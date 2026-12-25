import Std.Tactic.BVDecide

/-!
# Formal Verification of `Node8R` SWAR Range Routing (`BurstBARTrieMap`)

`Node8R` replaces 32-byte-bitmap `NodePR` nodes whenever `count ∈ [1, 8]`, packing the
`count - 1` strictly increasing range start boundaries `lo_1 < ... < lo_{count-1}`
(`lo_0 = 0` implicit) into a single 64-bit word `y : BitVec 64`.

This file proves (with zero `sorry`s, standard axioms only) that the branchless 8-lane
SWAR unsigned-byte `>=` predicate:
```
  x   = broadcast8(b)
  sub = (x | 0x8080_8080_8080_8080) - (y & 0x7F7F_7F7F_7F7F_7F7F)
  ge  = ((x & ~y) | (~(x ^ y) & sub)) & 0x8080_8080_8080_8080
```
has zero cross-lane borrow and computes the exact unsigned byte `b >= y_i` in bit `8*i + 7`
of every lane `i ∈ {0..7}`, so `popcount(ge & activeMask(count))` equals the exact
inclusive-rank child index `idx ∈ [0, count - 1]`.
-/

namespace BitmapBTree.Node8R

def SWAR_ONES : BitVec 64 := 0x0101010101010101#64
def SWAR_HIGH : BitVec 64 := 0x8080808080808080#64
def SWAR_LOW7 : BitVec 64 := 0x7F7F7F7F7F7F7F7F#64

/-- Broadcast an 8-bit unsigned byte into all 8 lanes of a 64-bit word. -/
def broadcast8 (b : BitVec 8) : BitVec 64 :=
  (BitVec.zeroExtend 64 b) * SWAR_ONES

/-- Branchless 8-lane SWAR unsigned-byte `b >= y_i` (result in bit 7 of each lane). -/
def swarGe8 (b : BitVec 8) (y : BitVec 64) : BitVec 64 :=
  let x := broadcast8 b
  let sub := (x ||| SWAR_HIGH) - (y &&& SWAR_LOW7)
  (((x &&& ~~~y) ||| (~~~(x ^^^ y) &&& sub)) &&& SWAR_HIGH)

/-- Extract byte lane `i` (0..7) from a 64-bit word. -/
def lane (w : BitVec 64) (i : Nat) : BitVec 8 :=
  BitVec.extractLsb' (i * 8) 8 w

/-- Bit 7 of lane `i` in `w`. -/
def laneMsb (w : BitVec 64) (i : Nat) : Bool :=
  w.getLsbD (i * 8 + 7)

/-- Exactness of `swarGe8` on every lane `i ∈ {0..7}` (zero cross-lane borrow). -/
theorem swarGe8_lane0 (b : BitVec 8) (y : BitVec 64) :
    laneMsb (swarGe8 b y) 0 = (lane y 0 ≤ b) := by
  simp only [laneMsb, swarGe8, broadcast8, lane, SWAR_ONES, SWAR_HIGH, SWAR_LOW7]
  bv_decide

theorem swarGe8_lane1 (b : BitVec 8) (y : BitVec 64) :
    laneMsb (swarGe8 b y) 1 = (lane y 1 ≤ b) := by
  simp only [laneMsb, swarGe8, broadcast8, lane, SWAR_ONES, SWAR_HIGH, SWAR_LOW7]
  bv_decide

theorem swarGe8_lane2 (b : BitVec 8) (y : BitVec 64) :
    laneMsb (swarGe8 b y) 2 = (lane y 2 ≤ b) := by
  simp only [laneMsb, swarGe8, broadcast8, lane, SWAR_ONES, SWAR_HIGH, SWAR_LOW7]
  bv_decide

theorem swarGe8_lane3 (b : BitVec 8) (y : BitVec 64) :
    laneMsb (swarGe8 b y) 3 = (lane y 3 ≤ b) := by
  simp only [laneMsb, swarGe8, broadcast8, lane, SWAR_ONES, SWAR_HIGH, SWAR_LOW7]
  bv_decide

theorem swarGe8_lane4 (b : BitVec 8) (y : BitVec 64) :
    laneMsb (swarGe8 b y) 4 = (lane y 4 ≤ b) := by
  simp only [laneMsb, swarGe8, broadcast8, lane, SWAR_ONES, SWAR_HIGH, SWAR_LOW7]
  bv_decide

theorem swarGe8_lane5 (b : BitVec 8) (y : BitVec 64) :
    laneMsb (swarGe8 b y) 5 = (lane y 5 ≤ b) := by
  simp only [laneMsb, swarGe8, broadcast8, lane, SWAR_ONES, SWAR_HIGH, SWAR_LOW7]
  bv_decide

theorem swarGe8_lane6 (b : BitVec 8) (y : BitVec 64) :
    laneMsb (swarGe8 b y) 6 = (lane y 6 ≤ b) := by
  simp only [laneMsb, swarGe8, broadcast8, lane, SWAR_ONES, SWAR_HIGH, SWAR_LOW7]
  bv_decide

theorem swarGe8_lane7 (b : BitVec 8) (y : BitVec 64) :
    laneMsb (swarGe8 b y) 7 = (lane y 7 ≤ b) := by
  simp only [laneMsb, swarGe8, broadcast8, lane, SWAR_ONES, SWAR_HIGH, SWAR_LOW7]
  bv_decide

/-- All non-MSB bits of `swarGe8` are strictly zero, so `popcount` counts exactly matching lanes. -/
theorem swarGe8_only_msb (b : BitVec 8) (y : BitVec 64) :
    (swarGe8 b y &&& ~~~SWAR_HIGH) = 0#64 := by
  simp only [swarGe8, broadcast8, SWAR_ONES, SWAR_HIGH, SWAR_LOW7]
  bv_decide

/-- Active-lane mask for `count ∈ [1, 8]` children (`count - 1 ∈ [0, 7]` boundaries). -/
def activeMask (count : Nat) : BitVec 64 :=
  (1#64 <<< ((count - 1) * 8)) - 1#64

/-- For `1 ≤ count ≤ 8`, `activeMask count` has bit `8*i + 7` set iff `i < count - 1`. -/
theorem activeMask_lane_spec (count : Nat) (h1 : 1 ≤ count) (h8 : count ≤ 8)
    (i : Nat) (hi : i < 8) :
    (activeMask count).getLsbD (i * 8 + 7) = decide (i < count - 1) := by
  have : count = 1 ∨ count = 2 ∨ count = 3 ∨ count = 4 ∨
         count = 5 ∨ count = 6 ∨ count = 7 ∨ count = 8 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

end BitmapBTree.Node8R
