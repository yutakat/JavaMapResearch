/-
  Wormhole/Tests.lean

  Executable `#guard` tests exercising every subtle Wormhole invariant & edge case:
  1. `shortestAnchor` truncation (`prevMax < anchor ≤ nextMin`)
  2. `Bitmap256.prevSetBit` across all 4 64-bit word boundaries (`0..255`)
  3. Zero-false-positive `swarEqByte8` (specifically verifying the `0x01` above `0x00` borrow trap!)
  4. All 4 `metaTrieRoute` subcases (1a: exact anchor, 1b: non-anchor prefix, 2a: sibling jump, 2b: no prev child)
  5. Multi-leaf dynamic insert/split (`maxLeafSize = 4`, 30 keys), empty key `[]`, prefix keys,
     and delete-time leaf merge collapsing leaves back down!
-/

import Wormhole.Tree
import Wormhole.Incremental

namespace Wormhole.Tests

private def strBytes (s : String) : Bytes :=
  s.toUTF8.toList

/-! ### 1. Shortest Distinguishing Anchor Key -/

#guard shortestAnchor (strBytes "key-p-000123") (strBytes "key-p-000200") == strBytes "key-p-0002"
#guard shortestAnchor [] (strBytes "abc") == strBytes "a"
#guard shortestAnchor (strBytes "ab") (strBytes "abc") == strBytes "abc"
#guard shortestAnchor (strBytes "a") (strBytes "b") == strBytes "b"

/-! ### 2. 256-Bit Child-Byte Bitmap `prevSetBit` Across Word Boundaries -/

private def testBm : Bitmap256 :=
  (((Bitmap256.empty.setBit 0).setBit 63).setBit 64).setBit 200

#guard testBm.prevSetBit 0 == none
#guard testBm.prevSetBit 1 == some 0
#guard testBm.prevSetBit 63 == some 0
#guard testBm.prevSetBit 64 == some 63
#guard testBm.prevSetBit 65 == some 64
#guard testBm.prevSetBit 200 == some 64
#guard testBm.prevSetBit 201 == some 200
#guard testBm.prevSetBit 255 == some 200

/-! ### 3. Zero-False-Positive 8-Way SWAR Hash-Tag Match -/

-- Classic borrow-bug case: lane 0 matches (`0x42 ^ 0x42 = 0x00`), lane 1 differs by 1 (`0x43 ^ 0x42 = 0x01`).
-- Borrow-based `(xor - 0x0101...) & ~xor & 0x8080...` gives a FALSE POSITIVE on lane 1;
-- our verified `swarEqByte8` matches ONLY lane 0 and lane 5!
private def testTags : UInt64 := 0x9988427766554342

#guard swarEqByte8 testTags 0x42 == 0x0000800000000080
#guard swarEqByte8 testTags 0x43 == 0x0000000000008000
#guard swarEqByte8 testTags 0x00 == 0x0000000000000000
#guard swarEqByte8 0xFFFFFFFFFFFFFFFF 0xFF == 0x8080808080808080

/-! ### 4. All 4 `metaTrieRoute` Subcases (1a, 1b, 2a, 2b) -/

private def testAnchors : List Bytes :=
  [ [], strBytes "app", strBytes "apple", strBytes "banana", strBytes "cat" ]

private def testMt : MetaTrie := buildMetaTrie testAnchors

-- Subcase 1a: exact anchor keys -> `u.leftmost`
#guard metaTrieRoute testMt [] == 0
#guard metaTrieRoute testMt (strBytes "app") == 1
#guard metaTrieRoute testMt (strBytes "apple") == 2
#guard metaTrieRoute testMt (strBytes "banana") == 3
#guard metaTrieRoute testMt (strBytes "cat") == 4

-- Subcase 1b: strict non-anchor prefix in MetaTrie -> `u.leftmost - 1`
#guard metaTrieRoute testMt (strBytes "a") == 0
#guard metaTrieRoute testMt (strBytes "ap") == 0
#guard metaTrieRoute testMt (strBytes "appl") == 1
#guard metaTrieRoute testMt (strBytes "ban") == 2
#guard metaTrieRoute testMt (strBytes "ca") == 3

-- Subcase 2a: sibling jump via `prevSetBit` -> `(mt.get (p ++ [c])).rightmost`
#guard metaTrieRoute testMt (strBytes "apricot") == 2   -- p="ap", b='r', prev='p' -> "app"'s rightmost = 2 ("apple")!
#guard metaTrieRoute testMt (strBytes "avocado") == 2   -- p="a", b='v', prev='p' -> "ap"'s rightmost = 2!
#guard metaTrieRoute testMt (strBytes "band") == 3      -- p="ban", b='d', prev='a' -> "bana"'s rightmost = 3!
#guard metaTrieRoute testMt (strBytes "dog") == 4       -- p="", b='d', prev='c' -> "c"'s rightmost = 4!

-- Subcase 2b: no child byte `< b` -> `u.leftmost` if `isAnchor` else `u.leftmost - 1`
#guard metaTrieRoute testMt (strBytes "000") == 0       -- p="" (isAnchor=true), b='0' < 'a' -> 0
#guard metaTrieRoute testMt (strBytes "app0") == 1      -- p="app" (isAnchor=true), b='0' < 'l' -> 1
#guard metaTrieRoute testMt (strBytes "aaa") == 0       -- p="a" (isAnchor=false), b='a' < 'p' -> 1 - 1 = 0
#guard metaTrieRoute testMt (strBytes "ap0") == 0       -- p="ap" (isAnchor=false), b='0' < 'p' -> 1 - 1 = 0
#guard metaTrieRoute testMt (strBytes "ba0") == 2       -- p="ba" (isAnchor=false), b='0' < 'n' -> 3 - 1 = 2

/-! ### 5. Dynamic Insert + Split + Prefix/Empty Keys + Delete + Leaf Merge -/

private def insertedTree : WormholeTree Nat :=
  let keys : List Bytes :=
    [ [], strBytes "a", [97, 0], strBytes "ab", [97, 98, 0], strBytes "abc" ] ++
    (List.range 24).map (fun i => strBytes s!"key-{if i < 10 then "0" else ""}{i}")
  keys.zipIdx.foldl (fun t (k, v) => t.insert k v) (WormholeTree.empty Nat 4)

-- 30 keys with maxLeafSize=4 forces many splits (> 8 leaves)
#guard insertedTree.leaves.length ≥ 8
#guard insertedTree.lookup [] == some 0
#guard insertedTree.lookup (strBytes "a") == some 1
#guard insertedTree.lookup [97, 0] == some 2
#guard insertedTree.lookup (strBytes "ab") == some 3
#guard insertedTree.lookup [97, 98, 0] == some 4
#guard insertedTree.lookup (strBytes "abc") == some 5
#guard insertedTree.lookup (strBytes "key-00") == some 6
#guard insertedTree.lookup (strBytes "key-23") == some 29
#guard insertedTree.lookup (strBytes "key-99") == none

-- Delete all 24 `key-*` entries -> sibling merges collapse back to ≤ 2 leaves while preserving prefix keys!
private def shrunkTree : WormholeTree Nat :=
  (List.range 24).foldl
    (fun t i => t.delete (strBytes s!"key-{if i < 10 then "0" else ""}{i}"))
    insertedTree

#guard shrunkTree.leaves.length ≤ 2
#guard shrunkTree.lookup [] == some 0
#guard shrunkTree.lookup (strBytes "a") == some 1
#guard shrunkTree.lookup [97, 0] == some 2
#guard shrunkTree.lookup (strBytes "ab") == some 3
#guard shrunkTree.lookup [97, 98, 0] == some 4
#guard shrunkTree.lookup (strBytes "abc") == some 5
#guard shrunkTree.lookup (strBytes "key-00") == none
#guard shrunkTree.lookup (strBytes "key-12") == none

/-! ### 6. Capped Binary Search & O(L) Incremental Split/Merge Equivalence Tests -/

-- `testAnchors` has maxAnchorLen = 6 ("banana"). Test keys shorter, equal, and much longer!
private def cappedKeys : List Bytes :=
  [ [], strBytes "a", strBytes "ap", strBytes "app", strBytes "apple",
    strBytes "apricot-very-long-key", strBytes "banana-extra-suffix",
    strBytes "band", strBytes "cat", strBytes "zzzzzzzzzzzz" ]

#guard cappedKeys.all (fun k =>
  longestPrefixLenCapped testMt k 6 == longestPrefixLen testMt k)

private def allPrefixesOf (xs : List Bytes) : List Bytes :=
  xs.flatMap (fun k => (List.range (k.length + 1)).map k.take)

private def metaNodeEq (a b : Option MetaNode) : Bool :=
  match a, b with
  | none, none => true
  | some u, some v =>
    u.isAnchor == v.isAnchor &&
    u.leftmost == v.leftmost &&
    u.rightmost == v.rightmost &&
    u.bitmap.w0 == v.bitmap.w0 &&
    u.bitmap.w1 == v.bitmap.w1 &&
    u.bitmap.w2 == v.bitmap.w2 &&
    u.bitmap.w3 == v.bitmap.w3
  | _, _ => false

private def checkInsertEquiv (anchors : List Bytes) (idx : Nat) (newAnchor : Bytes) : Bool :=
  let mt := buildMetaTrie anchors
  let anchors' := insertAnchorAt anchors idx newAnchor
  let mtRef := buildMetaTrie anchors'
  let probes := allPrefixesOf (anchors ++ [newAnchor, strBytes "z", strBytes "apx"])
  probes.all (fun p => metaNodeEq (metaTrieInsertGet mt idx newAnchor p) (mtRef.get p))

private def checkDeleteEquiv (anchors : List Bytes) (idx : Nat) : Bool :=
  let mt := buildMetaTrie anchors
  let oldAnchor := anchors[idx]!
  let anchors' := deleteAnchorAt anchors idx
  let mtRef := buildMetaTrie anchors'
  let probes := allPrefixesOf (anchors ++ [strBytes "z", strBytes "apx"])
  probes.all (fun p => metaNodeEq (metaTrieDeleteGet mt idx oldAnchor p) (mtRef.get p))

-- Incremental split: `u.rightmost == L` ("apricot"), `u.leftmost == oldNext` ("ba"), end-of-list ("dog"),
-- and prefix-of-existing-anchor ("ban")!
#guard checkInsertEquiv testAnchors 2 (strBytes "apricot")
#guard checkInsertEquiv testAnchors 2 (strBytes "ba")
#guard checkInsertEquiv testAnchors 2 (strBytes "ban")
#guard checkInsertEquiv testAnchors 4 (strBytes "dog")

-- Incremental merge: leaf with shared prefix ("apple"), anchor-is-prefix-of-next ("app"),
-- and entire branch removal ("banana", "cat")!
#guard checkDeleteEquiv testAnchors 1
#guard checkDeleteEquiv testAnchors 2
#guard checkDeleteEquiv testAnchors 3
#guard checkDeleteEquiv testAnchors 4

end Wormhole.Tests
