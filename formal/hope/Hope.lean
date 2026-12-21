import Hope.BitCode
import Hope.SingleChar
import Hope.Alm
import Hope.OptHope

/-!
# HOPE (High-speed Order-Preserving Encoder) Formal Model

Proves:
1. `Hope.encodeRanks_lt_iff` & `Hope.encodeRanks_injective` — prefix-free order-preserving
   codebooks (`OPCodebook`) strictly preserve lexicographic order and are lossless.
2. `Hope.natToBits_lt_of_lt` & `Hope.padToByte_lt_of_not_prefix` — MSB-first integer bit codes
   and zero-padded byte packing preserve lexicographic order for byte-oriented tries (ART).
3. `Hope.singleCharEncode_lt_iff`, `singleCharEncode_padded_lt_of_lt`, `singleCharEncode_injective` —
   Single-Char HOPE is order-preserving (even after byte padding) and injective.
4. `Hope.almTokenize_lt_iff` & `Hope.almEncode_lt_iff` (HOPE Theorem 1, SIGMOD 2020) —
   any complete left-to-right ordered multi-char dictionary trie (`AlmTrie`, covering both full
   expansion and interval-completed ALM) strictly preserves lexicographic key order.
-/

namespace Hope

-- Executable sanity check on canonical 4-symbol order-preserving codebook:
-- 0 -> [0,0], 1 -> [0,1], 2 -> [1,0,0], 3 -> [1,1]
private def sampleCode : Fin 4 → Bits
  | ⟨0, _⟩ => [false, false]
  | ⟨1, _⟩ => [false, true]
  | ⟨2, _⟩ => [true, false, false]
  | ⟨3, _⟩ => [true, true]

private def bitsLtBool : Bits → Bits → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => (!a && b) || (a == b && bitsLtBool as bs)

#guard bitsLtBool (sampleCode ⟨0, by omega⟩) (sampleCode ⟨1, by omega⟩) == true
#guard bitsLtBool (sampleCode ⟨1, by omega⟩) (sampleCode ⟨2, by omega⟩) == true
#guard bitsLtBool (sampleCode ⟨2, by omega⟩) (sampleCode ⟨3, by omega⟩) == true
#guard bitsToByte [true, false, true, true, false, false, false, false] == 0xB0

end Hope
