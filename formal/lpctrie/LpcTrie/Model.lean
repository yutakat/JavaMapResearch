/-
  LpcTrie/Model.lean
  Formal specification and correctness proofs for a Non-Byte-Aligned
  Level- and Path-Compressed Burst Trie (LPC-Burst-Trie).

  Proves:
  1. Bit-level extraction bounds & recursive decomposition (`extractBits_lt`, `extractBits_succ`)
  2. Prefix-bit splitting (`matchBitPrefix_succ`)
  3. Non-byte-boundary invariant for level-compression doubling (`doubleStride_not_byte_boundary`)
  4. Exact lookup equivalence of level-compression doubling (`lookup_doubleStride`)
  5. Exact lookup preservation under binary leaf bursting (`lookup_burstLeaf_binary`)
-/

namespace LpcTrie

abbrev Key := List UInt8
abbrev Val := Nat

/-- MSB-first bit at `pos` (`pos / 8` is byte index, `pos % 8` is `0=MSB .. 7=LSB`). -/
def bitAt (k : Key) (pos : Nat) : Bool :=
  match k[pos / 8]? with
  | none => false
  | some b => ((b.toNat >>> (7 - (pos % 8))) &&& 1) == 1

/-- Extract `stride` bits starting at `pos` within byte `pos / 8`.
    Valid when `pos % 8 + stride ≤ 8` and `pos / 8 < k.length`. -/
def extractBits (k : Key) (pos stride : Nat) : Nat :=
  match k[pos / 8]? with
  | none => 0
  | some b =>
    let shift := 8 - (pos % 8 + stride)
    (b.toNat >>> shift) % (2 ^ stride)

/-- Theorem 1: `extractBits` always yields a valid index `< 2 ^ stride`. -/
theorem extractBits_lt (k : Key) (pos stride : Nat) :
    extractBits k pos stride < 2 ^ stride := by
  unfold extractBits
  cases k[pos / 8]? with
  | none => exact Nat.two_pow_pos stride
  | some b => exact Nat.mod_lt _ (Nat.two_pow_pos stride)

/-- Helper arithmetic lemma for base-2 decomposition modulo `2 * M`. -/
private theorem mod_two_mul_low (x M : Nat) (hM : 0 < M) :
    x % (2 * M) = 2 * ((x / 2) % M) + x % 2 := by
  have h1 : x = 2 * (x / 2) + x % 2 := (Nat.div_add_mod x 2).symm
  have h2 : x / 2 = M * ((x / 2) / M) + (x / 2) % M := (Nat.div_add_mod (x / 2) M).symm
  have ha : (x / 2) % M < M := Nat.mod_lt _ hM
  have hb : x % 2 < 2 := Nat.mod_lt _ (by decide)
  have hlt : 2 * ((x / 2) % M) + x % 2 < 2 * M := by omega
  have heq : x = (2 * ((x / 2) % M) + x % 2) + (2 * M) * ((x / 2) / M) := by
    calc x = 2 * (x / 2) + x % 2 := h1
      _ = 2 * (M * ((x / 2) / M) + (x / 2) % M) + x % 2 := by rw [← h2]
      _ = 2 * (M * ((x / 2) / M)) + 2 * ((x / 2) % M) + x % 2 := by rw [Nat.mul_add]
      _ = (2 * M) * ((x / 2) / M) + (2 * ((x / 2) % M) + x % 2) := by rw [← Nat.mul_assoc, Nat.add_assoc]
      _ = (2 * ((x / 2) % M) + x % 2) + (2 * M) * ((x / 2) / M) := Nat.add_comm _ _
  conv => lhs; rw [heq]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- Helper arithmetic lemma for high-bit decomposition modulo `2 * M`. -/
private theorem mod_two_mul_high (x M : Nat) (hM : 0 < M) :
    x % (2 * M) = ((x / M) % 2) * M + x % M := by
  have h1 : x = M * (x / M) + x % M := (Nat.div_add_mod x M).symm
  have h2 : x / M = 2 * ((x / M) / 2) + (x / M) % 2 := (Nat.div_add_mod (x / M) 2).symm
  have ha : (x / M) % 2 < 2 := Nat.mod_lt _ (by decide)
  have hb : x % M < M := Nat.mod_lt _ hM
  have hlt : ((x / M) % 2) * M + x % M < 2 * M := by
    have hcases : (x / M) % 2 = 0 ∨ (x / M) % 2 = 1 := by omega
    rcases hcases with h0 | h1'
    · rw [h0]; omega
    · rw [h1']; omega
  have heq : x = (((x / M) % 2) * M + x % M) + (2 * M) * ((x / M) / 2) := by
    calc x = M * (x / M) + x % M := h1
      _ = M * (2 * ((x / M) / 2) + (x / M) % 2) + x % M := by rw [← h2]
      _ = M * (2 * ((x / M) / 2)) + M * ((x / M) % 2) + x % M := by rw [Nat.mul_add]
      _ = (2 * M) * ((x / M) / 2) + (((x / M) % 2) * M + x % M) := by
            rw [← Nat.mul_assoc, Nat.mul_comm M 2, Nat.mul_comm M ((x / M) % 2), Nat.add_assoc]
      _ = (((x / M) % 2) * M + x % M) + (2 * M) * ((x / M) / 2) := Nat.add_comm _ _
  conv => lhs; rw [heq]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- Recursive bit-extraction decomposition: extracting `stride + 1` bits equals
    `2 * extractBits k pos stride + bitAt k (pos + stride)`. -/
theorem extractBits_succ (k : Key) (pos stride : Nat)
    (hbound : pos % 8 + (stride + 1) ≤ 8) :
    extractBits k pos (stride + 1) =
      2 * extractBits k pos stride + (if bitAt k (pos + stride) then 1 else 0) := by
  have hdiv : (pos + stride) / 8 = pos / 8 := by omega
  have hmod : (pos + stride) % 8 = pos % 8 + stride := by omega
  unfold extractBits bitAt
  rw [hdiv, hmod]
  cases k[pos / 8]? with
  | none => simp
  | some b =>
    simp only
    have hshift1 : 8 - (pos % 8 + stride) = (8 - (pos % 8 + (stride + 1))) + 1 := by omega
    have hbitShift : 7 - (pos % 8 + stride) = 8 - (pos % 8 + (stride + 1)) := by omega
    rw [hshift1, hbitShift]
    let s := 8 - (pos % 8 + (stride + 1))
    let x := b.toNat >>> s
    have hshr : b.toNat >>> (s + 1) = x / 2 := by
      simp [x, Nat.shiftRight_eq_div_pow, Nat.pow_succ, Nat.div_div_eq_div_mul]
    have hband : (x &&& 1) = x % 2 := Nat.and_one_is_mod x
    have hpow : 2 ^ (stride + 1) = 2 * 2 ^ stride := by
      rw [Nat.pow_succ, Nat.mul_comm]
    change x % (2 ^ (stride + 1)) = 2 * ((b.toNat >>> (s + 1)) % 2 ^ stride) +
      if ((x &&& 1) == 1) = true then 1 else 0
    rw [hshr, hband, hpow, mod_two_mul_low x (2 ^ stride) (Nat.two_pow_pos stride)]
    have hmod2 : x % 2 = 0 ∨ x % 2 = 1 := by omega
    rcases hmod2 with h0 | h1
    · simp [h0]
    · simp [h1]

/-- Extracting 1 bit equals `if bitAt k pos then 1 else 0`. -/
theorem extractBits_one (k : Key) (pos : Nat) (hbound : pos % 8 + 1 ≤ 8) :
    extractBits k pos 1 = (if bitAt k pos then 1 else 0) := by
  have h0 : extractBits k pos 0 = 0 := by
    unfold extractBits
    cases k[pos / 8]? <;> simp [Nat.mod_one]
  have h := extractBits_succ k pos 0 hbound
  simpa [h0] using h

/-- Bit-prefix matching: `k` has at least `startBit + lenBits` bits and agrees with `pfx`
    on every bit in `[startBit, startBit + lenBits)`. -/
def matchBitPrefix (k : Key) (startBit lenBits : Nat) (pfx : Key) : Bool :=
  (startBit + lenBits ≤ k.length * 8) &&
  (List.range lenBits).all (fun i => bitAt k (startBit + i) == bitAt pfx (startBit + i))

theorem matchBitPrefix_zero (k pfx : Key) (startBit : Nat)
    (hlen : startBit ≤ k.length * 8) :
    matchBitPrefix k startBit 0 pfx = true := by
  simp [matchBitPrefix, hlen]

/-- Theorem 2: Splitting `matchBitPrefix` at offset `1` (used when `doubleStride` consumes
    a child's first prefix bit). -/
theorem matchBitPrefix_succ (k pfx : Key) (startBit lenBits : Nat) :
    matchBitPrefix k startBit (lenBits + 1) pfx =
      ((startBit + lenBits + 1 ≤ k.length * 8) &&
       (bitAt k startBit == bitAt pfx startBit) &&
       matchBitPrefix k (startBit + 1) lenBits pfx) := by
  unfold matchBitPrefix
  rw [List.range_succ_eq_map, List.all_cons, List.all_map]
  by_cases h : startBit + lenBits + 1 ≤ k.length * 8
  · have h1 : startBit + (lenBits + 1) ≤ k.length * 8 := by omega
    have h2 : startBit + 1 + lenBits ≤ k.length * 8 := by omega
    simp only [h, h1, h2, decide_true, Bool.true_and, Nat.add_zero]
    have hall :
        List.all (List.range lenBits)
          ((fun i => bitAt k (startBit + i) == bitAt pfx (startBit + i)) ∘ Nat.succ) =
        List.all (List.range lenBits)
          (fun i => bitAt k (startBit + 1 + i) == bitAt pfx (startBit + 1 + i)) := by
      congr 1
      funext i
      simp only [Function.comp]
      have ha : startBit + (i + 1) = startBit + 1 + i := by omega
      rw [ha]
    rw [hall]
  · have h1 : ¬(startBit + (lenBits + 1) ≤ k.length * 8) := by omega
    simp [h, h1]

/-- Theorem 3: Non-byte-boundary invariant for level-compression doubling.
    Whenever a node at `bitPos` can double its stride `s -> s + 1` within the same byte
    (`bitPos % 8 + s + 1 ≤ 8`, `s ≥ 1`), the intermediate bit offset `bitPos + s` is
    strictly interior to a byte (`(bitPos + s) % 8 ≠ 0`), so no byte-aligned key can
    terminate at `bitPos + s`. -/
theorem doubleStride_not_byte_boundary (bitPos stride : Nat)
    (hs : 1 ≤ stride) (hbound : bitPos % 8 + (stride + 1) ≤ 8) :
    (bitPos + stride) % 8 ≠ 0 := by
  omega

/-- Leaf lookup (linear scan over unsorted `NodeWH` entries). -/
def leafLookup (entries : List (Key × Val)) (k : Key) : Option Val :=
  match entries with
  | [] => none
  | (ek, ev) :: rest => if ek == k then some ev else leafLookup rest k

/-- Abstract LPC-Burst-Trie node. -/
inductive LpcTree where
  | empty : LpcTree
  | leaf (entries : List (Key × Val)) : LpcTree
  | lpc (prefixBits : Nat) (prefixKey : Key) (stride : Nat)
        (terminal : Option Val) (children : List LpcTree) : LpcTree
  deriving Repr

/-- Lookup in an `LpcTree` starting at bit offset `bitPos`. -/
def lookup : LpcTree → Nat → Key → Option Val
  | .empty, _, _ => none
  | .leaf entries, _, k => leafLookup entries k
  | .lpc pBits pKey stride term children, bitPos, k =>
    if !matchBitPrefix k bitPos pBits pKey then none
    else
      let bitOut := bitPos + pBits
      if k.length * 8 == bitOut then term
      else if k.length * 8 < bitOut + stride then none
      else
        let idx := extractBits k bitOut stride
        match h : children[idx]? with
        | none => none
        | some child =>
          have : sizeOf child < sizeOf children :=
            List.sizeOf_lt_of_mem (List.mem_of_getElem? h)
          lookup child (bitOut + stride) k
termination_by t => t

/-- Clean unfolding lemma for `lookup` on `.lpc` nodes (eliminates the dependent `match h :`). -/
theorem lookup_lpc (pBits : Nat) (pKey : Key) (stride : Nat) (term : Option Val)
    (children : List LpcTree) (bitPos : Nat) (k : Key) :
    lookup (.lpc pBits pKey stride term children) bitPos k =
      if !matchBitPrefix k bitPos pBits pKey then none
      else if k.length * 8 == bitPos + pBits then term
      else if k.length * 8 < bitPos + pBits + stride then none
      else match children[extractBits k (bitPos + pBits) stride]? with
        | none => none
        | some child => lookup child (bitPos + pBits + stride) k := by
  rw [lookup]
  by_cases h1 : !matchBitPrefix k bitPos pBits pKey
  · simp [h1]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : k.length * 8 == bitPos + pBits
    · simp [h2]
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : k.length * 8 < bitPos + pBits + stride
      · simp [h3]
      · simp only [h3, ↓reduceIte]
        cases children[extractBits k (bitPos + pBits) stride]? <;> rfl

/-- Well-formedness predicate for `LpcTree` at `bitPos`. -/
def wf : LpcTree → Nat → Prop
  | .empty, _ => True
  | .leaf entries, bitPos =>
    ∀ p ∈ entries, bitPos ≤ p.1.length * 8
  | .lpc pBits _ stride term children, bitPos =>
    let bitOut := bitPos + pBits
    1 ≤ stride ∧
    bitOut % 8 + stride ≤ 8 ∧
    children.length = 2 ^ stride ∧
    (term.isSome → bitOut % 8 = 0) ∧
    (∀ c ∈ children, wf c (bitOut + stride))
termination_by t => t
decreasing_by
  have : sizeOf c < sizeOf children := List.sizeOf_lt_of_mem (by assumption)
  simp_wf; omega

/-- Helper: split a single child at `childBitPos = bitOut + stride` into a `(bit=0, bit=1)` pair
    during level-compression doubling (`stride -> stride + 1`). -/
def splitChildForDouble (child : LpcTree) (childBitPos : Nat) : LpcTree × LpcTree :=
  match child with
  | .empty => (.empty, .empty)
  | .leaf entries =>
    let left  := entries.filter (fun p => !bitAt p.1 childBitPos)
    let right := entries.filter (fun p =>  bitAt p.1 childBitPos)
    (if left.isEmpty then .empty else .leaf left,
     if right.isEmpty then .empty else .leaf right)
  | .lpc pBits pKey cStride cTerm cKids =>
    match pBits with
    | 0 =>
      if cStride == 1 then
        -- Level compression! Absorb the binary child completely.
        (cKids.getD 0 .empty, cKids.getD 1 .empty)
      else
        -- Split a multi-bit child (`cStride ≥ 2`) into two `cStride - 1` halves.
        let half := 2 ^ (cStride - 1)
        (.lpc 0 pKey (cStride - 1) none (cKids.take half),
         .lpc 0 pKey (cStride - 1) none (cKids.drop half))
    | p' + 1 =>
      -- Consume the child's first prefix bit into the parent's doubled stride!
      let b := bitAt pKey childBitPos
      let trimmed := LpcTree.lpc p' pKey cStride cTerm cKids
      if b then (.empty, trimmed) else (trimmed, .empty)

/-- Expand a child list `[c_0, c_1, ...]` by replacing each `c_i` with `[l_i, r_i]`. -/
def doubleChildren (children : List LpcTree) (childBitPos : Nat) : List LpcTree :=
  children.flatMap (fun c =>
    let (l, r) := splitChildForDouble c childBitPos
    [l, r])

/-- Level-compression doubling on an `lpc` node (`stride -> stride + 1`). -/
def doubleStride (t : LpcTree) (bitPos : Nat) : LpcTree :=
  match t with
  | .lpc pBits pKey stride term children =>
    .lpc pBits pKey (stride + 1) term (doubleChildren children (bitPos + pBits + stride))
  | other => other

/-- Lemma: indexing into `doubleChildren` at `2 * idx + b` (`b ∈ {0, 1}`). -/
theorem doubleChildren_getElem? (children : List LpcTree) (childBitPos idx : Nat) (b : Bool) :
    (doubleChildren children childBitPos)[2 * idx + (if b then 1 else 0)]? =
      match children[idx]? with
      | none => none
      | some c =>
        let (l, r) := splitChildForDouble c childBitPos
        some (if b then r else l) := by
  induction children generalizing idx with
  | nil => simp [doubleChildren]
  | cons hd tl ih =>
    unfold doubleChildren
    rw [List.flatMap_cons]
    cases idx with
    | zero =>
      cases b <;> simp
    | succ idx' =>
      have hidx : 2 * (idx' + 1) + (if b then 1 else 0) =
          (2 * idx' + (if b then 1 else 0)) + 2 := by omega
      rw [hidx]
      simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ]
      exact ih idx'

/-- Lemma: `leafLookup` on a filtered leaf equals `leafLookup` on the original leaf
    when the key satisfies the predicate. -/
theorem leafLookup_filter (entries : List (Key × Val)) (pred : Key → Bool) (k : Key)
    (hk : pred k = true) :
    leafLookup (entries.filter (fun p => pred p.1)) k = leafLookup entries k := by
  induction entries with
  | nil => rfl
  | cons hd tl ih =>
    cases hpred : pred hd.1 with
    | true =>
      simp only [List.filter_cons, hpred, ↓reduceIte, leafLookup]
      by_cases heq : hd.1 == k
      · simp [heq]
      · simp [heq, ih]
    | false =>
      simp only [List.filter_cons, hpred, Bool.false_eq_true, ↓reduceIte, leafLookup]
      have hne : (hd.1 == k) = false := by
        cases heq : (hd.1 == k) with
        | false => rfl
        | true =>
          have := eq_of_beq heq
          subst this
          rw [hk] at hpred
          cases hpred
      simp [hne, ih]

/-- Lemma: `splitChildForDouble` preserves lookup for every key `k` whose length exceeds `childBitPos`. -/
theorem lookup_splitChildForDouble (c : LpcTree) (childBitPos : Nat) (k : Key)
    (hwf : wf c childBitPos)
    (_hnotByte : childBitPos % 8 ≠ 0)
    (hklen : childBitPos < k.length * 8) :
    let (l, r) := splitChildForDouble c childBitPos
    lookup (if bitAt k childBitPos then r else l) (childBitPos + 1) k =
      lookup c childBitPos k := by
  cases c with
  | empty =>
    cases bitAt k childBitPos <;> simp [splitChildForDouble, lookup]
  | leaf entries =>
    simp only [splitChildForDouble]
    cases hb : bitAt k childBitPos with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hfilt := leafLookup_filter entries (fun x => !bitAt x childBitPos) k (by simp [hb])
      cases hne : (entries.filter (fun p => !bitAt p.1 childBitPos)).isEmpty with
      | true =>
        have hnil : entries.filter (fun p => !bitAt p.1 childBitPos) = [] :=
          List.isEmpty_iff.mp hne
        rw [hnil] at hfilt
        simp [lookup, ← hfilt, leafLookup]
      | false =>
        simp [lookup, hfilt]
    | true =>
      simp only [↓reduceIte]
      have hfilt := leafLookup_filter entries (fun x => bitAt x childBitPos) k hb
      cases hne : (entries.filter (fun p => bitAt p.1 childBitPos)).isEmpty with
      | true =>
        have hnil : entries.filter (fun p => bitAt p.1 childBitPos) = [] :=
          List.isEmpty_iff.mp hne
        rw [hnil] at hfilt
        simp [lookup, ← hfilt, leafLookup]
      | false =>
        simp [lookup, hfilt]
  | lpc pBits pKey cStride cTerm cKids =>
    simp only [wf] at hwf
    obtain ⟨hcStride, hcBound, hcLen, hcTerm, _⟩ := hwf
    cases pBits with
    | zero =>
      have hneq : (k.length * 8 == childBitPos) = false := by
        have : k.length * 8 ≠ childBitPos := by omega
        exact beq_false_of_ne this
      have hm0 : matchBitPrefix k childBitPos 0 pKey = true :=
        matchBitPrefix_zero k pKey childBitPos (by omega)
      simp only [splitChildForDouble]
      by_cases hs1 : cStride == 1
      · -- Case: `cStride == 1` (absorbed completely!)
        have hc1 : cStride = 1 := eq_of_beq hs1
        subst hc1
        simp only [hs1, ↓reduceIte]
        have hlt1 : ¬(k.length * 8 < childBitPos + 1) := by omega
        have hext : extractBits k childBitPos 1 = (if bitAt k childBitPos then 1 else 0) :=
          extractBits_one k childBitPos (by omega)
        have hclen2 : cKids.length = 2 := by simpa using hcLen
        cases hb : bitAt k childBitPos with
        | false =>
          have h0lt : 0 < cKids.length := by omega
          rw [lookup_lpc]
          simp [hm0, hneq, hlt1, hext, hb, List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem h0lt]
        | true =>
          have h1lt : 1 < cKids.length := by omega
          rw [lookup_lpc]
          simp [hm0, hneq, hlt1, hext, hb, List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem h1lt]
      · -- Case: `cStride ≥ 2` (halved into two `cStride - 1` nodes!)
        have hcge2 : cStride ≥ 2 := by
          have : cStride ≠ 1 := fun h => hs1 (beq_iff_eq.mpr h)
          omega
        simp only [hs1, Bool.false_eq_true, ↓reduceIte]
        have hm0' : matchBitPrefix k (childBitPos + 1) 0 pKey = true :=
          matchBitPrefix_zero k pKey (childBitPos + 1) (by omega)
        have hneq' : (k.length * 8 == childBitPos + 1) = false := by
          have : (childBitPos + 1) % 8 ≠ 0 := by omega
          have hne : k.length * 8 ≠ childBitPos + 1 := by omega
          exact beq_false_of_ne hne
        have hadd : childBitPos + 1 + (cStride - 1) = childBitPos + cStride := by omega
        have hsplitExt : extractBits k childBitPos cStride =
            (if bitAt k childBitPos then 2 ^ (cStride - 1) else 0) +
              extractBits k (childBitPos + 1) (cStride - 1) := by
          have hdiv : (childBitPos + 1) / 8 = childBitPos / 8 := by omega
          have hmod : (childBitPos + 1) % 8 = childBitPos % 8 + 1 := by omega
          unfold extractBits bitAt
          rw [hdiv, hmod]
          cases hget : k[childBitPos / 8]? with
          | none =>
            have hge : k.length ≤ childBitPos / 8 := List.getElem?_eq_none_iff.mp hget
            omega
          | some b =>
            simp only
            have hsh : 8 - (childBitPos % 8 + 1 + (cStride - 1)) = 8 - (childBitPos % 8 + cStride) := by omega
            have hbitSh : 7 - childBitPos % 8 = (8 - (childBitPos % 8 + cStride)) + (cStride - 1) := by omega
            rw [hsh, hbitSh]
            let s := 8 - (childBitPos % 8 + cStride)
            let x := b.toNat >>> s
            have hshr : b.toNat >>> (s + (cStride - 1)) = x / 2 ^ (cStride - 1) := by
              simp [x, Nat.shiftRight_eq_div_pow, Nat.pow_add, Nat.div_div_eq_div_mul]
            have hband : (x / 2 ^ (cStride - 1)) &&& 1 = (x / 2 ^ (cStride - 1)) % 2 :=
              Nat.and_one_is_mod _
            have hpow : 2 ^ cStride = 2 * 2 ^ (cStride - 1) := by
              have hc : cStride = (cStride - 1) + 1 := by omega
              conv => lhs; rw [hc, Nat.pow_succ, Nat.mul_comm]
            change x % 2 ^ cStride =
              (if ((b.toNat >>> (s + (cStride - 1)) &&& 1) == 1) = true then 2 ^ (cStride - 1) else 0) +
              x % 2 ^ (cStride - 1)
            rw [hshr, hband, hpow, mod_two_mul_high x (2 ^ (cStride - 1)) (Nat.two_pow_pos _)]
            have hm2 : (x / 2 ^ (cStride - 1)) % 2 = 0 ∨ (x / 2 ^ (cStride - 1)) % 2 = 1 := by omega
            rcases hm2 with h0 | h1
            · simp [h0]
            · simp [h1]
        have hltExt : extractBits k (childBitPos + 1) (cStride - 1) < 2 ^ (cStride - 1) :=
          extractBits_lt k (childBitPos + 1) (cStride - 1)
        cases hb : bitAt k childBitPos with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [lookup_lpc, lookup_lpc]
          simp only [hm0, hm0', hneq, hneq', hadd, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          by_cases hshort : k.length * 8 < childBitPos + cStride
          · simp [hshort]
          · simp only [hshort, ↓reduceIte]
            rw [hsplitExt, hb]
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
            rw [List.getElem?_take_of_lt hltExt]
        | true =>
          simp only [↓reduceIte]
          rw [lookup_lpc, lookup_lpc]
          simp only [hm0, hm0', hneq, hneq', hadd, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          by_cases hshort : k.length * 8 < childBitPos + cStride
          · simp [hshort]
          · simp only [hshort, ↓reduceIte]
            rw [hsplitExt, hb]
            simp only [↓reduceIte]
            rw [List.getElem?_drop]
    | succ p' =>
      -- Case: `pBits = p' + 1` (consume first prefix bit into parent's doubled stride!)
      simp only [splitChildForDouble]
      have hsucc := matchBitPrefix_succ k pKey childBitPos p'
      have hadd1 : childBitPos + 1 + p' = childBitPos + (p' + 1) := by omega
      cases hbk : bitAt k childBitPos <;> cases hbp : bitAt pKey childBitPos
      · -- both false: goes to left (`trimmed`), bit matches!
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [lookup_lpc, lookup_lpc]
        rw [hadd1]
        by_cases hm : matchBitPrefix k (childBitPos + 1) p' pKey
        · have hlenOk : childBitPos + p' + 1 ≤ k.length * 8 := by
            unfold matchBitPrefix at hm
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
            omega
          have hfull : matchBitPrefix k childBitPos (p' + 1) pKey = true := by
            rw [hsucc, hbk, hbp, hm]; simp [hlenOk]
          simp [hm, hfull]
        · have hfull : matchBitPrefix k childBitPos (p' + 1) pKey = false := by
            rw [hsucc, hbk, hbp]; simp [hm]
          simp [hm, hfull]
      · -- key=false, pfx=true: left is `empty`, full match fails!
        have hfull : matchBitPrefix k childBitPos (p' + 1) pKey = false := by
          rw [hsucc, hbk, hbp]; simp
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [lookup, lookup_lpc]
        simp [hfull]
      · -- key=true, pfx=false: right is `empty`, full match fails!
        have hfull : matchBitPrefix k childBitPos (p' + 1) pKey = false := by
          rw [hsucc, hbk, hbp]; simp
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [lookup, lookup_lpc]
        simp [hfull]
      · -- both true: goes to right (`trimmed`), bit matches!
        simp only [↓reduceIte]
        rw [lookup_lpc, lookup_lpc]
        rw [hadd1]
        by_cases hm : matchBitPrefix k (childBitPos + 1) p' pKey
        · have hlenOk : childBitPos + p' + 1 ≤ k.length * 8 := by
            unfold matchBitPrefix at hm
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
            omega
          have hfull : matchBitPrefix k childBitPos (p' + 1) pKey = true := by
            rw [hsucc, hbk, hbp, hm]; simp [hlenOk]
          simp [hm, hfull]
        · have hfull : matchBitPrefix k childBitPos (p' + 1) pKey = false := by
            rw [hsucc, hbk, hbp]; simp [hm]
          simp [hm, hfull]

/-- Theorem 4 (Main Level-Compression Soundness):
    Doubling the bit-stride (`stride -> stride + 1`) of any well-formed `lpc` node
    at `bitPos` (with `(bitPos + pBits) % 8 + stride + 1 ≤ 8`) preserves `lookup`
    identically for ALL keys `k`. -/
theorem lookup_doubleStride (pBits : Nat) (pKey : Key) (stride : Nat)
    (term : Option Val) (children : List LpcTree) (bitPos : Nat) (k : Key)
    (hwf : wf (.lpc pBits pKey stride term children) bitPos)
    (hcanDouble : (bitPos + pBits) % 8 + (stride + 1) ≤ 8) :
    lookup (doubleStride (.lpc pBits pKey stride term children) bitPos) bitPos k =
      lookup (.lpc pBits pKey stride term children) bitPos k := by
  simp only [wf] at hwf
  obtain ⟨hs, _, _, _, hkidsWf⟩ := hwf
  unfold doubleStride
  rw [lookup_lpc, lookup_lpc]
  by_cases hm : matchBitPrefix k bitPos pBits pKey
  · simp only [hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hterm : k.length * 8 == bitPos + pBits
    · simp [hterm]
    · simp only [hterm, Bool.false_eq_true, ↓reduceIte]
      have hshortIff : (k.length * 8 < bitPos + pBits + (stride + 1)) ↔
          (k.length * 8 < bitPos + pBits + stride) := by
        have hne : k.length * 8 ≠ bitPos + pBits := fun h => hterm (beq_iff_eq.mpr h)
        omega
      by_cases hshort : k.length * 8 < bitPos + pBits + stride
      · have hshort' : k.length * 8 < bitPos + pBits + (stride + 1) := hshortIff.mpr hshort
        simp [hshort, hshort']
      · have hshort' : ¬(k.length * 8 < bitPos + pBits + (stride + 1)) := fun h => hshort (hshortIff.mp h)
        simp only [hshort, hshort', ↓reduceIte]
        rw [extractBits_succ k (bitPos + pBits) stride hcanDouble]
        rw [doubleChildren_getElem? children (bitPos + pBits + stride)
              (extractBits k (bitPos + pBits) stride) (bitAt k (bitPos + pBits + stride))]
        cases hget : children[extractBits k (bitPos + pBits) stride]? with
        | none => rfl
        | some c =>
          have hmem : c ∈ children := List.mem_of_getElem? hget
          have hcWf : wf c (bitPos + pBits + stride) := hkidsWf c hmem
          have hnotByte : (bitPos + pBits + stride) % 8 ≠ 0 :=
            doubleStride_not_byte_boundary (bitPos + pBits) stride hs hcanDouble
          have hklen : bitPos + pBits + stride < k.length * 8 := by omega
          have hadd : bitPos + pBits + (stride + 1) = bitPos + pBits + stride + 1 := by omega
          rw [hadd]
          exact lookup_splitChildForDouble c (bitPos + pBits + stride) k hcWf hnotByte hklen
  · simp [hm]

/-- Theorem 5: Binary leaf burst soundness.
    Partitioning a leaf `entries` at `bitOut = bitPos + pBits` with `stride = 1`
    preserves `lookup` for any key matching the common bit prefix and longer than `bitOut`. -/
theorem lookup_burstLeaf_binary (entries : List (Key × Val)) (pBits : Nat) (pKey : Key)
    (bitPos : Nat) (k : Key)
    (hmatch : matchBitPrefix k bitPos pBits pKey = true)
    (hbound : (bitPos + pBits) % 8 + 1 ≤ 8)
    (hklen : bitPos + pBits < k.length * 8) :
    let bitOut := bitPos + pBits
    let left  := entries.filter (fun p => !bitAt p.1 bitOut)
    let right := entries.filter (fun p =>  bitAt p.1 bitOut)
    let node  := LpcTree.lpc pBits pKey 1 none [.leaf left, .leaf right]
    lookup node bitPos k = leafLookup entries k := by
  dsimp only
  rw [lookup_lpc]
  have hneq : (k.length * 8 == bitPos + pBits) = false :=
    beq_false_of_ne (by omega)
  have hlt : ¬(k.length * 8 < bitPos + pBits + 1) := by omega
  have hext : extractBits k (bitPos + pBits) 1 = (if bitAt k (bitPos + pBits) then 1 else 0) :=
    extractBits_one k (bitPos + pBits) hbound
  simp only [hmatch, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hneq, hlt, hext]
  cases hb : bitAt k (bitPos + pBits) with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, List.getElem?_cons_zero, lookup]
    exact leafLookup_filter entries (fun x => !bitAt x (bitPos + pBits)) k (by simp [hb])
  | true =>
    simp only [↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero, lookup]
    exact leafLookup_filter entries (fun x => bitAt x (bitPos + pBits)) k hb

end LpcTrie
