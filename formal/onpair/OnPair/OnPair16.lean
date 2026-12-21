/-!
# OnPair16 Formal Model (Gargiulo & Venturini, 2025)

Formalizes the core invariants of **OnPair16**, a 16-bit dictionary string codec
with a strict 16-byte maximum token length for branchless SIMD / 2×64-bit decoding:

1. **16-bit LE framing round-trip**: `unpackIds16_packIds16` & `packIds16_length`
   (`(packIds16 ids).length = 2 * ids.length`).
2. **Dictionary well-formedness (`Dict16`)**: base tokens `0..255` are single literal bytes,
   total tokens ≤ 65,536, and every token has length `1 ≤ len ≤ 16`.
3. **Online pair merge safety (`mergePair_valid`)**: merging adjacent tokens `t1, t2`
   when `len(t1) + len(t2) ≤ 16` and `size < 65536` preserves `Dict16`.
4. **Longest-prefix-match (LPM) lossless round-trip (`decodeTokens_encodeLpm`)**:
   any LPM step function backed by `Dict16` makes strict progress (`1..16` bytes)
   and encodes/decodes every arbitrary byte sequence losslessly.
5. **Dead-token compaction equivalence (`decodeStream_compact`)**:
   dropping unused tokens and remapping remaining 16-bit IDs preserves exact
   decoding for every compressed stream.
-/

namespace OnPair

abbrev Byte := Fin 256
abbrev TokenId := Nat

/-- Pack a single 16-bit token ID (< 65536) into 2 little-endian bytes. -/
def packId16 (id : TokenId) : List Byte :=
  [⟨id % 256, by omega⟩, ⟨(id / 256) % 256, by omega⟩]

/-- Unpack 2 little-endian bytes back into a 16-bit token ID. -/
def unpackId16 (lo hi : Byte) : TokenId :=
  lo.val + 256 * hi.val

/-- Pack a list of 16-bit token IDs into a flat little-endian byte stream. -/
def packIds16 : List TokenId → List Byte
  | [] => []
  | id :: rest => packId16 id ++ packIds16 rest

/-- Unpack a flat little-endian byte stream (2 bytes per token) into token IDs. -/
def unpackIds16 : List Byte → List TokenId
  | [] => []
  | lo :: hi :: rest => unpackId16 lo hi :: unpackIds16 rest
  | [_] => []

theorem unpackId16_packId16 (id : Nat) (h : id < 65536) :
    unpackId16 ⟨id % 256, by omega⟩ ⟨(id / 256) % 256, by omega⟩ = id := by
  change id % 256 + 256 * ((id / 256) % 256) = id
  omega

theorem unpackIds16_packIds16 :
    ∀ ids : List TokenId, (∀ id ∈ ids, id < 65536) →
      unpackIds16 (packIds16 ids) = ids
  | [], _ => rfl
  | id :: rest, h => by
    have hid : id < 65536 := h id (by simp)
    have hrest : ∀ x ∈ rest, x < 65536 := fun x hx => h x (by simp [hx])
    simp only [packIds16, packId16, List.cons_append, List.nil_append, unpackIds16]
    rw [unpackId16_packId16 id hid, unpackIds16_packIds16 rest hrest]

theorem packIds16_length : ∀ ids : List TokenId, (packIds16 ids).length = 2 * ids.length
  | [] => rfl
  | _ :: rest => by
    simp only [packIds16, packId16, List.cons_append, List.nil_append, List.length_cons]
    have ih := packIds16_length rest
    omega

/-- An OnPair16 dictionary storing up to 65,536 byte-string tokens of length 1..16. -/
structure Dict16 where
  tokens : Array (List Byte)
  size_ge_256 : 256 ≤ tokens.size
  size_le_max : tokens.size ≤ 65536
  base_literals : ∀ b : Byte, tokens[b.val]'(Nat.lt_of_lt_of_le b.isLt size_ge_256) = [b]
  len_pos : ∀ (i : Nat) (h : i < tokens.size), 1 ≤ tokens[i].length
  len_le_16 : ∀ (i : Nat) (h : i < tokens.size), tokens[i].length ≤ 16

/-- Lookup a token's byte sequence (empty if out of bounds). -/
def Dict16.lookup (d : Dict16) (id : TokenId) : List Byte :=
  if h : id < d.tokens.size then d.tokens[id] else []

/-- Decode a list of token IDs by concatenating dictionary entries. -/
def decodeTokens (d : Dict16) : List TokenId → List Byte
  | [] => []
  | id :: rest => d.lookup id ++ decodeTokens d rest

/-- End-to-end stream decoder from packed 16-bit LE bytes. -/
def decodeStream (d : Dict16) (encoded : List Byte) : List Byte :=
  decodeTokens d (unpackIds16 encoded)

/-- Online pair merge: appends `tokens[t1] ++ tokens[t2]` when length ≤ 16 and room remains. -/
def Dict16.mergePair (d : Dict16) (t1 t2 : TokenId)
    (h1 : t1 < d.tokens.size) (h2 : t2 < d.tokens.size)
    (hlen : (d.tokens[t1]).length + (d.tokens[t2]).length ≤ 16)
    (hcap : d.tokens.size < 65536) : Dict16 where
  tokens := d.tokens.push (d.tokens[t1] ++ d.tokens[t2])
  size_ge_256 := by
    rw [Array.size_push]
    have := d.size_ge_256
    omega
  size_le_max := by
    rw [Array.size_push]
    omega
  base_literals := fun b => by
    have hlt : b.val < d.tokens.size := Nat.lt_of_lt_of_le b.isLt d.size_ge_256
    rw [Array.getElem_push_lt hlt]
    exact d.base_literals b
  len_pos := fun i hi => by
    rw [Array.size_push] at hi
    by_cases hlt : i < d.tokens.size
    · rw [Array.getElem_push_lt hlt]
      exact d.len_pos i hlt
    · have heq : i = d.tokens.size := by omega
      subst heq
      rw [Array.getElem_push_eq]
      rw [List.length_append]
      have hp1 := d.len_pos t1 h1
      omega
  len_le_16 := fun i hi => by
    rw [Array.size_push] at hi
    by_cases hlt : i < d.tokens.size
    · rw [Array.getElem_push_lt hlt]
      exact d.len_le_16 i hlt
    · have heq : i = d.tokens.size := by omega
      subst heq
      rw [Array.getElem_push_eq]
      rw [List.length_append]
      exact hlen

/--
Abstract specification of a valid OnPair16 prefix matcher step:
for any non-empty input `xs`, returns a valid token ID `id < d.tokens.size`
whose dictionary string is a non-empty prefix of `xs`.
-/
structure PrefixMatcher (d : Dict16) where
  matchStep : (xs : List Byte) → xs ≠ [] → TokenId
  valid_id : ∀ xs h, matchStep xs h < d.tokens.size
  is_prefix : ∀ xs h, d.lookup (matchStep xs h) <+: xs

/-- Concrete single-byte fallback matcher guaranteed to exist for every `Dict16`. -/
def literalFallbackMatcher (d : Dict16) : PrefixMatcher d where
  matchStep := fun xs h =>
    match xs, h with
    | b :: _, _ => b.val
  valid_id := fun xs h => by
    cases xs with
    | nil => exact absurd rfl h
    | cons b _ => exact Nat.lt_of_lt_of_le b.isLt d.size_ge_256
  is_prefix := fun xs h => by
    cases xs with
    | nil => exact absurd rfl h
    | cons b rest =>
      have hlt : b.val < d.tokens.size := Nat.lt_of_lt_of_le b.isLt d.size_ge_256
      simp only [Dict16.lookup, hlt, ↓reduceDIte, d.base_literals b]
      exact ⟨rest, rfl⟩

/-- Encode any byte list greedily via a valid `PrefixMatcher d`. -/
def encodeWithMatcher (d : Dict16) (m : PrefixMatcher d) : List Byte → List TokenId
  | [] => []
  | b :: rest =>
    let id := m.matchStep (b :: rest) (List.cons_ne_nil b rest)
    let tok := d.lookup id
    id :: encodeWithMatcher d m ((b :: rest).drop tok.length)
termination_by xs => xs.length
decreasing_by
  have hid : m.matchStep (b :: rest) (List.cons_ne_nil b rest) < d.tokens.size :=
    m.valid_id (b :: rest) (List.cons_ne_nil b rest)
  have hpos : 1 ≤ (d.lookup (m.matchStep (b :: rest) (List.cons_ne_nil b rest))).length := by
    simp only [Dict16.lookup, hid, ↓reduceDIte]
    exact d.len_pos _ hid
  simp only [List.length_drop, List.length_cons]
  omega

theorem encodeWithMatcher_ids_lt (d : Dict16) (m : PrefixMatcher d) :
    ∀ xs : List Byte, ∀ id ∈ encodeWithMatcher d m xs, id < 65536
  | [] => by
    intro id hid
    simp [encodeWithMatcher] at hid
  | b :: rest => by
    intro id hid
    rw [encodeWithMatcher] at hid
    simp only [List.mem_cons] at hid
    rcases hid with rfl | htail
    · exact Nat.lt_of_lt_of_le (m.valid_id (b :: rest) (List.cons_ne_nil b rest)) d.size_le_max
    · exact encodeWithMatcher_ids_lt d m _ id htail
termination_by xs => xs.length
decreasing_by
  have hid0 : m.matchStep (b :: rest) (List.cons_ne_nil b rest) < d.tokens.size :=
    m.valid_id (b :: rest) (List.cons_ne_nil b rest)
  have hpos : 1 ≤ (d.lookup (m.matchStep (b :: rest) (List.cons_ne_nil b rest))).length := by
    simp only [Dict16.lookup, hid0, ↓reduceDIte]
    exact d.len_pos _ hid0
  simp only [List.length_drop, List.length_cons]
  omega

theorem decodeTokens_encodeWithMatcher (d : Dict16) (m : PrefixMatcher d) :
    ∀ xs : List Byte, decodeTokens d (encodeWithMatcher d m xs) = xs
  | [] => by simp [encodeWithMatcher, decodeTokens]
  | b :: rest => by
    rw [encodeWithMatcher]
    simp only [decodeTokens]
    let id0 := m.matchStep (b :: rest) (List.cons_ne_nil b rest)
    let tok := d.lookup id0
    rw [decodeTokens_encodeWithMatcher d m ((b :: rest).drop tok.length)]
    rcases m.is_prefix (b :: rest) (List.cons_ne_nil b rest) with ⟨tail, htail⟩
    change tok ++ (b :: rest).drop tok.length = b :: rest
    rw [← htail, List.drop_left]
termination_by xs => xs.length
decreasing_by
  have hid0 : m.matchStep (b :: rest) (List.cons_ne_nil b rest) < d.tokens.size :=
    m.valid_id (b :: rest) (List.cons_ne_nil b rest)
  have hpos : 1 ≤ (d.lookup (m.matchStep (b :: rest) (List.cons_ne_nil b rest))).length := by
    simp only [Dict16.lookup, hid0, ↓reduceDIte]
    exact d.len_pos _ hid0
  simp only [List.length_drop, List.length_cons]
  omega

/-- End-to-end lossless OnPair16 round-trip: `decodeStream d (packIds16 (encodeWithMatcher d m xs)) = xs`. -/
theorem decodeStream_encodeOnPair16 (d : Dict16) (m : PrefixMatcher d) (xs : List Byte) :
    decodeStream d (packIds16 (encodeWithMatcher d m xs)) = xs := by
  unfold decodeStream
  rw [unpackIds16_packIds16 _ (encodeWithMatcher_ids_lt d m xs)]
  exact decodeTokens_encodeWithMatcher d m xs

/--
Dead-token dictionary compaction theorem:
If a remapping `remap : TokenId → TokenId` maps every used token ID `id` to a
new ID `< 65536` whose lookup in the compacted dictionary `d'` equals `d.lookup id`,
then remapping the 16-bit stream preserves exact byte-for-byte decoding.
-/
theorem decodeTokens_compact (d d' : Dict16) (remap : TokenId → TokenId) :
    ∀ ids : List TokenId,
      (∀ id ∈ ids, d'.lookup (remap id) = d.lookup id) →
      decodeTokens d' (ids.map remap) = decodeTokens d ids
  | [], _ => rfl
  | id :: rest, h => by
    simp only [List.map_cons, decodeTokens]
    rw [h id (by simp)]
    rw [decodeTokens_compact d d' remap rest (fun x hx => h x (by simp [hx]))]

theorem decodeStream_compact (d d' : Dict16) (remap : TokenId → TokenId) (ids : List TokenId)
    (hmap : ∀ id ∈ ids, d'.lookup (remap id) = d.lookup id)
    (hlt : ∀ id ∈ ids, remap id < 65536) :
    decodeStream d' (packIds16 (ids.map remap)) = decodeTokens d ids := by
  unfold decodeStream
  have hlt' : ∀ id ∈ ids.map remap, id < 65536 := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨id, hid, rfl⟩
    exact hlt id hid
  rw [unpackIds16_packIds16 _ hlt']
  exact decodeTokens_compact d d' remap ids hmap

/-! ### Bellman Dynamic Programming Optimal Parsing (OnPair+DP / OnPair16+DP) -/

/-- A valid OnPair token parse of `xs`: every token is in bounds and decoding reproduces `xs`. -/
def ValidParse (d : Dict16) (xs : List Byte) (ids : List TokenId) : Prop :=
  (∀ id ∈ ids, id < d.tokens.size) ∧ decodeTokens d ids = xs

/-- Any `PrefixMatcher` produces a `ValidParse`. -/
theorem encodeWithMatcher_validParse (d : Dict16) (m : PrefixMatcher d) :
    ∀ xs : List Byte, ValidParse d xs (encodeWithMatcher d m xs) := by
  intro xs
  refine ⟨?_, decodeTokens_encodeWithMatcher d m xs⟩
  induction xs using (WellFounded.induction (measure List.length).wf) with
  | h xs ih =>
    cases xs with
    | nil =>
      intro id hid
      simp [encodeWithMatcher] at hid
    | cons b rest =>
      intro id hid
      rw [encodeWithMatcher] at hid
      simp only [List.mem_cons] at hid
      rcases hid with rfl | htail
      · exact m.valid_id (b :: rest) (List.cons_ne_nil b rest)
      · have hid0 := m.valid_id (b :: rest) (List.cons_ne_nil b rest)
        have hpos : 1 ≤ (d.lookup (m.matchStep (b :: rest) (List.cons_ne_nil b rest))).length := by
          simp only [Dict16.lookup, hid0, ↓reduceDIte]
          exact d.len_pos _ hid0
        have hlt : ((b :: rest).drop (d.lookup (m.matchStep (b :: rest) (List.cons_ne_nil b rest))).length).length
            < (b :: rest).length := by
          simp only [List.length_drop, List.length_cons]
          omega
        exact ih _ hlt id htail

/--
Minimum token count over a list of candidate token IDs matching a prefix of `xs`,
given a cost oracle `f` for suffixes strictly shorter than `xs`.
-/
def minCandCost (d : Dict16) (xs : List Byte) (f : List Byte → Nat) : List TokenId → Nat
  | [] => xs.length
  | id :: rest =>
    let tok := d.lookup id
    let restCost := minCandCost d xs f rest
    if id < d.tokens.size ∧ tok <+: xs then
      Nat.min (1 + f (xs.drop tok.length)) restCost
    else
      restCost

theorem minCandCost_le_mem (d : Dict16) (xs : List Byte) (f : List Byte → Nat)
    (cands : List TokenId) (id : TokenId)
    (hmem : id ∈ cands) (hid : id < d.tokens.size) (hpref : d.lookup id <+: xs) :
    minCandCost d xs f cands ≤ 1 + f (xs.drop (d.lookup id).length) := by
  induction cands with
  | nil => simp at hmem
  | cons c cs ih =>
    simp only [minCandCost]
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | htail
    · simp only [hid, hpref, and_self, ↓reduceIte]
      exact Nat.min_le_left _ _
    · have hih := ih htail
      split
      · exact Nat.le_trans (Nat.min_le_right _ _) hih
      · exact hih

/-- Backward Bellman DP minimum token count over all dictionary tokens `0 .. d.tokens.size - 1`. -/
def dpTokens (d : Dict16) : List Byte → Nat
  | [] => 0
  | b :: rest =>
    let xs := b :: rest
    minCandCost d xs (fun ys => if ys.length < xs.length then dpTokens d ys else ys.length)
      (List.range d.tokens.size)
termination_by xs => xs.length

/--
**Bellman Optimality Theorem (`dpTokens_lower_bound`)**:
For every byte string `xs` and EVERY valid OnPair parse `ids` of `xs`,
the backward Bellman DP token count satisfies `dpTokens d xs ≤ ids.length`,
and therefore encoded byte length satisfies `2 * dpTokens d xs ≤ (packIds16 ids).length`.
-/
theorem dpTokens_lower_bound (d : Dict16) :
    ∀ (xs : List Byte) (ids : List TokenId), ValidParse d xs ids → dpTokens d xs ≤ ids.length
  | [], [], _ => by simp [dpTokens]
  | [], id :: rest, ⟨hvalid, hdec⟩ => by
    simp only [decodeTokens] at hdec
    have hid : id < d.tokens.size := hvalid id (by simp)
    have hpos : 1 ≤ (d.lookup id).length := by
      simp only [Dict16.lookup, hid, ↓reduceDIte]
      exact d.len_pos id hid
    have hlen := congrArg List.length hdec
    rw [List.length_append, List.length_nil] at hlen
    omega
  | _ :: _, [], ⟨_, hdec⟩ => by
    simp only [decodeTokens] at hdec
    exact absurd hdec (by simp)
  | b :: bs, id :: rest, ⟨hvalid, hdec⟩ => by
    simp only [decodeTokens] at hdec
    have hid : id < d.tokens.size := hvalid id (by simp)
    have hpos : 1 ≤ (d.lookup id).length := by
      simp only [Dict16.lookup, hid, ↓reduceDIte]
      exact d.len_pos id hid
    have hpref : d.lookup id <+: b :: bs := ⟨decodeTokens d rest, hdec⟩
    have hdrop : (b :: bs).drop (d.lookup id).length = decodeTokens d rest := by
      rw [← hdec, List.drop_left]
    have hlt : ((b :: bs).drop (d.lookup id).length).length < (b :: bs).length := by
      simp only [List.length_drop, List.length_cons]
      omega
    have hrestValid : ValidParse d ((b :: bs).drop (d.lookup id).length) rest :=
      ⟨fun x hx => hvalid x (by simp [hx]), hdrop.symm⟩
    have hih := dpTokens_lower_bound d ((b :: bs).drop (d.lookup id).length) rest hrestValid
    rw [dpTokens]
    have hmem : id ∈ List.range d.tokens.size := List.mem_range.mpr hid
    have hle := minCandCost_le_mem d (b :: bs)
      (fun ys => if ys.length < (b :: bs).length then dpTokens d ys else ys.length)
      (List.range d.tokens.size) id hmem hid hpref
    simp only [hlt, ↓reduceIte] at hle
    exact Nat.le_trans hle (by simp only [List.length_cons]; omega)
termination_by xs => xs.length

theorem dpBytes_le_greedyBytes (d : Dict16) (m : PrefixMatcher d) (xs : List Byte) :
    2 * dpTokens d xs ≤ (packIds16 (encodeWithMatcher d m xs)).length := by
  rw [packIds16_length]
  have h := dpTokens_lower_bound d xs (encodeWithMatcher d m xs) (encodeWithMatcher_validParse d m xs)
  omega

#print axioms decodeStream_encodeOnPair16
#print axioms decodeStream_compact
#print axioms dpBytes_le_greedyBytes

end OnPair
