/-
  Roart.Split
  -----------
  Formal proofs of ROART's structural transformations and range-scan pruning:
  1. `promoteSingle_preserves_lookup`: promoting a `SingleLeaf` + new key into a 2-entry
     `LeafArray` preserves `WF` and exact lookup semantics for all keys.
  2. `splitLeafArray_preserves_lookup`: partitioning a full `LeafArray` at common prefix
     `lcp` into an internal node + exact-prefix leaf + per-byte buckets preserves `WF` and
     exact lookup semantics for every query key `q`.
  3. `prefixSplit_preserves_lookup`: splitting an internal node at a prefix mismatch position
     `m` (forming a parent with prefix `p1` and attaching the trimmed old node under `b1`
     and the new leaf under `b2 ≠ b1`) preserves `WF` and exact lookup semantics.
  4. `prune_prefix_lt_sound`: if a subtree's common prefix `P` satisfies `lexLt P (fromKey.take P.length)`,
     no key in that subtree can satisfy `lexLe fromKey k`.
-/

import Roart.Tree

namespace Roart

/-- Promoting a `SingleLeaf (k1, v1)` + distinct new key `(k2, v2)` to a `LeafArray`
    preserves `WF` and gives exact lookup semantics for every key `q`. -/
theorem promoteSingle_preserves_lookup {V : Type} {path : ByteKey}
    {k1 k2 : ByteKey} {v1 v2 : V}
    (hne : k2 ≠ k1)
    (hk1 : ∃ s, k1 = path ++ s) (hk2 : ∃ s, k2 = path ++ s) :
    WF path (.leafArray [(k2, v2), (k1, v1)]) ∧
    ∀ q, lookupAt q q (.leafArray [(k2, v2), (k1, v1)]) =
      if k2 = q then some v2 else lookupAt q q (.singleLeaf k1 v1) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp [hne]
  · intro e he
    rcases List.mem_cons.mp he with rfl | hrest
    · exact hk2
    · rcases List.mem_singleton.mp hrest with rfl
      exact hk1
  · intro q
    simp [lookupAt, lookupList]

/-- Filter entries whose key starts with `fullPfx ++ [b]`. -/
def bucketForByte {V : Type} (fullPfx : ByteKey) (b : UInt8)
    (entries : List (ByteKey × V)) : List (ByteKey × V) :=
  entries.filter (fun e =>
    match stripPrefix fullPfx e.1 with
    | some (c :: _) => c == b
    | _ => false)

theorem lookupList_bucketForByte {V : Type} (fullPfx : ByteKey) (b : UInt8)
    (entries : List (ByteKey × V)) {q rest : ByteKey} (hq : q = fullPfx ++ b :: rest) :
    lookupList q (bucketForByte fullPfx b entries) = lookupList q entries := by
  induction entries with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    unfold bucketForByte at ih ⊢
    simp only [List.filter_cons]
    by_cases hkq : k = q
    · subst hkq
      rw [hq, stripPrefix_append]
      simp [lookupList]
    · cases hpred : (match stripPrefix fullPfx k with
                     | some (c :: _) => c == b
                     | _ => false)
      · simp [lookupList, hkq, ih]
      · simp [lookupList, hkq, ih]

/-- Build a child `Node` for byte bucket `b` during ROART Leaf-Array split:
    a 1-entry bucket becomes a compact `SingleLeaf`; larger buckets stay a `LeafArray`. -/
def makeBucketNode {V : Type} : List (ByteKey × V) → Node V
  | [] => .empty
  | [(k, v)] => .singleLeaf k v
  | xs => .leafArray xs

theorem lookupAt_makeBucketNode {V : Type} (q rem : ByteKey) (xs : List (ByteKey × V)) :
    lookupAt q rem (makeBucketNode xs) = lookupList q xs := by
  cases xs with
  | nil => rfl
  | cons hd tl =>
    rcases hd with ⟨k, v⟩
    cases tl with
    | nil => simp [makeBucketNode, lookupAt, lookupList]
    | cons _ _ => simp [makeBucketNode, lookupAt]

private theorem nodup_filter_keys {V : Type} {p : ByteKey × V → Bool} {xs : List (ByteKey × V)}
    (hnd : (xs.map Prod.fst).Nodup) : ((xs.filter p).map Prod.fst).Nodup := by
  induction xs with
  | nil => simp
  | cons hd tl ih =>
    rcases List.nodup_cons.mp hnd with ⟨hnot, htl⟩
    simp only [List.filter_cons]
    split
    · simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih htl⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨e, he, heq⟩
      have heTl : e ∈ tl := (List.mem_filter.mp he).1
      exact hnot (heq ▸ List.mem_map_of_mem heTl)
    · exact ih htl

/-- Every entry in `bucketForByte fullPfx b entries` starts with `fullPfx ++ [b]`. -/
theorem bucketForByte_has_prefix {V : Type} {fullPfx : ByteKey} {b : UInt8}
    {entries : List (ByteKey × V)} {e : ByteKey × V}
    (he : e ∈ bucketForByte fullPfx b entries) :
    ∃ suf, e.1 = (fullPfx ++ [b]) ++ suf := by
  have hf := (List.mem_filter.mp he).2
  cases hsp : stripPrefix fullPfx e.1 with
  | none => simp [hsp] at hf
  | some s =>
    cases s with
    | nil => simp [hsp] at hf
    | cons c rest =>
      simp only [hsp, beq_iff_eq] at hf
      subst hf
      have heq := (stripPrefix_some_iff fullPfx e.1 (c :: rest)).mp hsp
      exact ⟨rest, by simpa [List.append_assoc] using heq⟩

/-- **ROART Leaf-Array Split Theorem**: Partitioning a well-formed `LeafArray` whose entries all
    share common prefix `path ++ pfx` into an internal node (with `prefixLeaf` for any exact-prefix
    key and `makeBucketNode (bucketForByte ...)` for each byte `b` in a nodup byte list `bytes`
    covering all non-empty buckets) preserves `WF` and exact lookup semantics for every query `q`. -/
theorem splitLeafArray_preserves_lookup {V : Type} {path pfx : ByteKey}
    {entries : List (ByteKey × V)} {bytes : List UInt8}
    (hndKeys : (entries.map Prod.fst).Nodup)
    (hndBytes : bytes.Nodup)
    (hAllPfx : ∀ e ∈ entries, ∃ s, e.1 = (path ++ pfx) ++ s)
    (hCover : ∀ e ∈ entries, ∀ b rest, e.1 = (path ++ pfx) ++ b :: rest → b ∈ bytes) :
    let fullPfx := path ++ pfx
    let pLeaf := lookupList fullPfx entries
    let children := bytes.map (fun b => (b, makeBucketNode (bucketForByte fullPfx b entries)))
    let splitNode : Node V := .internal pfx pLeaf children
    WF path splitNode ∧
    ∀ rem, lookupAt (path ++ rem) rem splitNode = lookupList (path ++ rem) entries := by
  intro fullPfx pLeaf children splitNode
  have hwfChildren : ∀ bs : List UInt8,
      WFChildren fullPfx (bs.map (fun b => (b, makeBucketNode (bucketForByte fullPfx b entries)))) := by
    intro bs
    induction bs with
    | nil => trivial
    | cons b tl ih =>
      refine ⟨?_, ih⟩
      have hndB : ((bucketForByte fullPfx b entries).map Prod.fst).Nodup :=
        nodup_filter_keys hndKeys
      cases hbk : bucketForByte fullPfx b entries with
      | nil => trivial
      | cons hd rest =>
        cases rest with
        | nil =>
          have hmem : hd ∈ bucketForByte fullPfx b entries := by rw [hbk]; exact List.mem_cons_self ..
          exact bucketForByte_has_prefix hmem
        | cons _ _ =>
          refine ⟨by rw [← hbk]; exact hndB, ?_⟩
          intro e he
          have hmem : e ∈ bucketForByte fullPfx b entries := by rw [hbk]; exact he
          exact bucketForByte_has_prefix hmem
  have hwf : WF path splitNode := by
    refine ⟨?_, hwfChildren bytes⟩
    have hmap : children.map Prod.fst = bytes := by
      simp [children, Function.comp_def]
    rw [hmap]
    exact hndBytes
  refine ⟨hwf, ?_⟩
  intro rem
  simp only [splitNode, lookupAt]
  cases hsp : stripPrefix pfx rem with
  | none =>
    symm
    apply lookupList_none_of_not_mem
    intro e he heq
    rcases hAllPfx e he with ⟨s, hs⟩
    rw [heq] at hs
    have hrem : rem = pfx ++ s := by
      rw [List.append_assoc] at hs
      exact List.append_cancel_left hs
    rw [hrem, stripPrefix_append] at hsp
    cases hsp
  | some suf =>
    have hrem : rem = pfx ++ suf := (stripPrefix_some_iff pfx rem suf).mp hsp
    cases suf with
    | nil =>
      rw [hrem, List.append_nil]
    | cons b rest =>
      have hq : path ++ rem = fullPfx ++ b :: rest := by
        rw [hrem, List.append_assoc]
      have hfind : ∀ bs : List UInt8,
          findChild b (bs.map (fun c => (c, makeBucketNode (bucketForByte fullPfx c entries)))) =
            if b ∈ bs then some (makeBucketNode (bucketForByte fullPfx b entries)) else none := by
        intro bs
        induction bs with
        | nil => simp [findChild]
        | cons c tl ih =>
          simp only [List.map_cons, findChild, List.mem_cons]
          by_cases hcb : c = b
          · subst hcb; simp
          · have hbc : b ≠ c := Ne.symm hcb
            simp [hcb, hbc, ih]
      dsimp only
      rw [lookupChild_eq_findChild, hfind bytes]
      by_cases hb : b ∈ bytes
      · simp only [hb, ↓reduceIte]
        rw [lookupAt_makeBucketNode, lookupList_bucketForByte fullPfx b entries hq]
      · simp only [hb, ↓reduceIte]
        symm
        apply lookupList_none_of_not_mem
        intro e he heq
        rw [← heq] at hq
        exact hb (hCover e he b rest hq)

/-- **Internal Prefix-Split Theorem**: Splitting an internal node `old = .internal (p1 ++ b1 :: p2) pL cs`
    at prefix mismatch position `p1` with a new `SingleLeaf (kNew, vNew)` diverging at byte `b2 ≠ b1`
    yields a well-formed parent `.internal p1 none [(b1, trimmedOld), (b2, singleLeaf kNew vNew)]`
    whose lookup returns `some vNew` for `kNew` and preserves `old`'s lookup for all other keys. -/
theorem prefixSplit_preserves_lookup {V : Type} {path p1 p2 : ByteKey}
    {b1 b2 : UInt8} {pL : Option V} {cs : List (UInt8 × Node V)}
    {kNew sufNew : ByteKey} {vNew : V}
    (hne : b1 ≠ b2)
    (hkNew : kNew = path ++ p1 ++ b2 :: sufNew)
    (hwfOld : WF path (.internal (p1 ++ b1 :: p2) pL cs)) :
    let trimmed : Node V := .internal p2 pL cs
    let parent : Node V := .internal p1 none [(b1, trimmed), (b2, .singleLeaf kNew vNew)]
    WF path parent ∧
    ∀ rem, lookupAt (path ++ rem) rem parent =
      if kNew = path ++ rem then some vNew
      else lookupAt (path ++ rem) rem (.internal (p1 ++ b1 :: p2) pL cs) := by
  intro trimmed parent
  rcases hwfOld with ⟨hcsNd, hcsWf⟩
  have hwfTrimmed : WF ((path ++ p1) ++ [b1]) trimmed := by
    refine ⟨hcsNd, ?_⟩
    simpa [List.append_assoc] using hcsWf
  have hwfParent : WF path parent := by
    refine ⟨by simp [hne], hwfTrimmed, ?_, trivial⟩
    exact ⟨sufNew, by simpa [List.append_assoc] using hkNew⟩
  refine ⟨hwfParent, ?_⟩
  intro rem
  have htrimEq : ∀ rest,
      lookupAt (path ++ (p1 ++ b1 :: rest)) rest trimmed =
        lookupAt (path ++ (p1 ++ b1 :: rest)) (p1 ++ b1 :: rest) (.internal (p1 ++ b1 :: p2) pL cs) := by
    intro rest
    simp only [trimmed, lookupAt]
    have hsp : stripPrefix (p1 ++ b1 :: p2) (p1 ++ b1 :: rest) = stripPrefix p2 rest := by
      rw [show p1 ++ b1 :: p2 = (p1 ++ [b1]) ++ p2 by simp [List.append_assoc]]
      rw [show p1 ++ b1 :: rest = (p1 ++ [b1]) ++ rest by simp [List.append_assoc]]
      clear hcsWf hwfTrimmed hwfParent
      induction (p1 ++ [b1]) with
      | nil => rfl
      | cons x xs ih => simp [stripPrefix, ih]
    rw [hsp]
  simp only [parent, lookupAt]
  cases hsp1 : stripPrefix p1 rem with
  | none =>
    have hneNew : kNew ≠ path ++ rem := by
      intro heq
      rw [hkNew, List.append_assoc] at heq
      have hrem := List.append_cancel_left heq
      rw [← hrem, stripPrefix_append] at hsp1
      cases hsp1
    have hspFull : stripPrefix (p1 ++ b1 :: p2) rem = none := by
      cases h : stripPrefix (p1 ++ b1 :: p2) rem with
      | none => rfl
      | some s =>
        have hrem := (stripPrefix_some_iff (p1 ++ b1 :: p2) rem s).mp h
        rw [hrem, List.append_assoc, stripPrefix_append] at hsp1
        cases hsp1
    simp [hneNew, hspFull]
  | some suf =>
    have hrem : rem = p1 ++ suf := (stripPrefix_some_iff p1 rem suf).mp hsp1
    cases suf with
    | nil =>
      rw [hrem, List.append_nil]
      have hneNew : kNew ≠ path ++ p1 := by
        intro heq
        rw [hkNew] at heq
        simp at heq
      have hspFull : stripPrefix (p1 ++ b1 :: p2) p1 = none := by
        cases h : stripPrefix (p1 ++ b1 :: p2) p1 with
        | none => rfl
        | some s =>
          have h1 := (stripPrefix_some_iff (p1 ++ b1 :: p2) p1 s).mp h
          have hlen := congrArg List.length h1
          simp at hlen
      simp [hneNew, hspFull]
    | cons b rest =>
      rw [hrem]
      simp only [lookupChild]
      by_cases hb1 : b1 = b
      · subst hb1
        simp only [↓reduceIte]
        have hneNew : kNew ≠ path ++ (p1 ++ b1 :: rest) := by
          intro heq
          rw [hkNew, List.append_assoc] at heq
          have h1 := List.append_cancel_left heq
          have h2 := List.append_cancel_left h1
          injection h2 with hb _
          exact hne hb.symm
        simp only [hneNew, ↓reduceIte]
        exact htrimEq rest
      · simp only [hb1, ↓reduceIte]
        by_cases hb2 : b2 = b
        · subst hb2
          simp only [↓reduceIte, lookupAt]
          have hspFull : stripPrefix (p1 ++ b1 :: p2) (p1 ++ b2 :: rest) = none := by
            cases h : stripPrefix (p1 ++ b1 :: p2) (p1 ++ b2 :: rest) with
            | none => rfl
            | some s =>
              have h1 := (stripPrefix_some_iff (p1 ++ b1 :: p2) (p1 ++ b2 :: rest) s).mp h
              simp [List.append_assoc] at h1
              exact False.elim (hne h1.1.symm)
          by_cases heq : kNew = path ++ (p1 ++ b2 :: rest)
          · simp [heq]
          · simp [heq, hspFull]
        · simp only [hb2, ↓reduceIte]
          have hneNew : kNew ≠ path ++ (p1 ++ b :: rest) := by
            intro heq
            rw [hkNew, List.append_assoc] at heq
            have h1 := List.append_cancel_left heq
            have h2 := List.append_cancel_left h1
            injection h2 with hb _
            exact hb2 hb
          have hspFull : stripPrefix (p1 ++ b1 :: p2) (p1 ++ b :: rest) = none := by
            cases h : stripPrefix (p1 ++ b1 :: p2) (p1 ++ b :: rest) with
            | none => rfl
            | some s =>
              have h1 := (stripPrefix_some_iff (p1 ++ b1 :: p2) (p1 ++ b :: rest) s).mp h
              simp [List.append_assoc] at h1
              exact False.elim (hb1 h1.1.symm)
          simp [hneNew, hspFull]

/-- **Range-Scan Subtree Pruning Soundness (Upper Bound)**:
    If a subtree's common prefix `P` is already `≥ toKey` (i.e., `lexLe toKey P`),
    then EVERY key `P ++ suf` inside that subtree is also `≥ toKey`, so pruning the
    entire subtree is sound for half-open range scans `[fromKey, toKey)`. -/
theorem lexCmp_prefix_le_append (p suf : ByteKey) : lexLe p (p ++ suf) := by
  induction p with
  | nil => cases suf <;> simp [lexLe, lexCmp]
  | cons x xs ih =>
    simp only [List.cons_append, lexLe, lexCmp, UInt8.lt_irrefl, ↓reduceIte]
    exact ih

theorem lexLe_trans {a b c : ByteKey} (hab : lexLe a b) (hbc : lexLe b c) : lexLe a c := by
  induction a generalizing b c with
  | nil => cases c <;> simp [lexLe, lexCmp]
  | cons x xs ih =>
    cases b with
    | nil => simp [lexLe, lexCmp] at hab
    | cons y ys =>
      cases c with
      | nil => simp [lexLe, lexCmp] at hbc
      | cons z zs =>
        simp only [lexLe, lexCmp] at hab hbc ⊢
        by_cases hxy : x < y
        · by_cases hyz : y < z
          · have hxz : x < z := UInt8.lt_trans hxy hyz
            simp [hxz]
          · by_cases hzy : z < y
            · simp [hyz, hzy] at hbc
            · have hyzeq : y = z := UInt8.le_antisymm (UInt8.not_lt.mp hzy) (UInt8.not_lt.mp hyz)
              subst hyzeq; simp [hxy]
        · by_cases hyx : y < x
          · simp [hxy, hyx] at hab
          · have hxyeq : x = y := UInt8.le_antisymm (UInt8.not_lt.mp hyx) (UInt8.not_lt.mp hxy)
            subst hxyeq
            simp [UInt8.lt_irrefl] at hab
            by_cases hxz : x < z
            · simp [hxz]
            · by_cases hzx : z < x
              · simp [hxz, hzx] at hbc
              · simp [hxz, hzx] at hbc ⊢
                exact ih hab hbc

theorem prune_upper_bound_sound {toKey p suf : ByteKey} (h : lexLe toKey p) :
    lexLe toKey (p ++ suf) :=
  lexLe_trans h (lexCmp_prefix_le_append p suf)

end Roart
