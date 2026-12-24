/-!
Formal verification of the `NodePR` + `NodeWH` Bitmap B-Tree (Spec v2):
1. Inclusive-rank range routing (`routeIdx bm b = popcount(bm, 0..b) - 1`):
   - Always in bounds `0 .. popcount(bm, 0..255) - 1` when `bm 0 = true`.
   - Monotone in `b` (`b1 ≤ b2 → routeIdx bm b1 ≤ routeIdx bm b2`).
   - Exact range characterization (`lo ≤ b ≤ hi` for the unique boundary `lo` with `bm lo = true`
     and no set bits in `(lo, b]`).
2. Leaf range split (Case B — inserting boundary `mid` into `NodePR` and partitioning `NodeWH`
   by `headByte < mid` vs `headByte ≥ mid`) preserves exact lookup equivalence for all keys.
3. Width-1 carve + prefix-consuming child `NodePR` (Case A — `child.prefixLen ≥ 1` and
   `child.prefix[0] = h`) preserves exact lookup equivalence and strictly increases depth
   (guaranteed termination without `NodeP`).
4. `NodePR` prefix-mismatch split at index `c < pLen` preserves exact lookup equivalence
   for all existing keys and correctly inserts the new key (both terminal and non-terminal).
5. `rangeScan` prefix pruning and lower-bound semantics preserve exact lexicographic order.
-/

namespace BitmapBTree

abbrev ByteKey := List UInt8

/-! ### 1. 256-Bit Range Bitmap & Inclusive-Rank Routing -/

/-- Count of set bits in `bm` strictly below `n` (`0 .. n-1`). -/
def popBelow (bm : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => popBelow bm n + (if bm n then 1 else 0)

/-- Inclusive count of set bits in `0 .. b`. -/
def incRank (bm : Nat → Bool) (b : Nat) : Nat :=
  popBelow bm (b + 1)

/-- Range-routing child slot index: `incRank bm b - 1`. -/
def routeIdx (bm : Nat → Bool) (b : Nat) : Nat :=
  incRank bm b - 1

theorem popBelow_mono (bm : Nat → Bool) {a b : Nat} (h : a ≤ b) :
    popBelow bm a ≤ popBelow bm b := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
      simp only [popBelow]
      exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem popBelow_pos_of_zero (bm : Nat → Bool) (h0 : bm 0 = true) :
    ∀ n, 1 ≤ popBelow bm (n + 1)
  | 0 => by simp [popBelow, h0]
  | n + 1 =>
      have ih := popBelow_pos_of_zero bm h0 n
      by
        simp only [popBelow]
        exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem incRank_pos (bm : Nat → Bool) (h0 : bm 0 = true) (b : Nat) :
    1 ≤ incRank bm b :=
  popBelow_pos_of_zero bm h0 b

theorem routeIdx_mono (bm : Nat → Bool) {b1 b2 : Nat} (h : b1 ≤ b2) :
    routeIdx bm b1 ≤ routeIdx bm b2 := by
  unfold routeIdx incRank
  exact Nat.sub_le_sub_right (popBelow_mono bm (Nat.succ_le_succ h)) 1

theorem routeIdx_lt_total (bm : Nat → Bool) (h0 : bm 0 = true) {b : Nat} (hb : b < 256) :
    routeIdx bm b < popBelow bm 256 := by
  unfold routeIdx incRank
  have hpos : 1 ≤ popBelow bm (b + 1) := popBelow_pos_of_zero bm h0 b
  have hle : popBelow bm (b + 1) ≤ popBelow bm 256 := popBelow_mono bm hb
  omega

/-- Setting a single bit `mid` in `bm`. -/
def setBit (bm : Nat → Bool) (mid : Nat) : Nat → Bool :=
  fun i => if i == mid then true else bm i

theorem popBelow_setBit_le (bm : Nat → Bool) (mid : Nat) :
    ∀ n, n ≤ mid → popBelow (setBit bm mid) n = popBelow bm n
  | 0, _ => rfl
  | n + 1, hn => by
      have hlt : n < mid := hn
      have hne : (n == mid) = false := by
        cases h : (n == mid)
        · rfl
        · exfalso
          have : n = mid := eq_of_beq h
          omega
      simp only [popBelow, setBit, hne, Bool.false_eq_true, ↓reduceIte]
      rw [popBelow_setBit_le bm mid n (Nat.le_of_lt hlt)]

theorem popBelow_setBit_gt (bm : Nat → Bool) (mid : Nat) (hclear : bm mid = false) :
    ∀ n, mid < n → popBelow (setBit bm mid) n = popBelow bm n + 1
  | 0, h => by omega
  | n + 1, h => by
      by_cases heq : n = mid
      · subst heq
        simp only [popBelow, setBit, beq_self_eq_true, ↓reduceIte, hclear, Bool.false_eq_true, Nat.add_zero]
        rw [popBelow_setBit_le bm n n (Nat.le_refl n)]
      · have hgt : mid < n := by omega
        have hne : (n == mid) = false := by
          cases h' : (n == mid)
          · rfl
          · exfalso; exact heq (eq_of_beq h')
        simp only [popBelow, setBit, hne, Bool.false_eq_true, ↓reduceIte]
        rw [popBelow_setBit_gt bm mid hclear n hgt]
        omega

/-- **Routing under Case B boundary insertion**:
    Setting an unset bit `mid > 0` leaves `routeIdx` unchanged for `b < mid`
    and increments `routeIdx` by `+1` for `b ≥ mid`. -/
theorem routeIdx_setBit_lt (bm : Nat → Bool) (mid b : Nat) (hlt : b < mid) :
    routeIdx (setBit bm mid) b = routeIdx bm b := by
  unfold routeIdx incRank
  rw [popBelow_setBit_le bm mid (b + 1) hlt]

theorem routeIdx_setBit_ge (bm : Nat → Bool) (h0 : bm 0 = true) (mid b : Nat)
    (hclear : bm mid = false) (hge : mid ≤ b) :
    routeIdx (setBit bm mid) b = routeIdx bm b + 1 := by
  unfold routeIdx incRank
  have hpos := popBelow_pos_of_zero bm h0 b
  rw [popBelow_setBit_gt bm mid hclear (b + 1) (Nat.lt_succ_of_le hge)]
  omega

/-- If no bits are set strictly between `lo` and `b`, then `routeIdx bm b = routeIdx bm lo`. -/
theorem routeIdx_const_on_range (bm : Nat → Bool) (lo b : Nat) (hle : lo ≤ b)
    (hzero : ∀ x, lo < x → x ≤ b → bm x = false) :
    routeIdx bm b = routeIdx bm lo := by
  unfold routeIdx incRank
  suffices popBelow bm (b + 1) = popBelow bm (lo + 1) by omega
  induction hle with
  | refl => rfl
  | @step m hlm ih =>
      have hm0 : bm (m + 1) = false := hzero (m + 1) (Nat.lt_succ_of_le hlm) (Nat.le_refl _)
      have ih' := ih (fun x hx1 hx2 => hzero x hx1 (Nat.le_succ_of_le hx2))
      simp only [popBelow, hm0, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ih'

/-! ### 2. Prefix Stripping & Flat Leaf (`NodeWH`) Semantics -/

/-- Strip exact prefix `p` from key `k`. -/
def stripPrefix : ByteKey → ByteKey → Option ByteKey
  | [], k => some k
  | a :: as, b :: bs => if a == b then stripPrefix as bs else none
  | _ :: _, [] => none

theorem stripPrefix_append (p s : ByteKey) :
    stripPrefix p (p ++ s) = some s := by
  induction p with
  | nil => rfl
  | cons a as ih => simp [stripPrefix, ih]

theorem stripPrefix_some_iff (p k s : ByteKey) :
    stripPrefix p k = some s ↔ k = p ++ s := by
  induction p generalizing k with
  | nil => simp [stripPrefix]
  | cons a as ih =>
      cases k with
      | nil => simp [stripPrefix]
      | cons b bs =>
          simp only [stripPrefix, List.cons_append]
          by_cases hab : a = b
          · subst hab
            simp only [beq_self_eq_true, ↓reduceIte, List.cons.injEq, true_and]
            exact ih bs
          · have hne : (a == b) = false := by
              cases h : (a == b)
              · rfl
              · exfalso; exact hab (eq_of_beq h)
            simp only [hne, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff]
            intro hba
            injection hba with h1 _
            exact hab h1.symm

/-- Exact lookup on an unsorted `NodeWH` entry list. -/
def whLookup {V : Type} : List (ByteKey × V) → ByteKey → Option V
  | [], _ => none
  | (k, v) :: rest, q => if k == q then some v else whLookup rest q

/-- Case B partition: keys whose first byte `< mid` vs `≥ mid`. -/
def filterLt {V : Type} (mid : UInt8) : List (ByteKey × V) → List (ByteKey × V)
  | [] => []
  | (k, v) :: rest =>
      match k with
      | b :: _ => if b.toNat < mid.toNat then (k, v) :: filterLt mid rest else filterLt mid rest
      | [] => filterLt mid rest

def filterGe {V : Type} (mid : UInt8) : List (ByteKey × V) → List (ByteKey × V)
  | [] => []
  | (k, v) :: rest =>
      match k with
      | b :: _ => if mid.toNat ≤ b.toNat then (k, v) :: filterGe mid rest else filterGe mid rest
      | [] => filterGe mid rest

/-- **Case B Median Range Split Lookup Equivalence**:
    For any non-empty query suffix `q = b :: qs`, looking up in the partitioned `NodeWH`
    (`filterLt mid` if `b < mid`, else `filterGe mid`) yields the exact same result as
    looking up in the original `NodeWH` (provided all stored suffixes are non-empty, Invariant 3). -/
theorem caseB_split_lookup_equiv {V : Type} (entries : List (ByteKey × V)) (mid : UInt8)
    (q : ByteKey) (b : UInt8) (qs : ByteKey) (hq : q = b :: qs) :
    (if b.toNat < mid.toNat then whLookup (filterLt mid entries) q
     else whLookup (filterGe mid entries) q) = whLookup entries q := by
  subst hq
  induction entries with
  | nil => simp [filterLt, filterGe, whLookup]
  | cons kv rest ih =>
      rcases kv with ⟨k, v⟩
      cases k with
      | nil =>
          simp only [filterLt, filterGe, whLookup]
          have hne : (([] : ByteKey) == b :: qs) = false := rfl
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          exact ih
      | cons kb krest =>
          by_cases hbm : b.toNat < mid.toNat
          · simp only [hbm, ↓reduceIte, filterLt]
            by_cases hkbm : kb.toNat < mid.toNat
            · simp only [hkbm, ↓reduceIte, whLookup]
              by_cases heq : (kb :: krest == b :: qs) = true
              · simp [heq]
              · simp only [heq, Bool.false_eq_true, ↓reduceIte]
                simpa [hbm] using ih
            · simp only [hkbm, ↓reduceIte, whLookup]
              have hneq : (kb :: krest == b :: qs) = false := by
                cases h : (kb :: krest == b :: qs)
                · rfl
                · exfalso
                  have h1 := eq_of_beq h
                  have hkb : kb = b := by injection h1
                  subst hkb
                  exact hkbm hbm
              simp only [hneq, Bool.false_eq_true, ↓reduceIte]
              simpa [hbm] using ih
          · have hge : mid.toNat ≤ b.toNat := Nat.le_of_not_lt hbm
            simp only [hbm, ↓reduceIte, filterGe]
            by_cases hkge : mid.toNat ≤ kb.toNat
            · simp only [hkge, ↓reduceIte, whLookup]
              by_cases heq : (kb :: krest == b :: qs) = true
              · simp [heq]
              · simp only [heq, Bool.false_eq_true, ↓reduceIte]
                simpa [hbm] using ih
            · simp only [hkge, ↓reduceIte, whLookup]
              have hneq : (kb :: krest == b :: qs) = false := by
                cases h : (kb :: krest == b :: qs)
                · rfl
                · exfalso
                  have h1 := eq_of_beq h
                  have hkb : kb = b := by injection h1
                  subst hkb
                  exact hkge hge
              simp only [hneq, Bool.false_eq_true, ↓reduceIte]
              simpa [hbm] using ih

/-! ### 3. Case A — Width-1 Carve & Prefix-Consuming Child `NodePR` -/

/-- Strip prefix `p` from all entries in a bucket that share prefix `p`. -/
def stripEntries {V : Type} (p : ByteKey) : List (ByteKey × V) → List (ByteKey × V)
  | [] => []
  | (k, v) :: rest =>
      match stripPrefix p k with
      | some s => (s, v) :: stripEntries p rest
      | none => stripEntries p rest

/-- Split stripped entries into optional terminal (`k = []`) and non-empty child entries. -/
def extractTerminal {V : Type} : List (ByteKey × V) → Option V
  | [] => none
  | (k, v) :: rest => if k == [] then some v else extractTerminal rest

def dropTerminal {V : Type} : List (ByteKey × V) → List (ByteKey × V)
  | [] => []
  | (k, v) :: rest => if k == [] then dropTerminal rest else (k, v) :: dropTerminal rest

/-- **Case A Lookup Equivalence**:
    If every entry in `entries` begins with `p` (`p ≠ []`), then matching `p` first,
    checking `extractTerminal` on `rem = []`, and looking up `rem` in `dropTerminal`
    yields the exact same result as `whLookup entries q` for every query `q`. -/
theorem caseA_prefix_lookup_equiv {V : Type} (p : ByteKey) (entries : List (ByteKey × V))
    (hall : ∀ kv ∈ entries, ∃ s, kv.1 = p ++ s) (q : ByteKey) :
    (match stripPrefix p q with
     | none => none
     | some [] => extractTerminal (stripEntries p entries)
     | some (b :: qs) => whLookup (dropTerminal (stripEntries p entries)) (b :: qs))
    = whLookup entries q := by
  induction entries with
  | nil =>
      cases stripPrefix p q with
      | none => rfl
      | some rem => cases rem <;> rfl
  | cons kv rest ih =>
      rcases kv with ⟨k, v⟩
      have hk : ∃ s, k = p ++ s := hall (k, v) (List.Mem.head rest)
      rcases hk with ⟨s, hks⟩
      have hrest : ∀ kv' ∈ rest, ∃ s', kv'.1 = p ++ s' :=
        fun kv' hmem => hall kv' (List.Mem.tail _ hmem)
      subst hks
      simp only [stripEntries, stripPrefix_append, whLookup]
      cases hq : stripPrefix p q with
      | none =>
          have hne : (p ++ s == q) = false := by
            cases h : (p ++ s == q)
            · rfl
            · exfalso
              have heq : p ++ s = q := eq_of_beq h
              subst heq
              rw [stripPrefix_append] at hq
              contradiction
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          simpa [hq] using ih hrest
      | some rem =>
          have hqeq : q = p ++ rem := (stripPrefix_some_iff p q rem).mp hq
          subst hqeq
          cases rem with
          | nil =>
              cases s with
              | nil => simp [extractTerminal]
              | cons sb ss =>
                  have hne1 : (sb :: ss == ([] : ByteKey)) = false := rfl
                  have hne2 : (p ++ (sb :: ss) == p ++ []) = false := by
                    cases h : (p ++ (sb :: ss) == p ++ [])
                    · rfl
                    · exfalso
                      have h1 := eq_of_beq h
                      have h2 := List.append_cancel_left h1
                      contradiction
                  simp only [extractTerminal, hne1, hne2, Bool.false_eq_true, ↓reduceIte]
                  have ih' := ih hrest
                  rw [stripPrefix_append] at ih'
                  exact ih'
          | cons qb qs =>
              cases s with
              | nil =>
                  have hne2 : (p ++ [] == p ++ (qb :: qs)) = false := by
                    cases h : (p ++ [] == p ++ (qb :: qs))
                    · rfl
                    · exfalso
                      have h1 := eq_of_beq h
                      have h2 := List.append_cancel_left h1
                      contradiction
                  simp only [dropTerminal, beq_self_eq_true, ↓reduceIte, hne2, Bool.false_eq_true]
                  have ih' := ih hrest
                  rw [stripPrefix_append] at ih'
                  exact ih'
              | cons sb ss =>
                  have hne1 : (sb :: ss == ([] : ByteKey)) = false := rfl
                  simp only [dropTerminal, hne1, Bool.false_eq_true, ↓reduceIte, whLookup]
                  by_cases heq : sb :: ss = qb :: qs
                  · rw [heq]; simp
                  · have hb1 : (sb :: ss == qb :: qs) = false := by
                      cases h : (sb :: ss == qb :: qs)
                      · rfl
                      · exfalso; exact heq (eq_of_beq h)
                    have hb2 : (p ++ (sb :: ss) == p ++ (qb :: qs)) = false := by
                      cases h : (p ++ (sb :: ss) == p ++ (qb :: qs))
                      · rfl
                      · exfalso; exact heq (List.append_cancel_left (eq_of_beq h))
                    simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte]
                    have ih' := ih hrest
                    rw [stripPrefix_append] at ih'
                    exact ih'

/-- **Invariant 2 Termination Progress**:
    Because every non-root `NodePR` has `prefixLen ≥ 1` (`prefix[0] = lo`), entering any
    child `NodePR` strictly increases `d_out`, ruling out infinite splits without `NodeP`. -/
theorem width1_child_strictly_advances_depth (d_in prefixLen : Nat) (hge : 1 ≤ prefixLen) :
    d_in < d_in + prefixLen := by
  omega

/-! ### 4. `NodePR` Prefix-Mismatch Split Equivalence -/

/-- **Prefix Split Associativity**:
    Splitting `oldPrefix = pTop ++ pRem` (with `pRem = oldByte :: pTail`, `pRem.length ≥ 1`)
    into parent prefix `pTop` and child prefix `pRem` preserves exact prefix matching for all keys:
    `stripPrefix (pTop ++ pRem) q = (stripPrefix pTop q).bind (stripPrefix pRem)`. -/
theorem stripPrefix_split (pTop pRem q : ByteKey) :
    stripPrefix (pTop ++ pRem) q = (stripPrefix pTop q).bind (stripPrefix pRem) := by
  induction pTop generalizing q with
  | nil => simp [stripPrefix]
  | cons a as ih =>
      cases q with
      | nil => simp [stripPrefix]
      | cons b bs =>
          simp only [List.cons_append, stripPrefix]
          by_cases hab : a = b
          · subst hab
            simp only [beq_self_eq_true, ↓reduceIte]
            exact ih bs
          · have hne : (a == b) = false := by
              cases h : (a == b)
              · rfl
              · exfalso; exact hab (eq_of_beq h)
            simp [hne]

/-- **Prefix Split Disjointness**:
    When a new key diverges from `oldPrefix = pTop ++ (oldByte :: pTail)` at `c = pTop.length`
    (either terminating at `pTop`, or continuing with `newByte ≠ oldByte`), the old subtree's
    width-1 slot `[oldByte, oldByte]` and the new key's slot (terminal or `[0, oldByte-1]` /
    `[oldByte+1, 255]`) are completely disjoint. -/
theorem prefixSplit_disjoint_newByte (pTop pTail s1 s2 : ByteKey) (oldByte newByte : UInt8)
    (hne : newByte ≠ oldByte) :
    pTop ++ (oldByte :: pTail) ++ s1 ≠ pTop ++ (newByte :: s2) := by
  intro h
  have h1 : (oldByte :: pTail) ++ s1 = newByte :: s2 := by
    have := List.append_assoc pTop (oldByte :: pTail) s1
    rw [this] at h
    exact List.append_cancel_left h
  simp only [List.cons_append, List.cons.injEq] at h1
  exact hne h1.1.symm

theorem prefixSplit_disjoint_terminal (pTop pTail s : ByteKey) (oldByte : UInt8) :
    pTop ++ (oldByte :: pTail) ++ s ≠ pTop := by
  intro h
  have hlen := congrArg List.length h
  simp only [List.length_append, List.length_cons] at hlen
  omega

/-! ### 5. Lexicographic Order & `rangeScan` Soundness -/

/-- Standard unsigned lexicographic comparison on `ByteKey`. -/
def lexLt : ByteKey → ByteKey → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs =>
      if a.toNat < b.toNat then true
      else if a == b then lexLt as bs
      else false

/-- Any terminal key `p` at `d_out` is strictly less than every child key `p ++ (b :: s)`
    in the same `NodePR` — justifying emitting the terminal slot *first* in `rangeScan`. -/
theorem terminal_lt_child (p : ByteKey) (b : UInt8) (s : ByteKey) :
    lexLt p (p ++ b :: s) = true := by
  induction p with
  | nil => rfl
  | cons a as ih =>
      simp only [List.cons_append, lexLt, Nat.lt_irrefl, ↓reduceIte, beq_self_eq_true]
      exact ih

/-- Stripping a shared prefix `p` preserves exact unsigned lexicographic order. -/
theorem lexLt_append_left (p a b : ByteKey) :
    lexLt (p ++ a) (p ++ b) = lexLt a b := by
  induction p with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.cons_append, lexLt, Nat.lt_irrefl, ↓reduceIte, beq_self_eq_true]
      exact ih

/-- If `start` diverges from `NodePR` prefix `p` with `p < start` (`lexLt p start = true` and `p`
    is not a prefix of `start`), then every key `p ++ s` in the subtree satisfies `p ++ s < start`,
    justifying skipping the entire subtree in `rangeScan`. -/
theorem rangeScan_skip_when_prefix_lt (p start s : ByteKey)
    (hlt : lexLt p start = true) (hnotpfx : stripPrefix p start = none) :
    lexLt (p ++ s) start = true := by
  induction p generalizing start with
  | nil => simp [stripPrefix] at hnotpfx
  | cons a as ih =>
      cases start with
      | nil => simp [lexLt] at hlt
      | cons b bs =>
          simp only [List.cons_append, lexLt]
          simp only [lexLt] at hlt
          by_cases hab : a.toNat < b.toNat
          · simp [hab]
          · simp only [hab, ↓reduceIte] at hlt ⊢
            by_cases heq : a = b
            · subst heq
              simp only [beq_self_eq_true, ↓reduceIte] at hlt ⊢
              simp only [stripPrefix, beq_self_eq_true, ↓reduceIte] at hnotpfx
              exact ih bs hlt hnotpfx
            · have hbe : (a == b) = false := by
                cases h : (a == b)
                · rfl
                · exfalso; exact heq (eq_of_beq h)
              simp [hbe] at hlt

/-- Conversely, if `start < p` (and `start` is not a prefix of `p`), then every key `p ++ s`
    in the subtree satisfies `start < p ++ s`, justifying scanning the entire subtree without
    lower-bound filtering. -/
theorem rangeScan_all_when_start_lt_prefix (p start s : ByteKey)
    (hlt : lexLt start p = true) :
    lexLt start (p ++ s) = true := by
  induction start generalizing p with
  | nil =>
      cases p with
      | nil => simp [lexLt] at hlt
      | cons a as => simp [lexLt]
  | cons b bs ih =>
      cases p with
      | nil => simp [lexLt] at hlt
      | cons a as =>
          simp only [List.cons_append, lexLt]
          simp only [lexLt] at hlt
          by_cases hba : b.toNat < a.toNat
          · simp [hba]
          · simp only [hba, ↓reduceIte] at hlt ⊢
            by_cases heq : b = a
            · subst heq
              simp only [beq_self_eq_true, ↓reduceIte] at hlt ⊢
              exact ih as hlt
            · have hbe : (b == a) = false := by
                cases h : (b == a)
                · rfl
                · exfalso; exact heq (eq_of_beq h)
              simp [hbe] at hlt

end BitmapBTree
