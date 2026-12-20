import ArtOlc.VersionLock

/-!
# Optimistic Lock Coupling (OLC) Depth-Consistency & Deadlock-Freedom

Models the ART-OLC parent-child hand-over-hand optimistic validation protocol
(Leis, Scheibner, Kemper, Neumann, DaMoN 2016) and proves why:
1. Validating `parent` AFTER acquiring `cur`'s version (`readLock(cur)` -> `check(parent, pv)`)
   prevents the stale-depth prefix-split race.
2. Once a node transitions to `OBSOLETE`, no reader can pass validation on it.
3. Strict top-down locking (`depth parent < depth child`) prevents all lock-order cycles.
-/

namespace ArtOlc

/-- Snapshot state of a single node at a discrete logical timestamp. -/
structure NodeSnap where
  vl : Nat
  depth : Nat
  deriving DecidableEq, Repr

/-- A valid writer trace on a node: `vl` is monotonically non-decreasing over time,
    `OBSOLETE` is irreversible, and `depth` can only change during a write that
    strictly bumps `vl` from a clean version before the write to a strictly larger
    version at/after the write. -/
structure MonotoneTrace (f : Nat → NodeSnap) : Prop where
  vl_mono : ∀ t₁ t₂, t₁ ≤ t₂ → (f t₁).vl ≤ (f t₂).vl
  obsolete_sticky : ∀ t₁ t₂, t₁ ≤ t₂ →
    isObsolete (f t₁).vl = true → isObsolete (f t₂).vl = true
  depth_change_bumps_vl : ∀ t₁ t₂, t₁ ≤ t₂ →
    (f t₁).depth ≠ (f t₂).depth → (f t₁).vl < (f t₂).vl

/-- A prefix-split or structural mutation that alters `cur`'s depth/prefix holds
    BOTH `parent` and `cur` write-locked together: thus any change to `cur.depth`
    at timestamp `t_mut` implies `parent`'s `vl` has ALREADY been bumped (locked or
    unlocked) at or before `t_mut` relative to any earlier clean timestamp `t_p`. -/
structure CoupledMutation (parent cur : Nat → NodeSnap) : Prop where
  parent_trace : MonotoneTrace parent
  cur_trace : MonotoneTrace cur
  /-- Whenever `cur`'s depth changes between `t₁` and `t₂`, there exists a mutation
      instant where `parent`'s version was strictly bumped from `t₁`'s clean state. -/
  depth_change_bumps_parent : ∀ t₁ t₂, t₁ ≤ t₂ →
    isClean (parent t₁).vl →
    (cur t₁).depth ≠ (cur t₂).depth →
    (parent t₁).vl < (parent t₂).vl

/-- **Main OLC Lock-Coupling Theorem (No Stale Depth!)**:
    Suppose a reader executes the exact ART-OLC lock-coupling sequence:
    1. At `t_p`: reads clean `pv = (parent t_p).vl` and reads `cur` as child of `parent`
       (so at `t_p`, `cur`'s true depth is `d_expected = (cur t_p).depth`).
    2. At `t_c ≥ t_p`: reads clean `cv = (cur t_c).vl` (`readLockOrRestart(cur)`).
    3. At `t_check ≥ t_c`: validates `(parent t_check).vl = pv` (`checkOrRestart(parent, pv)`).
    4. At `t_end ≥ t_check`: validates `(cur t_end).vl = cv` (`checkOrRestart(cur, cv)`).

    Then:
    - `(cur t_c).depth = (cur t_p).depth` (the reader NEVER enters `cur` with a stale depth!), AND
    - `(cur t_end).depth = (cur t_p).depth` (throughout the entire read of `cur`, its depth
      and prefix remained identical to `t_p`!). -/
theorem lockCoupling_depth_consistent
    {parent cur : Nat → NodeSnap}
    (hCouple : CoupledMutation parent cur)
    {t_p t_c t_check t_end : Nat}
    (h1 : t_p ≤ t_c) (h2 : t_c ≤ t_check) (h3 : t_check ≤ t_end)
    (hCleanP : isClean (parent t_p).vl)
    (hCheckP : (parent t_check).vl = (parent t_p).vl)
    (hCheckC : (cur t_end).vl = (cur t_c).vl) :
    (cur t_c).depth = (cur t_p).depth ∧ (cur t_end).depth = (cur t_p).depth := by
  have hPc : (cur t_c).depth = (cur t_p).depth :=
    Decidable.byContradiction fun hne => by
      have hlt_c : (parent t_p).vl < (parent t_c).vl :=
        hCouple.depth_change_bumps_parent t_p t_c h1 hCleanP (Ne.symm hne)
      have hmono : (parent t_c).vl ≤ (parent t_check).vl :=
        hCouple.parent_trace.vl_mono t_c t_check h2
      omega
  have hCe : (cur t_end).depth = (cur t_c).depth :=
    Decidable.byContradiction fun hne => by
      have hlt_e : (cur t_c).vl < (cur t_end).vl :=
        hCouple.cur_trace.depth_change_bumps_vl t_c t_end (Nat.le_trans h2 h3) (Ne.symm hne)
      omega
  exact ⟨hPc, hCe.trans hPc⟩

/-- **OBSOLETE Node Safety**: Once a node becomes `OBSOLETE` at `t_obs`, no reader
    at any `t ≥ t_obs` can observe a clean lock word on that node. -/
theorem obsolete_blocks_all_future_reads
    {node : Nat → NodeSnap}
    (hTrace : MonotoneTrace node)
    {t_obs t : Nat} (hle : t_obs ≤ t)
    (hObs : isObsolete (node t_obs).vl = true) :
    isLockedOrObsolete (node t).vl = true := by
  have hObsT : isObsolete (node t).vl = true := hTrace.obsolete_sticky t_obs t hle hObs
  simp [isObsolete] at hObsT
  simp [isLockedOrObsolete]
  omega

/-- **Deadlock Freedom via Strict Top-Down Depth Order**:
    Any lock acquisition chain `parent -> child` strictly increases node depth (`Nat`).
    Therefore, no cyclic wait chain `n_0 -> n_1 -> ... -> n_k = n_0` (`k ≥ 1`) can exist! -/
theorem topDown_no_cycle (depths : List Nat)
    (hNonEmpty : depths.length ≥ 2)
    (hStrict : ∀ i (hi : i + 1 < depths.length),
      depths[i]'(Nat.lt_trans (Nat.lt_succ_self i) hi) < depths[i + 1]'hi) :
    depths[0]'(by omega) < depths[depths.length - 1]'(by omega) := by
  suffices ∀ m (hm : m < depths.length), 0 < m → depths[0]'(by omega) < depths[m]'hm by
    exact this (depths.length - 1) (by omega) (by omega)
  intro m hm hpos
  induction m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => exact hStrict 0 hm
    | succ j =>
      have hk_lt : j + 1 < depths.length := by omega
      have h1 : depths[0]'(by omega) < depths[j + 1]'hk_lt := ih hk_lt (by omega)
      have h2 : depths[j + 1]'hk_lt < depths[j + 2]'hm := hStrict (j + 1) hm
      exact Nat.lt_trans h1 h2

end ArtOlc
