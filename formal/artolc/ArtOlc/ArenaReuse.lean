import ArtOlc.VersionLock

/-!
# Arena-Packed OLC Slot Reuse & Monotonic Generation Safety

Formalizes slot reclamation and reallocation in `ArenaConcurrentArtOlcMap`
where freed slab slots (`Node1/4/16/48/256` and `Leaf`) are recycled without
resetting their 32-bit `versionLock`:

  clean (4v) --writeLock--> locked (4v+1)
             --writeUnlockObsolete--> obsolete (4v+6)
             --beginRealloc--> locked+obsolete (4v+7)
             --finishRealloc--> clean (4(v+2))

We prove that every recycled slot transitions strictly through `OBSOLETE` and
`LOCKED|OBSOLETE` before becoming clean at `version + 2`, so:
1. No reader holding an earlier clean version `4v` can ever pass `checkOrRestart`
   on a retired or reallocated slot.
2. During initialization (`beginRealloc`), both `LOCKED` and `OBSOLETE` are set,
   blocking all optimistic readers until `finishRealloc` releases the initialized slot.
-/

namespace ArtOlc

/-- Transition a retired `OBSOLETE` slot (`4v + 6`) into `LOCKED | OBSOLETE` (`4v + 7`)
    while the allocator re-initializes the slab slot's fields. -/
def beginRealloc (obsW : Nat) : Nat := obsW + 1

/-- Publish a re-initialized slab slot as clean (`4(v + 2) = obsW + 2`). -/
def finishRealloc (reallocLockedW : Nat) : Nat := reallocLockedW + 1

theorem beginRealloc_blocks_readers {w : Nat} (hClean : isClean w) :
    let obs := writeUnlockObsolete (writeLock w)
    let init := beginRealloc obs
    isLocked init = true ∧ isObsolete init = true ∧ isLockedOrObsolete init = true ∧ init > w := by
  simp [isClean] at hClean
  simp [writeLock, writeUnlockObsolete, beginRealloc, isLocked, isObsolete, isLockedOrObsolete]
  omega

theorem finishRealloc_clean_and_strict {w : Nat} (hClean : isClean w) :
    let obs := writeUnlockObsolete (writeLock w)
    let reused := finishRealloc (beginRealloc obs)
    isClean reused ∧
    versionOf reused = versionOf w + 2 ∧
    reused > obs ∧
    reused > w := by
  simp [isClean] at hClean
  simp [writeLock, writeUnlockObsolete, beginRealloc, finishRealloc, isClean, versionOf]
  omega

/-- Any reader holding `w` before retirement fails `checkOrRestart` after slot reuse. -/
theorem reallocated_slot_invalidates_stale_reader {w : Nat} (hClean : isClean w) :
    let reused := finishRealloc (beginRealloc (writeUnlockObsolete (writeLock w)))
    (reused == w) = false := by
  have ⟨_, _, _, hgt⟩ := finishRealloc_clean_and_strict hClean
  exact checkOrRestart_detects_any_write hgt

end ArtOlc
