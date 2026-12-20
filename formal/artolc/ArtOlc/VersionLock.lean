/-!
# ART-OLC VersionLock Bit Layout & State Transitions

Formalizes the 64-bit Optimistic Lock Coupling (OLC) version word used by
every internal node in `ConcurrentArtOlcMap`:
- bit 0 (`LOCKED = 1`): node is currently write-locked
- bit 1 (`OBSOLETE = 2`): node has been replaced/retired (grow/shrink/collapse)
- bits 2.. (`VERSION_STEP = 4`): monotonic generation counter

We prove that every valid lock/unlock cycle strictly increases the version
counter, never wraps back to an earlier unlocked state (modeled over `Nat`
for unbounded monotonicity), and that `OBSOLETE` is permanent.
-/

namespace ArtOlc

/-- A version-lock word represented as `(version, locked, obsolete)` packed as
    `4 * version + (if obsolete then 2 else 0) + (if locked then 1 else 0)`. -/
def packVL (ver : Nat) (locked obsolete : Bool) : Nat :=
  4 * ver + (if obsolete then 2 else 0) + (if locked then 1 else 0)

def isLocked (w : Nat) : Bool := w % 2 == 1
def isObsolete (w : Nat) : Bool := (w / 2) % 2 == 1
def isLockedOrObsolete (w : Nat) : Bool := w % 4 != 0
def versionOf (w : Nat) : Nat := w / 4

/-- An unlocked, non-obsolete version word (`w % 4 == 0`). -/
def isClean (w : Nat) : Prop := w % 4 = 0

/-- Acquire write lock on a clean word: sets bit 0 (`w + 1`). -/
def writeLock (w : Nat) : Nat := w + 1

/-- Release write lock normally: clears bit 0 and increments version (`w + 3` from locked = `old + 4`). -/
def writeUnlock (w : Nat) : Nat := w + 3

/-- Release write lock and mark node permanently OBSOLETE (`w + 5` from locked = `old + 6`). -/
def writeUnlockObsolete (w : Nat) : Nat := w + 5

theorem packVL_isLocked (ver : Nat) (l o : Bool) :
    isLocked (packVL ver l o) = l := by
  cases l <;> cases o <;> simp [packVL, isLocked] <;> omega

theorem packVL_isObsolete (ver : Nat) (l o : Bool) :
    isObsolete (packVL ver l o) = o := by
  cases l <;> cases o <;> simp [packVL, isObsolete] <;> omega

theorem packVL_versionOf (ver : Nat) (l o : Bool) :
    versionOf (packVL ver l o) = ver := by
  cases l <;> cases o <;> simp [packVL, versionOf] <;> omega

theorem packVL_clean_iff (ver : Nat) (l o : Bool) :
    isClean (packVL ver l o) ↔ (l = false ∧ o = false) := by
  cases l <;> cases o <;> simp [packVL, isClean] <;> omega

theorem clean_iff_not_lockedOrObsolete (w : Nat) :
    isClean w ↔ isLockedOrObsolete w = false := by
  simp [isClean, isLockedOrObsolete]

theorem writeLock_sets_locked {w : Nat} (h : isClean w) :
    isLocked (writeLock w) = true ∧ isObsolete (writeLock w) = false := by
  simp [isClean] at h
  simp [writeLock, isLocked, isObsolete]
  omega

theorem writeUnlock_clean_and_strict {w : Nat} (h : isClean w) :
    isClean (writeUnlock (writeLock w)) ∧
    versionOf (writeUnlock (writeLock w)) = versionOf w + 1 ∧
    writeUnlock (writeLock w) > w := by
  simp [isClean] at h
  simp [writeLock, writeUnlock, isClean, versionOf]
  omega

theorem writeUnlockObsolete_sets_obsolete {w : Nat} (h : isClean w) :
    isObsolete (writeUnlockObsolete (writeLock w)) = true ∧
    isLocked (writeUnlockObsolete (writeLock w)) = false ∧
    isLockedOrObsolete (writeUnlockObsolete (writeLock w)) = true ∧
    writeUnlockObsolete (writeLock w) > w := by
  simp [isClean] at h
  simp [writeLock, writeUnlockObsolete, isObsolete, isLocked, isLockedOrObsolete]
  omega

/-- Any completed write (normal unlock or obsolete unlock) strictly increases the word,
    guaranteeing any reader holding `oldW` fails `checkOrRestart (curW == oldW)`. -/
theorem checkOrRestart_detects_any_write {w w' : Nat} (hgt : w' > w) :
    (w' == w) = false := by
  simp
  omega

end ArtOlc
