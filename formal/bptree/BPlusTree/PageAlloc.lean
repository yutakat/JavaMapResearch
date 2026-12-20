/-
  BPlusTree.PageAlloc
  -------------------
  Abstract formal model of on-disk page allocation and free-list page reuse
  (Page 0 = Meta page, pages `1 .. totalPages - 1` partitioned into live tree pages
  and free-list pages). Proves page conservation across `allocPage` and `freePage`:
    `live.length + free.length + 1 = totalPages`
  and disjointness (`live ∩ free = ∅`, `0 ∉ live`, `0 ∉ free`).
-/

namespace BPlusTree

structure PagePool where
  totalPages : Nat
  live : List Nat
  free : List Nat

def PagePoolWF (p : PagePool) : Prop :=
  1 ≤ p.totalPages ∧
  p.live.Nodup ∧
  p.free.Nodup ∧
  (∀ pid ∈ p.live, 1 ≤ pid ∧ pid < p.totalPages) ∧
  (∀ pid ∈ p.free, 1 ≤ pid ∧ pid < p.totalPages) ∧
  (∀ pid, pid ∈ p.live → pid ∉ p.free) ∧
  p.live.length + p.free.length + 1 = p.totalPages

/-- Initial empty store containing only the Meta page (page 0). -/
def PagePool.empty : PagePool :=
  { totalPages := 1, live := [], free := [] }

theorem PagePool.empty_wf : PagePoolWF PagePool.empty := by
  refine ⟨by simp [PagePool.empty], List.nodup_nil, List.nodup_nil, ?_, ?_, ?_, by simp [PagePool.empty]⟩
  · intro _ h; cases h
  · intro _ h; cases h
  · intro _ h; cases h

/-- Allocate a page: reuse head of free list if non-empty, otherwise extend the file by 1 page. -/
def PagePool.alloc (p : PagePool) : Nat × PagePool :=
  match p.free with
  | pid :: rest => (pid, { totalPages := p.totalPages, live := pid :: p.live, free := rest })
  | [] => (p.totalPages, { totalPages := p.totalPages + 1, live := p.totalPages :: p.live, free := [] })

/-- Free a currently live page `pid` onto the head of the free list. -/
def PagePool.freePage (p : PagePool) (pid : Nat) : PagePool :=
  { totalPages := p.totalPages, live := p.live.erase pid, free := pid :: p.free }

theorem PagePool.alloc_wf {p : PagePool} (hwf : PagePoolWF p) :
    let res := p.alloc
    PagePoolWF res.2 ∧ res.1 ∈ res.2.live ∧ 1 ≤ res.1 := by
  rcases hwf with ⟨htot, hliveNd, hfreeNd, hliveBnd, hfreeBnd, hdisj, hcount⟩
  cases hfr : p.free with
  | nil =>
    have hnotLive : p.totalPages ∉ p.live := by
      intro hmem
      have := (hliveBnd p.totalPages hmem).2
      omega
    simp only [PagePool.alloc, hfr, PagePoolWF]
    refine ⟨⟨by omega, List.nodup_cons.mpr ⟨hnotLive, hliveNd⟩, List.nodup_nil, ?_, ?_, ?_, ?_⟩,
            List.mem_cons_self .., by omega⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hmem
      · omega
      · have := hliveBnd x hmem; omega
    · intro _ h; cases h
    · intro _ _ h; cases h
    · rw [hfr] at hcount
      simp only [List.length_cons, List.length_nil] at hcount ⊢
      omega
  | cons pid rest =>
    rw [hfr] at hfreeNd hfreeBnd hdisj hcount
    rcases List.nodup_cons.mp hfreeNd with ⟨hpidNotRest, hrestNd⟩
    have hpidBnd : 1 ≤ pid ∧ pid < p.totalPages := hfreeBnd pid (List.mem_cons_self ..)
    have hpidNotLive : pid ∉ p.live := fun h => hdisj pid h (List.mem_cons_self ..)
    simp only [PagePool.alloc, hfr, PagePoolWF]
    refine ⟨⟨htot, List.nodup_cons.mpr ⟨hpidNotLive, hliveNd⟩, hrestNd, ?_, ?_, ?_, ?_⟩,
            List.mem_cons_self .., hpidBnd.1⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact hpidBnd
      · exact hliveBnd x hmem
    · intro x hx
      exact hfreeBnd x (List.mem_cons_of_mem _ hx)
    · intro x hx hxin
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact hpidNotRest hxin
      · exact hdisj x hmem (List.mem_cons_of_mem _ hxin)
    · simp only [List.length_cons] at hcount ⊢
      omega

theorem PagePool.freePage_wf {p : PagePool} {pid : Nat}
    (hwf : PagePoolWF p) (hmem : pid ∈ p.live) :
    PagePoolWF (p.freePage pid) := by
  rcases hwf with ⟨htot, hliveNd, hfreeNd, hliveBnd, hfreeBnd, hdisj, hcount⟩
  have hpidNotFree : pid ∉ p.free := hdisj pid hmem
  have hlenErase : (p.live.erase pid).length + 1 = p.live.length := by
    have h1 := List.length_erase_of_mem hmem
    have hpos : 1 ≤ p.live.length := List.length_pos_of_mem hmem
    omega
  refine ⟨htot, hliveNd.erase pid, List.nodup_cons.mpr ⟨hpidNotFree, hfreeNd⟩, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact hliveBnd x (List.mem_of_mem_erase hx)
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hrest
    · exact hliveBnd x hmem
    · exact hfreeBnd x hrest
  · intro x hx hxin
    rcases List.mem_cons.mp hxin with rfl | hrest
    · exact (List.Nodup.not_mem_erase hliveNd) hx
    · exact hdisj x (List.mem_of_mem_erase hx) hrest
  · simp only [PagePool.freePage, List.length_cons]
    omega

/-- **Free-List Reuse Bound**: Allocating when `free` is non-empty never increases `totalPages`. -/
theorem PagePool.alloc_reuses_free {p : PagePool} {pid : Nat} {rest : List Nat}
    (hfr : p.free = pid :: rest) :
    p.alloc.1 = pid ∧ p.alloc.2.totalPages = p.totalPages := by
  simp [PagePool.alloc, hfr]

end BPlusTree
