/-!
# Fsst.Fsst12

Formal model of 12-bit FSST12 / OptFSST12 encoding:
- Codes `0..255` are all 256 literal single-byte symbols (ZERO escapes needed!).
- Codes `256..4095` index up to `3,840` multi-byte symbols (`len ∈ 2..8`).
- Pairs of 12-bit codes `(c0, c1)` pack into 3 bytes:
    `b0 = c0 % 256`
    `b1 = (c0 / 256) + (c1 % 16) * 16`
    `b2 = c1 / 16`
- A trailing single 12-bit code `c0` packs into 2 bytes:
    `b0 = c0 % 256`
    `b1 = c0 / 256`
- Proves bit-exact packing/unpacking, exact length formula `(packed.length * 2) / 3 = codes.length`,
  and exact lossless round-trip for ANY valid FSST12 / OptFSST12 tokenization.
-/

namespace Fsst

abbrev Code12 := Fin 4096
abbrev Dict12 := Code12 → List (Fin 256)

def packPair (c0 c1 : Code12) : Fin 256 × Fin 256 × Fin 256 :=
  ( ⟨c0.val % 256, by omega⟩,
    ⟨(c0.val / 256) + (c1.val % 16) * 16, by omega⟩,
    ⟨c1.val / 16, by omega⟩ )

def unpackPair (b0 b1 b2 : Fin 256) : Code12 × Code12 :=
  ( ⟨b0.val + (b1.val % 16) * 256, by omega⟩,
    ⟨(b1.val / 16) + b2.val * 16, by omega⟩ )

theorem unpackPair_packPair (c0 c1 : Code12) :
    let (b0, b1, b2) := packPair c0 c1
    unpackPair b0 b1 b2 = (c0, c1) := by
  simp only [packPair, unpackPair]
  have hc0 : c0.val < 4096 := c0.isLt
  have hc1 : c1.val < 4096 := c1.isLt
  ext <;> simp <;> omega

def packSingle (c0 : Code12) : Fin 256 × Fin 256 :=
  ( ⟨c0.val % 256, by omega⟩,
    ⟨c0.val / 256, by omega⟩ )

def unpackSingle (b0 b1 : Fin 256) : Option Code12 :=
  if h : b0.val + (b1.val % 16) * 256 < 4096 then
    some ⟨b0.val + (b1.val % 16) * 256, h⟩
  else none

theorem unpackSingle_packSingle (c0 : Code12) :
    let (b0, b1) := packSingle c0
    unpackSingle b0 b1 = some c0 := by
  have hc0 : c0.val < 4096 := c0.isLt
  have hlt : c0.val % 256 + (c0.val / 256 % 16) * 256 < 4096 := by omega
  simp only [packSingle, unpackSingle, hlt, ↓reduceDIte]
  congr 1
  ext
  simp
  omega

/-- Pack a list of 12-bit codes into compact bytes (3 bytes per pair, 2 bytes for odd tail). -/
def packCodes12 : List Code12 → List (Fin 256)
  | [] => []
  | [c0] =>
      let (b0, b1) := packSingle c0
      [b0, b1]
  | c0 :: c1 :: rest =>
      let (b0, b1, b2) := packPair c0 c1
      b0 :: b1 :: b2 :: packCodes12 rest

/-- Unpack bytes back into 12-bit codes. -/
def unpackCodes12 : List (Fin 256) → Option (List Code12)
  | [] => some []
  | [_] => none
  | [b0, b1] =>
      match unpackSingle b0 b1 with
      | some c0 => some [c0]
      | none => none
  | b0 :: b1 :: b2 :: rest =>
      let (c0, c1) := unpackPair b0 b1 b2
      match unpackCodes12 rest with
      | some tail => some (c0 :: c1 :: tail)
      | none => none

/-- Exact round-trip: `unpackCodes12 (packCodes12 cs) = some cs`. -/
theorem unpackCodes12_packCodes12 (cs : List Code12) :
    unpackCodes12 (packCodes12 cs) = some cs := by
  match cs with
  | [] => rfl
  | [c0] =>
    simp only [packCodes12, unpackCodes12]
    have h := unpackSingle_packSingle c0
    simp only [packSingle] at h ⊢
    rw [h]
  | c0 :: c1 :: rest =>
    simp only [packCodes12, unpackCodes12]
    have hp := unpackPair_packPair c0 c1
    simp only [packPair] at hp ⊢
    rw [hp]
    rw [unpackCodes12_packCodes12 rest]

/-- Exact packed byte length formula: `3 * (k / 2) + 2 * (k % 2)`. -/
theorem packCodes12_length (cs : List Code12) :
    (packCodes12 cs).length = 3 * (cs.length / 2) + 2 * (cs.length % 2) := by
  match cs with
  | [] => rfl
  | [c0] => simp [packCodes12, packSingle]
  | _ :: _ :: rest =>
    have ih := packCodes12_length rest
    simp only [packCodes12, List.length_cons] at ih ⊢
    omega

/-- Zero-header code-count recovery: `(packed.length * 2) / 3 = cs.length`. -/
theorem packedLen_recovers_codeCount (cs : List Code12) :
    ((packCodes12 cs).length * 2) / 3 = cs.length := by
  rw [packCodes12_length]
  omega

def flatten12 (dict : Dict12) : List Code12 → List (Fin 256)
  | [] => []
  | c :: cs => dict c ++ flatten12 dict cs

def decode12 (dict : Dict12) (bytes : List (Fin 256)) : Option (List (Fin 256)) :=
  match unpackCodes12 bytes with
  | some cs => some (flatten12 dict cs)
  | none => none

/-- Exact lossless round-trip for 12-bit FSST12 / OptFSST12 over ANY code list. -/
theorem decode12_packCodes12 (dict : Dict12) (cs : List Code12) :
    decode12 dict (packCodes12 cs) = some (flatten12 dict cs) := by
  unfold decode12
  rw [unpackCodes12_packCodes12]

end Fsst
