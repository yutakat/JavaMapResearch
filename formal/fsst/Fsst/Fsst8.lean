/-!
# Fsst.Fsst8

Formal model of 1-byte FSST / OptFSST encoding (Boncz et al., VLDB 2020):
- Codes `0..254` index up to `255` non-empty symbols (`len ∈ 1..8`).
- Code `255` (`ESCAPE = 0xFF`) is followed by 1 literal raw byte.
- Proves exact lossless round-trip `decode8 (encodeTokens8 tokens) = some (flatten8 dict tokens)`
  for ANY valid tokenization (both greedy FSST and DP-optimal OptFSST).
-/

namespace Fsst

abbrev Byte := Fin 256

def ESCAPE : Byte := ⟨255, by omega⟩

/-- One emitted step in an FSST8 parse: either a dictionary code `< 255` or an escaped literal byte. -/
inductive Token8 where
  | sym (code : Fin 255)
  | esc (b : Byte)
  deriving DecidableEq, Repr

/-- Symbol table mapping each code `0..254` to its non-empty byte sequence. -/
abbrev Dict8 := Fin 255 → List Byte

def tokenBytes8 (dict : Dict8) : Token8 → List Byte
  | .sym c => dict c
  | .esc b => [b]

def flatten8 (dict : Dict8) : List Token8 → List Byte
  | [] => []
  | t :: ts => tokenBytes8 dict t ++ flatten8 dict ts

/-- Encode a single FSST8 token to 1 byte (`sym`) or 2 bytes (`ESCAPE :: b`). -/
def encodeToken8 : Token8 → List Byte
  | .sym c => [⟨c.val, by omega⟩]
  | .esc b => [ESCAPE, b]

def encodeTokens8 : List Token8 → List Byte
  | [] => []
  | t :: ts => encodeToken8 t ++ encodeTokens8 ts

/-- Decode an FSST8 byte stream back to the original byte string. -/
def decode8 (dict : Dict8) : List Byte → Option (List Byte)
  | [] => some []
  | b :: rest =>
      if h : b.val < 255 then
        match decode8 dict rest with
        | some tail => some (dict ⟨b.val, h⟩ ++ tail)
        | none => none
      else
        match rest with
        | [] => none
        | lit :: rest2 =>
            match decode8 dict rest2 with
            | some tail => some (lit :: tail)
            | none => none

/-- Exact lossless round-trip for 1-byte FSST / OptFSST over ANY tokenization. -/
theorem decode8_encodeTokens8 (dict : Dict8) (ts : List Token8) :
    decode8 dict (encodeTokens8 ts) = some (flatten8 dict ts) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    cases t with
    | sym c =>
      have hc : c.val < 255 := c.isLt
      simp only [encodeTokens8, encodeToken8, List.cons_append, List.nil_append, flatten8, tokenBytes8]
      rw [decode8.eq_def]
      simp only [hc, ↓reduceDIte, ih]
    | esc b =>
      simp only [encodeTokens8, encodeToken8, List.cons_append, List.nil_append, flatten8, tokenBytes8]
      rw [decode8.eq_def]
      simp only [ESCAPE, Nat.lt_irrefl, ↓reduceDIte, ih]

/-- Encoded byte length of a token list: 1 byte per symbol, 2 bytes per escape. -/
def cost8 : List Token8 → Nat
  | [] => 0
  | .sym _ :: ts => 1 + cost8 ts
  | .esc _ :: ts => 2 + cost8 ts

theorem encodeTokens8_length (ts : List Token8) :
    (encodeTokens8 ts).length = cost8 ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    cases t <;> simp [encodeTokens8, encodeToken8, cost8, ih] <;> omega

end Fsst
