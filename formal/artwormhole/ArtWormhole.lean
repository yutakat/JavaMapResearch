/-
  ArtWormhole
  -----------
  Formal verification of ART-backed Wormhole (`ArtWormholeMap`):
  - Lexicographic order & per-leaf LCP prefix-skipping (`ArtWormhole.LexOrder`)
  - Zero-backtracking path-compressed Anchor ART `floorAnchor` exactness (`ArtWormhole.AnchorArt`)
  - Doubly-linked leaf partition lookup equivalence + split/merge preservation (`ArtWormhole.LeafPartition`)
-/

import ArtWormhole.LexOrder
import ArtWormhole.AnchorArt
import ArtWormhole.LeafPartition
import ArtWormhole.SuffixLeaf
