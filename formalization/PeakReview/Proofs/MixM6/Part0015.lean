module

public import PeakReview.Proofs.MixM6.Part0014

/-! Mixed root 6, leaves 264196 through 267113 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M6

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_rrrrllrl : start.r.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1b39c68e669b8dc367035ac6b671cc0da6b6686dac0e71b1b38e61b3639b0dc6e0d9b1b361b636c07334e6639b19b31b36336c606cd639c6c6ce398373339980d9c731cd8e70dc6e06cd8d9c366c7361b3639c06b371b1b383669ce36371b01b34d9b1cc366731cd8e70dc6c0db3346ad9c6cc06cd8d9b0d9b1b360d9b1b361b36366c0d9b1b361b36366c1b36366c366c6cd80d9b1b361b3631b363366c61b36366c366c6cd8366c66cd8c0e6c6d86e361b36366c36c6d81b36366c366c6cd8366c6cd86cd8d9b01b63398d9b19b8c366c673631b363366c600
  decide +kernel

theorem part_rrrrllrrl : start.r.r.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b36366c39b1cd873639b039b1cd873639b06cdb0d9b0d9b1b360366c6ce1cd8e6c371b81cd8e70dc6e0d9b1b361b36366c0371b1b8d873636c366c6d81b3639b0d9b1cd8366c6cd86cd8d9b01cce6371b1b360dc6c6e361b3639b0d9b1cd80366d86cd86cd8d9b06cd8d9b0d9b0d9b1b3606cd8d9b0d9b0d9b1b360d9b1b361b361b36366c06cd8d9b0d9b1b360d9b1b361b36366c0d9b1b361b36366c1b36366c366c6cd806cd8d9b0d9b1b360d9b1b361b36366c0d9b1b361b36366c1b36366c366c6cd80d9b1cd873639b06cd8d9b0d9b1b3606cd8d9b0d9b1b360d9b1b361b36366c00
  decide +kernel

theorem part_rrrrllrrr : start.r.r.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1b3639c730e71cc6cd8d9b0366738d8738d8d9b1b36035a6cd873398d9b1b381ad6359ce360366c6cd873636c36c6e073639b0e6c7360db1b361b361b36366c06e3639c36c6e1b3839b1b361ce3706cd8d9b0d9b1cd806ce398db1c73839b1b87363706cd8d9b0d9b1b603669ccd86e363670db1b61b8e00
  decide +kernel

theorem part_rrrrllrr : start.r.r.r.r.l.l.r.r.ok :=
  Work.join start.r.r.r.r.l.l.r.r (by decide +kernel) part_rrrrllrrl part_rrrrllrrr

theorem part_rrrrllr : start.r.r.r.r.l.l.r.ok :=
  Work.join start.r.r.r.r.l.l.r (by decide +kernel) part_rrrrllrl part_rrrrllrr

theorem part_rrrrll : start.r.r.r.r.l.l.ok :=
  Work.join start.r.r.r.r.l.l (by decide +kernel) part_rrrrlll part_rrrrllr

theorem part_rrrrlr : start.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6d8ce4db1b366c1b4dac1b4d6b439b40db1b5b06c6b5a386cd8e71cc399cc6cd8d9b0366cd86b4d9c6cc0d69cce61ccd98dc6c6d8d81b5a359cce600db471c9b359b34368d6a60d9b5a1c6d68c6b4dc6723666ce1cd8dc366c6e03572d0dc66c6cd8d8d86d41ae50
  decide +kernel

theorem part_rrrrl : start.r.r.r.r.l.ok :=
  Work.join start.r.r.r.r.l (by decide +kernel) part_rrrrll part_rrrrlr

theorem part_rrrrr : start.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1ae58e5a6e370dc703658e593999d2c6b6366cd839ad60e6b586e0d9ac738d8e71cc1ad3666cd06d359b343ad01b5a334dacd4668768cd3ad19a30
  decide +kernel

theorem part_rrrr : start.r.r.r.r.ok :=
  Work.join start.r.r.r.r (by decide +kernel) part_rrrrl part_rrrrr

theorem part_rrr : start.r.r.r.ok :=
  Work.join start.r.r.r (by decide +kernel) part_rrrl part_rrrr

theorem part_rr : start.r.r.ok :=
  Work.join start.r.r (by decide +kernel) part_rrl part_rrr

theorem part_r : start.r.ok :=
  Work.join start.r (by decide +kernel) part_rl part_rr

theorem part_top : start.ok :=
  Work.join start (by decide +kernel) part_l part_r

theorem checked : verifyTree (mixNode 6) 120 (mixRoot 6) = true :=
  from_source 6 part_top (by decide)
