module

public import PeakReview.Proofs.MixM5.Part0013

/-! Mixed root 5, leaves 304531 through 306740 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M5

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_rlrrllrl : start.r.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1ab364e5a6b46cd2356b336436acd91b50d9a365b26cb46ce3989b2d9365a366c6cd846b358e66c4d69ac6cd8d9c21b2d3968d9a4d969b2d1b363708d666c9acd6399b106b4ae67314cd656cd8a60
  decide +kernel

theorem part_rlrrllrr : start.r.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1ad35a36d0dad1c36b471b3835a6b46d3686b4d68da6d06b4d68d5ad0d66b46d680d69b46b4d1ad935a365c9cb40da6731ccd86b4d68d6d0d9ac6da0d6b1b51b4e06b3639a734734d0399cc5ad4d8da70d61ab2e5a6b446cd2d9c6c68eb4835a6b469ad35a369b41ad35a364d69ad1ad35a06b4da34d69b468d69ad1b26b4d68d906cb64d5b2365b26cb64365b26cb646b635b086b4d68da6d0d69ad1b4da0d66b46b4d686cd6359ac0d69b469ad35a369b41ad35a364d66b1ad35a035b26b46cb935c86ad935b2365b26cb6406ad4d935a6b50da6c359ac6c9ad3646d368365c9b2e45b36366c2d690da6d1b361b1ad34da6b43a61cb4d68b65b26b91ab500
  decide +kernel

theorem part_rlrrllr : start.r.l.r.r.l.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r (by decide +kernel) part_rlrrllrl part_rlrrllrr

theorem part_rlrrll : start.r.l.r.r.l.l.ok :=
  Work.join start.r.l.r.r.l.l (by decide +kernel) part_rlrrlll part_rlrrllr

theorem part_rlrrlr : start.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6cd366e3636706b9c6c738d81d9a3b33981b66730dce36371c0eb1d9a039c731ae71ce1ce37036738e70e71ce03b3636706d9b1b3603738d8e71b06ce71ce1ce39c0766730db36367003674eb0dc3746c1b363b34799cc1d8ec1d63b360e7600d69b99a39b8e3660e9d683a9ae66c1e81b398e738d8e71b06ce71b8738e701d9b0eccd981adc71b30d9ce370e71b03ad1b6673006b6668d9d8eb4370e761b00
  decide +kernel

theorem part_rlrrl : start.r.l.r.r.l.ok :=
  Work.join start.r.l.r.r.l (by decide +kernel) part_rlrrll part_rlrrlr

theorem part_rlrrr : start.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1ab9635a758d6cce60dd60dd61c0db334357a33463966a6cd399b1b3436cd836b361c3ad2675306ccd27334d48
  decide +kernel

theorem part_rlrr : start.r.l.r.r.ok :=
  Work.join start.r.l.r.r (by decide +kernel) part_rlrrl part_rlrrr

theorem part_rlr : start.r.l.r.ok :=
  Work.join start.r.l.r (by decide +kernel) part_rlrl part_rlrr

theorem part_rl : start.r.l.ok :=
  Work.join start.r.l (by decide +kernel) part_rll part_rlr

theorem part_rr : start.r.r.ok := by
  apply Work.checked _ 0x1ae5a3999ba374371b037168dd1998
  decide +kernel

theorem part_r : start.r.ok :=
  Work.join start.r (by decide +kernel) part_rl part_rr

theorem part_top : start.ok :=
  Work.join start (by decide +kernel) part_l part_r

theorem checked : verifyTree (mixNode 5) 120 (mixRoot 5) = true :=
  from_source 5 part_top (by decide)
