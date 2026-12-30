module

public import PeakReview.Proofs.MixZ29.Part0032

/-! Mixed root zero, proposed leaf ranks 27310888 through 27333023. Every instruction is checked by kernel reduction. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M0

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrlrrrrrrrllllrl : start.l.r.r.r.l.r.r.r.r.r.r.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b0b66c6cd86cd8d9b04d9b1b361b363616cd8d9b0d9b1b3608d9c6c9b36366c16cd8e364d9b1ad86cd82366c6c9b36366c16cd8d9366c6cd826cd8d92d9b1b24366c6b61b36366c16cd8d6c366c6cd826cd8d9b0d9b1b360b66c6cd86cd8d9b046cd8da366c6cd82d9b1ad1b36366c1366c6cd86cd8d9b05b36366c366c6cd821b36366c366c6cd82d9b1b361b36366c1366c6cd86cd8d9b05b36366c366c6cd82366c6cd86cd8d85b36366c366c6cd826cd8d9b0d9b1b0b66c6cd86cd8d9b040
  decide +kernel

theorem part_lrrrlrrrrrrrllllrr : start.l.r.r.r.l.r.r.r.r.r.r.r.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x6ce3670b66c6cd8db04da6c6cd85ad36366c6cd82399a7336705cce4e71b3823671a6cd8d86ce364d9b1b3605ccd3667223671ad8da1b3635b1b41b38d9b1ad0d9b1b3635b016ce369b0b671b4d84d9b1b36366c16cd8d9b1b36086cd8db0d8dad86c366c6b61b36366c1b36366c366c6cd80b6c6c6d86d8da361ad8d8d9b1b0d9b1b46cd8d9b010
  decide +kernel

theorem part_lrrrlrrrrrrrllllr : start.l.r.r.r.l.r.r.r.r.r.r.r.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.r.r.r.l.l.l.l.r (by decide +kernel) part_lrrrlrrrrrrrllllrl part_lrrrlrrrrrrrllllrr

theorem part_lrrrlrrrrrrrllll : start.l.r.r.r.l.r.r.r.r.r.r.r.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.r.r.r.l.l.l.l (by decide +kernel) part_lrrrlrrrrrrrlllll part_lrrrlrrrrrrrllllr

theorem part_lrrrlrrrrrrrlllrl : start.l.r.r.r.l.r.r.r.r.r.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlrrrrrrrlllrrl : start.l.r.r.r.l.r.r.r.r.r.r.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b36366c366c6cd82d9b1b361b36366c1366c6cd86cd8d9b05b36366c366c6cd82366c6b61b36366c16cd8d9b0d9b1b3609b36366c366c6cd82d9b1b361b36366c10d9b1b361b36366c16cd8d9b0d9b1b3609b36366c366c6cd82d9b1b361b36366c11b36366c366c2d9b1b361b36366c1366c6cd86cd85b36366c366c6cd820d9b1ad86cd8d9b05b36366c366c6cd826cd8d9b0d9b1b360b66c6cd86cd8d9b046cd8da366c6cd82d9b1ad1b36366c1366c6cd86cd8d9b05b36366c366c6cd821b36366c366c6cd8366c6cd86b4366c6cd86cd8d9b06cd8d9b0d9b1b3602d9b1b361b36366c1b36366c366c6cd81b36366c366c6cd8366c6cd86cd8d9b010
  decide +kernel

theorem part_lrrrlrrrrrrrlllrrr : start.l.r.r.r.l.r.r.r.r.r.r.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6cd8d9b1b360d9b1b36366c0d9b1b36366c1b36366c6cd80b66c6cd8d6c16cd8d9b1ad826cd8d9b1b360b69b1b36366c10d9b1b361b1b66c361b36366c366c6cd8366c6cd86cd8d9b016cd8d8db0d9b1ad86c366c6d1b361b36366c366c6cd808d9b1b36366c1b36361b36366c6b60d9b1b36366c05b38d6c6d0d9b1b3636c0d9c6b6361b38d9b1b409b66c36366c366c6cd86cd8d9b06cd8d9b0d82d9b1ad1b1b5b0d86cd8da366c6cd8366c6b46cd8d9b010
  decide +kernel

theorem part_lrrrlrrrrrrrlllrr : start.l.r.r.r.l.r.r.r.r.r.r.r.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.r.r.r.l.l.l.r.r (by decide +kernel) part_lrrrlrrrrrrrlllrrl part_lrrrlrrrrrrrlllrrr

theorem part_lrrrlrrrrrrrlllr : start.l.r.r.r.l.r.r.r.r.r.r.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.r.r.r.l.l.l.r (by decide +kernel) part_lrrrlrrrrrrrlllrl part_lrrrlrrrrrrrlllrr

theorem part_lrrrlrrrrrrrlll : start.l.r.r.r.l.r.r.r.r.r.r.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.r.r.r.l.l.l (by decide +kernel) part_lrrrlrrrrrrrllll part_lrrrlrrrrrrrlllr

theorem part_lrrrlrrrrrrrllrll : start.l.r.r.r.l.r.r.r.r.r.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlrrrrrrrllrlrl : start.l.r.r.r.l.r.r.r.r.r.r.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1b36366c6cd82d9b1b36366c135b1b46cd8d9b05ad8da366c6cd82366c6cd8d6c16cd8d9b1ad826b636366c6cd82d6c6c6cd8d9b04366c6cd86cd8d9b05b36366c366c6cd826cd8d9b0d9b1b360b66c6cd86cd8d9b046cd8d6c36c6c2d9b1b361b36366c1366c6cd86cd8d85b36366c366c6cd820d9c6b63685b3635b1ad09b36366c6cd82d9b1b36366c11b38d6c6d0b671ad8da1366c6cd8d9b05b36366c6cd821b3635a366c6cd82d9b1ad86cd8d9b04d9b1b361b36366c16cd8d9b0d9b1b3608d6c6d1b36366c16b635a366c6cd826cd8d9b0d9b1b360b66c6cd86cd8d9b040
  decide +kernel

theorem part_lrrrlrrrrrrrllrlrr : start.l.r.r.r.l.r.r.r.r.r.r.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x7339c2e66ce139c6cd85ce369b08d9ce16ce709ce366c2e71b3610d9c6d3685b3636c6d09b4d8d9b1b360b69b1b36366c11ce3662e71b4d84d9b1b385b36366c6b608367385cce709ce366c2e71b3611b39c2d9ce1399b361738d9b086ce369b0d9c6d83671ad8da1b3635b1ad80b9c6cd85ce366c26cd8d6c6b60b66c6b635b040
  decide +kernel

theorem part_lrrrlrrrrrrrllrlr : start.l.r.r.r.l.r.r.r.r.r.r.r.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.r.r.r.l.l.r.l.r (by decide +kernel) part_lrrrlrrrrrrrllrlrl part_lrrrlrrrrrrrllrlrr

theorem part_lrrrlrrrrrrrllrl : start.l.r.r.r.l.r.r.r.r.r.r.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.r.r.r.l.l.r.l (by decide +kernel) part_lrrrlrrrrrrrllrll part_lrrrlrrrrrrrllrlr

theorem part_lrrrlrrrrrrrllrrl : start.l.r.r.r.l.r.r.r.r.r.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlrrrrrrrllrrrl : start.l.r.r.r.l.r.r.r.r.r.r.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b1ad82d9b1b3635b04da6c6cd8d9b05b4d8d9b1b3608d9c6cd8d685b36366c6b426d36366c6cd82d9b1b36366c10d9b1b361b36366c16cd8d9b0d9b1b3609b36366c366c6cd82d9b1b361b36366c11b3635b0d9b1b360b66c6b61b36366c1366c6cd86cd8d9b05b36366c366c6cd820d9c6b4da16ce35b1b426cd8d9b1b360b66c6cd8d9b04738da6c2d9c6b4d84d9b1b3635b05b36366c6b6086cd8d68d9b1b360b66c6b46cd8d9b04d9b1b361b36366c16cd8d9b0d9b1b3608d69b46cd8d9b05ad8da366c6cd826cd8d9b0d9b1b360b66c6cd86cd8d9b040
  decide +kernel

theorem part_lrrrlrrrrrrrllrrrr : start.l.r.r.r.l.r.r.r.r.r.r.r.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1ccd9b0b9c6cd84e71b361738da6c2366ce17336709ce366c2e71b3610d9b1ad8db06cd8dad81b36366c6cd8366c6cd8d9b016ce36c6d0b66c6b63684d9b1b36366c16cd8d9b1b3608399b36173366c2738d9b0b9c6cd846ce70b99b384e66cd85ccd9b086cd8db4366c6c366c6cd8d686cd8d9b1b3602d9c6d361b38db06ce35a6c3671ad8d810
  decide +kernel

theorem part_lrrrlrrrrrrrllrrr : start.l.r.r.r.l.r.r.r.r.r.r.r.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.r.r.r.l.l.r.r.r (by decide +kernel) part_lrrrlrrrrrrrllrrrl part_lrrrlrrrrrrrllrrrr

theorem part_lrrrlrrrrrrrllrr : start.l.r.r.r.l.r.r.r.r.r.r.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.r.r.r.l.l.r.r (by decide +kernel) part_lrrrlrrrrrrrllrrl part_lrrrlrrrrrrrllrrr

theorem part_lrrrlrrrrrrrllr : start.l.r.r.r.l.r.r.r.r.r.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.r.r.r.l.l.r (by decide +kernel) part_lrrrlrrrrrrrllrl part_lrrrlrrrrrrrllrr

theorem part_lrrrlrrrrrrrll : start.l.r.r.r.l.r.r.r.r.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.r.r.r.l.l (by decide +kernel) part_lrrrlrrrrrrrlll part_lrrrlrrrrrrrllr

theorem part_lrrrlrrrrrrrlrl : start.l.r.r.r.l.r.r.r.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd8d8d9c366c6c6cd82d9b1ce1b366c1b3639c366c6cd81366c6c6ce16cd8d8d9b08d9b1b1b363635b05b2b652366c6c6cd85b3636366c26cd8d9b0d9b1b360b66c6cd86cd8d9b046cd8d9b0d9b0b66c6cd86cd846cd8d8d9b0d9b1b1b360b655b2a0b9572a56cab654a4
  decide +kernel

theorem part_lrrrlrrrrrrrlrrl : start.l.r.r.r.l.r.r.r.r.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6cce62e71c6cc4d9b1ce39c16cd8e71ce08d99cc5cce36708e71c6ce16cd8d8d9b09aae542d9b1b1b3616cd8d8d9b09b36366c366c6cd82d9b1b361b36366c11b36368d9b0b66c6cd86d8d846cd8d8d9b0b66c6cd86cd84d956ca84
  decide +kernel

theorem part_lrrrlrrrrrrrlrrrl : start.l.r.r.r.l.r.r.r.r.r.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlrrrrrrrlrrrrl : start.l.r.r.r.l.r.r.r.r.r.r.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6cd8d8d9b0b66c6cd86cd8d9b04d9b1b1b3616cd8d9b0d9b1b3608d9b1b1b3616cd8d8d9b08d9b1b1b3616cd8d8d9b09b2ad950d6c6d1b36366c16b6368d9b1b3609b36366c366c6cd82d9b1b361b36366c11ad8da366c6cd82d6c6d1b36366c1366c6cd86cd8d9b05b36366c366c6cd821b36366c366c6cd82d9b1b361b36366c1366c6cd86cd8d9b05b36366c366c6cd82366c6c6cd85b36366c366c6cd826cd8d8d9b0b66c6cd86cd8d9b040
  decide +kernel

theorem part_lrrrlrrrrrrrlrrrrr : start.l.r.r.r.l.r.r.r.r.r.r.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1b3398b671b63684d9c6ce16d36366c6cd823667316ccd988e71c6ce16cd8d8d9b09aae5439c6d3616ce369b09b36366c6b60b66c6cd8d6c11ce366c2e71b361366c6b635b05b3635b1ad821b636366c6cd836c6d1b66c0d6c6d1b36366c1b3635a366c6cd80b69c6ce16d36366c6b609b3636366c2d9b1ad86cd8d9b040
  decide +kernel

theorem part_lrrrlrrrrrrrlrrrr : start.l.r.r.r.l.r.r.r.r.r.r.r.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.r.r.r.l.r.r.r.r (by decide +kernel) part_lrrrlrrrrrrrlrrrrl part_lrrrlrrrrrrrlrrrrr

theorem part_lrrrlrrrrrrrlrrr : start.l.r.r.r.l.r.r.r.r.r.r.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.r.r.r.l.r.r.r (by decide +kernel) part_lrrrlrrrrrrrlrrrl part_lrrrlrrrrrrrlrrrr

theorem part_lrrrlrrrrrrrlrr : start.l.r.r.r.l.r.r.r.r.r.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.r.r.r.l.r.r (by decide +kernel) part_lrrrlrrrrrrrlrrl part_lrrrlrrrrrrrlrrr

theorem part_lrrrlrrrrrrrlr : start.l.r.r.r.l.r.r.r.r.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.r.r.r.l.r (by decide +kernel) part_lrrrlrrrrrrrlrl part_lrrrlrrrrrrrlrr

theorem part_lrrrlrrrrrrrl : start.l.r.r.r.l.r.r.r.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.r.r.r.l (by decide +kernel) part_lrrrlrrrrrrrll part_lrrrlrrrrrrrlr

theorem part_lrrrlrrrrrrrrll : start.l.r.r.r.l.r.r.r.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlrrrrrrrrlrl : start.l.r.r.r.l.r.r.r.r.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x73a370d9b0d9b1b361b36366c1b4d6c369b6034db1ad86d36c1ce8dc1ad366c6cd8366c6cd86b6366c06367316ce709b39c2d9b3846b62d9cc4d6c5b39887336c39c6c366cd873366c0b6731b3706ce6366ce046ce6366e0d9b1b3982d6c6ce61b635b04e71b1b8d873366c399b605b370e66c366ce1b367020d9b1cda16cb646b68d6d0b646d36c369b60b9b1ce1366c6cd86b6366c16d36c369b6086d2db13696b623716e2359b3616b4d6c26ad90db16b626d8b5b11b62db136c5b621b39c366e0d9cc6cd9c0b6726ce61ad3673040
  decide +kernel

theorem part_lrrrlrrrrrrrrlrr : start.l.r.r.r.l.r.r.r.r.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1ae4d7235a6b4365b626d2db11cb64e5d20e5b272e46b935a1b635b0da6d82d9b47384397272e46b4d686d8b6c4db16d88e5b49b4b6c41cb9397235c9ae436c5ad89b62d6c46d2db13696d880d5a9ad46b5356a1ad35c8d5a9ab506ad4d6a356a6ad4397272e46ad4d5ca06ad4d6a356a6b50e5c9cb91ab94d5ca0d5a9ad46ad4d5a872da4e5b48e5729cae500
  decide +kernel

theorem part_lrrrlrrrrrrrrlr : start.l.r.r.r.l.r.r.r.r.r.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.r.r.r.r.l.r (by decide +kernel) part_lrrrlrrrrrrrrlrl part_lrrrlrrrrrrrrlrr

theorem part_lrrrlrrrrrrrrl : start.l.r.r.r.l.r.r.r.r.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.r.r.r.r.l (by decide +kernel) part_lrrrlrrrrrrrrll part_lrrrlrrrrrrrrlr

theorem part_lrrrlrrrrrrrrr : start.l.r.r.r.l.r.r.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1ad35a35a35a6d0d69ad1ad35a1cb64e5b48d726b9035a6b91ad1b2d935a1ae4e5c8d69ad0da5b626d8b6c46b69365b6203569ab46ad46b4d86ad3568d5a8d5a9ab40d9b16cd8d6b09b3626ccd3666c2da46b4b5a4d9b3616cd9b08d696b48d99b1b336616b486b4ad6942
  decide +kernel

theorem part_lrrrlrrrrrrrr : start.l.r.r.r.l.r.r.r.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.r.r.r.r (by decide +kernel) part_lrrrlrrrrrrrrl part_lrrrlrrrrrrrrr

theorem part_lrrrlrrrrrrr : start.l.r.r.r.l.r.r.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.r.r.r (by decide +kernel) part_lrrrlrrrrrrrl part_lrrrlrrrrrrrr

theorem part_lrrrlrrrrrr : start.l.r.r.r.l.r.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.r.r (by decide +kernel) part_lrrrlrrrrrrl part_lrrrlrrrrrrr

theorem part_lrrrlrrrrr : start.l.r.r.r.l.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.r (by decide +kernel) part_lrrrlrrrrrl part_lrrrlrrrrrr

theorem part_lrrrlrrrr : start.l.r.r.r.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r (by decide +kernel) part_lrrrlrrrrl part_lrrrlrrrrr

theorem part_lrrrlrrr : start.l.r.r.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r (by decide +kernel) part_lrrrlrrrl part_lrrrlrrrr

theorem part_lrrrlrr : start.l.r.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r (by decide +kernel) part_lrrrlrrl part_lrrrlrrr

theorem part_lrrrlr : start.l.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r (by decide +kernel) part_lrrrlrl part_lrrrlrr

theorem part_lrrrrllllllll : start.l.r.r.r.r.l.l.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1ab6664d5acc8d5aca6ad6436a9ad46d436c6d86cc2d9b1a5b3635a3989ad362da6c6c46cd8d2d9b1ac6c4d69b16b4d8d886cad9b1a4d96ccc8d56cca6cb66641b3636c366c13665ad326cd8d8b66c6c46b365a1aad664d995b370d88d9ab906b4d6a36c356a705ad35a2da6c64d9b1b16cd8d688d69ad16b4d8c9b8dc362dc6e1ad10d96ccc9ab6646ad999365b320d9ab46cd96a1b636c08
  decide +kernel

theorem part_lrrrrlllllllr : start.l.r.r.r.r.l.l.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x6cb6664d5b32365b3326cb6990d6a9ad1ad535a836c6d87360b66c65ad36349ad362d9b191b3634b5b1b46c4d69b16cd8d21ad5356a8d996cca6cb66641b4db0f04d996d326cd8b69b11b3586ccb5a64e6c6c5ad8d88d9ad06b4d5a8da35a6b51b605ad38b66c64da6c5ad36235a6c5b36326b6362d6c6b44356a9ab946ae65356cc836c6cd61cda08
  decide +kernel

theorem part_lrrrrlllllll : start.l.r.r.r.r.l.l.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l.l.l.l.l.l (by decide +kernel) part_lrrrrllllllll part_lrrrrlllllllr

theorem part_lrrrrllllllrlll : start.l.r.r.r.r.l.l.l.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6b5368d9ac36a6b46cd839c6d1ce36c0e4d5a6b646ad35b321b368d9b06cd6366b4369b606c8d69b46cd686b535a366b41b4e366b4369b1b35a0726b664d6a359ad0d5b326b51acd6835a6d1ad686b5368d9ad036436a6b46cd86d35a8db06e36c371b606cc6ad356cc8d69ab66439b1cd8366b1b35a1b36366c0db1c1ad4da8d9b0d6c9b46cd8369b46cd686d368d9b40d98d5b389ab6646cd686cb66c4d6ce2366cd81ad4d68d9ad0d6a6b51b35a06d8d80d9c6cd86cd85cce6366c39b1b09b368e66d839c6ce0b9c6c738db06ce367046cd8e6d0d9b82e66c6cd86cdb0e70639c6b5a1ce366b41b36366d816cda35ad0e6d1b35a0d9b1b36c0c0d5a6cad46b4d9b16c86b4d968d69b2e40c
  decide +kernel

theorem part_lrrrrllllllrllr : start.l.r.r.r.r.l.l.l.l.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x6d3636369b1b0d9b1b8d8335a6d1b61ad368da1ce3639b1b068d5a9b3586b539a1ad35a35a6b41a6b4d68d6c35a6b46b60da6c6d86d368db0390d9b36360d9b1b1ce386ce367069b4d68da369b46c371b1b8d83646b4da369b0d69ad46b4da0d935a6d1b61b3636c1b4da36c369b46d81b306cd9b1cd80e71ce1b385b38d9c366c26cd6366b0db1cd60b66d1ce36c1b38d9c11ace5a1ce370e70b66c7386cdc1366b46cd686cd6366b05ce36c39c6d8366c6cdb02359cb40c
  decide +kernel

theorem part_lrrrrllllllrll : start.l.r.r.r.r.l.l.l.l.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l.l.l.l.l.r.l.l (by decide +kernel) part_lrrrrllllllrlll part_lrrrrllllllrllr

theorem part_lrrrrllllllrlr : start.l.r.r.r.r.l.l.l.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1b38d70d68b99cc6cd8738c6366c7361b8dc16cdb0d9b60d9c6b823669ad16cd3668e6631b8dc371c2d9b61cd86e37060d69ac5ad36326b4d8b5a6b446acb59b193665ad35a20d9ad1b365a1b35a366b02d9c6ce1cce61ce3619ad4da369b0d69b46d368366c6c3987336c399b60d9c6ce0cd9c6ce1b4e36706d636b439b0687336399b0e71b0d369b1b386d363670738d86cc366d86cdb06b8d7066ce398d9c730db1b61b3836606cd8d68d62e9c74e1cce61b3618d66b1ad173398d9b0d9b08d9b1ad1b174e39c399b0d9a31acd635a2e6731b361b34606b365b235a6cad50d9ab51b35a068
  decide +kernel

theorem part_lrrrrllllllrl : start.l.r.r.r.r.l.l.l.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.l.l.l.l.l.r.l (by decide +kernel) part_lrrrrllllllrll part_lrrrrllllllrlr

theorem part_lrrrrllllllrrll : start.l.r.r.r.r.l.l.l.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1b4e3635a9b46c3666ce0b5a66b4d686ce707363704da71b61b4d8d6b06ce366c16ccd8d69b46d43671d33608d6a6d1b46b5368dac1ce38e71b066ad35a3569ad90da71b4da0da6d87360c6b4da366b435a6d1acd68399b46d38dac0b5a6b46b5a1ad935a359ad06d38da35a6d1b6060d66cc6b45b36368d989b3670d9b0b59b31ad846ccd9c366c2d9b1ad86e384d9c6cd86cd85b38e66c359b308359ad1acd686cd6359ad02
  decide +kernel

theorem part_lrrrrllllllrrlr : start.l.r.r.r.r.l.l.l.l.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1ce363671b43666ce0b69b1c6b4da361b3399c135a6b61ad35ac1b358d9ac16d3636b0d69b46b583671ccd82366b4369b1b61b4d8da1b38d9b05ad368da35a6d1b60e71c738d831ad4d6b0d6a6cb58366b61ad35b02d69b46b586b4da35b0738db0da6c6d6061b366c6c0d9b1ad16b36635a26cd8d9ac366c2d66ce1b3611acd686ce635b0b666cc6b61366b1b3586cdb05b38d9b0d9ac2359ad02
  decide +kernel

theorem part_lrrrrllllllrrl : start.l.r.r.r.r.l.l.l.l.l.l.r.r.l.ok :=
  Work.join start.l.r.r.r.r.l.l.l.l.l.l.r.r.l (by decide +kernel) part_lrrrrllllllrrll part_lrrrrllllllrrlr

theorem part_lrrrrllllllrrr : start.l.r.r.r.r.l.l.l.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6ccd98d6a2e6731b361b8c4d9c6cd86cd85b38d9b0d66cc23671b386ad45cce70d9b0e7189b36366c366e0b99b1ccd86ce3670435a6b45ad36349ad362d69ad11ad35a2d69b1a4d69b16b4d68835a6b46b35a1b35a366b40b69c6d386ce61ce3616d335a6d0e66b4e0dc6c31b36399b0d99b382d9b4e1b39873637046d38da70e6730e71b0cd69ad1ad4d686b4e8d69b41b36361a399b47336c1b38d9c16d36369b0e99b4e0da6d8738306cd8da398b674c6cd86cc4d9ac6b45b3635a3662366c6b46cc5d33a70d9b0d9b09acd635a2d9b1ad86cd841acd5a35a6cb4366b1b35604
  decide +kernel

theorem part_lrrrrllllllrr : start.l.r.r.r.r.l.l.l.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.l.l.l.l.l.r.r (by decide +kernel) part_lrrrrllllllrrl part_lrrrrllllllrrr

theorem part_lrrrrllllllr : start.l.r.r.r.r.l.l.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.l.l.l.l.l.r (by decide +kernel) part_lrrrrllllllrl part_lrrrrllllllrr

theorem part_lrrrrllllll : start.l.r.r.r.r.l.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l.l.l.l.l (by decide +kernel) part_lrrrrlllllll part_lrrrrllllllr

theorem part_lrrrrlllllrllllll : start.l.r.r.r.r.l.l.l.l.l.r.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x6ccd8e666c8d9c731b38e60e671b31b3633661b38d8e66c39c6c738d80db706db06b6c3706cd8d9a1b3738366d8399b61b38366d1cd86ce3980db1b61b36c1b6368d9b41ccda6c366cd836c731b366c0d9b361b366c1b6398d9cc03969acd9a1cce7072d98e71b1b4e360e71ce06e33670e71b0d9ad1b61b39c39b0366c6e1b63706cd8d9a1b35a36c36731b3600d9b19b31b6363367186b358d9b0738dc3366c6366c6cd86c738dc30e66c73386ce36607338d70e666cc399b1b360d9b1c73386d8d8d367186cd8d9c39c7380734da399d3872db0d87339c35c6c06cb36663669b343659ce3346ccd98d99b30371b1acd1acd61b38d8d99a8e66c6cd80d9b1ae4e71b0d69ce3600
  decide +kernel

theorem part_lrrrrlllllrlllllr : start.l.r.r.r.r.l.l.l.l.l.r.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1ba39ad0bad475ac1e66ccd0ecce6672074f20
  decide +kernel

theorem part_lrrrrlllllrlllll : start.l.r.r.r.r.l.l.l.l.l.r.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l.l.l.l.r.l.l.l.l.l (by decide +kernel) part_lrrrrlllllrllllll part_lrrrrlllllrlllllr

theorem part_lrrrrlllllrllllr : start.l.r.r.r.r.l.l.l.l.l.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x6e2f476875a8f2d9818e66c6cd86cd8d668d66cd06e339c366366c7386e361ce3606cd8db0d9b60d6c6d86cdb039c6cd86ce6c1b639c367381ce366d0d9b360db1ce1b39b0074e5a35a6cd87339836a6d8e3646b98d9a366d1b61b3636c01acd4d63999a9b38cd986cd8d8399a6b1b8dc359a359b036a7351cb9399c68e66d8e1ccdb0e60356a72d1ad3586d359b3300
  decide +kernel

theorem part_lrrrrlllllrllll : start.l.r.r.r.r.l.l.l.l.l.r.l.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l.l.l.l.r.l.l.l.l (by decide +kernel) part_lrrrrlllllrlllll part_lrrrrlllllrllllr

theorem part_lrrrrlllllrlllr : start.l.r.r.r.r.l.l.l.l.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x79e1366cd8d986d3999b31b336606b58d66cc359b2c7336366c07368e5a72d0758ceccd9863ac66d66b0e06b4d9635b1b3398e66c0d966ccc6cc6d334d9b1b1a366c6cd80dc6ce60eac6ce6686c0f8f426b4d9b471b3631b38ce71835a6e35a36366c70d9ad1b1b36303966cb1b38d8e66399b1b306e2cd6c668d69b46c6cd8d86b4da36369b1b00da6d1cb4d6c0eccd9871d9ad1c6cd68e0da1b66c738d83639ad368d8d69b474c1b035b1b33663666c1b36366d1b1b31b34e606cd8cd367386c6c8d9c6cc6b35839c7386c72738e70d8dc61b4e8d8d9c63666cc074d9b0e6c7360759a3cb4d60d69b3358d9a1ad39c66cc6ccd980db1ce00
  decide +kernel

theorem part_lrrrrlllllrlll : start.l.r.r.r.r.l.l.l.l.l.r.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l.l.l.l.r.l.l.l (by decide +kernel) part_lrrrrlllllrllll part_lrrrrlllllrlllr

theorem part_lrrrrlllllrllrlllll : start.l.r.r.r.r.l.l.l.l.l.r.l.l.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1b639b4366d83639e1b863669b5361ccda686c6ce68d9b0d8366c6cd86b8d7039ad86d4d66c1cd68d9ad81b1b8db0dc6d8361ab5a3635a6b46cc36a6cc6ad68d98366c39b1b4d61cd8e6b06c1ad3a3635a746c399c7336036c6c6d86ce36c1ad98da36369b1b06cd8d9b0d9b81b8e6d0d730db0e6e1b46d8369a6b63586ccda61cc6ce6c35cc360e66d1ccd86b6366c039b31cd86d8e36c7439726b439c74e1ae4d80
  decide +kernel

theorem part_lrrrrlllllrllrllllrl : start.l.r.r.r.r.l.l.l.l.l.r.l.l.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6b366368d6c6d86d8db06b935a1d3a39d0d69c0
  decide +kernel

theorem part_lrrrrlllllrllrllllrr : start.l.r.r.r.r.l.l.l.l.l.r.l.l.r.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x6b35a36635a6b46cd835b1a6b358d98366c369ac6d4d9b06ccda6b06c35a6c69ad35a361b36335a6c686cd86b3634d69ad1b0d6c66cd8d0d9b0366c6cd86b35835a6cb46cd86ad365a8d69b06b4d68d9b0d69ab46cd81b361ab5a366c35a6b46b4d835ac6cd86ad68d9b036706b4d68d8d726b46c35a6b46cc6ad4d68d98366c35a6b46c6b4d68d986b4d68d98d69ad1b306cd81b4e3635a71b0d99ccc0d699b3631ada46cd5a6ac1cb698da36cd06cd8b66c635b348d9b0da5b3631ad91b3606cda366d0d9b06cd6358d69ad1b360d9b19b36360d9ab50da6c6b6366c1b335b1b06d6835a731a6b4d68d986cd8b673186cd86cd8d359ad1b30d6c66cd8d0d9b0366c6cd86b8d700
  decide +kernel

theorem part_lrrrrlllllrllrllllr : start.l.r.r.r.r.l.l.l.l.l.r.l.l.r.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.l.l.l.l.r.l.l.r.l.l.l.l.r (by decide +kernel) part_lrrrrlllllrllrllllrl part_lrrrrlllllrllrllllrr

theorem part_lrrrrlllllrllrllll : start.l.r.r.r.r.l.l.l.l.l.r.l.l.r.l.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l.l.l.l.r.l.l.r.l.l.l.l (by decide +kernel) part_lrrrrlllllrllrlllll part_lrrrrlllllrllrllllr

theorem part_lrrrrlllllrllrlllrl : start.l.r.r.r.r.l.l.l.l.l.r.l.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1b8d8e39c70e786e1b1b8d8c35a9b46b4da1b4d8da6c0e7873c1c6e36386d8db4371b683639c73861cb64da366c35a6d1b0d6a746cd86b5368db00d9c6cdb346d9a06cd9d4ea06ce36cd8399b606d35aa366d43671b381b8d8d9b668db340d9b1b3a9d40e6c6c6d9b06cd8db0366c72e91cd8d721b635a369b40399cc6cd8d86b98e71b06cd8db0d9b361b60d9ab46cd5a86ccd9835b1b1ad8db06d635ad0e5c80
  decide +kernel

theorem part_lrrrrlllllrllrlllrrl : start.l.r.r.r.r.l.l.l.l.l.r.l.l.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1ce3a70d9b1b0e6731ce360d9b1ad86cd9a366cd06b58d9ab4365b306d8da35ac6b60da6d872e40
  decide +kernel

theorem part_lrrrrlllllrllrlllrrr : start.l.r.r.r.r.l.l.l.l.l.r.l.l.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1b68e6b60d9cda0db0e6d86e1b60da6cd86b5366c1b4cda6b41cc6d8e6b60d9b60d8369c6cd86d38d9b073368e66d80d9b3586d4d66b41cd6c366cd81b61b68dad0db1b6836c1ab5a359b0d69ad1ad35a0d6b1b361ab5a359b0366c366b61b5359ad0735a366cd81b06cb67135b2366c365b3626b646cd835a9d1b1ad4e8db00db1b1ad936c8d9b1b361b36366c06ce369b46b4d9b0d69b3601ada6368d9b34d98d9a6cc0da6c6cd5a9ab501ad36697235a6cae435a6d1b4da0736366b60d6ce0da9b51b36366c366c6cd80d9b86d874e8d69b361ad366c035a6b1ad8d9b07335a6c1b3669b31b33660738e6d0d730d9ab535680d66b1d2da86cd63a5b506d35c39b1ae00
  decide +kernel

theorem part_lrrrrlllllrllrlllrr : start.l.r.r.r.r.l.l.l.l.l.r.l.l.r.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.l.l.l.l.r.l.l.r.l.l.l.r.r (by decide +kernel) part_lrrrrlllllrllrlllrrl part_lrrrrlllllrllrlllrrr

theorem part_lrrrrlllllrllrlllr : start.l.r.r.r.r.l.l.l.l.l.r.l.l.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.l.l.l.l.r.l.l.r.l.l.l.r (by decide +kernel) part_lrrrrlllllrllrlllrl part_lrrrrlllllrllrlllrr

theorem part_lrrrrlllllrllrlll : start.l.r.r.r.r.l.l.l.l.l.r.l.l.r.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l.l.l.l.r.l.l.r.l.l.l (by decide +kernel) part_lrrrrlllllrllrllll part_lrrrrlllllrllrlllr
