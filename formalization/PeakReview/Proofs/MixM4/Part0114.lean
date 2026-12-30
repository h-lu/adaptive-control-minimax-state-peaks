module

public import PeakReview.Proofs.MixM4.Part0113

/-! Mixed root 4, leaves 2238703 through 2258464 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrlrrlrrrllr : start.l.r.r.r.l.r.r.l.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6ad3568d9b0db1749ad8ba46ad35682d9b1b361cb4e5a359ac13569ab46cd86d2ba4da5748d5a6ad05b36366c35a6b46cd82366c6c6b36366c16b366c6c26cd8d8d9ac6cd82d99b363610
  decide +kernel

theorem part_lrrrlrrlrrrll : start.l.r.r.r.l.r.r.l.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.l.r.r.r.l.l (by decide +kernel) part_lrrrlrrlrrrlll part_lrrrlrrlrrrllr

theorem part_lrrrlrrlrrrlrl : start.l.r.r.r.l.r.r.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6d8b66c4b5a6b644d9b1b36c15b62d9b1236c5b625ad8b5b126cb6c4b65b6246cd8d9b0b66c6cd9a12da5b349b362d9b110d9b16d8d9b09ad8b66c46d366c35b360b66c6d9b045b362d9b1366c5b3588b6c5b626cd8b5b11366c6cd985b363666cd825b36366c2d9b1b3668482d69ad45ad35a26cd8ad691cb4b65a4d69b135b16cdb096b486b64d96c8d69ae435b1b616d8b5b10b65a6d8b916b4d689b3635b0b66c6cd612d9726b62e9104
  decide +kernel

theorem part_lrrrlrrlrrrlrr : start.l.r.r.r.l.r.r.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1ad35a8b5a6b44db16b625ad35a88e56a72d26ad3591b2da4b65b624e5a5b2d20d5b26cb645ad365c89b362d9b612db16cd891b2d36968b596b48db16d89b362d6c45b2d36c5c882d66b16c9ad35a2d9ac46cd8d9b0d5a6b26cd05ad35a2e6c4dc5b3625ad35a235b26c6b4b5a4e5b208
  decide +kernel

theorem part_lrrrlrrlrrrlr : start.l.r.r.r.l.r.r.l.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.l.r.r.r.l.r (by decide +kernel) part_lrrrlrrlrrrlrl part_lrrrlrrlrrrlrr

theorem part_lrrrlrrlrrrl : start.l.r.r.r.l.r.r.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.l.r.r.r.l (by decide +kernel) part_lrrrlrrlrrrll part_lrrrlrrlrrrlr

theorem part_lrrrlrrlrrrr : start.l.r.r.r.l.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6b5369356a35a5c8d5a9ab51ab46ab6535a0b5a5ad26d2d691b2da4b5a5ad21ab5395a8d69ab43656d8a6cadb146ad4e56a04d96b2726b64b45b3636356a6c235a96d8a6cb649b362b651aad65366c5b3624d96e24d6c6cda15ad485b4ab56a5235a6b46c6b4b64d85acd63635a6c26ad3568d9b0db1749ad8ba46b4d682d9b1b361d2d3a5a35a6b046cd8cd698b65ac91b3362d5a4d9a6cd85acd9cc23715b88d9a6cd86ce34db1b05ad2d690d5a5ae49b3668b5b311b2d91b334db1b0b65b26ce36c135a5b20b5a55b2a0
  decide +kernel

theorem part_lrrrlrrlrrr : start.l.r.r.r.l.r.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.l.r.r.r (by decide +kernel) part_lrrrlrrlrrrl part_lrrrlrrlrrrr

theorem part_lrrrlrrlrr : start.l.r.r.r.l.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.l.r.r (by decide +kernel) part_lrrrlrrlrrl part_lrrrlrrlrrr

theorem part_lrrrlrrlr : start.l.r.r.r.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.l.r (by decide +kernel) part_lrrrlrrlrl part_lrrrlrrlrr

theorem part_lrrrlrrl : start.l.r.r.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.l (by decide +kernel) part_lrrrlrrll part_lrrrlrrlr

theorem part_lrrrlrrrlllllllll : start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlrrrllllllllrl : start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360b66c6cd86cd8d9b04d99b31b36366c16ccd98d9a6cd08d69b1b1b3585b36366c366c6b4d6826ccd366c2d99b31b34d9a10d9b1b1acd85b36366c35a6c6b4d826cd8d8d9b0b669b346cd8d9b046cd8d8d66c2d9b1b1b3610d9b1b361b36366c16cd8d9b0d9b1b3609ad3666cc2d69b336611b36366c366c6b360b66c6cd86cd8d9b04d5a9b336616b4d99b3086cd8d9b0d9b1b360b66c6cd86cd8d9b04d99b31b36366c16ccd98d9b1b3608d9b1b361b36359b05b36366c366c6cd826ccd98d9b1b360b666cc6cd8d9b040
  decide +kernel

theorem part_lrrrlrrrllllllllrrlll : start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6ccd98d9b1b360b666b1b36366c1366cd85b5a23666cd8d9b05b3366c6cd09ad9b0b6b44366c6cd86d9b06cd8d9b0d86cd8d9b1b360d69b336606b1b36366c366c366c6cd86d9b03669b361ad3666cc0da0d66c6cd36685acd99b309b58bb11ad9a6cc2d6cd3584eb45d886cd8d9b0d8d9a6cd1b0d9ad35a1b359ac0d8d9b1b361b66c1b34d9a361b35a6b4366b3581c0e5a6c72d361b5a2db135a36a5b589ad06b4d8d69b0ec5c9ac762e4d602
  decide +kernel

theorem part_lrrrlrrrllllllllrrllr : start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.l.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1b3366366c6cd82d66b1b34d9a136cd85b588d99b31b36366c16b358d9b1b3426d9b0b6b10d9a6cd86c6cd366c361ad3671b34366b366071b36366c36cd8366c6cd86c3669b3636686cd99b3035835a6b3661acd66cc1ce19ad3666cc2d69b336613b17486b3663636b1b0d9ad86da0cd9a6cd1b1b3366361b366c36b41a0d69b1ad361b62ec4d68db17626b41acd8d69b0e5c9b1cb93602
  decide +kernel

theorem part_lrrrlrrrllllllllrrll : start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.l.l.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.l.l.r.r.l.l (by decide +kernel) part_lrrrlrrrllllllllrrlll part_lrrrlrrrllllllllrrllr

theorem part_lrrrlrrrllllllllrrlr : start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x758bb135a3a5d26b435a6ccd985ad3666cc2762ec46b3666cc2d66ccd984ec5d883b1726b1ad3586cd99ac366d60d8b5b33585ad66b09cb90366c6cd86b4d8d69b06cd8d9b0d9b1b3602d5a9ab51ab361ad9a6cc2d6cd3584eb45d88eb315d98a74ae9416ad4d8d9b0db336175989d2e474ae94d5a826cd8d9b0d69b1cad4d682d9b1b361ad36356a6c10
  decide +kernel

theorem part_lrrrlrrrllllllllrrl : start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.l.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.l.l.r.r.l (by decide +kernel) part_lrrrlrrrllllllllrrll part_lrrrlrrrllllllllrrlr

theorem part_lrrrlrrrllllllllrrrl : start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b3636366c3366c6cd86cd8d9b04d666cd16b34d9a6cd08d9b1b1b3619b33662366c6c6c6cd8d8d9b06c6cad530d9b1b346cd8d9b05b34d9a366c6cd826b4d9a6cd0b66ccd9846cd8d9a366c6cd833669b346cd8d9b04d69b3636685b3666cc21b36366c36366c6cd86c3669ad1b36366c1b3366366c6cd80da366c6c6d86cd8d9b0d86cd36366c3666cc6cd8d9b01b340da5b626b46d2d1b33668b4d5a1d8b9358ec5c9ac366ccd985b359ac272e46b662d9acd6135c80b66c6c6cd85b336626cd8d9b0d9b1b360b59ad35a11b3636366c2d5b311b363636366c6c6cd8363656a986cb4ec58d968d66cc5a6ad04
  decide +kernel

theorem part_lrrrlrrrllllllllrrrr : start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1acd8d9a6cd0b59b3366136b176235b34d616b669ac275a2ec4366c6cd86cd8d9b05b34d9a366c6cd826cd366c6cd0b66ccd9846cd8d8d9b0b669b346cd8d9b04d99b316b3666cc20b66ccd985ad99ac272e4759b0bb3139721b3366366c6cd82d99b31b36366c1366cd85b5a23666cc6cd8d9b05b3358d9b1b3609b359b0b5ad104d69b1ad361b62ec4d68d97626b416b4d8d69b0e5c9b1cb93608f2576629aba51ab46cd8e366c2d5b3135685d98ae94d5a8d5a9ab0d66c6cd8d9b05accd9b1b3609acd69ad0b5acd611ad98ad6cd35853b257662826ad4d68d58da5a6ac2d5a9ac6cd8762e935a395d8a6ad410
  decide +kernel

theorem part_lrrrlrrrllllllllrrr : start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.l.l.r.r.r (by decide +kernel) part_lrrrlrrrllllllllrrrl part_lrrrlrrrllllllllrrrr

theorem part_lrrrlrrrllllllllrr : start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.l.l.r.r (by decide +kernel) part_lrrrlrrrllllllllrrl part_lrrrlrrrllllllllrrr

theorem part_lrrrlrrrllllllllr : start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.l.l.r (by decide +kernel) part_lrrrlrrrllllllllrl part_lrrrlrrrllllllllrr

theorem part_lrrrlrrrllllllll : start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.l.l (by decide +kernel) part_lrrrlrrrlllllllll part_lrrrlrrrllllllllr

theorem part_lrrrlrrrlllllllrl : start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlrrrlllllllrrl : start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360b66c6cd86cd8d9b04d96a6ccd985ab4d99b308d9b1b361b36366c16cd8d9b0d9b1b3609b2d93669b30b56a6ccd984366c6cd86cd8d69b05b36366c366c6cd826cd3668d9b1b360b666cc6cd8d9b046cd8d9b0d69b1ad360b66c6cd86b36359b04d9a6cd1b36366c16ccd98d9b1b36083669b346cd8d9b05b3366366c6cd826cd96c8b66ad446cd3668d9b1b360b669b31b36366c1366ccd985b356a21b36366c366c6cd8366c6cd86d9b0365a9b33661ab4d99b302d9b1b361b36366c16cd8d9b0d9b1b3609b3366366c6cd0b666c9b34d9840
  decide +kernel

theorem part_lrrrlrrrlllllllrrrl : start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6cd8d69b0d9b1ad358366c6cd86cb664366c6cd86cd8d9b06cd8d9b0d9b1b3602e5c9ac762e4d61b8b713972366cd616cd9ac272e41ad363969b0e71b16da2db135a06cd8d9b0d9b1b360d9b1b361b36366c04d9b1ad361acb6691b2d64d96b21b36366c366c6cd8366c6cd86b66c05cb935a39b61736c278b90dc6c6c5b8d9ac39b0dc6c235a6b46e2dc4e5c8738d8b6c6e1cc435a6c6b4d86b4d639726b06cd8d9b0d66c6b4d808
  decide +kernel

theorem part_lrrrlrrrlllllllrrrrl : start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6b4d6365c9cb4399b16e370d88d69b1cb4d686ccb9c6c4366c6b4d61b3635a6b41b36366c366c6b4d80b6c6cd616e366c27368b6e11acd9a366c6cd82d66cd1b34d9b04d9a6ce366c16cd66cc21cd8db3436c6c39b46e0cd9a6c6cd86ccd9b0db3606b398e6c6b36681b0736c2db13716c8d9ac6b36685cd8d66cc26cd6c2db44366c7361b385b36636cd8366b1b0d9ad8736c0c1e2e4d68ec5d26b436e16e272e46b62d9b366135c83969b1cb4d872e4d68db45b689ad018
  decide +kernel

theorem part_lrrrlrrrlllllllrrrrr : start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1ad35a3716c9cb43969ad1b62dc4d9720d69b1cb935a1ad36365c9ad0366c6cd86b3635a6c1b36366c366c6b4d80b66cd985b366b09cb91b3666cc2d9b3366139721b358d66cd0b9b1acd9a1366cd85b39a23666cc6cd8d9b05b3366366c6cd826cd66b0b66b34416da2db44d68d6cd16d689ad0dc6cd616ce6c26da2dc46b358d9b1b342d9b1b34d9a136b45b6209ad3635a6c3b1726b1d8b93582d9b1b361ad3635a6c10
  decide +kernel

theorem part_lrrrlrrrlllllllrrrr : start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.l.r.r.r.r (by decide +kernel) part_lrrrlrrrlllllllrrrrl part_lrrrlrrrlllllllrrrrr

theorem part_lrrrlrrrlllllllrrr : start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.l.r.r.r (by decide +kernel) part_lrrrlrrrlllllllrrrl part_lrrrlrrrlllllllrrrr

theorem part_lrrrlrrrlllllllrr : start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.l.r.r (by decide +kernel) part_lrrrlrrrlllllllrrl part_lrrrlrrrlllllllrrr

theorem part_lrrrlrrrlllllllr : start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.l.r (by decide +kernel) part_lrrrlrrrlllllllrl part_lrrrlrrrlllllllrr

theorem part_lrrrlrrrlllllll : start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.l (by decide +kernel) part_lrrrlrrrllllllll part_lrrrlrrrlllllllr

theorem part_lrrrlrrrllllllrll : start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlrrrllllllrlrl : start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd366366c6cd82d99ac6cd8d9b04d9ab516d688d666cd8d9b05b3366c6cd09ad99ac2ead10d9b1b361b3635a6c16cd8d9b0d9b1b3609b33663669b342d5a9b336611b36366c366c6cd82d9b1b361b36366c13666cc6cd36685b2d98d99b3083666cd36685acd99b309d8b91ad9a6c2eb3613ac5d21b36366c366c6cd82d9a6cd1b36366c135a6ccd985b356a2366c6cd86cd8d9b05b34d9a366c6cd826b4d99b30b66cb6440
  decide +kernel

theorem part_lrrrlrrrllllllrlrrl : start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b363668d9b1b360b66c6b1b36366c13669ac6cd8d9b05acd8d9b1b3608d66c6cd8d9b05b38d9b1b3609b3366c6cd0b5b34d610d9b1b361d2e935a356a6ac1b36366c399a5ab53606cd8d9b0d9b1b360d9b1b361b36366c05b36366c356a6c6cd82d9b1b361b2d1366c6cd86cd8d9b05b36366c366c6cd820
  decide +kernel

theorem part_lrrrlrrrllllllrlrrr : start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1b36366c366c6cd82d9b1b361b36366c1366c6cd86cd8d9b05b363668d9b1b3608d9b1b346cd8d9b05b34d6366c6cd826cd36366c6cd82d66c6cd8d9b04356a6ad46acd86b66c6cc2d6cd3584ecd17623ace15d98a752ba505ab536366c36ccd85d6709d8b91d8ae94d5a826acd8d9b0e5a6c72b535a0b66c6cd86b4d8d5a9ac11b36366c3a574a6ad46ad4d582d9b1b361ab5356a3566c1366c6cd86ad4d58d9b05b36366c3566c6cd820
  decide +kernel

theorem part_lrrrlrrrllllllrlrr : start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.r.l.r.r (by decide +kernel) part_lrrrlrrrllllllrlrrl part_lrrrlrrrllllllrlrrr

theorem part_lrrrlrrrllllllrlr : start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.r.l.r (by decide +kernel) part_lrrrlrrrllllllrlrl part_lrrrlrrrllllllrlrr

theorem part_lrrrlrrrllllllrl : start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.r.l (by decide +kernel) part_lrrrlrrrllllllrll part_lrrrlrrrllllllrlr

theorem part_lrrrlrrrllllllrrl : start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlrrrllllllrrrl : start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b3366366c6cd82d66b1b34d9a136b45d88d99b31b36366c16ccd98d9a6cd09b5a2db10d9b1b361b36366c16cd3668d9b1b3609ad3666cc2d9b336611b36366c366c6cd82d9b1b361b36366c1356a6ccd985ad3666cc20d69b336616cd66b09cb46b4d99b30b66ccd984e5c86ccd98d9b1b360b666cc6cd8d9b04dad16d623666cc6cd8d9b05b3366366c6cd826cd5a8b6b440
  decide +kernel

theorem part_lrrrlrrrllllllrrrrl : start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b36366c366c6cd82d9b1b361b36366c1366c6cd86cd8d9b05b34d9a366c6cd82366c6cd86cd8d9b05b36366c366c6cd826cd8d9a366c6cd82d9a6cc6cd8d9b0435a6c6b4d86cd2e5c9ac1b36366c3596cc86cd8d9b0d9b1b360d9b1b361b36366c05ad36359b0db17626b4762ec4d6835a6c6cd8738cb9726c0d9b1b361b36366c1b36366c366c6cd808
  decide +kernel

theorem part_lrrrlrrrllllllrrrrr : start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1acd8d9b0e5c9b1cb9360b66c6cd86b4d8d69b04d9b1b361b36366c16cd8d9b0d9b1b3608d9b1b361ad358d59b05b36366c35a6c6cd826cd8d9b0d9b1b360b66c6cd86cd8d9b043c5c9ad1d8bb135a1b8b713972366cd985b366b09cb9072d3639726c3671b16da2db44d681b36366c366c6cd8366c6cd86cd8d9b01762ec4d68e9749ad0d69b336616b3666cc2762e91acd99b30b59b336613b17482e5c9b1ad3586cd66b0b66b344e5a35acd616b59a272d04d9b1b361ad3635a6c16cd8d9b0d9b1acd820
  decide +kernel

theorem part_lrrrlrrrllllllrrrr : start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.r.r.r.r (by decide +kernel) part_lrrrlrrrllllllrrrrl part_lrrrlrrrllllllrrrrr

theorem part_lrrrlrrrllllllrrr : start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.r.r.r (by decide +kernel) part_lrrrlrrrllllllrrrl part_lrrrlrrrllllllrrrr

theorem part_lrrrlrrrllllllrr : start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.r.r (by decide +kernel) part_lrrrlrrrllllllrrl part_lrrrlrrrllllllrrr

theorem part_lrrrlrrrllllllr : start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.r (by decide +kernel) part_lrrrlrrrllllllrl part_lrrrlrrrllllllrr

theorem part_lrrrlrrrllllll : start.l.r.r.r.l.r.r.r.l.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.l.l (by decide +kernel) part_lrrrlrrrlllllll part_lrrrlrrrllllllr

theorem part_lrrrlrrrlllllrll : start.l.r.r.r.l.r.r.r.l.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1b34d8d9b0b669b31b36366c135ac5b3666b08d65b3616b48d9b1b1b3616cccd9a26cab542d726c6b1ad2d3584d5a55ab2a3655aa56b4a5366c6c6b3616ccd8d9b09acab551b2ad9522
  decide +kernel

theorem part_lrrrlrrrlllllrlrl : start.l.r.r.r.l.r.r.r.l.l.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlrrrlllllrlrrl : start.l.r.r.r.l.r.r.r.l.l.l.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6b36359366c6cb3582d9b1b26cd8d9b04d9b1b25b34d92359ac6b25b363649366c6acd586cd8d66b05b36366c35a6cd826cd8d59b0d9b1acd60b66cc6cd86cd8d9b046cb3658d96a6b0d59ab1b2d39c5a0b66c6cd86cd8d9b04d69b1ac6b3585b3636366c20
  decide +kernel

theorem part_lrrrlrrrlllllrlrrrll : start.l.r.r.r.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6e362d9359ce705b362366c6c5b36239c6c5cdb0db82e711b8d8d8b9b1cd86cd84365a9b362d91b2d935686cb4e716c8d969b38b640b666c6cd86b3668d9b05b3636c6cd609b3636366c2d999b3446cd8d8e6730b656a46b62d6cd6135a35a5a366c5c9aad04
  decide +kernel

theorem part_lrrrlrrrlllllrlrrrlr : start.l.r.r.r.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1b8dc2d936c6cd86e366c16e3c236e1b85ce2736366c39b1b360b9b61b70439c5b2736c39b60b9c46e36362dc6cd86ce6c16e37083659b2c732d936c6e16c86cb3658d96a78e2d40b66c6cd86cd8d9b05b5a36c26cd364d9b1b360b69b5846cd8d9366c6cd82d99b26b4d9b04d9b1b25ad486cd8d9b0d9b1b360bb1d84d9b1b361b36366c1763b08d9b1b361b36366c16cd9b0d9b3609b36366c366c6cd83366cd1b366c105ccb4d968da6d616c9cb43659b2c763b0b53a7616a08
  decide +kernel

theorem part_lrrrlrrrlllllrlrrrl : start.l.r.r.r.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l (by decide +kernel) part_lrrrlrrrlllllrlrrrll part_lrrrlrrrlllllrlrrrlr

theorem part_lrrrlrrrlllllrlrrrr : start.l.r.r.r.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6cd371b360b66c4d9b1b25ac8d696c939b61cdb05b389b36366c366c6cd82d9cc6da11b8d9c367360b66e13666c6cd85ccd882e716a6b1b2d2738b4e7168d9b16c9ad8b41366c6c6cd85ad626cab46cab54972d358d692365a9ab46b29ad35a35914
  decide +kernel

theorem part_lrrrlrrrlllllrlrrr : start.l.r.r.r.l.r.r.r.l.l.l.l.l.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.l.r.l.r.r.r (by decide +kernel) part_lrrrlrrrlllllrlrrrl part_lrrrlrrrlllllrlrrrr

theorem part_lrrrlrrrlllllrlrr : start.l.r.r.r.l.r.r.r.l.l.l.l.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.l.r.l.r.r (by decide +kernel) part_lrrrlrrrlllllrlrrl part_lrrrlrrrlllllrlrrr

theorem part_lrrrlrrrlllllrlr : start.l.r.r.r.l.r.r.r.l.l.l.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.l.r.l.r (by decide +kernel) part_lrrrlrrrlllllrlrl part_lrrrlrrrlllllrlrr

theorem part_lrrrlrrrlllllrl : start.l.r.r.r.l.r.r.r.l.l.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.l.r.l (by decide +kernel) part_lrrrlrrrlllllrll part_lrrrlrrrlllllrlr

theorem part_lrrrlrrrlllllrrl : start.l.r.r.r.l.r.r.r.l.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1ab363569366c6cad4d582d9b1b26cd8d566c1366c6c96ce3648d6c95c9ab1b2ad525ab3635924d9b1b2b4d586cd8d566ac16cd8d59b0d9b1b3609b36366c366c6cd82d9b1b361b36366c11d98ecc2b64d95b23666c9b36366c16b535b3609ad92ba43a7456c9b2b46ce366c3666cd82d6cd86d684d6cc6b66c15d93c882d959aac73a2d4d586cacd58e7169ce2b4135a5b1b1d2b535616cd8d8d5a6c20b66c6c9b36366c16b4d935a6cd826ccd92d5a91acd8d92d9a6c926cd8d9b0d9b1b360b5a6cd86cd684d9b1b361b36366c16ad9a35b3608d66b1acd61acd8d9ac16cd8d9b0d9b1b35826cd8d8d66c2d99b1b36104
  decide +kernel

theorem part_lrrrlrrrlllllrrrl : start.l.r.r.r.l.r.r.r.l.l.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlrrrlllllrrrrl : start.l.r.r.r.l.r.r.r.l.l.l.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b36366c366c6c2d9b1b361b36366c13666cc6cd8d85b33663666cc2366c6c6c96cd8d9b0d9b1ac26ccd364b65b31b34d984366c6c6b26cd8d9b0d59ab05b34d8d93666cc6cd8d826cd8d92d99b1b24366c6cd86cd8d9b05b34d9a366c6cd826b4d99b30b66ccd9846cd8d9b0d9b1b360b66c6cd86cd8d9b04d5a9b336616b4d99b3086cd8d9b0d9b1b360b66c6cd86cd8d9b04d99b31b36366c16ccd98d9a6cd08d9b1b361b363585b36366c366c6cd826ccd98d9b1b360b666cc6cd8d9b040
  decide +kernel

theorem part_lrrrlrrrlllllrrrrrlll : start.l.r.r.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6ccd8d9b1b360b59b1b34d9a136cd16d88d6cd8d85ad9a6b09d98bb10d9b1b361b363616cd8d9b0d9b1b3609b36366c6c2d69b336611b3636364d9b361b360b5a9b366c10b59b336616cd99b309d8b91b666c2eb384ec5c86cd366366c6cd82d99b31b36366c1366b4d616cd66b08d9a6cc6cd8d9b05b3366366c6cd826cd69ad0b66b358413969b1cb4d86d62db135a366d85b216b4d8d69b0ec5c9ac762e4d608
  decide +kernel

theorem part_lrrrlrrrlllllrrrrrllr : start.l.r.r.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1b34d9a6cc2d69acd984dac5d88d66c6cd36685ad3666cc26d62ec4359b346cd8d9b05b3668d9a6cd826b4d9c6cd0b66cd9846cd8d9b0d9b1b360b669b346cd8d9b04d9a6cd8d9a16cd99b308366cd616cd9ac272e46cd99b30b66b3584e5c8736359b3436c6d60db46e0b666cc6cd8d9b05b3366366c6cd826cd9b0b6b440d69b1ad361d8b9358ec5c9ac1b36366c35a6c72d3602
  decide +kernel

theorem part_lrrrlrrrlllllrrrrrll : start.l.r.r.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.l.l (by decide +kernel) part_lrrrlrrrlllllrrrrrlll part_lrrrlrrrlllllrrrrrllr

theorem part_lrrrlrrrlllllrrrrrlr : start.l.r.r.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1d8ba4d68d69ad0d9b336616cd66b09cb91b3666cc2d6b3584e5c82e5a6c6b4d86d68b6b135a36b45d689ad04d9b1b361ad3635a6c16cd8d9b0d9b1b3608d5a9b1b361b666c2eb384ec5c8e95d29ab505b36366c3b31749cb46ad4d5a826cd8d9b0d69b1ab53582d9b1b361b363566c10
  decide +kernel

theorem part_lrrrlrrrlllllrrrrrl : start.l.r.r.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.l (by decide +kernel) part_lrrrlrrrlllllrrrrrll part_lrrrlrrrlllllrrrrrlr

theorem part_lrrrlrrrlllllrrrrrrl : start.l.r.r.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6cd8d8d93669b346cd82d6a6cd6684d9b1b25ad2366c6c96ccd924d99b31b361b3366366c16d68db09b3366366c3666cc6cd82dac6d846cd8d9b0d9b1b360b59a6cd86b4d9b04d9b1b26cd8d9b05acd935a6cd820b5c9ac6b1ad2d272d363969b0dac6d85b26d36c2d904d9b1b26cd8d9b05b4dac272d92e46cd8d92d66c925b8b4d6365a48
  decide +kernel
