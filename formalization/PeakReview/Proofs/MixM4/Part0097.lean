module

public import PeakReview.Proofs.MixM4.Part0096

/-! Mixed root 4, leaves 1904915 through 1924311 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrlllrlrlrlrrrrlll : start.l.r.r.r.l.l.l.r.l.r.l.r.l.r.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6cd8d9b36366c0d9b1b4d83366c6cd86cd8da6c18d9ce1b36366c36c6e06cd8d9b066cd8d9b8dc0d9b1b360c366c6cd9b1b361b1b66c3606b93639726d066cd8d9b0e5c9b1cb936831b36366c35b1b1b36360d9b1b361b1b66c361ad358d9b1b360d66b1b66c0366c6d360cd9b636366c1b36366c366c6c6b363606cd8da6c18366c6cd86cd8d69b06cd8d9b0d96b4d81b36366cd8366c6cd8366c6cd86cd8d9b01b395a1ad3636726c39726b47633b135c8335a6c6b9361cb935a3c5b89ae418d9b1b361ad3635c9b06a6cd8d9b0d69b1ad360c0
  decide +kernel

theorem part_lrrrlllrlrlrlrrrrllrl : start.l.r.r.r.l.l.l.r.l.r.l.r.l.r.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6cd8da6c35a6c72e4d6834d9b1b4d86b4d8d69ad06366c6cd86cd8d69b0729b36366c366c6b4d830d9c9b1cd398e9b076336c4e5c8db3466d9ac31cce981a72e4d8e674c7343c5b6272e46d9a336cd86399e20c6cd8e69b66c36366c0e5c9b4733b18d9a0dc64d9b1b4d872e4da39789ad06a0
  decide +kernel

theorem part_lrrrlllrlrlrlrrrrllrr : start.l.r.r.r.l.l.l.r.l.r.l.r.l.r.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6cd8d9b36366c3636cd86c0d69b1ae4d83366c6cd86b4d8d69b06366c6cd873639b06cd366c3636cd86c35b1ccd9b06d8db301b36366c1a6ce6c6d8366c6cd86d36371b0366c6cd830da6cd8d9b0d8d9b06cd8d9b0d9b1b361b1b36366c360733b135a3a6758c6e4d819ad36369b66c36366c0e5e26b47633b136720c6d9b0d8d9b0d9b1b361b36366c1b34d9b0db360366c6cd86c6cd8d9b0d86cd8d9b0d9b1b360d9b1b361b36366c035a6c6d36366c6cd80d8d9b1b361b36366c363666cd86c1b66c36366c366c6cd86cd8d9b06cd8d9a3606b4d8d9a6c1a0
  decide +kernel

theorem part_lrrrlllrlrlrlrrrrllr : start.l.r.r.r.l.l.l.r.l.r.l.r.l.r.r.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.l.r.l.r.r.r.r.l.l.r (by decide +kernel) part_lrrrlllrlrlrlrrrrllrl part_lrrrlllrlrlrlrrrrllrr

theorem part_lrrrlllrlrlrlrrrrll : start.l.r.r.r.l.l.l.r.l.r.l.r.l.r.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.l.r.l.r.r.r.r.l.l (by decide +kernel) part_lrrrlllrlrlrlrrrrlll part_lrrrlllrlrlrlrrrrllr

theorem part_lrrrlllrlrlrlrrrrlrl : start.l.r.r.r.l.l.l.r.l.r.l.r.l.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1b36366c35a6b46b4d68366c6cd86cd8cd9b18366c6cd9b1b3606d36369b06cd8d9b0d9b1ad360366c366c6cd86b4d68d69ad06cd8d9b0d69ad1ad35a06cd9b1b360d9b1b361b36c366c0d69b1b4d8366c6cd9b1b3606b4d8da6c06cd835c9ad1ad35a1b36c36368db1b61b1b606cd8e366c70d9b61b1b1b636c363681b36366c35a6c6b4d8366c6cd86cccd69b01b3586b4d68d69ad0db1b61ce1b473a39c36835a6b46b4d686d8db0e70da39d1ce1b40d69b1b4d872e4d68e97626cd06b4d8da6c39726b4762ec4d9c80d9ac0
  decide +kernel

theorem part_lrrrlllrlrlrlrrrrlrr : start.l.r.r.r.l.l.l.r.l.r.l.r.l.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1b4d8d9b0d7272e46b4d68366c6cd86b4e5c8d69ad0366ce70d8d9b06cd8d9b0d9b1b9c1ce3606b4d8d69b06cd8d9b636366c0d69b1ae4d80d9ac366c6cd86b4e5c8d69ad066cd8d9b0d69ad1ad35a0c6d3636738e70d8db46c0e976272e472e935c83369b1b361d2e93972397272e41839726b472e4d721b636c3636c3731b61ce1b6072e4d68e5c9cb90db1b61b1b61b636c39c36c06cd8da6c35a6d1cb9368369b1b4d86b4d8e5c9ad01b3561cb935c8d69ad0dcc6d8763b06d86d2db13b319b9c20d7272e46b4d721b636c3b1b60db0db1b61d3b06d80d72731ad36cd86c6cd81d8cdb18d9c8eb19d98c7398e606b93635a730ec66d89cce47633731399cc03672b40
  decide +kernel

theorem part_lrrrlllrlrlrlrrrrlr : start.l.r.r.r.l.l.l.r.l.r.l.r.l.r.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.l.r.l.r.r.r.r.l.r (by decide +kernel) part_lrrrlllrlrlrlrrrrlrl part_lrrrlllrlrlrlrrrrlrr

theorem part_lrrrlllrlrlrlrrrrl : start.l.r.r.r.l.l.l.r.l.r.l.r.l.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.l.r.l.r.r.r.r.l (by decide +kernel) part_lrrrlllrlrlrlrrrrll part_lrrrlllrlrlrlrrrrlr

theorem part_lrrrlllrlrlrlrrrrrl : start.l.r.r.r.l.l.l.r.l.r.l.r.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360cd9b1b361b36366c13666cd1b36366c16ccd98d9b1b3608d9b1b39b1cd81b36366c19b36366c366c6cd831b3639b1cd8738366c6cd83366c6ce61b36366c18366c6cd86d9b06cd8d9b0da1acd98d9b1b360d66cc6cd8d9b01ad86cd8d9b0d9b1b360d9b1b361b2d9b0366c6cd86cd8d9b06cd8d9b0d9b1b3603672b0366c6cd86cd8d9b05b36366c366c6cd826cd63666cd0b66b1b3366846cd8d9b0d9b1b360cd9b1b361b36366c18d9a6cd86cd8d9b066cd366c366c6cd821b36366c36366c6cd86c366b1b336686cd63666cd0368d9b1b361ad9b06cd8d9b0d686ccd9a366c6cd83666cd1b36366c06cd80
  decide +kernel

theorem part_lrrrlllrlrlrlrrrrrr : start.l.r.r.r.l.l.l.r.l.r.l.r.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6cd8d9b61b0d9b1b360d9b1b361b36366c0d9b1b33661b363666cd039c6c6cd86cd8d9b636c074ec39c39c6c366c6cd81ad3669ce360d66b1ce34e71b00d9b1b361b2d986b66c365b306cd8d9b0d9b1b360d9b1b361b36366c06cd8d9b0d999ad360d9b1b361b333666c0d9ce1b39c1b36366c1b3636738366c6cd80355a9e2ae546ccad5369b361b685736c3c286cd68d59cab540d9b1b361b36366c1b36366c35b3606cd63669b34359b31b36366c06ce70d9ce0d9b1b360d9b1b361b36366c0d66cc6cd8d9b1b06ccd98d9b1b3601b66c366b46d8366cd86d8e0d9b1b361b46cd8d9b0d68366c6d361b333666c1b33598d999b33606cd8d9b0d9b1b360d9b1b361ad9b006cd68d59b8e2b950d9ac6cd680
  decide +kernel

theorem part_lrrrlllrlrlrlrrrrr : start.l.r.r.r.l.l.l.r.l.r.l.r.l.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.l.r.l.r.r.r.r.r (by decide +kernel) part_lrrrlllrlrlrlrrrrrl part_lrrrlllrlrlrlrrrrrr

theorem part_lrrrlllrlrlrlrrrr : start.l.r.r.r.l.l.l.r.l.r.l.r.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.l.r.l.r.r.r.r (by decide +kernel) part_lrrrlllrlrlrlrrrrl part_lrrrlllrlrlrlrrrrr

theorem part_lrrrlllrlrlrlrrr : start.l.r.r.r.l.l.l.r.l.r.l.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.l.r.l.r.r.r (by decide +kernel) part_lrrrlllrlrlrlrrrl part_lrrrlllrlrlrlrrrr

theorem part_lrrrlllrlrlrlrr : start.l.r.r.r.l.l.l.r.l.r.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.l.r.l.r.r (by decide +kernel) part_lrrrlllrlrlrlrrl part_lrrrlllrlrlrlrrr

theorem part_lrrrlllrlrlrlr : start.l.r.r.r.l.l.l.r.l.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.l.r.l.r (by decide +kernel) part_lrrrlllrlrlrlrl part_lrrrlllrlrlrlrr

theorem part_lrrrlllrlrlrl : start.l.r.r.r.l.l.l.r.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.l.r.l (by decide +kernel) part_lrrrlllrlrlrll part_lrrrlllrlrlrlr

theorem part_lrrrlllrlrlrrll : start.l.r.r.r.l.l.l.r.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1b4d66cc39369b33661366c6cd86cd8d9b06cd8d9b0da0d69b1b8b7135a1ce34b6c6d86c46ccb9c6939c65b8db0d886cd8d9b0d9b1acd8366c6cd86cd8d9b00d9ac6ccd98726b358d99b3431b68b6c46ccd98d9b1b360dad1c366738c6cd8d9b0788da6b3661c9b359b3082
  decide +kernel

theorem part_lrrrlllrlrlrrlr : start.l.r.r.r.l.l.l.r.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6b4d8e5c9ac3665b8e362359b1ad361b32e71a4366c6cd86cd8d9b06cd8d9b0d9b1b3603716e26b46cd9b0b9cd84dc5b21cdb0b6d84e5c8db1acd985b6359b309b62db1072e4d68db16d89cb436c6d86c5b366c366d839886cd8d69ac35a6c72e4d68366c6b4d86cd8d69b00d99b31b36366c1b626ccd98d9b1b360e46cd9ac34d9b3584738d371b86c367386cd8d8d9b1b0db1b80da6cd87839c69b8dc361b39c366e3c06da30d69ac6e2f135a1ce34b9b61b61b11b32e5a6b0d996e3c3480e4
  decide +kernel

theorem part_lrrrlllrlrlrrl : start.l.r.r.r.l.l.l.r.l.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.l.r.r.l (by decide +kernel) part_lrrrlllrlrlrrll part_lrrrlllrlrlrrlr

theorem part_lrrrlllrlrlrrrll : start.l.r.r.r.l.l.l.r.l.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlllrlrlrrrlrl : start.l.r.r.r.l.l.l.r.l.r.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1ad363996a6b4366c6b4d60cd9b1ab4d61b36366c1366c6cd86cd8d9b0726cd8d9b0d9b1b3608d9b19b38c6ce46d9b0d9c366b61cc39a730732d4d5a36c6c66d3626e3367181ae4e1b38b94e5a8d69b61a6d8d8c734dc60d5a6b46ce2e53996a0e91b39b8366c6c6d6361b8db035a6c6cd360d9b361e0d9b1b4db1b606cd8d69b06d8c0
  decide +kernel

theorem part_lrrrlllrlrlrrrlrr : start.l.r.r.r.l.l.l.r.l.r.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1b4db1b60da6d8db03969b1cce6360d9b3586d0d69b1b39361ad36365a9b41ad383666cc6cd8db1cd86c1b366c3c1ce339c6366c6cd836c70359ac6d9b06ccd98d86d8db06b358d9b1b360d99b31b36366c0db1b60734db18d8e731b6346cd8db343666cc6c06b35a35a6ad0d96d886ce4d9b361b360d9a6cd1b1b66c361b366c366cd80db1a6d8c6d1d8d9c36c730e68396d26b90738d366e1b0d9b1b361ce1b359b30d6c6c39c0d9b1ad35a1b35b036c6d86c6d8db0d86ce70d9b1b1b361b3701b4d9b0db00
  decide +kernel

theorem part_lrrrlllrlrlrrrlr : start.l.r.r.r.l.l.l.r.l.r.l.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.l.r.r.r.l.r (by decide +kernel) part_lrrrlllrlrlrrrlrl part_lrrrlllrlrlrrrlrr

theorem part_lrrrlllrlrlrrrl : start.l.r.r.r.l.l.l.r.l.r.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.l.r.r.r.l (by decide +kernel) part_lrrrlllrlrlrrrll part_lrrrlllrlrlrrrlr

theorem part_lrrrlllrlrlrrrrl : start.l.r.r.r.l.l.l.r.l.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlllrlrlrrrrrl : start.l.r.r.r.l.l.l.r.l.r.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1cb64da39a6d8c6d0d69ad1ccb9939683713569ad1b8cd935a1acd8d5a9ad072366c736366c361b36369b0735b0e1b370d9ce0d9b1ad360db10e731b6391cd1d8db1c36c730d9a6cd1b1b36366c3606cda34db1b18e69e30d9b3661b6386cd8d9ac3670739c36c7301ad635a6b436d06d8e636d1a3668db1b6386d9a36706d39836716ce26e33646cd8d6c39366c6d868db1cc6d8d0366cd61e06cd66b0d9b0e70d9b33661b63666cc1ce0d69b36366c1b34db1b661b6360359b1ad3586cd9b036c6c6d8d87386cd8db30d9b1b0dc6e06b4d8d9a6c1ad8d66b436d00
  decide +kernel

theorem part_lrrrlllrlrlrrrrrrl : start.l.r.r.r.l.l.l.r.l.r.l.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b358d9a6cd83666cc6cd8d9b036c6d8359ac6cd8d9b06ccd98d9b1b3606d8e6d80e69cc6cd636cd83666cc6c1b36366c35a36cd86b4359b31b36366c1b3366366c6cd8035a6b472ad3956a86cd6359ad03666cc6d9b06cd3668d87366c366cd81b3366366c6cd83669b346cd8d9b0366cd86cd9b01ce4db1a368ec731b6391b336636cd83669b346c06cd68d66b4369b3580dc6d86c6d8db0d86cd8d99b30d9b1b0dc6e0d9ac6cd36686cd63669b3606d8db01acd635a6b4369b3581b636c3636c736c1b0d9b1b1b58d86d8db06b36636cd83666cc6c36c6d80d6c6b35a1b680
  decide +kernel

theorem part_lrrrlllrlrlrrrrrrr : start.l.r.r.r.l.l.l.r.l.r.l.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6cd66b0d9b0e70d9b361b3666cc1ce0d69b36366c1b34d9b361b360359b46b4d686cd66b0366cdb06cd8db30d66b1b0d9b606b93636726c1ad8d66b436d03666cc6d8e6c3636d8736c1b06b6359b0db41ce339c68d9b1b36366c360e6b61c0
  decide +kernel

theorem part_lrrrlllrlrlrrrrrr : start.l.r.r.r.l.l.l.r.l.r.l.r.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.l.r.r.r.r.r.r (by decide +kernel) part_lrrrlllrlrlrrrrrrl part_lrrrlllrlrlrrrrrrr

theorem part_lrrrlllrlrlrrrrr : start.l.r.r.r.l.l.l.r.l.r.l.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.l.r.r.r.r.r (by decide +kernel) part_lrrrlllrlrlrrrrrl part_lrrrlllrlrlrrrrrr

theorem part_lrrrlllrlrlrrrr : start.l.r.r.r.l.l.l.r.l.r.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.l.r.r.r.r (by decide +kernel) part_lrrrlllrlrlrrrrl part_lrrrlllrlrlrrrrr

theorem part_lrrrlllrlrlrrr : start.l.r.r.r.l.l.l.r.l.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.l.r.r.r (by decide +kernel) part_lrrrlllrlrlrrrl part_lrrrlllrlrlrrrr

theorem part_lrrrlllrlrlrr : start.l.r.r.r.l.l.l.r.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.l.r.r (by decide +kernel) part_lrrrlllrlrlrrl part_lrrrlllrlrlrrr

theorem part_lrrrlllrlrlr : start.l.r.r.r.l.l.l.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.l.r (by decide +kernel) part_lrrrlllrlrlrl part_lrrrlllrlrlrr

theorem part_lrrrlllrlrl : start.l.r.r.r.l.l.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.l (by decide +kernel) part_lrrrlllrlrll part_lrrrlllrlrlr

theorem part_lrrrlllrlrrllll : start.l.r.r.r.l.l.l.r.l.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6db398d73066d9b1ccec60c75cc6b433cce63973060
  decide +kernel

theorem part_lrrrlllrlrrlllrll : start.l.r.r.r.l.l.l.r.l.r.r.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6db619ad8e1d3b3430db46d8da1d9c1b3636c6c39b381d9a359b361b360ecda366836cd86cd9b0d9ac1d9b1b601b36366399cc3671cc73360d99b31b636371b06b366366c6ce00ed9b0cd9b4d870ecc66d9b0c39b1c6d386d639cc35b26cd8035e33b18ecd866d8c1b368db1b0e6d383671ce1e367036cd86cd9b0d9cc1d9ad1b3606ccd6c366c6d839b3636c039c6738e61ace6686cd8db0d9b0db1b61b636c0db1b19b6368db1c01d9b1c6cd8d8e1ad6c6b60e359b66c1c1cd38d9c3c6d3879c1e39c3cc00
  decide +kernel

theorem part_lrrrlllrlrrlllrlr : start.l.r.r.r.l.l.l.r.l.r.r.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1b6731d8bb183671ce1cd87334e686db0d9b1b60ed8d8366c6d8d8736701b3366356b0da6c6cc738e70738ce71cc03b3636d871b36383671b31cd8e369c035cce6367307334e730d66c366c6d38736c6c1b38e63c6ce0356c6b46ce339c730e666cd01e6731cce61b3358e6c71b4e00
  decide +kernel

theorem part_lrrrlllrlrrlllrl : start.l.r.r.r.l.l.l.r.l.r.r.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.r.l.l.l.r.l (by decide +kernel) part_lrrrlllrlrrlllrll part_lrrrlllrlrrlllrlr

theorem part_lrrrlllrlrrlllrr : start.l.r.r.r.l.l.l.r.l.r.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x766336cd863a5d988f38761cd9c3b06cd8d6c3636cd0ece1d80f4c366d871b34d8e86d9b0cd66cd8707369c3b3839b3876703b6361d9c1cda70ed3601b97272e40dc99b36366cd83b0d9b1ad86e1b66c0d6cd8d9b071b4d8d9b1b360ec071d98b6cd863976623b636c1dc1cdb1b43b3606cd8d6c39b360ecd8366c6cd873a1b5b1b403e4c0
  decide +kernel

theorem part_lrrrlllrlrrlllr : start.l.r.r.r.l.l.l.r.l.r.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.r.l.l.l.r (by decide +kernel) part_lrrrlllrlrrlllrl part_lrrrlllrlrrlllrr

theorem part_lrrrlllrlrrlll : start.l.r.r.r.l.l.l.r.l.r.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.r.l.l.l (by decide +kernel) part_lrrrlllrlrrllll part_lrrrlllrlrrlllr

theorem part_lrrrlllrlrrllr : start.l.r.r.r.l.l.l.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1b5b31c6cdb0e1b4db3438335d266cd8d8ec3a70d9b366c1c6cd8db0ec0743d326db3361b366cc1b874eccd83063d326d368e70da74366c46e71b874ec30d9b1ce1ce636730ec741b34d9a35a6cd1b3601cdb0ce639c4db1b61b1b636d8361cd9a3ac36b61d601b669a3a6cd98db036669b358d839b331d983699b34d9a139b619c9d3a20f53b8cdc60ce990
  decide +kernel

theorem part_lrrrlllrlrrll : start.l.r.r.r.l.l.l.r.l.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.r.l.l (by decide +kernel) part_lrrrlllrlrrlll part_lrrrlllrlrrllr

theorem part_lrrrlllrlrrlrl : start.l.r.r.r.l.l.l.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1bb33661b666cc19da68bad8d6860dad99b30da6ccd98336ccd986ad99b3060
  decide +kernel

theorem part_lrrrlllrlrrlrrl : start.l.r.r.r.l.l.l.r.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x7366c7339c1b36366c0ecb46cd8d9b0d9b1b36036ccd986ad3669b340e71ce1b66c366c361d9c39cc39c3b3873987381ce363a71cdb03716ce398d9c73078b66c6ce1b36367006dc66c8db339d86036ccd91ae9d066ccd8d9a71ab58365b36383666cd361ad6439b361acd6c1cec366b01d69e4336cd8d6c18dc731b1ccd399a1b635b0cd9b1b386cd8d9c06b36368d9c7386e3986ce6681acd8d68d9c7387386ce66836699ccd358da06cd8d9b8396b46cb99a6b0366c73361ad8d96b400
  decide +kernel

theorem part_lrrrlllrlrrlrrr : start.l.r.r.r.l.l.l.r.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6d8db0ce6d8639c6c738d8366e1b361ad66b0f31d1b03ad1d99b20e719e2738e6d8366c6cd361ce06d8db60ce9d863b1d86c763b0db1b68073ad03b33711b34e70e731b34738359b1ab4d9b01b666cc359b1acd8e706cd8d66b01d9b1b361b36366c0e6cd8d9b0d9b1b3601d99b88e69b3473873663c7383a706b34d9b0d69b1b36036e33661acd8e70d9cc73361d3835a6b1b34d4d9b00db1b619cdb0c738d8ec741b36366c35acd8763a3600
  decide +kernel

theorem part_lrrrlllrlrrlrr : start.l.r.r.r.l.l.l.r.l.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.r.l.r.r (by decide +kernel) part_lrrrlllrlrrlrrl part_lrrrlllrlrrlrrr

theorem part_lrrrlllrlrrlr : start.l.r.r.r.l.l.l.r.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.r.l.r (by decide +kernel) part_lrrrlllrlrrlrl part_lrrrlllrlrrlrr

theorem part_lrrrlllrlrrl : start.l.r.r.r.l.l.l.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.r.l (by decide +kernel) part_lrrrlllrlrrll part_lrrrlllrlrrlr

theorem part_lrrrlllrlrrr : start.l.r.r.r.l.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1e5da6270dbb1b619cec30d66cd8d9833b4c5b96d8c72e43036f4930
  decide +kernel

theorem part_lrrrlllrlrr : start.l.r.r.r.l.l.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.r (by decide +kernel) part_lrrrlllrlrrl part_lrrrlllrlrrr

theorem part_lrrrlllrlr : start.l.r.r.r.l.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r (by decide +kernel) part_lrrrlllrlrl part_lrrrlllrlrr

theorem part_lrrrlllrl : start.l.r.r.r.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l (by decide +kernel) part_lrrrlllrll part_lrrrlllrlr

theorem part_lrrrlllrrlll : start.l.r.r.r.l.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1e92adcac72ad4d6c9d16ca86e85ea8a3572b4746ad3671728dac1cb6a705aea70e89ce8d8b36714da5ad8c72da45cda3628dac6b5a1ce85a7368d8b1ab4e56a3a365729cda362dc711ad835b19ace568e833699ab95a3a1cb6984355b8ab951b38b395369ad86e196e38a0b955b8e2b951b38b35369ad6873a166e362875355b2ad410
  decide +kernel

theorem part_lrrrlllrrllrlll : start.l.r.r.r.l.l.l.r.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6b58d9ab43a6d60add1c53569b38cd46ccad4d9b866cd8c1b3568d59b38ad5069ad6359ab436c6b5828d66ce2d46ab4d9b16ce21b35a366ce2d059ad635ab0e9ad60a6cd8cd994d6c6ce1b3630d9ce19b3631d8d9b0d6c7303956a738dc3367146e362b654e71cd86738dc303664d59b38b51b38b535b19b3886b39968d966cd8b990660e71b15a9ad8d672b4369b60ae6d1b851b535ac39b42cdc714d66cd8b991ace71b16cd886ad68d66b4166b5a366b4369b5a0b02
  decide +kernel

theorem part_lrrrlllrrllrllrl : start.l.r.r.r.l.l.l.r.r.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlllrrllrllrrl : start.l.r.r.r.l.l.l.r.r.l.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1acd68d66cd8b436b1ad682cda9ad6873858d995ca9b636336711cd8d8ad9c535b1b361b35b066cd6c36c306b4d568e55a9b8e2b95069acd568e55a9b8e2b950da5b630c3966e362d9b11cb5366d1b19b8d886b3968d66cb905c6cd68d9cb436b1ad682c6d35b0e70b39b1b16366c6cd86cd8d9b071b36366c35b1b360c366c6cd86b6366c1c6d35b0e6c2c6cd8d9c366c6cd836366c6cd86cd8d9b070371c56ca9b4d9b0db0b39b46c51cda370b371b16366c6cd86cd8d9b066b6366c39b42c0d94d9c572a6d35b0d9b43371b14736362b6714d9b1b361ad8d9b071b4db0dc2c1ace56a3a395a6e362d991b606a0
  decide +kernel

theorem part_lrrrlllrrllrllrrrl : start.l.r.r.r.l.l.l.r.r.l.l.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1ce39c3371b14d9b361b361cce6c30d9b3867339c31b98db1b0d6ce1b36036715ca9b4da39b0cdc6c51cd8d8ad9c5366c6d36c19b36370b03671366c5a9ce370d366c46e3633665367386ce1ccdc306b366c5b388d9b16a738dc3366c41a636ce1cd8dc1b3670d9b074e71b83b31b360798dc6c35b386cd8366c6cd1b36366c1b36366c365b3601b3635b1b360e366c6d36c18d5b363586d8d6c361b34d9b1ad0d9b03666b4d86cd86ce35a6b4386d668db1ad86db0356b4d61b368d806cda3709b3670d9b0d9ce18f31ce3706b9c36703731b8d86b9c367074e71b83cc6cd80d9b1ce19b8d8a6cd8d69ad0cd9b1b36861b36369b4339b1ce18d9b361b361ce366c30371b10
  decide +kernel

theorem part_lrrrlllrrllrllrrrr : start.l.r.r.r.l.l.l.r.r.l.l.r.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6ccad539b1b866cd8c371b15b329b38d9b0ce6c6e183569b32b5472ad4dc6c56cca0e53566ce2d46ccb4d9b16ce21ab5a359b38b41639c6cd86cd86ce39b0c6d9a39b46e0d9b361b8d81ad9c371b0e66cd86cd83ac6cd8e6c1ad9c371b01b4da39b4339c6c6366c6cd686ce1b358db0c35a6b46d36c19b368e6c31b363669b34366c366c6b4d9b06cd806ce26e363366c4d9b361b386cdc30e673619b8d8c6b9c371b0d9ce1b380d956a6d8d8cd9c46e362b95366c6cda19cd8dc303650
  decide +kernel

theorem part_lrrrlllrrllrllrrr : start.l.r.r.r.l.l.l.r.r.l.l.r.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.l.l.r.l.l.r.r.r (by decide +kernel) part_lrrrlllrrllrllrrrl part_lrrrlllrrllrllrrrr

theorem part_lrrrlllrrllrllrr : start.l.r.r.r.l.l.l.r.r.l.l.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.l.l.r.l.l.r.r (by decide +kernel) part_lrrrlllrrllrllrrl part_lrrrlllrrllrllrrr

theorem part_lrrrlllrrllrllr : start.l.r.r.r.l.l.l.r.r.l.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.l.l.r.l.l.r (by decide +kernel) part_lrrrlllrrllrllrl part_lrrrlllrrllrllrr

theorem part_lrrrlllrrllrll : start.l.r.r.r.l.l.l.r.r.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.l.l.r.l.l (by decide +kernel) part_lrrrlllrrllrlll part_lrrrlllrrllrllr

theorem part_lrrrlllrrllrlr : start.l.r.r.r.l.l.l.r.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x7368dc2e94d6732d1ad36717321b535ad05b535ad0e74235ac35ac6cd61b36b05b398d6c2732d366c5b388d9b16cc9b8d8b66c4359ad1ad366c5a0b59ccb46b366c5a1b58d66b411ad68395a736362d9c46d61b8d8ba536b1ad6873617368dc235ad02db8e29d1d8aba9ab5a1ce85ca36a1d4e356e38b46d04
  decide +kernel

theorem part_lrrrlllrrllrl : start.l.r.r.r.l.l.l.r.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.l.l.r.l (by decide +kernel) part_lrrrlllrrllrll part_lrrrlllrrllrlr
