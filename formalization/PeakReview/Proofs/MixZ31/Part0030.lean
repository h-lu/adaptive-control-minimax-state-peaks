module

public import PeakReview.Proofs.MixZ31.Part0029

/-! Mixed root zero, proposed leaf ranks 29076609 through 29099051. Every instruction is checked by kernel reduction. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M0

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_rlrrllrrlrrrllrll : start.r.l.r.r.l.l.r.r.l.r.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x79c6d3b306e8da6d0738d9d03cb670e4e67663b303b03b363671acd86cd9b0366b1b8dc0da7661b636c1ad8d9b31b366c01ecd876c70766c3b36366c0768eccd9b036ce1d9b301d33b361da703b31d987a3b3366c003b366c366cd835d1ae07a746d3b381bb0db1b6074e8d9c075b1ad86b63660e746e1d6c9d0738dc3b4e80ed9c3b60db386d9b0366b1bb0de0369d9c1b9c3b606cd8dd1bb000
  decide +kernel

theorem part_rlrrllrrlrrrllrlr : start.r.l.r.r.l.l.r.r.l.r.r.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x76c766c1b636ce06cd8de1b81b4ecc36c766c0d6c6cd98d9b3600f66730ecd8e0ecd98766c6cd80ecd8766c6cd81b670ecd980e9d1d9b0f36381d98ecc3b361d99b360035a5ad96b60d6cb60d6b661ad6b01cdd8359ae0da6b63839e8737073b0db01ae6761d99b3606cd8b66c36c71b3606cb66c3667360d696cd86ccd98b66c0766cc3b36366c0d5b387666cd80db38766cc1b2d9c3666d800eb635b0d99b073a370f2d93a0e71b8769d01e6ce1d9b06d9b0d6d81b358dd86ec073b3836ce1d9b036c786ce6ce006cd8d68d59b2d91ab365b21b365a366cb40dc5ad3a35a7435a746b4e80d6e8746cb4da5ad236b61ad9b03596a6d2d91b5b0db20d9acb51cec36b606b3596a3761b5800
  decide +kernel

theorem part_rlrrllrrlrrrllrl : start.r.l.r.r.l.l.r.r.l.r.r.r.l.l.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.r.l.r.r.r.l.l.r.l (by decide +kernel) part_rlrrllrrlrrrllrll part_rlrrllrrlrrrllrlr

theorem part_rlrrllrrlrrrllrr : start.r.l.r.r.l.l.r.r.l.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_rlrrllrrlrrrllr : start.r.l.r.r.l.l.r.r.l.r.r.r.l.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.r.l.r.r.r.l.l.r (by decide +kernel) part_rlrrllrrlrrrllrl part_rlrrllrrlrrrllrr

theorem part_rlrrllrrlrrrll : start.r.l.r.r.l.l.r.r.l.r.r.r.l.l.ok :=
  Work.join start.r.l.r.r.l.l.r.r.l.r.r.r.l.l (by decide +kernel) part_rlrrllrrlrrrlll part_rlrrllrrlrrrllr

theorem part_rlrrllrrlrrrlr : start.r.l.r.r.l.l.r.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x7d26766d3cc1b8da6d06cdc0f4e8e7661d983cc0766c743d23acd9b4366e0d9ac6b81e9d1b4ecc1ba369b6074e8dd006ba334ecce87a40f94ae97663c8eccd9b0766c740dd307b16230
  decide +kernel

theorem part_rlrrllrrlrrrl : start.r.l.r.r.l.l.r.r.l.r.r.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.r.l.r.r.r.l (by decide +kernel) part_rlrrllrrlrrrll part_rlrrllrrlrrrlr

theorem part_rlrrllrrlrrrr : start.r.l.r.r.l.l.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6ae5ad98ceb61e60ec1d48ccda78ccd9b1cc1b72c1c9e4cecd87983b3661e6c7606e6c3b33660356ce347670e3b361d9c039adb1c61d81eb4798766c3b3606d8ecd836c766c06ccd3b1e43b1d1b63b3600ef198e6e1c69d9b0f380dadb1c380ee70eccd983596ce1cb66c0d66d2d646cd8d9b30d99b3603b361d9b1b606e63b336606e63b360d5b386ad9c01d9c6d8731d9b0ee381d99b360ecd8db03c66cd8766c6cd807333666d868ecd87c61d66b0ecd8db0006ad9cb366c687a468d7319b3b1d81d87276731e31b34d99b03acd366c366c6b4d80d9d8e8766c6cc6cd366cc03729b638d3b387906dd8e3006d5b95b63c30ed0c3c0
  decide +kernel

theorem part_rlrrllrrlrrr : start.r.l.r.r.l.l.r.r.l.r.r.r.ok :=
  Work.join start.r.l.r.r.l.l.r.r.l.r.r.r (by decide +kernel) part_rlrrllrrlrrrl part_rlrrllrrlrrrr

theorem part_rlrrllrrlrr : start.r.l.r.r.l.l.r.r.l.r.r.ok :=
  Work.join start.r.l.r.r.l.l.r.r.l.r.r (by decide +kernel) part_rlrrllrrlrrl part_rlrrllrrlrrr

theorem part_rlrrllrrlr : start.r.l.r.r.l.l.r.r.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.r.l.r (by decide +kernel) part_rlrrllrrlrl part_rlrrllrrlrr

theorem part_rlrrllrrl : start.r.l.r.r.l.l.r.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.r.l (by decide +kernel) part_rlrrllrrll part_rlrrllrrlr

theorem part_rlrrllrrrlllllll : start.r.l.r.r.l.l.r.r.r.l.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_rlrrllrrrllllllrl : start.r.l.r.r.l.l.r.r.r.l.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1b362da6d0d95a8d9ac365b38732e706b3583671c9ce346b4d68d9b0d69ad1b3681cccd98d9b1b386d3639c03a656c9ce2b646cd8e2e64d9b361ad9b056e63886cb36563559b632b641ccce663c65a9d38ac3666a732e70d9720366c6cd86cd8d9b06cd8d9b0d9b1b3606ad4d9b1b31b3616cd3636c2366cd8cb5a50d9b4ad46cd839b15a9b38d9b0db0b5ad31c46cd9b1a96ccd8c86ce658d9b00
  decide +kernel

theorem part_rlrrllrrrllllllrrll : start.r.l.r.r.l.l.r.r.r.l.l.l.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360b66c6cd86cd99b360d9b04d9ab1b356a1b36366c16cd8d9b2c366c6cd823671b86cd86e8e70d9a1b363b0d9b1b360dd86c6e3706cd8dc6e01a3666c6cd85b3635689b36366c366c6cd82d9b1b361ccd36366c11b362b5366c6cd86cd85b363670d9b08366c6cd86cd8d9b05b38e98e71a366c3999ccc6cd8d9c3609b36356732c366c6cd582e666cc6cd86ccd4d9b046cd8e71b83666e0b66c6cd86cd8d9b0d84d9cac6cd86cd8d9b05b36366ac366c6cd986c6cd821b36366c366c2d699b35c86d61366c6cd86cd8d9b05b366c3673336608d9b196cb4d8a6cd8d9b0d9b1b30b66c6ce1b1b361cce70e4d840
  decide +kernel

theorem part_rlrrllrrrllllllrrlr : start.r.l.r.r.l.l.r.r.r.l.l.l.l.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1ab366c6cd85b36352371ad2b50d9ab1b360d55a9b36366c366c2d99b361cb986cc6ccd96846cd9ce196cd286cd9a56a366c0
  decide +kernel

theorem part_rlrrllrrrllllllrrl : start.r.l.r.r.l.l.r.r.r.l.l.l.l.l.l.r.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.l.l.l.l.l.r.r.l (by decide +kernel) part_rlrrllrrrllllllrrll part_rlrrllrrrllllllrrlr

theorem part_rlrrllrrrllllllrrr : start.r.l.r.r.l.l.r.r.r.l.l.l.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6b358d9b0e6c2d9ad8d1c4d671b361b366c16b666b0dce08d9b196b4d8a6cd8d9b0d9b3986cc2e66c738d86cd86b4d3610e56a6b66c38b6c646cd9b1a5cd8c8356b3626b646cd4d686b9936a35a6c1b3634d8e68b73319399a6cd1b361acd6366c16ce667330dad3086cda36c7436a6c7383566cd98e2e50399b361b366c16b9c36c26cd9b0d6ce0b6c7446cd8d9ab0d9b1b360b99b1b346cd86ccd6366c1366c6acd961b36366ac16ccd98d9b0e71b36086b9c36c2e9c4db1d1732366c6cd86ccd9b05ce366c36cc26cd8d9b0e71b360b66cd86b66c106d4da3670e658d99ac6cd873366c16b666a36c273366c35b360b6c7443671cc738d1ad9b0dace0bb1c4db3876174c80
  decide +kernel

theorem part_rlrrllrrrllllllrr : start.r.l.r.r.l.l.r.r.r.l.l.l.l.l.l.r.r.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.l.l.l.l.l.r.r (by decide +kernel) part_rlrrllrrrllllllrrl part_rlrrllrrrllllllrrr

theorem part_rlrrllrrrllllllr : start.r.l.r.r.l.l.r.r.r.l.l.l.l.l.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.l.l.l.l.l.r (by decide +kernel) part_rlrrllrrrllllllrl part_rlrrllrrrllllllrr

theorem part_rlrrllrrrllllll : start.r.l.r.r.l.l.r.r.r.l.l.l.l.l.l.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.l.l.l.l.l (by decide +kernel) part_rlrrllrrrlllllll part_rlrrllrrrllllllr

theorem part_rlrrllrrrlllllrl : start.r.l.r.r.l.l.r.r.r.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_rlrrllrrrlllllrrl : start.r.l.r.r.l.l.r.r.r.l.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6b3558d9b0d69ad1acd60d672ad46cd86b4d68d66b0366c6d856d8c9b36366c39c6cd82b66cd86d611b3633669b360d99b1b3609aad5366c715b58e28d9b32b511b366c38adc64d9b361b615b6388d9b196d8a6cd8d9ac3666c2d9c6cd86d84355aa6d8cae651acd9b195cc80e9d1ce86cd8ec366c741d2d66ad0d6ad536369c35a6c6d3600
  decide +kernel

theorem part_rlrrllrrrlllllrrrl : start.r.l.r.r.l.l.r.r.r.l.l.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6b99a74e360ead694dad628da750d69aad651ad36a036666cd986cd8b66c6cd81d3ad0ece3606b2d3a741acd5a1b363568d9a6cce463671ad1b3630cdad629b694794e1b4ae669cce14d6b628db29e500
  decide +kernel

theorem part_rlrrllrrrlllllrrrrl : start.r.l.r.r.l.l.r.r.r.l.l.l.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b36366c366c6cd8366c6cd8738d9b0366c6cd86cd8d9b06cd8d9b0e71b3602d9b19b3631b36366c366c1b366c6366c6cd86cd8d9b01366c6cd86cd8d9b05b36366c366c26cd8d9b0d9b1b360b66c6cd8738d9b046ccd9b0d9b18d9b19b3631b36366c366c6cd80c366c6cd86cd8d9b05acd6366c399b3609b36366c366c6cd82d9c6cd86cd9b046cd8d9b0d9b1b360b66c6cd86cd8d9b04d9ac6cd61b36366c16cd8d9ac366c6cd821b36366c399b360b66cd86b9c1366c6cd86cd9b05ad9b0db08d9b1b361b3616cd6c366c366c26cd8d9b0d9b1b360b66c6cd86cd8d9b040
  decide +kernel

theorem part_rlrrllrrrlllllrrrrr : start.r.l.r.r.l.l.r.r.r.l.l.l.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1b3634b66c64d9b1b361b3636616cd8d9b0d66c23666cc6cd8d463566cd8e6c2d9b191ab4c366c6cc6cd85b34d8da26cd8d9b0d9b1b360b669b346cd86ce366b6046cd8ad4d9b1b361b3616cd8d98d9b086ad4d9a6cd86d85b366388d9b3632d6940
  decide +kernel

theorem part_rlrrllrrrlllllrrrr : start.r.l.r.r.l.l.r.r.r.l.l.l.l.l.r.r.r.r.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.l.l.l.l.r.r.r.r (by decide +kernel) part_rlrrllrrrlllllrrrrl part_rlrrllrrrlllllrrrrr

theorem part_rlrrllrrrlllllrrr : start.r.l.r.r.l.l.r.r.r.l.l.l.l.l.r.r.r.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.l.l.l.l.r.r.r (by decide +kernel) part_rlrrllrrrlllllrrrl part_rlrrllrrrlllllrrrr

theorem part_rlrrllrrrlllllrr : start.r.l.r.r.l.l.r.r.r.l.l.l.l.l.r.r.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.l.l.l.l.r.r (by decide +kernel) part_rlrrllrrrlllllrrl part_rlrrllrrrlllllrrr

theorem part_rlrrllrrrlllllr : start.r.l.r.r.l.l.r.r.r.l.l.l.l.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.l.l.l.l.r (by decide +kernel) part_rlrrllrrrlllllrl part_rlrrllrrrlllllrr

theorem part_rlrrllrrrlllll : start.r.l.r.r.l.l.r.r.r.l.l.l.l.l.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.l.l.l.l (by decide +kernel) part_rlrrllrrrllllll part_rlrrllrrrlllllr

theorem part_rlrrllrrrllllr : start.r.l.r.r.l.l.r.r.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x6cd8e366c6cd8366c6cd86cd8d98366ab519b36386cd9b196aa366c366c6cd80f33398766d1ac6cd81d99ce343ad368e9c35a6b46cda00d9b1b346cd8c6b358d9ac366b46cd60d66b1b361b35a369b406cd399b0d999b38d980b66c6cd86cd9a6b360d86cd8d99b30d9b1b366c60d9b0d99b361ad3361b06cd9b196d68c8d9ab0d9b1b360d9b1b361b2d6c69368d6a6c1b3555a86b4da366b0d69b46cd8366c06cd8dc366c3666c6c8d9b1e61b36366c1b36366c366c6cd806cd8d4d69ccb6711b4d86d3666a3583671cc6c66cd8d9c39c730da6cd8d69b036731a6d9c0366c6c6cd86ccd8d9a04
  decide +kernel

theorem part_rlrrllrrrllll : start.r.l.r.r.l.l.r.r.r.l.l.l.l.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.l.l.l (by decide +kernel) part_rlrrllrrrlllll part_rlrrllrrrllllr

theorem part_rlrrllrrrlllrll : start.r.l.r.r.l.l.r.r.r.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6cd9b0dcc2e9c4d6ce1b617388e65b2732d473366c35b360b731d1366cd86d9c1763a21b2cd58dce1d85cc9b63a2e641b34e9c59ccb0d9b2cd9606cb3658d6ce1b61d386d4e3984d59b1ce2d939c5b20d9b2cd961ad59b01369c5a9d38b1b3639c5b2732d90e66cb4d960d6acd1b60d9c6cb536586cd59ac1b636c08
  decide +kernel

theorem part_rlrrllrrrlllrlrl : start.r.l.r.r.l.l.r.r.r.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd8e65b26cad4366c6ab3558366cd86b9c0d96ccd98a6cd8d66b11b366c36c0b6c6d15d389b6368ae711b366366c70d69b46cd35ce02732b64e656c8d99b361ccd9c11ccb5365a8d6cd86d85b6389ad36c2e9c43559ab1ccb539c5b206d8d8e6366c730ad69b46cd36c1ad4da3669b04e65a9ccb516d363670da6c6ce08d969b2b1b362e64d9c5cc86cd8e716c9ccb6404
  decide +kernel

theorem part_rlrrllrrrlllrlrrll : start.r.l.r.r.l.l.r.r.r.l.l.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_rlrrllrrrlllrlrrlrl : start.r.l.r.r.l.l.r.r.r.l.l.l.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x738d4d9b360d6ce1b60d6a6cd1ad9c36c0b65b26cd8d46cd8d9b0d9b1b3606ab65355b28d9b1b26cd8d9b01366ce1b61b4e1b5358da7056ad4d9b1a39c6cd86cd9b0355b29ae51ce364d9b360236c6d17326d8e8b991b36366c366cd8366cd86e60d9b1b29b366c1ad9c36c09ccad93995a8d9b361ae705b63a26cd35cc2db1c40
  decide +kernel

theorem part_rlrrllrrrlllrlrrlrr : start.r.l.r.r.l.l.r.r.r.l.l.l.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1ce366c366cd8366cd86b9839c6c9b366c1b366c37302d9b19b363646cd8d9b0d9b1b3606ad4d9b1a366c6cd86cd8d9b01366cd86b9c15b63689b366c35b0adb1d11b3639366c68d9b1b361b366c0d969b36346cd8d9b0d9b360235b386d85d389ae636c2e9c46cd8d9ac366c6cd82e66cd86cd9b04d9b1b361b38d9b05b366c35b36086d38ad939c56c8e66cd86cd9b05ad9c36c26cd9b0d6cd82dcc6d840
  decide +kernel

theorem part_rlrrllrrrlllrlrrlr : start.r.l.r.r.l.l.r.r.r.l.l.l.r.l.r.r.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.l.l.r.l.r.r.l.r (by decide +kernel) part_rlrrllrrrlllrlrrlrl part_rlrrllrrrlllrlrrlrr

theorem part_rlrrllrrrlllrlrrl : start.r.l.r.r.l.l.r.r.r.l.l.l.r.l.r.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.l.l.r.l.r.r.l (by decide +kernel) part_rlrrllrrrlllrlrrll part_rlrrllrrrlllrlrrlr

theorem part_rlrrllrrrlllrlrrr : start.r.l.r.r.l.l.r.r.r.l.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1ccad4e656a3669b16d8e26cd362da710d959aac6d38ae64da715b20d9b1ccb53996a1b38d966ab0365a6cb45acd8e9c366c73826acd58b671b1b38d851b36365a6cb0e66b3602
  decide +kernel

theorem part_rlrrllrrrlllrlrr : start.r.l.r.r.l.l.r.r.r.l.l.l.r.l.r.r.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.l.l.r.l.r.r (by decide +kernel) part_rlrrllrrrlllrlrrl part_rlrrllrrrlllrlrrr

theorem part_rlrrllrrrlllrlr : start.r.l.r.r.l.l.r.r.r.l.l.l.r.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.l.l.r.l.r (by decide +kernel) part_rlrrllrrrlllrlrl part_rlrrllrrrlllrlrr

theorem part_rlrrllrrrlllrl : start.r.l.r.r.l.l.r.r.r.l.l.l.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.l.l.r.l (by decide +kernel) part_rlrrllrrrlllrll part_rlrrllrrrlllrlr

theorem part_rlrrllrrrlllrrl : start.r.l.r.r.l.l.r.r.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b38e65a9b2d4366acd582d6b1b61366cb3561ad9b05b63a235b361b616d8c9ad9c36c2e9c46cd8d2d9b19366c6cd61b363616ce366c366c21b2d4e996c8d9b3638bc641732cd96366c717326cd9b0d6ce0bb1c43566ac6acf196a09b63a2e64e9c5b2366c6cd86ce366c173366c35b3609b36366c399b360b5b361b9c10e65b26cb51b366c35b0b7387135b361b9c1763882d966ac6b670db0ba7136c745ca1b34e9c59ccb0436ce1b45d389b63a2e646cd58d9ab50d9b1b360b59b3561b366c13659ab1b32d936717321b363566cb505b3659b2c35b3420
  decide +kernel

theorem part_rlrrllrrrlllrrrl : start.r.l.r.r.l.l.r.r.r.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1ab3563569b32d4366c6cd60b9c6cd586b66c13566ac738b64e716c86cd8d5a9b2d05b3566ac35b3608d9b19b36366c1b356366c366c6cd81b32d9366c5b632366c6ccc4d9ccb51ac8e65a9ccb646ad4d99c5b6321b356366ad404
  decide +kernel

theorem part_rlrrllrrrlllrrrrl : start.r.l.r.r.l.l.r.r.r.l.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1aad4d9b1b1b3616b3636c236666cd24d9b62b518db196a738d9b0db0b5ac711b366c6a5b36321b3996a366c0d9b1b361b36366c1ce366c366cd06cd8d9366c6c8e71b361b366c05b3633663666c6cd835a72d1b36366c366c6cd809ce336c2e6c7139c6a6cc5ad9c36c236666b4d986cd8cd9b1b36046cd9b0d6cd82dcc6d84d9b361ae705b63a2366c6cd61b363616cd8d9b0d9b09b36366b0d9b1b360b66c6cd873366c10dcc7174c9b63a2e646cd8d2db19366c6cd86cd985b366c36c202
  decide +kernel

theorem part_rlrrllrrrlllrrrrr : start.r.l.r.r.l.l.r.r.r.l.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6d38b99369c5b239c6cd86d85ad6389b34d98b5ce1b610d56a6cad4732d4d9c5d320d966ac6d8e2e64db1d17321b36356a732d40e9c5b2738b646cd358b6c6d1369ac5b636886cad4d95a366c5ce26cd8b9906acd63a716c9d38b64366c6cb5365a02
  decide +kernel

theorem part_rlrrllrrrlllrrrr : start.r.l.r.r.l.l.r.r.r.l.l.l.r.r.r.r.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.l.l.r.r.r.r (by decide +kernel) part_rlrrllrrrlllrrrrl part_rlrrllrrrlllrrrrr

theorem part_rlrrllrrrlllrrr : start.r.l.r.r.l.l.r.r.r.l.l.l.r.r.r.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.l.l.r.r.r (by decide +kernel) part_rlrrllrrrlllrrrl part_rlrrllrrrlllrrrr

theorem part_rlrrllrrrlllrr : start.r.l.r.r.l.l.r.r.r.l.l.l.r.r.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.l.l.r.r (by decide +kernel) part_rlrrllrrrlllrrl part_rlrrllrrrlllrrr

theorem part_rlrrllrrrlllr : start.r.l.r.r.l.l.r.r.r.l.l.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.l.l.r (by decide +kernel) part_rlrrllrrrlllrl part_rlrrllrrrlllrr

theorem part_rlrrllrrrlll : start.r.l.r.r.l.l.r.r.r.l.l.l.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.l.l (by decide +kernel) part_rlrrllrrrllll part_rlrrllrrrlllr

theorem part_rlrrllrrrllrllll : start.r.l.r.r.l.l.r.r.r.l.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_rlrrllrrrllrlllrlllll : start.r.l.r.r.l.l.r.r.r.l.l.r.l.l.l.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1ab3563567638b50d9b1b3560b66c6738c6b66c3ac1b36636b1d81b3561b335b383b1d0d9b1d38366c6cd8cd9a61b36366cc04d9b1d8ec2d4e7161b363996732c16cd8ec743671cc366c39c72738c6cd8d9ac3608e766c1abb0738dc1e3b0dd839d9b073816cd8d9b3630d58ecd87666b0763b360366c6cd8cd986cd8d9b19b3630763b23b18274e2d6c36b1d85cc8da56b1b3366c36c2db31c60d59ccb51b8db15ac0b566ac76336336cd1d985a86cd8d9b19b3630d8d9d32c10
  decide +kernel

theorem part_rlrrllrrrllrlllrllllrl : start.r.l.r.r.l.l.r.r.r.l.l.r.l.l.l.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1b632d6b60db31b661763360d671b33635b0b6c71839d6c1d8cb5b41cecd835702e66d1d9b1b360738e3b3606d2d6c35b38cd9b18366cd86d86c7335b01b36366c66cd8c399b18ecd8766c66cd306d8b68d6ccd9804db1d85cce1b63b0b991b36366c369b360b5b361b5863666cd86cd9b05b66c36c306d8e2e66c3b1d16c8d66c6d85d8e31acd9b0d9b360b6c76181738ba3996366cd86b66c1c6e35b306d98db30b6740e659b2c6b66c3b0d8e5acd60db31b66172d808
  decide +kernel

theorem part_rlrrllrrrllrlllrllllrr : start.r.l.r.r.l.l.r.r.r.l.l.r.l.l.l.r.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x6cb3658dad1d85cc9b58ec2e643659b2c738b53b1d16c82d9b1ad366c35a6cd81b3635a66b3074cb39961b363366c6366cd86d68366b31b366c36b40d59ab04d59ab1d8ec2d939c5a86acd63b1d85a9ce2d416cd8d99ad9b0366c6ccd60d966ac366cc6d63b06cd8e741b3608
  decide +kernel

theorem part_rlrrllrrrllrlllrllllr : start.r.l.r.r.l.l.r.r.r.l.l.r.l.l.l.r.l.l.l.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.l.r.l.l.l.r.l.l.l.l.r (by decide +kernel) part_rlrrllrrrllrlllrllllrl part_rlrrllrrrllrlllrllllrr

theorem part_rlrrllrrrllrlllrllll : start.r.l.r.r.l.l.r.r.r.l.l.r.l.l.l.r.l.l.l.l.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.l.r.l.l.l.r.l.l.l.l (by decide +kernel) part_rlrrllrrrllrlllrlllll part_rlrrllrrrllrlllrllllr

theorem part_rlrrllrrrllrlllrlllr : start.r.l.r.r.l.l.r.r.r.l.l.r.l.l.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1b2ce7168e56a6d98e8b990d66cb1b395a82d59ab1ccb4e716a1b358de1ccb04e659ccb1b68db0b9936b1b617321b2cd9636c716a6d8e8b6416cd8e7169ce2d0d9b1ccb4e65a08dc6ac7986f0d8dc6e06eb5835760e766c1bad039d6b06ed073b360dd6c01b638b64db31b66174e236666ccd986d8e86c3566d8e2d91acce4e60ec65ae1ce2d46d8cb998d9b361b6617638c1abb0e65ac37686d8e2e6601a366ac6cd86cd8d9b05b363786ac366c6cd9b186c6ec3609b2cd963996a6d638b990d66ac6ce65a82d9b1ccb39c5a1b36359b2c11b8d8dc6e0d9b1b8dc0dd61bb41cecd0dd6c06ce70e9d603672b51d86cd8f306ec3996c371ab83761bc1bb43700d0
  decide +kernel

theorem part_rlrrllrrrllrlllrlll : start.r.l.r.r.l.l.r.r.r.l.l.r.l.l.l.r.l.l.l.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.l.r.l.l.l.r.l.l.l (by decide +kernel) part_rlrrllrrrllrlllrllll part_rlrrllrrrllrlllrlllr

theorem part_rlrrllrrrllrlllrllrll : start.r.l.r.r.l.l.r.r.r.l.l.r.l.l.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6cd99b360e74365a9b0b666cc6b63686cd8d986a9366c6ec361b36366cc36366c16cd8cd9b18d69b361ad8366c66cd31acd9b0d9b360366c6cd986c366c6d86b33661d38db1d06cd8d9b0d99a9b336602399c95a9d8ecc3c766c0e7661ce0e9d87382ec761b33366cc1d98ecd83accd66c06ccd993a610
  decide +kernel

theorem part_rlrrllrrrllrlllrllrlr : start.r.l.r.r.l.l.r.r.r.l.l.r.l.l.l.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1bad83760f1d9b06eb6039d1bb074eb0e766c02d9b19b331b36366c366c1b366c6366c6cd86cd8d9b01b8d8dc6c3b1d9b01b335a3666cc35b19b3635b03669b361b33366cc04d5d8732d1bb436c7173381b3563761abb016cd9b18d9b1b361ad366c0d9b1b36335a6cd80d6c6732c366c66cd8c6b4d9b0d9b3606cd8cd9b18d69b361b366c06cd8d9b3630d5823b1da1d98ecd81ce3b3366c0763b30e76605e718f3367039c673c39c0eccd9b07666cc0d96a9d4e8351d8ecd839d9b039d9b07383b1d9cc1e3b36073b360e702f334e71cc1d9b1b361b36366c06b5cc3b3398d99b301d9b0ecd8cd9b183b361d9b19b36301cf0d8d9c6cc371b86cd9b183b361d99b360766c3b363366c6010
  decide +kernel

theorem part_rlrrllrrrllrlllrllrl : start.r.l.r.r.l.l.r.r.r.l.l.r.l.l.l.r.l.l.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.l.r.l.l.l.r.l.l.r.l (by decide +kernel) part_rlrrllrrrllrlllrllrll part_rlrrllrrrllrlllrllrlr

theorem part_rlrrllrrrllrlllrllrr : start.r.l.r.r.l.l.r.r.r.l.l.r.l.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6cd8dc6c3666e0b746ec1bb0dda06e8dd04d9ab1b361b36366c16f0d63761bc0dd86e1bb0dd808dc6e1ad1b363b60d9b1cec074eb0e75833c6763b0763b36366c0733a760ec759ad00730d9b196cd8c9b36366c366c6cc2dd1b1ba37606ccdd046ae371b86cd85cec39d83520
  decide +kernel

theorem part_rlrrllrrrllrlllrllr : start.r.l.r.r.l.l.r.r.r.l.l.r.l.l.l.r.l.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.l.r.l.l.l.r.l.l.r (by decide +kernel) part_rlrrllrrrllrlllrllrl part_rlrrllrrrllrlllrllrr

theorem part_rlrrllrrrllrlllrll : start.r.l.r.r.l.l.r.r.r.l.l.r.l.l.l.r.l.l.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.l.r.l.l.l.r.l.l (by decide +kernel) part_rlrrllrrrllrlllrlll part_rlrrllrrrllrlllrllr

theorem part_rlrrllrrrllrlllrlrll : start.r.l.r.r.l.l.r.r.r.l.l.r.l.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x7339c6c6c35b33660b6c744d6cd86d9c174e2366c6ce1b1ab3561b38e70d9c730d9b05cccd98d9b1acdb06cd8d9c0d96a6b363a743671cc09b36366c39c6c73346cd82d96a6cd8e70d9c721b39c673304356b389ad91b53686d8e8b51ce36399b0d9b0d9a6cc6cd82d9ce3939c61b3999b304d9a6cc6cd86b38d9b05b3999b30d6ac20
  decide +kernel

theorem part_rlrrllrrrllrlllrlrlr : start.r.l.r.r.l.l.r.r.r.l.l.r.l.l.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6cd8d9b0e66c6c6cd82d99b31b3639c361ce39c6c733604d9b1b361b36366c16b38d9b0d9b3636682366c732ce6586cd8d59b2c16cd8e666b0d9b1b358359b0d9b1b9c36c1b3636706cd826cd8d966cb0d9b1ab3560b66c6cd86c6cd86cd8e70d9c730d9b043669b1b361b38d9b05b366c6cd0d6b35826cd8d9b0e66cd82d9b33586e7046cd8d59b2c366c6cd582d9b1ce1b38e706cd8738d8e66c366c1366c6cb36586cd8d59ab05ce398e71b0d9b0d9b1b346cd820
  decide +kernel

theorem part_rlrrllrrrllrlllrlrl : start.r.l.r.r.l.l.r.r.r.l.l.r.l.l.l.r.l.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.l.r.l.l.l.r.l.r.l (by decide +kernel) part_rlrrllrrrllrlllrlrll part_rlrrllrrrllrlllrlrlr

theorem part_rlrrllrrrllrlllrlrrll : start.r.l.r.r.l.l.r.r.r.l.l.r.l.l.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1ccb9c6c73361365b34d988d9a6ac9b366c0d96cd36626ad6711b364d6a0d9cc6b670e1b3636741b361cce70d9b0d99b361b3366c05e333998d99b1b6386b336635b346d80d696ce3909b3639c3671cc366c39c6c73361b36366c360b65b26ccd63b1d0d9b1d381ab367472738c10
  decide +kernel

theorem part_rlrrllrrrllrlllrlrrlr : start.r.l.r.r.l.l.r.r.r.l.l.r.l.l.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1ccd8d9a2d9b1b386cd8e704d99ac5b38e70d9c7308d9b1ce339989b363666cc43666b16ce39c3671cc2732e71b1ccd846ad99b31356ac8366c6cd8cd9c6cd81b3636719ccc1b3561b39c6399b361b366c0d9b1b335ce0366c16cd9b0db360e98db346d61d30d9b19b3631b36366c35a6cd81b366c6366c6cd86b4d9b00eb1d867638c6cd8cd9b1b360d69b361ad8366c66cd31b366c366cd8026cd8e666b0d9b1b360e659b2c366c6cec1b3639c1b3560b7387619d8e31b366c6359b361b366c0d9b1b335b34074e33998d9b19ccc6b66c36b06ce636c76010
  decide +kernel

theorem part_rlrrllrrrllrlllrlrrl : start.r.l.r.r.l.l.r.r.r.l.l.r.l.l.l.r.l.r.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.l.r.l.l.l.r.l.r.r.l (by decide +kernel) part_rlrrllrrrllrlllrlrrll part_rlrrllrrrllrlllrlrrlr

theorem part_rlrrllrrrllrlllrlrrrl : start.r.l.r.r.l.l.r.r.r.l.l.r.l.l.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x738e639c6c366c3669b346cd82d9a6b1b363a70d9c730738d9cc6b604e66c6cd86cd86ccd6366c16ce39c6c73360d9b3636682366c6cd86cd85b334d9b30db19cd8db0366ccd9b03666c6ccd909b36366c366c6cd82d9ac6b670db06cd8d9d06cd86ce3a63671cc366c6cd86c10
  decide +kernel

theorem part_rlrrllrrrllrlllrlrrrr : start.r.l.r.r.l.l.r.r.r.l.l.r.l.l.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b36359b0d9b1b360d9b0d9b1ce1b38e706cd82db1d1cc78e361b363999ad9b0366c6ccd607334d9a3666b1b9c36c1b3636c7404d9b1b361b38e639c6c366c17336366c366c6b361b3636703666b1b363a70d9c7302366c6cd86cd8d9b05b366c6366c6cd86cd8d9b0366c6cd8cd9b1b360371b0d9b19b31b33636c1b36698d9c6cd86cd9b01b36366cc3609b36356732d0d9b1b3560b66c6cd8cd9c6cd81b3639c673306b3561b39c6366cd86b66c0d9b1b335ce0366c10
  decide +kernel

theorem part_rlrrllrrrllrlllrlrrr : start.r.l.r.r.l.l.r.r.r.l.l.r.l.l.l.r.l.r.r.r.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.l.r.l.l.l.r.l.r.r.r (by decide +kernel) part_rlrrllrrrllrlllrlrrrl part_rlrrllrrrllrlllrlrrrr

theorem part_rlrrllrrrllrlllrlrr : start.r.l.r.r.l.l.r.r.r.l.l.r.l.l.l.r.l.r.r.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.l.r.l.l.l.r.l.r.r (by decide +kernel) part_rlrrllrrrllrlllrlrrl part_rlrrllrrrllrlllrlrrr

theorem part_rlrrllrrrllrlllrlr : start.r.l.r.r.l.l.r.r.r.l.l.r.l.l.l.r.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.l.r.l.l.l.r.l.r (by decide +kernel) part_rlrrllrrrllrlllrlrl part_rlrrllrrrllrlllrlrr

theorem part_rlrrllrrrllrlllrl : start.r.l.r.r.l.l.r.r.r.l.l.r.l.l.l.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.l.r.l.l.l.r.l (by decide +kernel) part_rlrrllrrrllrlllrll part_rlrrllrrrllrlllrlr
