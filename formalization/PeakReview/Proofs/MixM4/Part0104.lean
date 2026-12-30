module

public import PeakReview.Proofs.MixM4.Part0103

/-! Mixed root 4, leaves 2042509 through 2062476 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrllrlrrllllrl : start.l.r.r.r.l.l.r.l.r.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1b36366c3666ccd86cd82d6c6cd86d36c1366b1ad626cd6359ab416cd8da4d99b1b3608cdb1b1b3586b59b0d96c1b635b0e741b358b6c5359ab46b356a0da5b589b36366c064d96c5b3626d98b6cc45d2db135a26cd58d9ab0d66c6cd8d986ccd8d82b66c5b3626b662d6c446cd8b66c4da5b623696d89ad0d9ab1b3561b36366c6cc366c16cd8d9b0d6cc6b6088da5b626b46b4d86cd8d35a6b60b5b45b216b62d35d235a6d0d69ad8d9b05b39b4226b4d8b593696b626b916cb5235c9b45b326b62d6c4e5d22d726b440
  decide +kernel

theorem part_lrrrllrlrrllllrr : start.l.r.r.r.l.l.r.l.r.r.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1cba4d68b5a64d6c5b36274b6c45d2db135a23a5b626b46b4d86cd8b536c5ad88db169ae4135a6c6cd874ba4d68b5a691b4cb64e9749ad16b4d88365a9ad362d646ccd8d69b46d309b336365a8d5b1acb640
  decide +kernel

theorem part_lrrrllrlrrllllr : start.l.r.r.r.l.l.r.l.r.r.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.l.r.r.l.l.l.l.r (by decide +kernel) part_lrrrllrlrrllllrl part_lrrrllrlrrllllrr

theorem part_lrrrllrlrrllll : start.l.r.r.r.l.l.r.l.r.r.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.r.l.r.r.l.l.l.l (by decide +kernel) part_lrrrllrlrrlllll part_lrrrllrlrrllllr

theorem part_lrrrllrlrrlllr : start.l.r.r.r.l.l.r.l.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x6ad4d5a8d9b0da5ad89cba45b2d9235c9b45b4c9b62d6c4e9748b9749ad10d9b1b361ab94d5a8d5a1b36366c39749ad16b4d20d96ca6cb636996c86cb64d99acd80d69b3616b9365b6096b4b49b34dc68a9b36366c2d6d86ccd84b5b1ad85d3a24d9b1b361b636366b056cd366c365a6cd8286b935b0b7912d6936696cb6494d6c6b6174e8974ba4d689b6358d9ac3666cd86ce366c0ad69b3616cdb2241b8b64b64d696a5365a59ad282
  decide +kernel

theorem part_lrrrllrlrrlll : start.l.r.r.r.l.l.r.l.r.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.r.l.r.r.l.l.l (by decide +kernel) part_lrrrllrlrrllll part_lrrrllrlrrlllr

theorem part_lrrrllrlrrllrll : start.l.r.r.r.l.l.r.l.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6
  decide +kernel

theorem part_lrrrllrlrrllrlrl : start.l.r.r.r.l.l.r.l.r.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6d34d9b60db1b8356a6b46b4db1a0e4cd6c9ad8d9b06d35b0d9b6072b694d9728d6a6b906cc636c6cd86d36c1cda39c1ad9399b1b360d9b1a6b6366c06cc66cd8d9b0d731b37036c6b61d36c0d96d29b2db11ad9399b1b8d80d98c366d345ad396d21b4d68b66b119b4d366d839b1b835a9ad1ad36c68364c6d8b53a5b6239749ad0d69ad8d9b05b34b7443356a6d8b5b11d2d35c86b64d9b1c8b5a6d8d110
  decide +kernel

theorem part_lrrrllrlrrllrlrr : start.l.r.r.r.l.l.r.l.r.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1b4b5b1365ad88e5b49ad90da6d8d9b05b2d365ad88335a6d8d9b05b62d4da5ad886b64d9b1a2d69b6366c118e96d89ae45ae4da26b62d9b135b16b622db16b6272e911ad8b66c4e96d88e5b49ad0d9b16ca6b62d9b11ad8b66c4da5b6208d726b46d31b2d396d235c9b4174b4d7235c9b4356a6d8b5b11cb4d7209b32d9b0d749ad16d3235a6c5b274b6c4d68b5a6c40
  decide +kernel

theorem part_lrrrllrlrrllrlr : start.l.r.r.r.l.l.r.l.r.r.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.l.r.r.l.l.r.l.r (by decide +kernel) part_lrrrllrlrrllrlrl part_lrrrllrlrrllrlrr

theorem part_lrrrllrlrrllrl : start.l.r.r.r.l.l.r.l.r.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.l.r.r.l.l.r.l (by decide +kernel) part_lrrrllrlrrllrll part_lrrrllrlrrllrlr

theorem part_lrrrllrlrrllrr : start.l.r.r.r.l.l.r.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6b4d68b5a6d135c9ad916cb648d6c9ad91ae4d686cb4d96d88d6c9ad90635729ab51ad361b2da4e5b622d96c91cba4d68b56a6d0db16b626d8b5b1172da4d7220d969b1ad29b4cb64d69ad16d321ad8cd64d69b1ad362d90366d85ad1b299cd8e70d9b0d69ad1b35b034c6cd6c2d9b61357235ad14cd6c6cd85b6366c26d35b0b69b611ad366c6cd82d69ad366c1186cb7135a36533745b89ac6b6490c
  decide +kernel

theorem part_lrrrllrlrrllr : start.l.r.r.r.l.l.r.l.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.l.r.r.l.l.r (by decide +kernel) part_lrrrllrlrrllrl part_lrrrllrlrrllrr

theorem part_lrrrllrlrrll : start.l.r.r.r.l.l.r.l.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.r.l.r.r.l.l (by decide +kernel) part_lrrrllrlrrlll part_lrrrllrlrrllr

theorem part_lrrrllrlrrlrlll : start.l.r.r.r.l.l.r.l.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6
  decide +kernel

theorem part_lrrrllrlrrlrllrlll : start.l.r.r.r.l.l.r.l.r.r.l.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6cd8d9b1b360ad9b1b36366c14d99b3636615b3366c6cc28d6cd3615b3366c6c29b662b6cc50d9b1b361cb66c16cd8d9b0e5a26cd8d9a366c6cd82d9b1b361b36366c116cd8d6366c6cd82d9b1b3472d13666c6cd8d9b05b336366c6cd822366c6cd8d9b05ad3635b3609b33666c2d99b34d6116b669b0b666d6136cc5b66226cd8d9b0e5a35b361cae4366c6b1b36366c1b36366366c6cd80ad9b1b31ad16cd8d9a39689b336366c6cd82d99b1b36366c110
  decide +kernel

theorem part_lrrrllrlrrlrllrllr : start.l.r.r.r.l.l.r.l.r.r.l.r.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1b38db0b66c6c4d9c6cd85b36366c6cd08e66d85b38d89ccd9b0b66c6b4d8436c6b1b356a1b36366c6cd8366c6c6b416cd8d8db1ac3671b3635a1b3635b360238d9b1b1b35686ce3669b0d9b1ad9a05b38d8db1b0e66cd86ccd9a6c09b35a2d66b44d9a6c6b46b66c35682db1ad1b35a26cd8d6cd8366c6c6b4118
  decide +kernel

theorem part_lrrrllrlrrlrllrll : start.l.r.r.r.l.l.r.l.r.r.l.r.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.r.l.r.r.l.r.l.l.r.l.l (by decide +kernel) part_lrrrllrlrrlrllrlll part_lrrrllrlrrlrllrllr

theorem part_lrrrllrlrrlrllrlrl : start.l.r.r.r.l.l.r.l.r.r.l.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd9c366cd835cc6ce7036c6b98763b0366c6c6cd8d9b06cd8d9b0d9b1b3606cd8d9b1b360d69b1b36366c06cd8d9b1b360d9b1b36366c0e71b36361b38d9b1b340366ac6cd5a86b6366c0e66b361b38d9b1ac1b3670d9b3606cd9c366cd83731ae701b36366c35c8d6cd872d4366c6b46cd8d9b06cd8d9b0d9b1b360366c6c6cd8d9b06cd8d9b0d5b3606cd8d9b1b360d66c6cd8d9b006b6366c35a0
  decide +kernel

theorem part_lrrrllrlrrlrllrlrr : start.l.r.r.r.l.l.r.l.r.r.l.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6cd9c399acd835cc6cd9c0db1ae61b4db0366c6b1ad46ad35a86cd8d9b1b360d9b1b1ad9b01b38d9b1b343666c6ad0e66b4d86ce366c6b00d96c9ae4366c6b661b336356873366c3671b34d81b366c3671b34d835cc6cd9c06d8d98d6cc730e9b31b639835b346ad46b35a26cd8d9b1b360d9b1ac6ad01ad935a0
  decide +kernel

theorem part_lrrrllrlrrlrllrlr : start.l.r.r.r.l.l.r.l.r.r.l.r.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.l.r.r.l.r.l.l.r.l.r (by decide +kernel) part_lrrrllrlrrlrllrlrl part_lrrrllrlrrlrllrlrr

theorem part_lrrrllrlrrlrllrl : start.l.r.r.r.l.l.r.l.r.r.l.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.l.r.r.l.r.l.l.r.l (by decide +kernel) part_lrrrllrlrrlrllrll part_lrrrllrlrrlrllrlr

theorem part_lrrrllrlrrlrllrrl : start.l.r.r.r.l.l.r.l.r.r.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b62b5cc53a574a395d29ad4366ce17336c26b9c2e66cd845ad9c2b5b3853b315b662835ce15ad9c29d2bb31474aea5356a1ccdb0b671b1399b3616ccd9b08b5b385b33626d8b5b3110d6a6b46cd86d98adb314e95d28e574a6b506ad4d68d69b0d6cc56b59b0a74ae9474ae94d5a80
  decide +kernel

theorem part_lrrrllrlrrlrllrrr : start.l.r.r.r.l.l.r.l.r.r.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6cd9c2b66cd853673856cd9c28d9cc56cd9c29ae62b5ce143671acd85b3636273366c2d9c6cd845ccd9b0b671b61366ce1738d9b088d9b3616ce3626ce62e66cd845b3670b99b6135b16b9c226cd8d8db1ad0e66cd86ce3669b02b671b61b6361b366c399b36050d73856b670a74aec51d2ba535a86ce35a6c2b671b363614d99ad3615b33669b0a399b3615ccd69b0a6b59b0ad6b36141ad9c2b66cd853b15d98a3a576629ab50d9c6cd8d615b36366c6cd0a6ccd9a6c2b666cd35851b335a6c2b666cd3614d6b3615ad66c280
  decide +kernel

theorem part_lrrrllrlrrlrllrr : start.l.r.r.r.l.l.r.l.r.r.l.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.l.r.r.l.r.l.l.r.r (by decide +kernel) part_lrrrllrlrrlrllrrl part_lrrrllrlrrlrllrrr

theorem part_lrrrllrlrrlrllr : start.l.r.r.r.l.l.r.l.r.r.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.l.r.r.l.r.l.l.r (by decide +kernel) part_lrrrllrlrrlrllrl part_lrrrllrlrrlrllrr

theorem part_lrrrllrlrrlrll : start.l.r.r.r.l.l.r.l.r.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.r.l.r.r.l.r.l.l (by decide +kernel) part_lrrrllrlrrlrlll part_lrrrllrlrrlrllr

theorem part_lrrrllrlrrlrlrl : start.l.r.r.r.l.l.r.l.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6
  decide +kernel

theorem part_lrrrllrlrrlrlrrlll : start.l.r.r.r.l.l.r.l.r.r.l.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6cd8d9b1b360ad9b1b36366c14d99b36366856ccd9b1b30a35b3256b669b0a6d92b6cc50d9b1b361b3615b36366c366c6cd829b36366c36c6c2b66c6cd86cd8d9b051b3364d9b1b360ad96c9b3366c14366c6cd8d9b056cd8d9b1b360a6ccd9b1b30ad99b36366146b669b0ad6cd3614db315b66286cd8d9b0d9b1b360b66c6cd872d9b04d9b1b361b36366c16cd8d9b0d9b1b3608b66c6cc6cd8d9b056cd8d98d9b1b360a6cd36366c6cd82b669b1b36366c140
  decide +kernel

theorem part_lrrrllrlrrlrlrrllr : start.l.r.r.r.l.l.r.l.r.r.l.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1ccd9b0ae66cd8539c6b63615b38d9b1b0a367315ccd9c29cb662b99b4d850d9c6e16cd8d89b4d8d9c2d9b1b1b36366c1172d399b0b972738d9c12399b3616ce36c2738d9b0b671ad36116cd9c2e71b61399b3616ccd9b089b363636c6b0d9b1b36366c1ad36366c6cd80ad9c6c5b363626cd8d9b1b360b5b1b1b36366c110
  decide +kernel

theorem part_lrrrllrlrrlrlrrll : start.l.r.r.r.l.l.r.l.r.r.l.r.l.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.r.l.r.r.l.r.l.r.r.l.l (by decide +kernel) part_lrrrllrlrrlrlrrlll part_lrrrllrlrrlrlrrllr

theorem part_lrrrllrlrrlrlrrlrl : start.l.r.r.r.l.l.r.l.r.r.l.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6b4d8d9b1b360ad69b1b36366c14d9b1ad86cd8d9b056cd8d6c366c6cd828d9b1b36366c15b36366c6cd829b36358d9b1b360ad9b1ac6cd8d9b050d9b1b361b36366c16cd8d9b0d9b1b3609b36366c366c6cd82d9b1b361b36366c11b36366c366c6cd82b66c6cd86cd8d9b05366c6cd86cd8d9b056cd8d9b0d9b1b360a0d69b1b36366c15b3636366c6cd829b3635a366c6cd82b66c6b46cd8d9b051b36366c6cd82b69b1b36366c14d6c6c6cd8d9b056cd8d8d9b1b360a1b36366c366c6cd8366c6cd872e4366c6cd86cd8d9b06cd8d9b0d9b1b360368d9b1b361b36366c16cd8d9b0e5b3609b36366c366c6cd82d9b1b361b36366c110
  decide +kernel

theorem part_lrrrllrlrrlrlrrlrr : start.l.r.r.r.l.l.r.l.r.r.l.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1b38d9b1b0b66c6d9b04d9c6b4d85b36366c6cd822e66cd85b38d9b1b09ce366c2d9c6b4d844d9b1b1ad1b36366c35a1ad36366c6cd8366c6b46cd8d9b01c6cd8db360d9b1b1ac366c6cd8d9b06b4d8d9b1b36028d9b1b66c1b34d8d61b38d9b1b0d9b1b36366c056ce366c6c2d9b1b13671b3616cd8d9b1ad089b36366c35a8d69ad4366c6c6cd8d9b06cd8d9b0d6cd80cd9b1b1ac6d9b0d5a1b36366c6cd8366c6c6b66c050
  decide +kernel

theorem part_lrrrllrlrrlrlrrlr : start.l.r.r.r.l.l.r.l.r.r.l.r.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.l.r.r.l.r.l.r.r.l.r (by decide +kernel) part_lrrrllrlrrlrlrrlrl part_lrrrllrlrrlrlrrlrr

theorem part_lrrrllrlrrlrlrrl : start.l.r.r.r.l.l.r.l.r.r.l.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.l.r.r.l.r.l.r.r.l (by decide +kernel) part_lrrrllrlrrlrlrrll part_lrrrllrlrrlrlrrlr

theorem part_lrrrllrlrrlrlrrrl : start.l.r.r.r.l.l.r.l.r.r.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6d8ba539748d69ad0d7315b398a6b9c2b5ce146d8adb14e95d283a56d8a74b946b535a1b39c2b66ce14d6ce15ad9c28dcc56b9c29d2bb25035a6b635b06d8ce9d06d98adb314da96d6239749ad06b4d63674c36cc56d98a6d62e9474b94d680
  decide +kernel

theorem part_lrrrllrlrrlrlrrrr : start.l.r.r.r.l.l.r.l.r.r.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b62b6c536c56b98a3695b629ad68b6c50d9b38573366c29ccd9b0ae66cd851b39c2b66ce14d9b3856cd9c2835cc56ce70a6b98ad9ce146d8ad7314db15b98a1ccd9b0ad9c6b4d85399b3615ce35a6c28d9b38573366c29b366c2b99b36140d672e45ae70a6e5a2dcb446d4b6a4d9b1a1ce369b0ae71ad3614d9c6cd8d6856ce366c6b428e66cd8573366c29acd65b22d6b36141ae70ad738536b45d28dac5d29ad0e71ad3615ce35a6c29b335b1b42b666cd8da1473366c2b99b3614d6b3615ad66c280
  decide +kernel

theorem part_lrrrllrlrrlrlrrr : start.l.r.r.r.l.l.r.l.r.r.l.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.l.r.r.l.r.l.r.r.r (by decide +kernel) part_lrrrllrlrrlrlrrrl part_lrrrllrlrrlrlrrrr

theorem part_lrrrllrlrrlrlrr : start.l.r.r.r.l.l.r.l.r.r.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.l.r.r.l.r.l.r.r (by decide +kernel) part_lrrrllrlrrlrlrrl part_lrrrllrlrrlrlrrr

theorem part_lrrrllrlrrlrlr : start.l.r.r.r.l.l.r.l.r.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.l.r.r.l.r.l.r (by decide +kernel) part_lrrrllrlrrlrlrl part_lrrrllrlrrlrlrr

theorem part_lrrrllrlrrlrl : start.l.r.r.r.l.l.r.l.r.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.l.r.r.l.r.l (by decide +kernel) part_lrrrllrlrrlrll part_lrrrllrlrrlrlr

theorem part_lrrrllrlrrlrrll : start.l.r.r.r.l.l.r.l.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1b638
  decide +kernel

theorem part_lrrrllrlrrlrrlrl : start.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6b6366c369ad839b61b83a731d3a1b36366c35cc6cd9c035ad1ace57286cd8639a6ce6366e06cd8d9b0db1b360733b18ecc73983a729d8e81b635ab439b08da6d87386e31b336c366c6b0d9b3873359b035cc6cd9b06d35cc06cd68b5a72b944d96d886cd9c399b60db1b3660db1ae61cda0e6cc76346cd8dac359b1ac1b38d6c36c6b4366ce1b335a6c03696cd689b2d90369ad873686e361ae5366e1b360db1b361b4d7301b8e1b1b36366c36c6ce60da6b61cda0e5729d3946b64d9b1ccd80e6c6c361b8d8d8d731b36c1b635cc1b36c39b40d9ab46b4d56a872d90d6c6cd9c1b4db0736c39c1b2d9ac4e66ccd86cd8d60d9b86ccd86b98d9b380736361b80
  decide +kernel

theorem part_lrrrllrlrrlrrlrr : start.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1ae6366c369ad82db16cd89b2db10e66c6cd86ce6399b605ad8d9b0db1ae608d8d9b1b3706d35b06cd6c3706cb94e66d86e360d9b1b361ad8d9b3806d8d86c36c56ce629b62b6c51b4adb14d95b6286cd9c2d99b6135b16cd9c22d6c5b3709b62d9b111b3662e66d84db16ce622db16cd9c26cb5b113666d86d8d61b366399b36056cdc3671b0d6c6cd9c0a0e5b626b645ab65357286d8b66c4d96b622d96d89cb6911ad8b66c4da5b3623696b626cb6c4366c6c9ad8d9b816b6366c369ad82361cada5365b28d9729cb90db15ae629b62b6c51b2b6c53656d8a0db15ad8a6d2b6c51b2b6c536974a1ae62e66c4db16ce622db16cd89b2d6c440
  decide +kernel

theorem part_lrrrllrlrrlrrlr : start.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r (by decide +kernel) part_lrrrllrlrrlrrlrl part_lrrrllrlrrlrrlrr

theorem part_lrrrllrlrrlrrl : start.l.r.r.r.l.l.r.l.r.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.l.r.r.l.r.r.l (by decide +kernel) part_lrrrllrlrrlrrll part_lrrrllrlrrlrrlr

theorem part_lrrrllrlrrlrrrl : start.l.r.r.r.l.l.r.l.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1cd8d8
  decide +kernel

theorem part_lrrrllrlrrlrrrrl : start.l.r.r.r.l.l.r.l.r.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1cda370d98d9b1b361ae6366e06d36c39b40e5b26b435cc6cd86d35b07368dc1ce639cc366c726b98d9b8072d935a0dc6c6c6b98d9b3836c6b98366d873681b358d9ab50db1ad81b4d730e6d0dc6c3666d86cd8d86cd9c3666cd8d81ae6366d836c6b980d9b1b3586b90396d26b646b935a1b4d6c366d82dc6e11b1b635b0d9b60b96d89cb690d69ad8d9b05b634da6d82386d2b6c53695b628d5ca72b6943696cdc26b4b673845ada2db1236c5ae626d8b5b116d2b6c53695b6286cdc399b0d731b36702b7316cd89ad8b6738440
  decide +kernel

theorem part_lrrrllrlrrlrrrrr : start.l.r.r.r.l.l.r.l.r.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6ae535728d5a9ab50da5ad89b2db1172da4d6c88da5ad89cb69172b694e56ca1ad8e66c36c6b982b696b626cb6c4435729b2e51ad4d6c86d2b6c53695b628e56d29cada5072b694e56d28e5729b2e50d7315b36629b62b5cc51b4adb14da56d8a0356a6b51b4d686ae535728d5a9ab506ae5356a356a6b50e5b49ad916ae5357281ad366c68d69ad8d9b035729b2e51ae4d6c835a9ad91ad35a1cada5395b4a35729b2e500
  decide +kernel

theorem part_lrrrllrlrrlrrrr : start.l.r.r.r.l.l.r.l.r.r.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.l.r.r.l.r.r.r.r (by decide +kernel) part_lrrrllrlrrlrrrrl part_lrrrllrlrrlrrrrr

theorem part_lrrrllrlrrlrrr : start.l.r.r.r.l.l.r.l.r.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.l.r.r.l.r.r.r (by decide +kernel) part_lrrrllrlrrlrrrl part_lrrrllrlrrlrrrr

theorem part_lrrrllrlrrlrr : start.l.r.r.r.l.l.r.l.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.l.r.r.l.r.r (by decide +kernel) part_lrrrllrlrrlrrl part_lrrrllrlrrlrrr

theorem part_lrrrllrlrrlr : start.l.r.r.r.l.l.r.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.l.r.r.l.r (by decide +kernel) part_lrrrllrlrrlrl part_lrrrllrlrrlrr

theorem part_lrrrllrlrrl : start.l.r.r.r.l.l.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.l.r.r.l (by decide +kernel) part_lrrrllrlrrll part_lrrrllrlrrlr

theorem part_lrrrllrlrrrll : start.l.r.r.r.l.l.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1b335b0b66ac4db25ad988e5b49ad0d969b4cb646cb536656c86b36366c6b0d66c6cd8d9816cd62d9b2c4db25ad988359b2d16acd96a26b62d9b11ad8b5ac4d721b32d936695b323666c6cd8b6644d66cb51ab4d65b20b59b2d1ab3656a1ad8d9ac10
  decide +kernel

theorem part_lrrrllrlrrrlr : start.l.r.r.r.l.l.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1b36369b1b0b666c6cd8b661359b2d1b2d3596c82d9cb16b6629ad8b5ac435a6b46cc6b39b0b66c45b3362d69b0d9b316cd889b34b64d726b45b348d69b1b1cda362d69b045b336662d9b1b34b61359b2c6cb4d96c8235a6c6c6cd8b5a6c16b4d68da6c366c5b36226cd3666c2d99b1ad36366116ccd9b0b66c6d36361366ac6b66226ce6d0b5a6b435a6b6345b3988b5a6c5b3626b64d68b5a6c44d69b1b31b4cdc2d69b4172d35a35a6c369b4c5b36222da6c6c6cd8b6616b4da366366c5b36226ccd99b0b666c6b4d8d6110
  decide +kernel

theorem part_lrrrllrlrrrl : start.l.r.r.r.l.l.r.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.l.r.r.r.l (by decide +kernel) part_lrrrllrlrrrll part_lrrrllrlrrrlr

theorem part_lrrrllrlrrrrll : start.l.r.r.r.l.l.r.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1ad32d9b0e96d89ad16b4d88d69a5b326d8b5b135a2d749b10d9b1ac6b4d8d9b06cd8d98da65b20d9b1ac6ccb646cb535a65b21b33669b0d9b1b34d60399b16cd89b62d6c46d8b5b135a1b36366c399b61b4d82d9b1b361b6635b045b3634db1ad82d6c5b36272e90d96c9b336366c16cd8e4d6c6b6089cba4d68b5a6935b16cd89d2db11762db135a23a5d26b45ad349b36366c3a760adb16d89ad1072e9368b5a64d6c5b36274b69174ba4d688e96d89ad1ad361b3634e9b60b6c5a6b413596c9ae4d8b6991b32d935d26c5ad3202
  decide +kernel

theorem part_lrrrllrlrrrrlr : start.l.r.r.r.l.l.r.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6cd8d9b0e5729ab51ab5360d69b1b361cba4d68b5a690d9a6c6cd8d9b06cd358d9b1b360359b1b3636686cd36366c6cd81b3359b0d99b336035cc5adc274ba45d2e935a2738d8b71b1399b3616ce366c22e66c5ccd89b662d6cc446b70b66c4e96d88ba5b626b44dc6c6cd873366c399b0573362d9b135b316b6221cae5356a356a6c35b33615ad99b0a6d98adb314792bb314e5728395d29ab51ab5361ad66c2d9b13a5b622e97626b441ad362d9b0db16d89ae45ae4d688d69b16cc9b62d6c4e5d22e5d26b44366c6cd1ab5356a35a6c1b36366c35a6c5b3202
  decide +kernel

theorem part_lrrrllrlrrrrl : start.l.r.r.r.l.l.r.l.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.l.r.r.r.r.l (by decide +kernel) part_lrrrllrlrrrrll part_lrrrllrlrrrrlr

theorem part_lrrrllrlrrrrrll : start.l.r.r.r.l.l.r.l.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrllrlrrrrrlrl : start.l.r.r.r.l.l.r.l.r.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6b6366c366d8366d86e0d6c9b36346cd8d36c6cd80d2d9b1b26ce6366c1ad8d9b0da6b6072b6c5365b62365b49b363641c9366c5b3626b62d9cc46b62d9b13696b621b36366c3673873360b66c6cd86b6366c116cd8d936731b360b66c6cd86d8d6c1365b627336366c16cd8d9366e1b36088d6c5a9b62d9b11b4b66c4e5b621ad35b1b360b5b1a6d8d9b045ad9366c6cd82d9b16a6b62d9b10d6c9ad916b64d9b1a226d8b5b135c8d726d0d9b16cd89ad8b66c46d8b5b135d20b5b16cd89d2db11d2db135a1b36364d6c6cd82d9b16a6d2d6c410
  decide +kernel

theorem part_lrrrllrlrrrrrlrr : start.l.r.r.r.l.l.r.l.r.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6d8b66c4d96d88d96d89ae4366c5b3626d8b66c46d8b66c4d96b620b66c5a9b62d9b11ad8b66c4da5b621ad9366c6cd82d9b1a6d8d9b044e574a6ad46ad4d86d8b66c4e5b622e96d89ad11b4b6c4d68b5c9b1366c5b3626d8b5b116d8b5b135d220e5d26d16d326d2d6c4e5b48b96d26b446d2d6c4d7235d26d0d9b16a6d8b5b11b62d6c4d74826cd8d9b0d726c5ad360da65b361cb6935a2d69a40
  decide +kernel

theorem part_lrrrllrlrrrrrlr : start.l.r.r.r.l.l.r.l.r.r.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.l.r.r.r.r.r.l.r (by decide +kernel) part_lrrrllrlrrrrrlrl part_lrrrllrlrrrrrlrr

theorem part_lrrrllrlrrrrrl : start.l.r.r.r.l.l.r.l.r.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.l.r.r.r.r.r.l (by decide +kernel) part_lrrrllrlrrrrrll part_lrrrllrlrrrrrlr

theorem part_lrrrllrlrrrrrrl : start.l.r.r.r.l.l.r.l.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrllrlrrrrrrrl : start.l.r.r.r.l.l.r.l.r.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b2db1365b48e5b26b6435b1b361b635b05b36c366d822d6c6cd86d35b05b62d9b1365ad886b4d9b1b360b5b1a6d8d9b044d96d89b2da45b2b694e574a1ad8b66c4db16ce622db16b626d8b5b111b62d9b13696b622da5b6272db11366c6cd86b98d9b815ad8b66c4d6c5b36220d726b916b4d689b2d9365b22d6c9ad911b2db1365b62396c9ae436c5a9b62d9b11b2db1365b6209cae5356a356a6c365b6272db1172e935a2396d26b45ad3626d8b66c4db16b622e96d89ae440
  decide +kernel
