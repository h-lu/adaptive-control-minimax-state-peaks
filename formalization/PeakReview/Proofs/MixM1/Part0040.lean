module

public import PeakReview.Proofs.MixM1.Part0039

/-! Mixed root 1, leaves 785215 through 804764 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M1

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrlllllrrrrrrrrlr : start.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1b3b1d835d630d9b1b61b36366c1ba36366c366c6cd80b726c7638d9b1b360db1d86cd8d6c04ec761ad8ec1d633b1d81b36366c36366c6cd86c174bb1d0da366c6cd8d6c3608dd269ad366c3669b360e9ad05acd6c761b363b0763a3b1d809d2e9d0d8d9a6cd86c6b4c2d9a6cd8ec363b1d86c10e746c6cd86cd8d9b07334d9b0d9a6cd81b363616d8ec366c6cd839b1d86cd8d9b0366c6cd826cd8d9b0d8d9a6cd86cd366c0d9b1b0b66c6cd86c6cd8d9b0d86cd8d9b046b4e6c36c69b6360e9ad0d936c761b36366c1d8ec35b1d81b36366c36360b669b361b1ad36686c9b36366c36366c6b61b36366c0da6c10
  decide +kernel

theorem part_lrrrlllllrrrrrrrrl : start.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.r.r.l (by decide +kernel) part_lrrrlllllrrrrrrrrll part_lrrrlllllrrrrrrrrlr

theorem part_lrrrlllllrrrrrrrrr : start.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1d8b939d1aec70d6d8ec05b369b98237317626ccd9ad36c1ba0b5aec70d763b010d9b636173a6d09adb1d835b4ec0da761b1b0b731bc61e3363b1c6c11ae4dd382d9b4ec1b61b26ec70d763b03b1d86c6c10d69d8bc472d3b4d85d88762e4dc6d8d6c16cda6d82373a17626d3730e66c78cd9b1cd80b71b635b040
  decide +kernel

theorem part_lrrrlllllrrrrrrrr : start.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.r.r (by decide +kernel) part_lrrrlllllrrrrrrrrl part_lrrrlllllrrrrrrrrr

theorem part_lrrrlllllrrrrrrr : start.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.r (by decide +kernel) part_lrrrlllllrrrrrrrl part_lrrrlllllrrrrrrrr

theorem part_lrrrlllllrrrrrr : start.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r (by decide +kernel) part_lrrrlllllrrrrrrl part_lrrrlllllrrrrrrr

theorem part_lrrrlllllrrrrr : start.l.r.r.r.l.l.l.l.l.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.r.r.r.r (by decide +kernel) part_lrrrlllllrrrrrl part_lrrrlllllrrrrrr

theorem part_lrrrlllllrrrr : start.l.r.r.r.l.l.l.l.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.r.r.r (by decide +kernel) part_lrrrlllllrrrrl part_lrrrlllllrrrrr

theorem part_lrrrlllllrrr : start.l.r.r.r.l.l.l.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.r.r (by decide +kernel) part_lrrrlllllrrrl part_lrrrlllllrrrr

theorem part_lrrrlllllrr : start.l.r.r.r.l.l.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.r (by decide +kernel) part_lrrrlllllrrl part_lrrrlllllrrr

theorem part_lrrrlllllr : start.l.r.r.r.l.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r (by decide +kernel) part_lrrrlllllrl part_lrrrlllllrr

theorem part_lrrrlllll : start.l.r.r.r.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l (by decide +kernel) part_lrrrllllll part_lrrrlllllr

theorem part_lrrrllllrll : start.l.r.r.r.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x72ea4d68d69b436c786d8db0d9ad1b35a0e9b46d8d6c06ce7436c35ac6b586cd68d9ad06d36c35ac6b580763b0e9d0e71b0d9ad1b35a1ae91ad9ad0d683b1d8763b074e8e741b35a359cb43cc5e62366b46cd686b9016b66d3687370399ce36c6d83673a03656b46ce34d6cd61ad1ad35a023ac5d5a272d1cba4d686ce9d836e0d9ad1b35a1b35a359ad06d8d6b0d9ad1b35a0399cc739c1b35a36b60d69b435ad1ad61b35a359ad00ec71ce1d3b0e9d81ace5a35c8f172366b46cd6874bb10738e39c35c9b46b478b9033c66d368db1ad60dc6d3681b638db1b46b5a366b41ccdb1b601b8dc3670d9ad1b35a1ad1ad8d6c35a0e9d1d3b06cd86cd68d9ad0e97988d6b1b35a1ad010
  decide +kernel

theorem part_lrrrllllrlr : start.l.r.r.r.l.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x798bcc4eccd1766c688e9749cba435cdc36c1b35cda1d81b638da6d1ad8d6b06e369b6036e1e1b636c366b1b35a0e9b46d8d6c016e6378c35b39c36c1ccd9b4da1cdc023cc5e62766c6c2ecd8dc11d2e4ec5d88733b4d8760d74c3674e86dc1b35a366b0d66b46b35a0db1ad1b358d9ad01ccdb1b60d73835b1b46b4d68d66b41b3366b1ad802dd26d1d8e369b1ad8d6c1b369b603b1c6b5b1b43b3010
  decide +kernel

theorem part_lrrrllllrl : start.l.r.r.r.l.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l (by decide +kernel) part_lrrrllllrll part_lrrrllllrlr

theorem part_lrrrllllrrl : start.l.r.r.r.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1d99b30ba9353cb1766689ad0db1c6c9d3a366c1ad35a35a35c9359ad1ad35a1ae9c4d720733935a6b46b48738e4d6c9ad1ca26ce70e738369b35a1b535b21b4da369b40e746ce1b39c1b35a36746b435b89ad0d9ad1b35a1b535cc80e71ce1ce39c1af1c4d6ce88ec5d88da9ad91d2f3841d8e39c35b389ae4762e4068ea5d26a74e3670d69ad1ad1ad35a0d5ad28e56b4a48
  decide +kernel

theorem part_lrrrllllrrrl : start.l.r.r.r.l.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6d69b60bc4f33453b385e9c2771b1b360bccd10da71b49b36369b41ad3635a4d69b46b64d6816b64d5b226d38da4d6c9ad1ad229ccd9b0d738366c6b4d686ccd69b40bb31d986b69a35b3604d9b46d368738da6d06b64d6c8d5b389ad0d6a6b46b64d73205b636369c35a6b46c6b4d6820
  decide +kernel

theorem part_lrrrllllrrrr : start.l.r.r.r.l.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6b9c6d8e1b3a740b5ae4d9ce04f38d39c6c179c688ed8ec176c709ec746c6e360bd3a3639c6c10e9b46b58db06cda6d81b638da6b46cda0da71ad35a366b40d69cb46b4d720d9ac6cd9b1b606b35a35a6b4074ce4dc6d8db03671acd4d9ad06d6a1ad26cd9b1b60e66b58ec0d69ad1ad35a01b35a368da4db1ad61b358da0d69b2e46b646b5a49ad35a35a72d0d6d8e26b6761035ac6c6d26b67135a35b2417370db0db1ad86cd6366b41b4da36c6b603673a1b61adb1c35d8c359ad1acd6836c6d1ad635ad00da6d86b6366c1ce36c6d81acd68d66b435a6b46b4e5a0d9ac6cd686b35a359ad01b636c366b1b3583a746d8db035a6b46b4e5a1ad36968d6ce21b35a359ad0d69ad1ad35a008
  decide +kernel

theorem part_lrrrllllrrr : start.l.r.r.r.l.l.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.r (by decide +kernel) part_lrrrllllrrrl part_lrrrllllrrrr

theorem part_lrrrllllrr : start.l.r.r.r.l.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r (by decide +kernel) part_lrrrllllrrl part_lrrrllllrrr

theorem part_lrrrllllr : start.l.r.r.r.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r (by decide +kernel) part_lrrrllllrl part_lrrrllllrr

theorem part_lrrrllll : start.l.r.r.r.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l (by decide +kernel) part_lrrrlllll part_lrrrllllr

theorem part_lrrrlllrlll : start.l.r.r.r.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6cdb1b8399cd8db036c786c6cd8e6c366c6cd80da70d7386cdb1b81ccd8db1e1b072366c6cd86c6cdb0d9b0d9b1b1b3606cd68d69ad05b36366c6cd86c366c6cd68236d1ad686cdb06b5a366b60d6c6b681ad8d736370366c6cd8369b986b6366c0d9b1b361b36366c1b36366c366c6cd806cd9b0d8d6d1b0d9a366c6cd86b66c1b36366c3686cd8d9b0da369b406cc7368dc36c6d86d36c0db46d36c1b35b41ad8d9b0d9b1b360da6b61ad366c036c6c6d361b1ad8d9b0da369ad86c3668346cd6c36366b46c39c9c8d9b1b361b36366c1b36366c36cd81b36366c35a36cd86b40e69c9e393c46e369c3c7236c6ce1b63902d9b1b1b361ad1b36366c368d6c6cd86c39c9c86b4e5c8e72726d8e4db1810
  decide +kernel

theorem part_lrrrlllrllrll : start.l.r.r.r.l.l.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1b36366c366c6cd8366c6cd86cd8d9b0366c6cd86cd8d9b06cd8d9b0d8366c6cd86cd8d69b06cd8d9b0d9b1acd81b36366c366c6cd8366c6cd86cd8d9b00d6cd86b46b4da1d8bb11b3635a6b0d5ad2366c6b4d86b6435a9ad46b4d6a02d9b1b361b36366c1ad8d9b0d86cd366c36366c1b36366c366c6cd8366c6b61b36366c0d9b1b361b66c1b34d9b0d81cb4e5c8d6a6b51ad35a1d8bb104
  decide +kernel

theorem part_lrrrlllrllrlr : start.l.r.r.r.l.l.l.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x738db1b60d9cda0d9b1b361b36366c1ad8d6c366c6cd80da6d1b636c1b369b41b3639b1e1b0d9b1b35a0d6c6cd86cd8d9b00d6c6b61b36366c1b636c366c6cd81b36366c35a366c6cd86b41b36366c366b1b35a0db1ad86cd8d9b0359ac6b4d686b3635a6b41b36366b435ad35a00b6c761b4db0d6c6b60d9b46d36c06cdc36c36c6d1b36366c1b4d8db1ad806d368d6c6b60d9b0d9b1b361b46cd8369b46b635b0738da6d81b36366c35a366c6cd86b404
  decide +kernel

theorem part_lrrrlllrllrl : start.l.r.r.r.l.l.l.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.l.r.l (by decide +kernel) part_lrrrlllrllrll part_lrrrlllrllrlr

theorem part_lrrrlllrllrr : start.l.r.r.r.l.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1ccd9b47360e6d86e1b368d9ad836c6cda039b46d86d36366c1ada366b60db1b368366cd86cd9b06cd68d80b66e38738d9b61cd81b8e366c6cd839b61cd86b68d8db1b01369b61b361ad8d8db1b06cd9b0d9b360d9ad1b35a0d9b31ad366c1b358dad01b36366c35a369b361b1b361cb905b36366c366c6cd835b46cd686b636c1b363636c6c0d9b1ad35a08
  decide +kernel

theorem part_lrrrlllrllr : start.l.r.r.r.l.l.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.l.r (by decide +kernel) part_lrrrlllrllrl part_lrrrlllrllrr

theorem part_lrrrlllrll : start.l.r.r.r.l.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.l (by decide +kernel) part_lrrrlllrlll part_lrrrlllrllr

theorem part_lrrrlllrlrlll : start.l.r.r.r.l.l.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1b36366c35a366c6cd86b4366c6cd86b46b4d6835a6cd1b26cd69ad0d9b341b3635366b1b3580da6c9b6391ad364d9b1c86d35b1a3669b302d9b1b361ad1b36366c3686d8e4db1a1b3635a6c35b30d9b1b361ad435b361ad61ad8d681b63936c7239b1c9cd8e4366c6d98d8736369c1b3635ac6c366c6d3804
  decide +kernel

theorem part_lrrrlllrlrllr : start.l.r.r.r.l.l.l.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x6cd8d69ac366c6c366c6cd86cd8d9b0366c6cd86cd8d86cd8d9b0d9b1b3603669b361ad1ad1ad26b4d68da6b46d35a1cb435a6b46cb641ad35a3668d9359b1ad35a1ad356a0366c69b3635a1b364dc721ad35a3535a9a8364d9b1b361b36366c1b36366c366c6cd81b36366c366c6cd8366c6cd86d9b01b358d69ad0d69b1ad35a0d9b1b35a1b3635a6b40d9b1ad35a1b3635a6b41b3635a6b0d9b1acd806b66c368da6d0e72730d66c6b4d686b51b3635a6b435a873635b361c39b1b58c068
  decide +kernel

theorem part_lrrrlllrlrll : start.l.r.r.r.l.l.l.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.l.l (by decide +kernel) part_lrrrlllrlrlll part_lrrrlllrlrllr

theorem part_lrrrlllrlrlr : start.l.r.r.r.l.l.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1b36366c366cda1b35b035b346cd9b06b635ad06cd68db1b360d6c6d35b00d6c6c6d8d86b46d366c36366b61b0e7273036639b1b61b36c366c1b4db0da6d0db1b3686d366c06cd8d9b0d68d9b1b1b6361ad068d9b46c6cda361b36366c1ad8d9b0d9b1b360db1b361b0d9b1b361b46d9b0da072d3c5c8e727346d8e4db1a05b363636c6c35a369ad86c6cda361cce435a72e473393c69e208
  decide +kernel

theorem part_lrrrlllrlrl : start.l.r.r.r.l.l.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.l (by decide +kernel) part_lrrrlllrlrll part_lrrrlllrlrlr

theorem part_lrrrlllrlrrlll : start.l.r.r.r.l.l.l.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1b3635a6c366c6b4d68366c6b4d86cd8d66c0d9b1b361ad46cd8d9b0d683c5c9ad1ad68bb44e5a1b8b935a369b45b3689e2e41ad358e5a6b435a6b46d8b7135a06cd8d69b0d9b1ad360d9b1b361ab66c035b26b646b64d6a1b362d9b11b362da6d16cd89b62f10d9b1738dc39c6e08d9b16e38e626b4b99cc435a6b586d31b4d6b082
  decide +kernel

theorem part_lrrrlllrlrrllrl : start.l.r.r.r.l.l.l.r.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlllrlrrllrrl : start.l.r.r.r.l.l.l.r.l.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1ad3635a6b4356cd88d5ad89ab690d5ac9b2d91ad4d6c8366d17362738b9c46b366c35a6c2d9b361b366c135a6b45b4d6b086cd8d9b0b669b4da1b34d9b061ce2dc4e5c8d6b1ad9a16d8db09b368b9b44366c5b368e6c366d1cd8306ccb65b89ad0d9a5b8d88d65b349b32e66c40
  decide +kernel

theorem part_lrrrlllrlrrllrrr : start.l.r.r.r.l.l.l.r.l.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1ad35a39c5b89ad0d69ac6cb4d6835a6c6b4d686b3635a6b40d9b1b361b36359b06cd8d9b0d9b1b36035a6b6616d35a26e2f11b3399b0f1c6c6cd8e6c360b56b1b34dc786c1369ad16cd6886d36c2da6d139b16e23669b8f0d86cd8d9b05b3399a366c6cd826b4d6b0b69ad107368b9b135a35a6ad985acd6b09cd8b710e6c5ce272e46b58d9b342d69ad984e6d1736206b4d8e5c9b0d69b1e2e4d60d66c6b4d86b4d8d69b00
  decide +kernel

theorem part_lrrrlllrlrrllrr : start.l.r.r.r.l.l.l.r.l.r.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.r.l.l.r.r (by decide +kernel) part_lrrrlllrlrrllrrl part_lrrrlllrlrrllrrr

theorem part_lrrrlllrlrrllr : start.l.r.r.r.l.l.l.r.l.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.r.l.l.r (by decide +kernel) part_lrrrlllrlrrllrl part_lrrrlllrlrrllrr

theorem part_lrrrlllrlrrll : start.l.r.r.r.l.l.l.r.l.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.r.l.l (by decide +kernel) part_lrrrlllrlrrlll part_lrrrlllrlrrllr

theorem part_lrrrlllrlrrlrl : start.l.r.r.r.l.l.l.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9ac6cd6835b1ad86cd8d9ac0d66b1ad35a1acd8d69ad06cd8d9ac366c6b4d680d9ac6d8e35a1acd68d69ad06b635b0d9ac6cd681ad371723969d9b0bb10f169b8bc46e742ec4d6d1ad9b05b8d6b420d66b46b4d686b4d68e5a7368bc40359ad1ad35a1ad358d69ad06cd8d66b435a1b3635a6b435b235ad3586b506b4e5a35a770bb10e5a78b91d8b9371ad685cdb08359ad1ad35a1ad35a35a78b90371726cb91b68d6cd82e6d84db1b616d36886cd8b66d1cd86cda39b046b4d68dc5c9cd8b710d9b16e38e71b8202
  decide +kernel

theorem part_lrrrlllrlrrlrrl : start.l.r.r.r.l.l.l.r.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlllrlrrlrrrll : start.l.r.r.r.l.l.l.r.l.r.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6cdb1b982dce84d9ad86b399b05ada35b3608d9b9c3705b369b9826b66c78366b4db035a6d86c6c2de31bb1c1b3636c761b04366d86cd85b68d6b609b635a2da6d846d38d93746b6360b66c6c6c9b363c786c366c10f169cdb0b744762e4e746b635b05b36c6d821cdb0bc4d9b45ce2371b635b05cda6d09ad399b0d9b1b360b66d86b366c1035ad1ad9a16d8db09b4db0b69b4473363670d9a6cd86cd366c0d9b1b0b66c6cd8db0e6c7381b36366c1366c6ce70d86cd8d85b34dc71b0d9b1b36086d362d9b44e6c5ce235b1a9ad9b0d9b05ad8d35b1ad821b368b9b139c5ce235a78cd986cd8d9b05b35b0d69b3609b366c366cd82d6b46b66c10e71b1b8d85ad9b0d9b360b5ad1ad9b04db1ad685b4db080
  decide +kernel

theorem part_lrrrlllrlrrlrrrlr : start.l.r.r.r.l.l.l.r.l.r.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6b4d68dd1789ce2dc435a6b4738b71371720d69ad1ad39686b4d68d69ad035a6b4738b64e5a1b2d9b11ad358d69ad0d5b3620
  decide +kernel

theorem part_lrrrlllrlrrlrrrl : start.l.r.r.r.l.l.l.r.l.r.r.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.r.l.r.r.r.l (by decide +kernel) part_lrrrlllrlrrlrrrll part_lrrrlllrlrrlrrrlr

theorem part_lrrrlllrlrrlrrrrll : start.l.r.r.r.l.l.l.r.l.r.r.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1b8db1af1e02d9b4db04d9b361acd9b05ada366cd82369b61b39b1b60e66b4d8db016e378c6bb1c09d8e36d8783b19d69b0eb036c6c6cd86cd8d9b06d8db0d8e9b46c366c6cd80b5e386e91cd8dc39c738366c6d86cd8d9b010d9ad86b399b05ada35b3609ad68d6cd0b6c6d8473369b1b83b1c6cd8d8d9b0366c6cd86c6cd8d9b0d9b1b3602d78e1adb1d81b63c3639b1d86c139c6c6ce1b58d8db1b0d9b1b3606cd8d9b1b361b05b36366c7361b3639c0d9b1b36083b1789b636c2e6d11ce6d0bb136673398f19b63b016b5b1af1c086e36c2e6d1369b45cd88da6d1ad8e66c16e36c6d826cd3c71b38366c6cd82d9ad86b4d9b040
  decide +kernel

theorem part_lrrrlllrlrrlrrrrlr : start.l.r.r.r.l.l.l.r.l.r.r.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1b35a366c3b172369ad1b35a1ad396d235a6b40f169b36c6f1c0b74da11dc2f13a6d1adb1d835cd8ec05b3731bc608366c7361ad1b36366c35a1ad3b17235a6dc2ec40
  decide +kernel

theorem part_lrrrlllrlrrlrrrrl : start.l.r.r.r.l.l.l.r.l.r.r.l.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.r.l.r.r.r.r.l (by decide +kernel) part_lrrrlllrlrrlrrrrll part_lrrrlllrlrrlrrrrlr

theorem part_lrrrlllrlrrlrrrrr : start.l.r.r.r.l.l.l.r.l.r.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1ad35a366d1b361cb435a6b472d39b45e20d9ad1b35a1ad35a35a6b40d69ad1cda2dc4e6c5ce21ad35a39c5b89ce2dc41ad35a3969cb90d69ad1cb4d680
  decide +kernel

theorem part_lrrrlllrlrrlrrrr : start.l.r.r.r.l.l.l.r.l.r.r.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.r.l.r.r.r.r (by decide +kernel) part_lrrrlllrlrrlrrrrl part_lrrrlllrlrrlrrrrr

theorem part_lrrrlllrlrrlrrr : start.l.r.r.r.l.l.l.r.l.r.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.r.l.r.r.r (by decide +kernel) part_lrrrlllrlrrlrrrl part_lrrrlllrlrrlrrrr

theorem part_lrrrlllrlrrlrr : start.l.r.r.r.l.l.l.r.l.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.r.l.r.r (by decide +kernel) part_lrrrlllrlrrlrrl part_lrrrlllrlrrlrrr

theorem part_lrrrlllrlrrlr : start.l.r.r.r.l.l.l.r.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.r.l.r (by decide +kernel) part_lrrrlllrlrrlrl part_lrrrlllrlrrlrr

theorem part_lrrrlllrlrrl : start.l.r.r.r.l.l.l.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.r.l (by decide +kernel) part_lrrrlllrlrrll part_lrrrlllrlrrlr

theorem part_lrrrlllrlrrrl : start.l.r.r.r.l.l.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6b6366c366c6cd8369b361b36366c0d9b1b361b36366c1b36366c360d9b1b361b36366c1b36366c366c6cd81b36366c366c6cd8366c6cd86cd8d9b00db361b46cda1b8b711b36366c35a35b361ad0d69ad1ad35a02d9b361ad8d9b06cd68dad81ad8d9b0d8dad86c1b36366c366c6cd8366c6cd86cd8d9b0366c6cd86d9b06cd8d9b0d81ad3972369ad1b4da1b62db104
  decide +kernel

theorem part_lrrrlllrlrrrr : start.l.r.r.r.l.l.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1ad8e66c366c6cd8369ad86b4d9b0366c6cd86cd8d9b06b4d9b0d69b360366c6e1b1b3636c366c6cd81b36359ac1ccd8f19b0d9b1b3606cd8d9b0d9b1b360d9b1b361b36366c0366c6cd86cd8d9b06cd8d9b0d9b1b3606cd8d9b0da35b1b361b06cd8d69b0d9b1acd8366c6cd86cd8d9b0366c6cd86b66c1b36366c35a02d9b46cd6c1b6366d06cd9b0d9b360d9ad1b36681ad8d6c366c6cd8369b61ad8d6c0d9b1b361b36366c1b36366c366c6cd806b4d9b0db360d9ad86c35b1b361b1b360d9b1b361b36366c1b36366c366c6cd81b36366c368d9b1b361b404
  decide +kernel

theorem part_lrrrlllrlrrr : start.l.r.r.r.l.l.l.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.r.r (by decide +kernel) part_lrrrlllrlrrrl part_lrrrlllrlrrrr

theorem part_lrrrlllrlrr : start.l.r.r.r.l.l.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.r (by decide +kernel) part_lrrrlllrlrrl part_lrrrlllrlrrr

theorem part_lrrrlllrlr : start.l.r.r.r.l.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r (by decide +kernel) part_lrrrlllrlrl part_lrrrlllrlrr

theorem part_lrrrlllrl : start.l.r.r.r.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l (by decide +kernel) part_lrrrlllrll part_lrrrlllrlr

theorem part_lrrrlllrrl : start.l.r.r.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1d2f24d7235a6b4369b46e636d8f016e36c6e608f317989d2f291cba4d686e6378c35b369b436c1b366d3686ce700b69b46ec70db63810d69b1b361cce6d1b60ec66b68d9ad8366b680d6c6ce34d82dce1ae6c6e0763b046b935a35a6c3b1c6d368d6c6b60dc6d8db01d8e36c6d86b6366b0738db1b601ce8d8d935a3a746e1b386b4d68d69ad016b66d3686d835b369b436c0db1ab5820
  decide +kernel

theorem part_lrrrlllrrrll : start.l.r.r.r.l.l.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x766c6cc2eccd9c13a5a3a976589ae436c6da781b363661d3a3b1b606b35a35a6b4359ac6b4366c6b35a1b36359ad01b9c38d93a761b635b035a6b46b91ad26b35a35a72d0d69ad1ae7101ce3939c738369ad1a9b35a35a0e71c9ad4d68d419b3b1d83738366c6cd86cd8d9ac1b635b0d9b1b360371d8ec1b3a741b35a366b4359ad1acd6835b1ad61b35a366b403b1d8763b0763b0e9d06b4d68d69ad0763b0ec70ec761d8ec0d69ad1ad35a1ae91ad9ad0d6808
  decide +kernel

theorem part_lrrrlllrrrlr : start.l.r.r.r.l.l.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1d9c68bb363644e5d239726b436d1cdb06cdd81ad9b0d9b360d6b46b5a06d8db0d6c6b60e9d1d8ec0d9b1b361b36366c1b36366c366c6cd8074ec37439d86c366c6cd83b1d87638763b0ec7606b66c368da6d017370f0db1ad86d36c0d9d3a1b61ad8d9b0d9b1b360da6d86b4d9b00dc71c9b1d8ec39d83a761b835a08
  decide +kernel

theorem part_lrrrlllrrrl : start.l.r.r.r.l.l.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.l (by decide +kernel) part_lrrrlllrrrll part_lrrrlllrrrlr

theorem part_lrrrlllrrrrl : start.l.r.r.r.l.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x79c763b06ce9d02dce36c6d83674e813bb0d8d9b05ec761b1d8ec3608ed8ec17731d82766c6cc2ecd8d9b043673a1b61adb1c35b63c0d9ad1b35a0da6d1ad8d6c06cda6d0db0d6cd8db06cd9b1b606d8f0d68d9b1b61ad06e6378c35ac6cd6806d8db0d9b1b358369b46b635b035a6b46b4d686b4d68d69e2e41b35a366b435a6b46b4d680d6c6b586cd63686d36c35b1ad81ad3968d69d2e435a6d8bb11ada7610d66b46b4d686b4d68d69e2d005ccdc6d36c1b39c0f19cda36c6d8366d3680d9b4da1b706b635ac366b46cd6836c6d86cd8d9ac06e36c6d836738366b1b35a1acd68d66b41b635b0d9ad1b35a008
  decide +kernel
