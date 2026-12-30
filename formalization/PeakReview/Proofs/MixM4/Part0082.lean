module

public import PeakReview.Proofs.MixM4.Part0081

/-! Mixed root 4, leaves 1611166 through 1630764 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrllllllrllrllllrlrrl : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6cdb30d673839d60eccc6d9c7306e0e7c1d3c1e71b5a0eb4d81d9b1b361d8eb03a7366c3c7680da6c763c1b33663b31e403ce3705dc709b8e742dc6f0479c6d36c0bcce7413b1b361d98ecd81a763b0ed1d6c0c1d2e4dc716ce23b8e177189d8ecd839d82f1d6c1bc10736370da6c6d8374e1b61cce70d9b1b360dc6b4d6c0359b347336399b00
  decide +kernel

theorem part_lrrrllllllrllrllllrlrrr : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x76668db33660e3a75863b33670de07366c6cd86e06cce6cd836669d3a0799b1b3639839b3363b1b36036cd8d86b366c6cd803b1db0768eb605e71cdb027366c3a760ce71cec1876c3b60eb61d6c0cf38db1b606366c6cd8766c3ccd81b31b36366c3ad8767303641ced0dc2f8939d86e16ec3623b61d9b078f05da6d86e09d9b0ecd83b1d82ecd8766c1d8ecd8106e36b60e6e835b31b66c1b8dad80d9b636c1ae9d06ce3670d9b1b360da6d86cd8d9b00d9b1ccd86ce639b0db1b98e1cf1c00
  decide +kernel

theorem part_lrrrllllllrllrllllrlrr : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.l.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.l.l.r.l.r.r (by decide +kernel) part_lrrrllllllrllrllllrlrrl part_lrrrllllllrllrllllrlrrr

theorem part_lrrrllllllrllrllllrlr : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.l.l.r.l.r (by decide +kernel) part_lrrrllllllrllrllllrlrl part_lrrrllllllrllrllllrlrr

theorem part_lrrrllllllrllrllllrl : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.l.l.r.l (by decide +kernel) part_lrrrllllllrllrllllrll part_lrrrllllllrllrllllrlr

theorem part_lrrrllllllrllrllllrrl : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1d6730d7435b66c1cccd8356c6b3361da63b3340eccd86d6d8db01ad9b1b30dadb1d01d93ad9b1b303b331db363601d4f6983b33175b1b03b63b1874bb300f1cb876c38738ed86b606d99b0dae9c0d6cd8d986f380ecc7b38d076668f6603ccc7cc1d99a2ed306f43a97403a9d99871b26d9b1b31d9b0ed03a7358eb476035a673398d9b06ccd3b31c0d99a7631b38d8e61d9b1a36cd8d98076668db660dd0e7463a7b30753e41d99ce0eb3981d9b0dc35b66c1ab600
  decide +kernel

theorem part_lrrrllllllrllrllllrrrl : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b363663b361d98366c6cc78eb036b635a1ad9b1b3035b363661ab66c6cd81d93b2c0ec6e6cda075a36db01b66c6cd873a0e6d9b0dc0758eb61d8766c3d33a700eccd1d6cd8d9b00eb4d68ec6cd81b666c9d3a00eccd3707369b06cce6cd83659ce06ccce98d99a730eb4d8766681d636dc0db3346dc0de1cf03ac75ad8d681d99a3da6c076b473a0e7a00
  decide +kernel

theorem part_lrrrllllllrllrllllrrrr : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x74ed83ac7b039d366c3cc7981d399e3c039ec1d3d81d99d366c0eb3980d6cd8d986cce6cd81d8f2d074b66d8da0d6ba7035b2746d8d9c6cd81ad3371b4d6c01ad9b1b30d6cdb1b60366cd8d9c1b674e80eb6361b99a6cd8d9b01b66c6cc37335b1ad800ec787663c1d3d83b1ec074f43b1e0ed8e61bc06ce6cd83667383b31b66683a5b9c1b6c1ad38e6b98369739c035b363661b39b3607663b3072dce0db9c0d699ace71ce06b5b636800
  decide +kernel

theorem part_lrrrllllllrllrllllrrr : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.l.l.r.r.r (by decide +kernel) part_lrrrllllllrllrllllrrrl part_lrrrllllllrllrllllrrrr

theorem part_lrrrllllllrllrllllrr : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.l.l.r.r (by decide +kernel) part_lrrrllllllrllrllllrrl part_lrrrllllllrllrllllrrr

theorem part_lrrrllllllrllrllllr : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.l.l.r (by decide +kernel) part_lrrrllllllrllrllllrl part_lrrrllllllrllrllllrr

theorem part_lrrrllllllrllrllll : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.l.l (by decide +kernel) part_lrrrllllllrllrlllll part_lrrrllllllrllrllllr

theorem part_lrrrllllllrllrlllrlll : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1b636730e6d0ce6e1b84d5c6da33711b2e3b1c9b6341ab95a8e59b6370b67106c9b3570e66e33836a6b960e436c6d872e4738da1b399a359ccd835b31c6cdb1c3730366c6cd61d336c700d9ce1ccd66c1ae98e674e81b26b635b0d6c6cd606cd8d9cc366e60d3a6d86b6c06b8d58e5b5872db035c6b87667383b39c03a746d69b43b3606b66c35b0e56cd8d9cc1ab71b80366d5a1b8366b46d8e369b1b3606b399b0d69d8e3980d671ae3586b358e5e1ae074e3a743c746d9b0ec0736361b358d9ac366b46cd9a00
  decide +kernel

theorem part_lrrrllllllrllrlllrllr : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1b398d9ce0d9ac6cd60d98e9b46b635b0366c6cd86d35b072738e9b6036c6b61cec1d3b0e1b38ece1e43b1b1ec3b806cd6d0dc1ae635ce0d9ac6cd681ccdb1b60db1b61ce8366cd1cce9c0e6c6c36c6d86b6366c0399d3b0738dc1b39a3678e0736361b636c366c6cd606ce63673a0d9ac6ce60dc70e9b46b635b01caf8761b670db606d98db60e740d699b3b1c1acd6359ac1b68e66cd8db0359ad1d8e35b1b600e9d871c9d38f8760f1b1d98db601b35a636c1ae635b0d9ad1b356a00
  decide +kernel

theorem part_lrrrllllllrllrlllrll : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.l.r.l.l (by decide +kernel) part_lrrrllllllrllrlllrlll part_lrrrllllllrllrlllrllr

theorem part_lrrrllllllrllrlllrlr : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x7998db38d838dca3ac6ce70d9ce0d9b31b366c076668d9b1b3986da366c074ec334f3878770ec1dc3b0ecc6d9b00db1b61ce8738c7398f38760ec71dc3b00738e34e71d8e1ce3b1b60367386e31b366c39c7380de636e0dd0e7461abb1c76636c1e636c37400
  decide +kernel

theorem part_lrrrllllllrllrlllrl : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.l.r.l (by decide +kernel) part_lrrrllllllrllrlllrll part_lrrrllllllrllrlllrlr

theorem part_lrrrllllllrllrlllrrlll : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1acd8d71ae0d9ac758dc0e9d1d8e873a0e718d9ad1b3586ad9a36839c6e361acd635c6b81cce9d0e9c763b01b8e1b358d9ac366b46cd9a03b3987367306ccec6c366676381ad36673836c9ad9b01ab968d5b370369e38d1ad9a3c787380d5ad1d3c6c7206b4da65ca356a6ccb9c710e741b3636c39c7386b1d38d8369b61ccd39c6c0dc731ad38dcc706cda701cbb0d70ece39c1cd67380ecd86e86ccec6cd83667380d6e361ad9b07335c6c3a761b835738d74072b99ce0e56cdc0ecc763b0e9e06b2e71b636c00dab46b4dc65ca1cda0d673361b636c366c6c6cd81ccd36cd871d8e0e66c6d98e3b1c00
  decide +kernel

theorem part_lrrrllllllrllrlllrrllr : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1ce3b1c39c6b8d70399d3a1d38f2740d98d9ac6cd61b35a366cd0399ce1ce39c1b63674e0726b635b0e5b3580d96d86adb074d9b1d3b03c5ae701cb6c396d83b363b1b381cd9a73806e63c8d9b1cd9b073a361ae9d1b035738d61adc6c1b38d9b1b0ec798738395b636c35ad801b58d72b50dc1ace66c35b1b61b98d8dc6c0e669b638e61ccd8dccc71b63806ad8d70d5ad6c1ab6c0d761ab874e6c7383c5b603a74798e86d9b0e8d73398d6a1ae71b4039b51b0d9ad1b36686b399b0d69b638e600
  decide +kernel

theorem part_lrrrllllllrllrlllrrll : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.l.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.l.r.r.l.l (by decide +kernel) part_lrrrllllllrllrlllrrlll part_lrrrllllllrllrlllrrllr

theorem part_lrrrllllllrllrlllrrlrl : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6e3339c6dc6c35b06d8d6c3a760366b4d686d8367386b986cd68d9ad03a761b8731ccec7439c6db0d6c06cdd0dc1ae635cc366b1b35680e9e1d8b873c3a5d81cb8e970ecd86c1ad9b1b30d9cc3b31b99836d87b074b6cd83a5b9c036ccc5adb309d8b6b11b370db839c6c6b61d38db360074e3b3170e78762e0e971d8b878d60d9b1b3361d9c36ccd81b3b1c6b3635b01adb0d9b0ecc7660d35b1b61ce34d8e66c00
  decide +kernel

theorem part_lrrrllllllrllrlllrrlrr : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x738e9d83a761b839c74da1ce3b1d80e6c6c367386b986cd6366b0399ce1ce3a7606cd68e674d81b8d86d8d6c366c6cd80f1676c3b60db6361ad9b1b3036ccd1adb3074ec072b8d6359746cae0d5c6ae1b8bb0d9740d6b51b63b0d9b1b1b3606b4d5ca36c761b3636366c01d3b0e393b386c6cce63667381db0ee0db4d86d99b00d67336d1d81ab358d5c6ae06cd9ad0dad1d8e359b1ad800
  decide +kernel

theorem part_lrrrllllllrllrlllrrlr : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.l.r.r.l.r (by decide +kernel) part_lrrrllllllrllrlllrrlrl part_lrrrllllllrllrlllrrlrr

theorem part_lrrrllllllrllrlllrrl : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.l.r.r.l (by decide +kernel) part_lrrrllllllrllrlllrrll part_lrrrllllllrllrlllrrlr

theorem part_lrrrllllllrllrlllrrr : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1d2e9d871e278f0eb61e703b1c6d8d6c0733a760e71c3719cce7078e3b87601bb3346b9ac1b874ec30d5db0ec3b31b59a0ecc6b6c1ce806da6d873a1cc35738ed86b60ec6d873a03a79d1980
  decide +kernel

theorem part_lrrrllllllrllrlllrr : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.l.r.r (by decide +kernel) part_lrrrllllllrllrlllrrl part_lrrrllllllrllrlllrrr

theorem part_lrrrllllllrllrlllr : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.l.r (by decide +kernel) part_lrrrllllllrllrlllrl part_lrrrllllllrllrlllrr

theorem part_lrrrllllllrllrlll : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.l (by decide +kernel) part_lrrrllllllrllrllll part_lrrrllllllrllrlllr

theorem part_lrrrllllllrllrllrlll : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6ce70e66e0d9b1b360e6c6c39b1b4d6c0d9b1b39c1b4d9b06e3873740db339e186cd8d9b0d6cd81cb4d9b1b360d9b1b361ad603ac6da1c73a31d34e70ecd876706da6c36c06b38d9a35c6b1ab8d58366b61ae371c7363700738e70ec6d86e0d66c74cf1c0e6b1b0da6b986b6366c079d19b88d69b1b363ce1a1ad36359b1b340db363a76186b363669ac35b1b34d68035a6cd86d68726e36d06cd6c370d39c1b36366c366cd83a639cda0da6cd86d8726dc06b4e6366c79c360d9ac738d99c0e6d86e0d6c6cd86cd8d9b0366c6cd36686b4d9cc1b8e1d35b0db1b36039c763b078f0e7606cd8da71cc1acd66c36b06cd6c366c6cd81b36399b8366c6cd8366cd86d839b46b6366c00
  decide +kernel

theorem part_lrrrllllllrllrllrllr : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x7933666c9b36366c1b336639b360753b3506b99b87636c38365a6cd8e67380dd40
  decide +kernel

theorem part_lrrrllllllrllrllrll : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.r.l.l (by decide +kernel) part_lrrrllllllrllrllrlll part_lrrrllllllrllrllrllr

theorem part_lrrrllllllrllrllrlrll : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6cd8d9a738366c738d60d6b470d69b361b36366c0d9b1b361ad366c1b638735a35b1b360366e1ccd86cd8d9b06b8d99ad0d9b3681b363673b0366c6cd836c70d9b4d6c0366c770ec1d726c36cd98d8399b1b334e701b63b0e668dcdb06e6e073670e6cc06cd8d99729d32e50d9ad81b3639b1b86cd8db0366c6b36606cd8e9d0d71ae1e6d0ece039c6b46e70db0e7278e40db1ad35687368366c6cd86cd8d9b01d8db0e3a75863a69ce1d9c3ce0db1ad80d66c6cd86d38b70e65c395c6ae06cd8d9b0d66c6cd80e71b86da36c361b398f386c78e06ccd9cc395c6ae1acd8366b61b36366c00
  decide +kernel

theorem part_lrrrllllllrllrllrlrlr : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x73a337139c6c78f0e76035a6b46acd636686b35a366c733980ec6d86c74ec31b363a71ce06cda366c6b4366c6cd6c03b2e46cd8d69ce0d9b1ad36079e19b8c366c6cd86cd8d9b00d5b6cc359b0e70db3346d99b30706ccb8e570d71ab0d716e61b32ec1e2db43716e0395b872b872b8e5706d362e6da0d9c5cdd036d1c5b686d38b6c01ce2d3b87707636d06cdb30d99ce0e7580e571ae1acd61cae8e570d96e1b2e06b36399b8e0e56a6d1cd8db0da6c6d801db31b0dc3b87703b3366361b666cc6c1b336cd836669ce039c758e1e361d370eb4783e1b80e6c79c3cc1d9b0e70ecdb0766c074ed0ce66c3ac6b87968d86e39c00
  decide +kernel

theorem part_lrrrllllllrllrllrlrl : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.r.l.r.l (by decide +kernel) part_lrrrllllllrllrllrlrll part_lrrrllllllrllrllrlrlr

theorem part_lrrrllllllrllrllrlrr : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1b6ce39d861ab66c6cd81c77168f63b0ce74430
  decide +kernel

theorem part_lrrrllllllrllrllrlr : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.r.l.r (by decide +kernel) part_lrrrllllllrllrllrlrl part_lrrrllllllrllrllrlrr

theorem part_lrrrllllllrllrllrl : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.r.l (by decide +kernel) part_lrrrllllllrllrllrll part_lrrrllllllrllrllrlr

theorem part_lrrrllllllrllrllrrl : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6d99cc35b363660dc3a76618e6cd8d9b0e66cd81d99a366c6cd86cd81d99a6b4d9b03acd98d9b3601cd9ce1b31b358d9cc0f2c6cd8d9b0d9b1b36035b363b1b6186ccd366c7339c00d9b1b361b6366b06738d86d8d9b0e6d0b9b07336399cc359b1b34e70371b1b8e6d0366c6cd86cd8d9b0726e36d01b398d9cc366b1b35a0e4e9d1b636c0d9b1b361ad8d9b069b8dd0399d3b074db0dc1ccd8f31c39b1dc3b01b58d5b32e50e6d0e9d1ad8d6c06ce63674e83567386cd4e9c0e6d1b1ce3a6d007370dc2dc6c4d9b1b3586cd6c19b4d9b0db08d673934366b1b3586cdac19e37439c26b4d68e65a76393c60d66b1ad3996839359ac6b3666a1b6359ad061b8ce4dc736874db0d86e3c600
  decide +kernel

theorem part_lrrrllllllrllrllrrrll : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1b35a399b2d0d6c6cd68336d1b6c1cdd0635a6b46ce4d63727341b358d69ab41b386cd8d69b34366c6b358390dc72726ce6d0e9ad87a0dc78c0e71b3638d61acd636c71acb0738e5c39c733681b31ad8d6c396d8c1b3670e66acd60d9cc733a70393b1b61ae41d8e36c70ed6361b83a78763c1d9b1b6703b3636036719ab1b68e39c61b36363c8d9c5cd836cd87706b68e80dad1ace5728738366c6b36686d3a36673360399672b1ce3987638d7163b70d87381b38e666a3959ac6cdb0e367181cda8d86cd8d9ac35b36600
  decide +kernel

theorem part_lrrrllllllrllrllrrrlr : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x7339c399ce0d66ad1ace69cc0dc70db1b61ad8d9b036731b3986cd6366b41c9d3a36d80e71b8763b0e1cd8e9c3b3879878f01ace65ca36569b6362d9c4369ae568369ae61b36366c0738d8e71cec0d9a731ccd8ec7036a6b95a1b87368da6b600e67636c1d8db0e741b353cc73839b1d8e81b535cad4370db1b61ad8d9b01cce70e67636c0d66cd1ad3a6c0dc70db1b61ad8d9b01ba333ad87986d69b0d6c1adb0d9b0f31d980e5729cad9473366c6d81b38b664d996ce239c6cd8db01ace5728d9ac395a9b638b6646cd9a03b1b61b86e8c79c39c3b87703b8746db0d6c06b4d9c5ca3665c9b36362d9b10da9ae56a0dcc6d86cd8d9ac00
  decide +kernel

theorem part_lrrrllllllrllrllrrrl : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.r.r.r.l (by decide +kernel) part_lrrrllllllrllrllrrrll part_lrrrllllllrllrllrrrlr

theorem part_lrrrllllllrllrllrrrr : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x74f330cce6cd8e746366c6b36075366c6ce706cd8d9ac06d99ce30d5b36366c073339c738738e9d80d9c6c738e9c39c7380f8a79c673880
  decide +kernel

theorem part_lrrrllllllrllrllrrr : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.r.r.r (by decide +kernel) part_lrrrllllllrllrllrrrl part_lrrrllllllrllrllrrrr

theorem part_lrrrllllllrllrllrr : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.r.r (by decide +kernel) part_lrrrllllllrllrllrrl part_lrrrllllllrllrllrrr

theorem part_lrrrllllllrllrllr : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.r (by decide +kernel) part_lrrrllllllrllrllrl part_lrrrllllllrllrllrr

theorem part_lrrrllllllrllrll : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l (by decide +kernel) part_lrrrllllllrllrlll part_lrrrllllllrllrllr

theorem part_lrrrllllllrllrlrll : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1b656ccd398d9b1b31cc3b36361ad9b1b3036cd8d986b6cc1cea074eb0cd3b361b66c1ae6cd83966c1ab636666c3b31d99a01dd193d4eccc38d907a7519a3d998ed0d8d9830dd45768db0d8dd18f1ce1ec3c1e336d86b60399d3b074e8d86ce98e70e69cc0f6668db660d8dd186ae71d3a1d3b0d80d5b633a743a7461b32e6763b074cd81d4ecc80
  decide +kernel

theorem part_lrrrllllllrllrlrlrl : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x73370d98d9b1b36c60d9cc6cd86b36366c0dd8db0dc37186cad9d3a1d3360356cd8d986b2d9b1b360753b320db363661b36366c39d1cdb01ab66c6cd839b46c6ce701cd4e70e66d8d6c0e9d871b398733a58f1cb039a9cd1cd398738dc36d0e9c716b9806b5398d9b0e71b19ae61ae4d8d73035a6c6d31ccdc339c7187336c6d80db19ce86e31ace58e6366c1b3a6366c39674b1cd46b53600
  decide +kernel

theorem part_lrrrllllllrllrlrlrr : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1ab6c673b0738d836669b36c636c673a03b29e746683b29e71c68639a9ce1cce61d3b0d8d9b0e674b1ce581b3539a8d6a730e6c6e1b6c1ce363367301ad8d9b0ecc6d9a0ecc6dc1b8371ce1db1b0dc1e358eb61b0399ad8d9b06b633c9d81cce98f1ce0dc72c766c35806cec6d83a761b835729cd61ad4e7036731b3a741cb9368d730d5ca6cd6037465d8d8db686b60db61ad874ea074ec36364d9ac731b3b1d800
  decide +kernel

theorem part_lrrrllllllrllrlrlr : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.r.l.r (by decide +kernel) part_lrrrllllllrllrlrlrl part_lrrrllllllrllrlrlrr

theorem part_lrrrllllllrllrlrl : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.r.l (by decide +kernel) part_lrrrllllllrllrlrll part_lrrrllllllrllrlrlr

theorem part_lrrrllllllrllrlrrll : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1b8cd399d8db06d8d6c39d039c6c6e31b398e67636c03cb479c66c83d3b0d8d91ab6c6b61ba1d3a3070ee3391b3636730d9b1b3606d9c738c366c6cd86cd9b01b370db46d86c399b1ce398366c7339d0733639c6c07638f1c39c7698ed03a71d8c7361b8e9c3b361b80e6c78e1ce39874ec38d9b0e67631e3980e9d619b279c3cc36da1ad83666731b4d87663b2d01da36c36374639c7387a38db1ad800
  decide +kernel

theorem part_lrrrllllllrllrlrrlr : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1ec7586c6e30d5b635b0e743a761b0370ea771913b38761ad8d66c1f0ec36b4d86b6cc06ce639c371ce1db1b0ece01ce39c3b1d1ccd8d99b039d19b361ccec639b01ce3364e71d8ec1acd8d99a6c39d80ec6d8673b0c73363b1d1b6c36c01ad99cc366c3a7583b1d986c36cd8738766c6dc0ecd81d9b0db360d99d8d9b06ccd39c03c71da6c35b6606d99b0d6c3a750738e9c3b6361e0dc7387666c3b3600d5ad99b30d66d9c0e70eccd1d99b306c1b8ad99a6c6ccd98d8763ad06b66c6cc3573660e7400
  decide +kernel

theorem part_lrrrllllllrllrlrrl : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.r.r.l (by decide +kernel) part_lrrrllllllrllrlrrll part_lrrrllllllrllrlrrlr

theorem part_lrrrllllllrllrlrrrl : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1d6635b1b361b366c0dad361b4db0d8366c6ce706d398e67306cd8d9b0d66d1b360366c6ce706b368da7306cd8d9b0d671acb81ce36366399cc6cec6d80d9ce1ce386d398d9cc03666cd8d9b07368d8e6c1acd8d9b1b360d9c6d81b9c6c6cc36746b356a1ce8d9b40d66cd8d9b0736a36366e01ad9b1b38366d686e1b39c0d666cd8d9b06e38db03ce3391b3636730d9b61b35cc06b67387330d9b1b361b8e7400
  decide +kernel

theorem part_lrrrllllllrllrlrrrr : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b363673a0d9a738734e70366c6cd86ccdb0d99b603a761b1b31ce39c399d98db01b39d0e746c399ce1cce700e746e1b31b398d9b636c06ce70e71b8369cc6cd81ab6c6b61ce873a360d99a733b31b60db1ad873a00d5b39c39c706ce8d9ab50e6d1cdb01b334d9b1b39c0e6d46c6ce701e9d8672366cc6cec6c1ccd66b0d671ab3580d73370e9d8706cd8d9b0db61b35cc01b9c6e1b8c366c6cd8736c366d80d5b39c39c6e06e8d9b0dd1cdb00e6c763a1ce35b706b36074ec3639c73839c74e1b8e701ce639c39b1d8e0ec6d86e1b39c1d3b0e3673800
  decide +kernel

theorem part_lrrrllllllrllrlrrr : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.r.r.r (by decide +kernel) part_lrrrllllllrllrlrrrl part_lrrrllllllrllrlrrrr

theorem part_lrrrllllllrllrlrr : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.r.r (by decide +kernel) part_lrrrllllllrllrlrrl part_lrrrllllllrllrlrrr

theorem part_lrrrllllllrllrlr : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.r (by decide +kernel) part_lrrrllllllrllrlrl part_lrrrllllllrllrlrr

theorem part_lrrrllllllrllrl : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l (by decide +kernel) part_lrrrllllllrllrll part_lrrrllllllrllrlr

theorem part_lrrrllllllrllrrlllll : start.l.r.r.r.l.l.l.l.l.l.r.l.l.r.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x7538ad9b1a5b38d91b36352da6c6c8536ccd92e9d1c6c8e96b36428
  decide +kernel
