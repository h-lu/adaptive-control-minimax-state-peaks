module

public import PeakReview.Proofs.MixM6.Part0008

/-! Mixed root 6, leaves 158602 through 176402 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M6

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrrrlrrllll : start.l.l.r.l.r.r.r.l.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6cd5b2366b4366b1ce370369ccb6711cd686d68eb60395b8a6cd8b51ccad9b14e74574db0a1ab65395b8a35a9ce2b66c5073a2e9b61395b88d71b16cd8e709b4d6c2b6c6b610e716cd89ce8ae9b611ab535d1b856cd8e7080e71b1ce370738dc3b075a38eb61c1ab55371b856cdb0e6c28d9aab9c650d9ab551b360e71ce3639b46cd81ad1ad9b1cc35a86d98d6a36a039c6c73b0738ec1d68eb60eb61c1ad395b28d9ad4366b46cd835a738ad9b11d35b06d6c3a81d8ec3b13b360d9b1b361b3631d59b00d69c6ad4da0
  decide +kernel

theorem part_llrlrrrlrrlllr : start.l.l.r.l.r.r.r.l.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x74ea366b5439c738355aa732b6c6e146d3665738d286d356ca343a746bb194d763286ce9d074cae9b614e6573a28d9b386ce15b3670d99b60a6b636730ad6c6cd9850d5d8e29aba714732e6c693b1c5b366c36738220da366d1b1b31cb361ccae71a53b195ccd9b0d9d828da97332d9b19b1239799268d9b1b315b6363670a6ccd9b0d9b1b360ad9c6cd86cd8d9b051b38cd9b1b382d9c726cd8d9b049cd8d8b6c6c6ce12e9a418d9b19b363361ada336a7546d35732873a3906b3561b3366c36999cb360e0
  decide +kernel

theorem part_llrlrrrlrrlll : start.l.l.r.l.r.r.r.l.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.l.l (by decide +kernel) part_llrlrrrlrrllll part_llrlrrrlrrlllr

theorem part_llrlrrrlrrllr : start.l.l.r.l.r.r.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1d8d8dc366c726ce70dc6e0395ce370e435cc935ac6b46cd8c366c726cd8ec36741caec74721e526b58d68d5ac6a0
  decide +kernel

theorem part_llrlrrrlrrll : start.l.l.r.l.r.r.r.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.l (by decide +kernel) part_llrlrrrlrrlll part_llrlrrrlrrllr

theorem part_llrlrrrlrrlrl : start.l.l.r.l.r.r.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1b3674e87360d9b39c36c0d9b0d9d386d86b535a357329ae650e9d1ad4d6a81ad8ec369d1ae535a874e8d6a6d01ab50de31e9874e86cd9ce87360d9b3a74366c0e9b40e71acd7381b39c1b36366c366c6cd81b36e1c36763a0d9c6cd986cd8d9ac06cd69d18da6b4366b1b35a0da6c6b64e5b886d368d9ad903a7469b39d06cd8b4da6b4686cd35a35a9b38b41b358da6b0d9ac72dc4d5a01cdc3b0dc6cd86cdc0d74c6d8738d9ac371b3580d9ac6cd86e39b06cd68eb43c7681b4e8d6a6b943a746d35a8369ac72d93c56e21ad35a366cad9006cd8d6c35a6b46b4d680
  decide +kernel

theorem part_llrlrrrlrrlrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1adc635b63c0e66e3878d8d8db1b361ce6c036b61adc60e6b46b35a1b8db40d99cce1b370e6c366d61b3701cd8d35b1b3986ccd9b0d86b8d8366c6c6cd8d9b0e6c6e01ccd9b383719b363606b3658d66b0dac6b580
  decide +kernel

theorem part_llrlrrrlrrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r (by decide +kernel) part_llrlrrrlrrlrl part_llrlrrrlrrlrr

theorem part_llrlrrrlrrl : start.l.l.r.l.r.r.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l (by decide +kernel) part_llrlrrrlrrll part_llrlrrrlrrlr

theorem part_llrlrrrlrrrllll : start.l.l.r.l.r.r.r.l.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6
  decide +kernel

theorem part_llrlrrrlrrrlllrll : start.l.l.r.l.r.r.r.l.r.r.r.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6ccb9c724d9b361ccd8573366c3671b608da6cd8e62b6c6c6ce10d9b8cad9b1c91b5a0d9c738d366b1b3606ad9b1b306e71a3a1ad34d5835cc6cd9c15b366399b360a6d35b0adb1ae6146cd8d9b0d9b1b360ad9b1b361b36366c14d9b4e1b3366d057335a6d0da71b35a0a1ccd9b0d9c6d82b99b361b38d9b05366cc6cd9b056cd98e66cd828d9b1b315b6363670a6cd8d9b0d9b1b360ad9b1b361b36366c141b3670d9b360d99b361b34d9b0369ad86b6366cc0b66c6cd86cd8d9b06cd8cd873369c3671b3683666cd61b36366b018e66cd86ce361b36366c366c61ae6366ce0d9b31b3366c066cd8e70d9b0d9c6cd86cd8db06cd8d9b0d9b18340
  decide +kernel

theorem part_llrlrrrlrrrlllrlr : start.l.l.r.l.r.r.r.l.r.r.r.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1ce8b9b44e56e235c6c5b368e709b4db0adb1ae610e716cd89ce8ae6d11ab54d71b856ce639b0839b46d8d6c1ce741738d8d9b361ccd83a6b61b36366cc0c73366c6c39c6d35b03366c738d8e6c6cd81c0e5729ad1cda2ba6d853715b8a1e2b714e5728da6b615b635cc29cda2ba6d8506e2e744d5c8db1ae616b6367309ce8ae9b4439c5cda26e2b9c46d8d730d9b1b3660e746d8d6c0c0
  decide +kernel

theorem part_llrlrrrlrrrlllrl : start.l.l.r.l.r.r.r.l.r.r.r.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.r.l.l.l.r.l (by decide +kernel) part_llrlrrrlrrrlllrll part_llrlrrrlrrrlllrlr

theorem part_llrlrrrlrrrlllrrll : start.l.l.r.l.r.r.r.l.r.r.r.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x73a2b9b45395ca35b1b36615ae6366b4e0a7368ada6d850da6b615b635cc29ce8ae6d146cd9c3666cda0ae66d3686ce366d0535b1b36615ae6366d30a0da6d85b635b09b8ae7446cd98e66cd82d9b346ccd9b04da6b9856b6366b086b98d9b30b66cc6cd9a13a6d856d35b08d99b361b38d9b06cd8d9b0d9b1a1ad8d9b4c366cc6cd9b010
  decide +kernel

theorem part_llrlrrrlrrrlllrrlr : start.l.l.r.l.r.r.r.l.r.r.r.l.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6ce6366ce0b66ce1ccd9b04da6b615ad8d7308d9b1b361b3636c16cd8d9b0d9b1b3609ccd9c3666cd82b666cd86ce366c10e66cd86d3616ccd9b0d9c6c26b98d9b382b66ce1ccd9b046cd8e4b66c6ce1366c6cd86cd8d9b056cd8d9b0d9b1b3608399b3873366c1b3366c366c61b635cc366cc6cd9a05b36366c366c6d8366c66c399b361b38d9b06cd8d9b0d9b1b36026ccd9b0db1b0d9b19b3630d6cc6cd9b06ccd9b0d99b3603366c726cd86cd8d9b0d9b1b0d9b1b361b363060
  decide +kernel

theorem part_llrlrrrlrrrlllrrl : start.l.l.r.l.r.r.r.l.r.r.r.l.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.r.l.l.l.r.r.l (by decide +kernel) part_llrlrrrlrrrlllrrll part_llrlrrrlrrrlllrrlr

theorem part_llrlrrrlrrrlllrrr : start.l.l.r.l.r.r.r.l.r.r.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x72e4d639b45b4db09b8adc4396e272b91b4db0b6c6b984e6d15b4db0837173a26b91b4db0d6c6ce60dc74db0273a2e9b6137173a236c6b986cd9c366cc1d3b0d6c6cd810d69cb46ad4d686b4d68dc56e29ab506cd6396e26b435c9ac73a2e9b61395b880
  decide +kernel

theorem part_llrlrrrlrrrlllrr : start.l.l.r.l.r.r.r.l.r.r.r.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.r.l.l.l.r.r (by decide +kernel) part_llrlrrrlrrrlllrrl part_llrlrrrlrrrlllrrr

theorem part_llrlrrrlrrrlllr : start.l.l.r.l.r.r.r.l.r.r.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.r.l.l.l.r (by decide +kernel) part_llrlrrrlrrrlllrl part_llrlrrrlrrrlllrr

theorem part_llrlrrrlrrrlll : start.l.l.r.l.r.r.r.l.r.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.r.l.l.l (by decide +kernel) part_llrlrrrlrrrllll part_llrlrrrlrrrlllr

theorem part_llrlrrrlrrrllrlll : start.l.l.r.l.r.r.r.l.r.r.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_llrlrrrlrrrllrllrl : start.l.l.r.l.r.r.r.l.r.r.r.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6cd98e66cd82b66ce1ccd9b0535b1b36615ad8d9b30a366c6cd86cd8d9b056cd8d9b0d9b1b360a6ccd69ad0da6d1b35a0ad99ad35a1b4da366b414399b361b3b056ccd9b0d9b1b360a73366c367382b99b361b38d9b4146d8d8d98ad9b1b1b3614d9b1b361b363615b368d9b0d9b1b360a0d9b3873366c15ccd9b0d9c6cda0a6b6366cc2b5b1b366146cd8d9b0d9b1b360b66d1b361b36313666b4d686d368da6b416d335a6b435a6d1b4d68226ce366c366c6cd82d9b1b361b36366c1399b361b38d9b4173369b0d9b1b36822d9b1b61b316cd8d9b0d9b189b368d9b0d9b1b360b66d1b3686cda3110
  decide +kernel

theorem part_llrlrrrlrrrllrllrr : start.l.l.r.l.r.r.r.l.r.r.r.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x738d2b66c725399b361b3636c15b3366c366c6cd828d6a6d8d8d9c2b66c6c6cd850d69cd8d2b66c6cc51b35aa0db1b1b3856d8d8d9b0a6ce366c366c6cd82b671b361b36366c146ce393671c9b36366c0a6ccdb1b1b382bca50
  decide +kernel

theorem part_llrlrrrlrrrllrllr : start.l.l.r.l.r.r.r.l.r.r.r.l.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.r.l.l.r.l.l.r (by decide +kernel) part_llrlrrrlrrrllrllrl part_llrlrrrlrrrllrllrr

theorem part_llrlrrrlrrrllrll : start.l.l.r.l.r.r.r.l.r.r.r.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.r.l.l.r.l.l (by decide +kernel) part_llrlrrrlrrrllrlll part_llrlrrrlrrrllrllr

theorem part_llrlrrrlrrrllrlr : start.l.l.r.l.r.r.r.l.r.r.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1ccae6d14d95b8a35b46e15b398d9b0a6d8d730adb1ae61435cca6ba651aad994ec656cd9c3670a0e9b615b4db0a6e2b9c51b366399b60ad9b386ccd9b0536c6b9856b6366cc286d8dc2b5b1b3614e9b615b4db0a39c695b36398a6cd9c3666d82b66ce1b3366c140d5b29ccb51b4db0ada6d8539d15ce8a1ae6535b28ec656b636730a7632b69b6141b8adc5356a369b615b4d730a7368ae6d1439d15ce8a6e2b7146b6366cc2b5b1b3670536c6d856d8d730a02
  decide +kernel

theorem part_llrlrrrlrrrllrl : start.l.l.r.l.r.r.r.l.r.r.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.r.l.l.r.l (by decide +kernel) part_llrlrrrlrrrllrll part_llrlrrrlrrrllrlr

theorem part_llrlrrrlrrrllrrll : start.l.l.r.l.r.r.r.l.r.r.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_llrlrrrlrrrllrrlrl : start.l.l.r.l.r.r.r.l.r.r.r.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1cda2b9b453c578a35b1b369856b6366b4e0a6d35b0ada6b61436c6cd9856b6366cc29cda2b9b6146ccd69b4369b1b35a0ad99ad3686d36366b414d731ccd69b056b98e66b4d82839b4574db0a6e2b7146b98d9ad382b66cc7335a6c14da6b615b4d6c286b6366cc2b5b1b367053a6d856d35b0a3699ad35a1ad368da6b416d38d69ad0d69b46c89b366399ad360b66cc7335a6c110
  decide +kernel

theorem part_llrlrrrlrrrllrrlrr : start.l.l.r.l.r.r.r.l.r.r.r.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1b366366cd82b66cc73366c14db1ae615b635cc28d9b1b361b36366c15b36366c366c6cd829ccda6c3671b3682b99b4d86cd8d9ad050e66cd86cd8d9b056ccd9b0d9b1b360a6cd98e66cd82b66ce1ccd9b051b6363670ad9b1b1b3614d9b1b361b36366c15b36366c366c6cd828366ce1b3366c15ccda6c3671b36829ad8d9b30ad6c6cd9851b36366c366c6cd82b66d1b361b36366c14d99ad3686d36366b415b4cd69ad0d69b46d35a0a1b38d9b0d9b1b360ad9b1b361b36366c14d9b386ccd9b0573369b0d9c6cda0a36c6c6ce1b36366c366c61b36366c366c6cd8366d1b361b36366c050
  decide +kernel

theorem part_llrlrrrlrrrllrrlr : start.l.l.r.l.r.r.r.l.r.r.r.l.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.r.l.l.r.r.l.r (by decide +kernel) part_llrlrrrlrrrllrrlrl part_llrlrrrlrrrllrrlrr

theorem part_llrlrrrlrrrllrrl : start.l.l.r.l.r.r.r.l.r.r.r.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.r.l.l.r.r.l (by decide +kernel) part_llrlrrrlrrrllrrll part_llrlrrrlrrrllrrlr

theorem part_llrlrrrlrrrllrrr : start.l.l.r.l.r.r.r.l.r.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1cae5356a3a6d856d36c29b8adc50dc56e29cad946d8d730adb1ae614da6d856d36c283715b8a6ae51b4db0adb1ae614e7457368a1ce2b9d14dc56e28d6c6cd9856ce6366ce0a6d35b0adb1ae6140d69cd8b472b94d686ad4d68e74573a29cae506b4d68e5729ad0d5ca6b47368ae6d14e578a02
  decide +kernel

theorem part_llrlrrrlrrrllrr : start.l.l.r.l.r.r.r.l.r.r.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.r.l.l.r.r (by decide +kernel) part_llrlrrrlrrrllrrl part_llrlrrrlrrrllrrr

theorem part_llrlrrrlrrrllr : start.l.l.r.l.r.r.r.l.r.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.r.l.l.r (by decide +kernel) part_llrlrrrlrrrllrl part_llrlrrrlrrrllrr

theorem part_llrlrrrlrrrll : start.l.l.r.l.r.r.r.l.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.r.l.l (by decide +kernel) part_llrlrrrlrrrlll part_llrlrrrlrrrllr

theorem part_llrlrrrlrrrlrl : start.l.l.r.l.r.r.r.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd6c8d9b0d9b1b360dcc66d8763ad0397389b91b2d9939c5d36c21ad9397388d9ccb671074d8b6c6b6137173a239c6c5b363626b635cc2d9b1b36610e65b389d362db1ad846cdc6c360366c6cd87363b075a3ad0eb47681ad371b174d8e708d9ab964366b51b360d99ce34d9b1b3606c6d9c68d875358dad00d9b1b86cd8763ad0ed1d81b35b2366d0d9b1b360dcc6c735a1b68eb406e3a393b8d358366c738d8738e63b075b1ad1ad35a00d68
  decide +kernel

theorem part_llrlrrrlrrrlrr : start.l.l.r.l.r.r.r.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1b365732366b50d9ad1b360d69b38b66c46cd5aa1b35a8e0dc5738a72b946cd8ad71b14e6d8574db0a1b2b994dc5738a356a9b362b5c6c5073a2e6d13c56e235b46e16ce6366c26d35b0adb1ae610d9c5b36273a2b9b446ad9935cc73856cd98e66c202d9b1b361b3639b073c3b1da06aad994d9b473615b3670da6c28d9ce32b66c7250d9aab6651b36839c696cd8e49ccd9b0d9c6d82b99b361b38d9b046b4db1b1b3856cd8d8d9b086ce71a56cd8e623701366c6cd86cd86cd8ed0ec7606b4d95b28d9ad4366b46cd835a732b6711b355aa1b35a8d9b019b36364ec761d3a0d9b1b361b36361b363ad0eb475b008
  decide +kernel

theorem part_llrlrrrlrrrlr : start.l.l.r.l.r.r.r.l.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.r.l.r (by decide +kernel) part_llrlrrrlrrrlrl part_llrlrrrlrrrlrr

theorem part_llrlrrrlrrrl : start.l.l.r.l.r.r.r.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.r.l (by decide +kernel) part_llrlrrrlrrrll part_llrlrrrlrrrlr

theorem part_llrlrrrlrrrrll : start.l.l.r.l.r.r.r.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1cce670e71b3983671b361b36366c0da6b986ce6399b380d9e31b3586cd6366b06cd8da6c366c6e4da0733969c3c69c6b4e5a0d9c6cd61b358d9ac0399c6cdc61b36366b06cd8d9b0d9b1b3607339a70e9c72d3683671b3586cd8d9ac06cd635a6b0d9ac72dc4d5a0d9b1cb713686d3639cda1e1835a6b46b4d686b4d68d69ad06cd6369ac366b1b4d68035b30
  decide +kernel

theorem part_llrlrrrlrrrrlr : start.l.l.r.l.r.r.r.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x73369d0d9d3a0d69b46b4d686b4d68d69ad03674c6b987335a70da71ad35a02d69b2d1ad35a1ad35a35a6b41ad35a35a9ad0d69ad1ab535a81cb4da39b169cb4369d1ad3996835a6b46b4d686b4d68d69ad0136c761d3a35a6b43a746b4da0763a3a71ad368733a7406b474e8d729ad0e71d3a0d69ad1cae535a86b535a3995ce8a72bc503a71ad3686ce9d06b4d68d69ad0d69ad1ab5356a030
  decide +kernel

theorem part_llrlrrrlrrrrl : start.l.l.r.l.r.r.r.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.r.r.l (by decide +kernel) part_llrlrrrlrrrrll part_llrlrrrlrrrrlr

theorem part_llrlrrrlrrrrrl : start.l.l.r.l.r.r.r.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1ce3999ce30e71b3998366c6cd86cd8d9b0367370e1cce719cdc06ce366c366c6cd80d9b3631b4dc86cd8d9b41ad9368d6a6cb9c4369ae46cd6c81cd8cdc7360d9b3630d9b19cd8c6e4d8366c72dc4da1b36365ce26b900dc6cd86cdb06d8d9b0d9b60738e66738c39c6ce660d9b1b361b36366c06cd8d9b0e6c6cd8366d1d873b0366cd8c6d3721b36366b41ae4d8d6c9b2e710da6d1b35b200d69b1ad35a0
  decide +kernel

theorem part_llrlrrrlrrrrrr : start.l.l.r.l.r.r.r.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x738d9ac36738366c6cd86cd8d9b0399b4f306ce9d06cd6366b0d9ac6cd6038d9ac6b4d5c86cd6366ad06b4d8e5b272dc4369ad1b365b20738b4e99a35a6cd8b435a6ad1cae535a8366b1ae4d61b358dc5b89ab9018db1c738d9b0d9b81b63b0e71b3586ce6c06ad4738d9b0d9ce0d9b1b361b36366c0e9d1ad4d728738e9d06d358d6c9cadc4369ad1b395b2035a0
  decide +kernel

theorem part_llrlrrrlrrrrr : start.l.l.r.l.r.r.r.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.r.r.r (by decide +kernel) part_llrlrrrlrrrrrl part_llrlrrrlrrrrrr

theorem part_llrlrrrlrrrr : start.l.l.r.l.r.r.r.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.r.r (by decide +kernel) part_llrlrrrlrrrrl part_llrlrrrlrrrrr

theorem part_llrlrrrlrrr : start.l.l.r.l.r.r.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.r (by decide +kernel) part_llrlrrrlrrrl part_llrlrrrlrrrr

theorem part_llrlrrrlrr : start.l.l.r.l.r.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r (by decide +kernel) part_llrlrrrlrrl part_llrlrrrlrrr

theorem part_llrlrrrlr : start.l.l.r.l.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r (by decide +kernel) part_llrlrrrlrl part_llrlrrrlrr

theorem part_llrlrrrl : start.l.l.r.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l (by decide +kernel) part_llrlrrrll part_llrlrrrlr

theorem part_llrlrrrrll : start.l.l.r.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1d368d669b34d6835e31aee187583c66e8c366e6d0c6dd0ce6d1ad8d9cc1b7406b661b36e18f19b8e6d0f03599ad3581b4d78c2d69ae610e9b986cd8d9b0d66b1ad35a0763371b361dc0ec78738d9b0e736035a6b1b36356a07368d9a6ad1acd8d69ac0e9af186b35a6ac0770ce746b636730739d039cda1b706d8db0d9b386cd9b039d1ad8d9cc0366c6cd1b36366c0e66e39b43c1d8ce71b635b0739c06cd8d9a359b1acd80d6dc31bc339b46d35cc1bc06b3356a6ad41ae6399cdc30d69a9ad35a00
  decide +kernel

theorem part_llrlrrrrlr : start.l.l.r.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1b36366c366c6cd8366a6b6399b0366c6cd86cd8d9b06cd8d9b0da836c9b4732da6d84d5ba21b4d8d5d3a26b99078cb71d35a1e1373a1c69b4db0d6c6cd983c6da0c1b3635a6c366c6d9368366c6b361b2e78640ec6b61d8db60763b0d69ad1ad35a1ad35a35a6b406cd8d9b0d9b1b360e9ad8758d6b01ccd8ec71b0d9b1d38d83cc71d38d731b3a703673681d8e366b98db06db1d806b4d68d66b0d69ad1ad35a0366c6d361b36369b078cd3674db06e18e66c6ec743b0d600
  decide +kernel

theorem part_llrlrrrrl : start.l.l.r.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l (by decide +kernel) part_llrlrrrrll part_llrlrrrrlr

theorem part_llrlrrrrrll : start.l.l.r.l.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1ce36c6d839c74db035b1ad86d8da8366c6ce70733366c61ab66c3573306cd8d9c0d9d8f06cdb1d81b36366c366c6b4d681b39c36e0d9b19ce366c0d9cc739c1ce339c60d69ad1ad36a037a760f41ec63e67806cd8d6366c6cd82d99b1b4d8d9b04d69b33585acd99b08d5b3345acd99b09b52dac4366c6cd86cd8d9b05b537235a6d0d9b46b4d6826cd8d9b0d9b1b360cda6d1b3686d36a35a6d411b3636366c6b0b66c6c6cd8c4d99a6cd8d85b336366d1b080
  decide +kernel

theorem part_llrlrrrrrlr : start.l.l.r.l.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1b3ce1d8399b63b0366c6cd86cd8d9b0366d38739c1b6370d9b0db1b61b3606ce70d9ce0d9b19b36366c06cd369b03b1af186cd8d9b0d9b1b36079c38e71acd986e6c0e738761ce366c371b360359ad36037276339c6d8db06e3a6d03b1e1ccdc639c6d8dc01be31ad9ce1c06cd8d9b0d9b1b360b5a6d1b361b4da366c1366c731b36366c16cd8d98da6c6cd82365b3625acb6926ad92d96b24366c6cd86cd8d9b05b368d9b0d9b1b3609b36366c366c6cd82da6c6cd86cda366c11b62d2e5a4d9b16d896d2e480
  decide +kernel

theorem part_llrlrrrrrl : start.l.l.r.l.r.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.l (by decide +kernel) part_llrlrrrrrll part_llrlrrrrrlr

theorem part_llrlrrrrrrl : start.l.l.r.l.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x73366c6cd83b1d86cd8d9b0db1b5a03b1ad87636c1d8ec366c6cd86cd8d69ad00d9d3a1ad86cdb4366c1d3c36731ccdc70371cd730366c6cd61b636c06cdb0dcc761ce0d9b1ce36d03cc761d8e367386cdc0e66d8d7301d8e8d9b6386cdb1d806cd8d9b0d69ad1ad35a00
  decide +kernel
