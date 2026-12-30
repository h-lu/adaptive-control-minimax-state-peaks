module

public import PeakReview.Proofs.MixM4.Part0109

/-! Mixed root 4, leaves 2160142 through 2179817 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrllrrrrlrlrlrr : start.l.r.r.r.l.l.r.r.r.r.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6d8b66c4d96d88b6c5ad89cb644d9b1b8d86d8d9cc15b36366c36c6b60a366c6cd86d8d6c16b6366c366d826cd8d366c6cd82d9b1b361b6366c118e56d29ab9472b94d5a86b62b67314db15b628db15ad8a6cadb141b4b6c4d722d95b629cae50d9cc6cd86d36c15ad8b66c4d96d8883695b629cad9472b694d5ca1ad8b66c4d96b622da5b36272da446d8b66c4d96d88b696b626b644d9b1b361b6366c15b362d9b136c5b36221ab94d6a35a9ad0da56d8a72b69472b694d5ca0e56ca6ae51cae5356a1b62d9b1365b622db15b629b2b6c500
  decide +kernel

theorem part_lrrrllrrrrlrlrlr : start.l.r.r.r.l.l.r.r.r.r.l.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.r.l.r.l.r.l.r (by decide +kernel) part_lrrrllrrrrlrlrlrl part_lrrrllrrrrlrlrlrr

theorem part_lrrrllrrrrlrlrl : start.l.r.r.r.l.l.r.r.r.r.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.r.l.r.l.r.l (by decide +kernel) part_lrrrllrrrrlrlrll part_lrrrllrrrrlrlrlr

theorem part_lrrrllrrrrlrlrrl : start.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b2
  decide +kernel

theorem part_lrrrllrrrrlrlrrrl : start.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1cda370d9b0d9b386ccd86d8d9b306d35cc39b40d9b61ce0d9cc6cdb06d35b06d36c3706ce4e66d86cd8d8399b61b6361ad8d9b3806cd8da0db15ae629b2db146d2b6c5395b4a1b3670e66cd836c6b98335cc56cd9c29b62d9cc506cd98ad9b3614db16ce628db15b398a6d8adb14399b61b36361b398d9b36066cd9c3666d836c6ce60a0da56d8a72b69472b65357286b6366c369b60ada5ad89b2da446b62d9b1365ad88b696b6272da44d9b1b361ad8d9b815ad8d9b0da6b60a1cad94e5728d5ca6ad436c56b98a6d8adb146d2b6c53656d283695b629b2b6c51cada5395b286b98b66e136c5b3622db15b398a6d8ad6c500
  decide +kernel

theorem part_lrrrllrrrrlrlrrrr : start.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1ab6535728d5a9ab50db15ad8a6cadb1472b694d5ca0db15b629cada51cadb14d5ca1b398b66c4da5b3622db16cd89b2db110d5a9ad1ad35a1cad94d5ca35729ab506ae5356a356a6b50da56d8a72b69472b694e57280d5a9ad1ad35a1ab94d5a8d5a9ab506ae5356a356a6b50da56d8a72b69472b694d5ca06b4d9b1b360d9b19ad8d6c0d5a9ad1ad35a0d6a6b46b4d9b1a1ab94d5ca356a6b900
  decide +kernel

theorem part_lrrrllrrrrlrlrrr : start.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.r (by decide +kernel) part_lrrrllrrrrlrlrrrl part_lrrrllrrrrlrlrrrr

theorem part_lrrrllrrrrlrlrr : start.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.r.l.r.l.r.r (by decide +kernel) part_lrrrllrrrrlrlrrl part_lrrrllrrrrlrlrrr

theorem part_lrrrllrrrrlrlr : start.l.r.r.r.l.l.r.r.r.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.r.l.r.l.r (by decide +kernel) part_lrrrllrrrrlrlrl part_lrrrllrrrrlrlrr

theorem part_lrrrllrrrrlrl : start.l.r.r.r.l.l.r.r.r.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.r.l.r.l (by decide +kernel) part_lrrrllrrrrlrll part_lrrrllrrrrlrlr

theorem part_lrrrllrrrrlrrlll : start.l.r.r.r.l.l.r.r.r.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6
  decide +kernel

theorem part_lrrrllrrrrlrrllrl : start.l.r.r.r.l.l.r.r.r.r.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1b636730e70d9b61b0d9b1b1b361b3670d9b3606cd9b0e66d836c6ce60369ad87368366c6cd86d8db06b6366c39b41cce4e68e6726cd9c366e01cda360e71b1b31b398d9b3836c6d836c6b61ce06d8d6c39b41b4db0d8e71b0d9b61ccd86d8d6c1b398d9b3836c6d80e6d1b80da6d86e1ce361ccd9b0d9c6d60d6c6ce60d9cc6cd9b06d8db01b4d6c39b06cd8d9ce0d9b60db1b61ce0e6726cd9b0e66c1ccdb0d9b1b0d9b1b36700e6d1b81b62db13696d88db16d89cb690d9b36173366c26ce70b673846cd9c2d9b36135cc5b39c20db16b6272db11b62db1396d21b366c399b0db1ad83366ce1b366c1b636c180
  decide +kernel

theorem part_lrrrllrrrrlrrllrr : start.l.r.r.r.l.l.r.r.r.r.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x72db135a39726b435b1b361b36c19b62d9b1365b620da6d86c5cb6c4d686cd8d9b0da6d8335b1b361cda1835a6b46b4d6872da4d68e5c9ad06b4d68d69b0e5b626b472e4d680d729ad46ad4d5a86d8b6c4e5b48da5b629cb941cb6535a8e5729ab50db16cd89cb6c46d8b5b14e5b4a06b5366c68d69b36366c0e5c9ad1ae535a835a9b46ad4d61cb935a35ca6b500
  decide +kernel

theorem part_lrrrllrrrrlrrllr : start.l.r.r.r.l.l.r.r.r.r.l.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.r.l.r.r.l.l.r (by decide +kernel) part_lrrrllrrrrlrrllrl part_lrrrllrrrrlrrllrr

theorem part_lrrrllrrrrlrrll : start.l.r.r.r.l.l.r.r.r.r.l.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.r.l.r.r.l.l (by decide +kernel) part_lrrrllrrrrlrrlll part_lrrrllrrrrlrrllr

theorem part_lrrrllrrrrlrrlrl : start.l.r.r.r.l.l.r.r.r.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1a
  decide +kernel

theorem part_lrrrllrrrrlrrlrrll : start.l.r.r.r.l.l.r.r.r.r.l.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1b62d9cc4db16d88db16b626d2db10e66cd85b38d9a6c26cd9c2e66cd846cd9c2e66cd84d9cc5b36708367316cd9c26d8b67311b62d9ce136c5b621b38d9a6c366c6c366ce1b366c0cd9b361b38d99b06b98d9b381836c5b6272db11b2db139721b3670b66cd84d9ce16ce708d9ce16cd9c26b98b673841b62db1396d88da5b6272e4366ce173366c26ce70b66ce11b39c2d9b384d7316ce7080
  decide +kernel

theorem part_lrrrllrrrrlrrlrrlr : start.l.r.r.r.l.l.r.r.r.r.l.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6cd9b0b99acd84d9cc5b36708d9cc5b366c26d8b67310d9b1b6686b36361b366c399acd819ccd99b0d9b1b668366ce1b366c0c366cd873361ad8d9cc19b3670d9b360db1b60c6b3636366b0e66b361b38dac0cd9b1b661b36361b3670e66cd81835b16ce626d8b6c46d8b6c4db16d8873359b0b671b34d61366cd85ccd9b08d9b36173359b09b3670b66ce106b62d9cc4db16d88db16b626d8b6c439c6b361b38dac1b39c366ce0673366c2e66b361366ce16cd9b080
  decide +kernel

theorem part_lrrrllrrrrlrrlrrl : start.l.r.r.r.l.l.r.r.r.r.l.r.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.r.l.r.r.l.r.r.l (by decide +kernel) part_lrrrllrrrrlrrlrrll part_lrrrllrrrrlrrlrrlr

theorem part_lrrrllrrrrlrrlrrr : start.l.r.r.r.l.l.r.r.r.r.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1cb935a35c9ad0db16b6272db11b4b6c4e5c839726b46b935a1b62d9cc4da5b6236c5b6272db1035a738d8d9b06cd8d9b0e71b61ce36072e4d7239726b41ad35a35a6cd8d9b039749ae472e4d680d6a6cd8d1ad366c6cd81cb6935c8d729ae506b535a8d5a9ad43696d89cb91cb6c535ca06e36366c366ce1b36c0e66c6e361ae70d7380d726cd8d9b06cd8d9b0d9b1b1b360366c69b36366c1b36366c366e1b3606b935a35a9b36366c00
  decide +kernel

theorem part_lrrrllrrrrlrrlrr : start.l.r.r.r.l.l.r.r.r.r.l.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.r.l.r.r.l.r.r (by decide +kernel) part_lrrrllrrrrlrrlrrl part_lrrrllrrrrlrrlrrr

theorem part_lrrrllrrrrlrrlr : start.l.r.r.r.l.l.r.r.r.r.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.r.l.r.r.l.r (by decide +kernel) part_lrrrllrrrrlrrlrl part_lrrrllrrrrlrrlrr

theorem part_lrrrllrrrrlrrl : start.l.r.r.r.l.l.r.r.r.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.r.l.r.r.l (by decide +kernel) part_lrrrllrrrrlrrll part_lrrrllrrrrlrrlr

theorem part_lrrrllrrrrlrrrll : start.l.r.r.r.l.l.r.r.r.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x72
  decide +kernel

theorem part_lrrrllrrrrlrrrlrl : start.l.r.r.r.l.l.r.r.r.r.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1cd398e66cd8d9b036c66c9ce61cce639c0d726b435a731cd3986b4e5a365a9ce41b388db1ad87361b4db0dc1ce4d9ce1b370367386cd86b6366c06cb66ad0e5b21b36366c36c6d836c6d86cd839c9cc734d9b1b36035c9ad0366c6cd86d8db06d8db0e6c1ce639c366c6cd86cd8d9cc06cb5b1396c873366c6cd8366c6cd86d8db0399c9ce1ce639c0d6c9ad06d36c363718d9b386cdb06d8d9b06cd8d9cc366d80d9ac6b356872d9b036c6b61b361b4db0e70734d9cc6cd8366e1b361b36366c072d935c80
  decide +kernel

theorem part_lrrrllrrrrlrrrlrr : start.l.r.r.r.l.l.r.r.r.r.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6cd8d8d98d9b1b361b636c1b635b0d9b035b1b3586b90db1b61b386cd8d86cd8d9b636c06b935a0d99a6d8db0e70e6c6c1b36366c36c6cd81ccd8d98d9b1b361b361b636c39c0da6b61cda039c6c6cc6cd8d9b0da6d836c6d87381ad8d9b0da6b606cdb0e70e71b0d9b36366c1b36366c36c6d80da6b61ad072db14d728e5729ad435b16ce626d2db11b62d9b14e5b62836c5b629cb6946d2b6c535ca1b36366c369b60cd9b1b361b36c140
  decide +kernel

theorem part_lrrrllrrrrlrrrlr : start.l.r.r.r.l.l.r.r.r.r.l.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.r.l.r.r.r.l.r (by decide +kernel) part_lrrrllrrrrlrrrlrl part_lrrrllrrrrlrrrlrr

theorem part_lrrrllrrrrlrrrl : start.l.r.r.r.l.l.r.r.r.r.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.r.l.r.r.r.l (by decide +kernel) part_lrrrllrrrrlrrrll part_lrrrllrrrrlrrrlr

theorem part_lrrrllrrrrlrrrrl : start.l.r.r.r.l.l.r.r.r.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x72
  decide +kernel

theorem part_lrrrllrrrrlrrrrrl : start.l.r.r.r.l.l.r.r.r.r.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6ce636738369b60da6b61ce0e9d31ccd9b0d9c6c1ccdb0d9c6c35cc6cd9c0366c6cd686b64366c6cd86cd8d9cc1b398d9b836c6b60734ec63b1cc3a731ccdb0e71b01cb64d68366d86c6e31b366c3671ad35836c6cd9835b1b36706cdb01b36366ad0d6c6cd81ad8d9cc366d8369b61b8366c6b1b361b366c399b36073366c3671b0d731b36700d6c6cd86d36c0369ad86e1b8e1b336c366c6c35cc6cd9b035cc6cd9c1b4db01ad8d9b0d9b606ce70d9b836c6cd836c6cd87368399d31b38db0db1b06ce3636c6c366cc73366c036c6cd86b41b8e3635b1b36706cdb0736c370366c6cd86d8d6c0da6d87386e361b3359b0d9b1b0d731b367036731b366c1b4db01b6366c366d00
  decide +kernel

theorem part_lrrrllrrrrlrrrrrr : start.l.r.r.r.l.l.r.r.r.r.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1ce3636636731b36706d36c1b635b0e7035b1b361b36836c6d87361cda361ccd8d9b0d9cc6cdc0d9cc6cdc1b635b01b36c39b0396d26b46b935a1ad8b67313696d88db16b6272da41b4b6c4d72396d26b90d9cc6cdb06d36c19b62d9cc4da5b620396d8a6b946ad94d5a86b62d9b384da5ad88da5ad8a72db141b62d9b14e5b628da56d8a72b650d9b3873361b635b066cd8b66d84da5ad8886b535a8d6a6cd8d9b0396d89ae46b94d6a0d729ad46ae535a86d8b5b1396d88da5b629cb6500
  decide +kernel

theorem part_lrrrllrrrrlrrrrr : start.l.r.r.r.l.l.r.r.r.r.l.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.r.l.r.r.r.r.r (by decide +kernel) part_lrrrllrrrrlrrrrrl part_lrrrllrrrrlrrrrrr

theorem part_lrrrllrrrrlrrrr : start.l.r.r.r.l.l.r.r.r.r.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.r.l.r.r.r.r (by decide +kernel) part_lrrrllrrrrlrrrrl part_lrrrllrrrrlrrrrr

theorem part_lrrrllrrrrlrrr : start.l.r.r.r.l.l.r.r.r.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.r.l.r.r.r (by decide +kernel) part_lrrrllrrrrlrrrl part_lrrrllrrrrlrrrr

theorem part_lrrrllrrrrlrr : start.l.r.r.r.l.l.r.r.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.r.l.r.r (by decide +kernel) part_lrrrllrrrrlrrl part_lrrrllrrrrlrrr

theorem part_lrrrllrrrrlr : start.l.r.r.r.l.l.r.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.r.l.r (by decide +kernel) part_lrrrllrrrrlrl part_lrrrllrrrrlrr

theorem part_lrrrllrrrrl : start.l.r.r.r.l.l.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.r.l (by decide +kernel) part_lrrrllrrrrll part_lrrrllrrrrlr

theorem part_lrrrllrrrrrll : start.l.r.r.r.l.l.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x7764c63396bb19ad8e86e90e8e9758c6c74f0e9d9835b1c7306d7631c0e96dd8c63070
  decide +kernel

theorem part_lrrrllrrrrrlr : start.l.r.r.r.l.l.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x73e8b0cce9b661c731d9b0ecd83ad8766c0eb1d874dcc075c3cc3b1ad9836c6b706e0dce361d9b079c6c3b360766c39b360eb61d9b006e7619a359ad9b0e66d839d0e9e6181ae9b9871b0f466763b0ec6b660ec6b61b80e7580d6d8d9b0dd0e761874ccd3a5e38738e7601ceb074dd370cd0c7b387475b0f307670ec3c781b4ba6cd873983c6cc71d9b0ecd803ec4e5e70e83c9f240f4ec334ecc746b66366d81b36c399b0e9e601e71cec1d8d6c3873363cc70e9c6b70d9b0035cc6cd86e873b0c766c3b383b361d9b03b3879878f01d9c38f8760f1d1cec0ead9b1c87671a7336366c01ae9b661c78c3d199d70ec3a6e60db1adc1b800e9bac6ec6d866e8c19ba40
  decide +kernel

theorem part_lrrrllrrrrrl : start.l.r.r.r.l.l.r.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.r.r.l (by decide +kernel) part_lrrrllrrrrrll part_lrrrllrrrrrlr

theorem part_lrrrllrrrrrr : start.l.r.r.r.l.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1f22
  decide +kernel

theorem part_lrrrllrrrrr : start.l.r.r.r.l.l.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.r.r (by decide +kernel) part_lrrrllrrrrrl part_lrrrllrrrrrr

theorem part_lrrrllrrrr : start.l.r.r.r.l.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.r (by decide +kernel) part_lrrrllrrrrl part_lrrrllrrrrr

theorem part_lrrrllrrr : start.l.r.r.r.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r (by decide +kernel) part_lrrrllrrrl part_lrrrllrrrr

theorem part_lrrrllrr : start.l.r.r.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r (by decide +kernel) part_lrrrllrrl part_lrrrllrrr

theorem part_lrrrllr : start.l.r.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r (by decide +kernel) part_lrrrllrl part_lrrrllrr

theorem part_lrrrll : start.l.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l (by decide +kernel) part_lrrrlll part_lrrrllr

theorem part_lrrrlrlll : start.l.r.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1b5a72e46cb6473a366d0e35a1d2d8ec5cc35c9ae435a6ce70674db30d86d2e981c6ad2ad5a561b3632b5c974c5389b2d9b1b0cecc70d99b36366c19da6c30dc99ad6c6c27533b3310d9b1b1b26cd8d9b0d9b066b364d99b36360d86ccd9335b260e3b3319b51d6c6c33706ba4d9a6cd81b2cd933666c9b363618db266d99b0c356c99d3070f256956acac366c6c99ad9315ad93398a6e11574ccecc6635d26cd366c0d6c9acd9b06c6e346b64cd0e366c6c6d1b36366c36b41acd35a6c3706cd8d8635655ad38ac35b266c566cac4d99d8c6cc6cd8d866b526cab46cab548a94
  decide +kernel

theorem part_lrrrlrllr : start.l.r.r.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x74cacad56c9ac6d266ccda8d5a8d56a4d455b3636358d9b1b1b360d5a8d66b513598d9b1b1b361b3636366e86c1ab51b2b6526ad654d6aa390a94
  decide +kernel

theorem part_lrrrlrll : start.l.r.r.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.r.l.l (by decide +kernel) part_lrrrlrlll part_lrrrlrllr

theorem part_lrrrlrlrllll : start.l.r.r.r.l.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6cd8d8d9b0d998d9b31b3630d95a9ad94355aa4e71369b27661b4e86b3626cd8c2ad9b1b1b1acd986cad1ac9b3631b336359369ad1c854
  decide +kernel

theorem part_lrrrlrlrlllr : start.l.r.r.r.l.r.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1ab5356a35cc5ad8c35a6b434d66b1b3386b4d686c8d5a6b46ce2e64e65a86cd8d5a6b416b358e59ac366c6b4d60e43666ce19b370d61b34cd36686ad49b38e6339c7318d9b1b1ad8db06b1b6366c39683596b26ccb6641ae46e363b0d9c35a4e71a74738d63ac1b2d936666cc0e716d88366c66cd63616cd8e4d9b1cd826b4da34b5a6b46c90b699cd9b0c6d36c361acd86b626cd8d99b0d9c6c61b36366cd871b0d9b1b360da4d9b1b36399cc1ccd9c3a06b4d9b0dc35a70d9366c6cd87386e36371b0e706acd60d9b19cd8c359a6c9b36639c69b306cd8d366c6d806cd8d9366c6cd82d9b1b1b26cd9b0d9b06359b1b25b36364d04
  decide +kernel

theorem part_lrrrlrlrlll : start.l.r.r.r.l.r.l.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.r.l.r.l.l.l (by decide +kernel) part_lrrrlrlrllll part_lrrrlrlrlllr

theorem part_lrrrlrlrllrlll : start.l.r.r.r.l.r.l.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1acd4c
  decide +kernel

theorem part_lrrrlrlrllrllrl : start.l.r.r.r.l.r.l.r.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1b36364d9b1b360b666c6c9acd98d9b068d9b1b25b36364c366c69b363645366c6cd86cd8db06cd6366c39b1b36071b36366c366c6cd833669b361b361b34d9b0d9b06c1b363636c6c366c6cd86cd8d9b03366c6c6b1b3636366c1c0d99b1b26b366366c16d39b60c6cd8d92d99b261b36364b6927358d9b0db1b360b6c6e13669b361b361b3366c366c16d4d66c369acd98350d9b1b361b3636c1cdc36d816cd8d8d9b0b99ac6cd840d9b1ac6b35866cd8d9b39b0366c351acacd95a86cad94e26cd8d9b3b0366c34d69b26ccd86a36569aa8d956ca90
  decide +kernel

theorem part_lrrrlrlrllrllrrll : start.l.r.r.r.l.r.l.r.l.l.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1b8cb58da653665b326d8db0d8b5a64366c6a6cd8d68359ac6ca6cd8d90d66c66c6c9a6b524d996cc9d8e8d2ec74691aad5399973321b3635a366c6c1b32d963a7469732355aa738cb9c64366c6b61b363606d8ec363a761a366c6c393c7869d8e31b3636763a06366ccd16b65b223699b5a31b8c6ce74361a9ad58c0
  decide +kernel

theorem part_lrrrlrlrllrllrrlrll : start.l.r.r.r.l.r.l.r.l.l.r.l.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1b36366cd8d9b03566b0d9b1b366c6cd81acd960d8e6c7361ce1cd8db0db1b0d9d81b366c7360d86d8dc398db1b1b361e3c0d9b1b366c6cd806d38d0d66b1b34db1a6cd81b8b63961b29b36363635a8d9b1b361b361b66c0d99a6cd361ce8366cd366c1b0d6660
  decide +kernel

theorem part_lrrrlrlrllrllrrlrlr : start.l.r.r.r.l.r.l.r.l.l.r.l.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1b636366c36c6d86cd8366c6c6cd8d86cd366c35a6cd80d9b1b366c6cd80d9c366c6cd873639b06d8d8db1b0d69b361acdb01b36366c1b38366d86d86c6d68dad0d86cd9b1ad8366c6cd86d8db01b386d8db0d8db1d86c366d8db06cd8d9b0db1d80d98366c6c6cd8d86cd8d9b0d9b1b3606cd8d9b0d9b1b60d9a6cd86b4d9b01ad366c6cd8366c6d8d81b361b636366c3669b61ad36c0d9b1b1b36361ad366c359b36035a6c6ce4d9b1b360366c1b366c36b43636b1b5a1b0d9b1b361ad8d6c1b63635a0d9b0db46d86c6d636c361b36366c36c6d8366c6cd86d8db01b380
  decide +kernel

theorem part_lrrrlrlrllrllrrlrl : start.l.r.r.r.l.r.l.r.l.l.r.l.l.r.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.r.l.r.l.l.r.l.l.r.r.l.r.l (by decide +kernel) part_lrrrlrlrllrllrrlrll part_lrrrlrlrllrllrrlrlr

theorem part_lrrrlrlrllrllrrlrr : start.l.r.r.r.l.r.l.r.l.l.r.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1b3634d9b1b0d9b1b26cd8d9b0366c69b34d90d936636c6c6cd86cd8db0d9b1b06cd8d8d9b1b0d9b1b361b36366c06cd8d61b383666c9ad366c1ce1ad4c6cd359a26cd31ad36c359b0e70d9b361b366c1cc366d36366c1b3363666c0db1c0d9b1b1b1b3636366c1b2b546b26cd1ad633636564d9b1a0d9b1b266cd8d8d6395a364d984
  decide +kernel

theorem part_lrrrlrlrllrllrrlr : start.l.r.r.r.l.r.l.r.l.l.r.l.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.l.r.l.l.r.l.l.r.r.l.r (by decide +kernel) part_lrrrlrlrllrllrrlrl part_lrrrlrlrllrllrrlrr

theorem part_lrrrlrlrllrllrrl : start.l.r.r.r.l.r.l.r.l.l.r.l.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.l.r.l.l.r.l.l.r.r.l (by decide +kernel) part_lrrrlrlrllrllrrll part_lrrrlrlrllrllrrlr

theorem part_lrrrlrlrllrllrrrl : start.l.r.r.r.l.r.l.r.l.l.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b363719b8c366c6cd8335cc6cd8d9b072366c73361b36366c16d366ce0d0da6cd86e1b4d6c3706cd9b0d9b0d9ad8366c6cd8736c06cd8d9b06d8c6cd8dc6730db471b8c6d366c370d9ad86e035b1d07368e36369b361b86d366c370366c6cd839366c6cd8733636c71b8c1b6380d9b1b361b36366c16cd9b0d9b1b360e46cd8d9b0d9b1b360b5b1b36366c11b36366c366c6cd83399cc6d38db1c1b36366cdc06d8c366c6cd86cd8d9b066cd8e6730d9b1b360c0d6c73366c17626d35cc2e4732e64e65cc8dc65b8c9b366c32dad864366c6cd86b4d68366c73363c67306721b3670d9b1b360b9ad84d6c73366c16d88e6731b4cdc61b36366c1c9ad35a6c8e46cd8e6730d9b1b360b66cd6840
  decide +kernel

theorem part_lrrrlrlrllrllrrrr : start.l.r.r.r.l.r.l.r.l.l.r.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6cd39b470d9cd86b8366c6c34d9b1b346cd8d86b623719b1cd6c3639b4706cd8d9b07273366c366c6cce60dcc60d99a6d8d86cdb06cd8d35a1b26c9b36366c36c6e0d9b1b1b6361b6366c371b60366c6c391b36c370d69c3669b139c4dc6e1b1b8d9b0e6d839c1b36c6e0d99b1ad8d81d88366c6c6c9b36366c366c19acd8d9359b31b34d835a1b36364cd99ac6c9c8365b26b8d89b34b646b36358d56a1b2d9399732365b26ccb990d9b361ad356a06cec362e64d994f1c65d38c9b6370d8b666c64366c6a6cd8d5a81acd8d92d9b31b34d84d9c96d366c23666b1b269ad4c0
  decide +kernel

theorem part_lrrrlrlrllrllrrr : start.l.r.r.r.l.r.l.r.l.l.r.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.l.r.l.l.r.l.l.r.r.r (by decide +kernel) part_lrrrlrlrllrllrrrl part_lrrrlrlrllrllrrrr

theorem part_lrrrlrlrllrllrr : start.l.r.r.r.l.r.l.r.l.l.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.l.r.l.l.r.l.l.r.r (by decide +kernel) part_lrrrlrlrllrllrrl part_lrrrlrlrllrllrrr

theorem part_lrrrlrlrllrllr : start.l.r.r.r.l.r.l.r.l.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.r.l.r.l.l.r.l.l.r (by decide +kernel) part_lrrrlrlrllrllrl part_lrrrlrlrllrllrr

theorem part_lrrrlrlrllrll : start.l.r.r.r.l.r.l.r.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.r.l.r.l.l.r.l.l (by decide +kernel) part_lrrrlrlrllrlll part_lrrrlrlrllrllr

theorem part_lrrrlrlrllrlrl : start.l.r.r.r.l.r.l.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1b2
  decide +kernel

theorem part_lrrrlrlrllrlrrll : start.l.r.r.r.l.r.l.r.l.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6ce3970dc69b60dc6c6d1b3360d9b1b361b2cd60e5c56ca3656ca6d944d56b8ca6ae551b48da6c6cd6c361b39b0dc1b36361ad364dc6c6c1b4e2b51b2b6526ccdb0cad9b1b361b14d955b2a8d690
  decide +kernel

theorem part_lrrrlrlrllrlrrlr : start.l.r.r.r.l.r.l.r.l.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6cd8d366c6cb90d9b1b1b26cd8d9b0d9b0366c6c9b358d90d6c9b38c6d9b184d9b1b2d91ad8d96c86cd9b0d9b0d9b1b606b358d666b0d66b1accd998366c6ce706cd86cd8d9ce0d9b01b3666c366cd98366c6cd86cd8db039c6cd8d9b0d9b1b603669b36361b3636366c1d366c6cd86cd803556b4a6ab6546d26ad4e5c95b633c4a35a6b40d9b27363666c1cdb06ccd9386cd8d3666c89b363666cd0d9b1b366836c6d8366cc6cd8d86b366366c6cd81b636d80d9b1b1b36361b366366c366cc6cd81b363635b0d9b1b31b3601b36339b1c2d9b19b3636c1366c696cd8d9236a4d55b63c36c709b36336c70ad9b46cd86cd8d9b046b5356b280
  decide +kernel

theorem part_lrrrlrlrllrlrrl : start.l.r.r.r.l.r.l.r.l.l.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.l.r.l.l.r.l.r.r.l (by decide +kernel) part_lrrrlrlrllrlrrll part_lrrrlrlrllrlrrlr

theorem part_lrrrlrlrllrlrrrllll : start.l.r.r.r.l.r.l.r.l.l.r.l.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6cb35c9b0e716c9b2d0d96738ce1ce2d4d9b866cc0d6366cd8d9b06cd9b1b1b63606cb3586cd8d9b36366c0d59b2c1b8cbc50da66d1b66c33721d336ad18da7341ad366cd836371b0d5b267306a6ce358d9b1b3634db1b03719b1cce0e67190
  decide +kernel
