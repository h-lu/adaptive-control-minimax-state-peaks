module

public import PeakReview.Proofs.MixM4.Part0092

/-! Mixed root 4, leaves 1826948 through 1846947 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrllllrrllrlrlrr : start.l.r.r.r.l.l.l.l.r.r.l.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1acb671b3136b4365c9738d8dc6c26b5a0d6c9d1b2e5c936c83572d2746cb666c936b06d38d6c9d036369b46d3686cda39b05b6386ad8d96d0da6cd9835a6b661b4da836b06d368da6d0da6d1b4da0b6c6c366761cec1acd98d99b3606ad8d74366cc6ad981b366e1b807370d8dc6c2d8e67346cd86ce6366c16ce0dc6e1ce1b363705ad1d364e9b3239a736439b27364734e682e71b1cd80736370e6c6c2e635a6b646cd686d36a366d05ce360d9b1cd86cd8e705b31ad935c35b26b6436c9ad86d936c8339c6e1b3700d99b25cd8dc39b1b09b51ce36371c2d69ad91cd686d36c8e741359cb406ccd90
  decide +kernel

theorem part_lrrrllllrrllrlrlr : start.l.r.r.r.l.l.l.l.r.r.l.l.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.l.l.r.l.r.l.r (by decide +kernel) part_lrrrllllrrllrlrlrl part_lrrrllllrrllrlrlrr

theorem part_lrrrllllrrllrlrl : start.l.r.r.r.l.l.l.l.r.r.l.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.l.l.r.l.r.l (by decide +kernel) part_lrrrllllrrllrlrll part_lrrrllllrrllrlrlr

theorem part_lrrrllllrrllrlrrl : start.l.r.r.r.l.l.l.l.r.r.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x753a34e64b665acd8c9b1aae54d86ca62
  decide +kernel

theorem part_lrrrllllrrllrlrrr : start.l.r.r.r.l.l.l.l.r.r.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1b2dc62d8d9b1a6cd8e705ae0d959b3634b0d6a9b44d9725b1b36370e6c6c2e61b8cd9c2d8d9b1cc6cd8e705cc1b2d9724db2356ca6d0358d6cc6c6c9b64d6c8e6c6c1b586d3b0dc364d99d86cec1acd8d66c0d5b1cb9c06cd8d938dc6c6b89ad681b8d8d2d366c6c96c26d368da6d0da6d1b4da0b66c6d836671b33b06b4d99b341b336366760d69acd981adc36c0da6c6d361b4da369b419b398db073b0d9b4db03666e361ae0d9d86e86cce71b0d99b360396ce61ad9ce00dc738731b8dc39c16b1cce9a8d9b0e67346ce60bc69b073636398b58e71ab51cd61cd361738d806b3369839c659b3636398b46aad9561ad4e266cd8d8d9b0da366cdb07386b8d86cb9720d95c72b50d9566d2ad44d660
  decide +kernel

theorem part_lrrrllllrrllrlrr : start.l.r.r.r.l.l.l.l.r.r.l.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.l.l.r.l.r.r (by decide +kernel) part_lrrrllllrrllrlrrl part_lrrrllllrrllrlrrr

theorem part_lrrrllllrrllrlr : start.l.r.r.r.l.l.l.l.r.r.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.l.l.r.l.r (by decide +kernel) part_lrrrllllrrllrlrl part_lrrrllllrrllrlrr

theorem part_lrrrllllrrllrl : start.l.r.r.r.l.l.l.l.r.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.l.l.r.l (by decide +kernel) part_lrrrllllrrllrll part_lrrrllllrrllrlr

theorem part_lrrrllllrrllrr : start.l.r.r.r.l.l.l.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1cccdc68b64d6c9d1d386c9ad935ad2398dc6c18d95a6b538e63648d66ad24d9c6cc5a9b4d723743a6d1b0b6473a34dc6c2d935b6272e711d386e4e6d88e9b4172d06cb366725a8d5a6ccb502
  decide +kernel

theorem part_lrrrllllrrllr : start.l.r.r.r.l.l.l.l.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.l.l.r (by decide +kernel) part_lrrrllllrrllrl part_lrrrllllrrllrr

theorem part_lrrrllllrrll : start.l.r.r.r.l.l.l.l.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.l.l (by decide +kernel) part_lrrrllllrrlll part_lrrrllllrrllr

theorem part_lrrrllllrrlrlll : start.l.r.r.r.l.l.l.l.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6c
  decide +kernel

theorem part_lrrrllllrrlrllrlll : start.l.r.r.r.l.l.l.l.r.r.l.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6cd8d9ac63666e1b363635a0d99b1b2d9835a59b4d9a1ab583998e5a3666ce1ad8d8d9b1b3606b64d96cd8d981ad9386b4e3968d8d9b46c6b4ce43656ca1aad4d56a2d693a5a0
  decide +kernel

theorem part_lrrrllllrrlrllrllrl : start.l.r.r.r.l.l.l.l.r.r.l.r.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6d36366c36c6c6cd8366c6ce70d9b06b63636c6cd80e5c9ce366c1ae4e66cd8d80dc9ccd1ad9b1c39c6c1ab363664d59ab1b3638d5a06cd8d5366c6c8366d86cd86cd8e5b06cd8d8d9b98366c6b61b3606ce366c366c6cd83666cd8d9b06ccdb1b3601ad9b1b0db1b0e66cd8d86cd83569ab1b3638d9b161ab4d58d9b19b362c0e5b1b2b51b36365b2386b36365731b0d59b1b2d93356c00e5a5b36367096cb662d9a6cd849ad933a91b2d99b24b65c96cd8d9b093699ad64c0
  decide +kernel

theorem part_lrrrllllrrlrllrllrr : start.l.r.r.r.l.l.l.l.r.r.l.r.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1b58cd9ac6366c6b61b363568399a6ce361ccd93671b36035a6cd985b1d3730d9b06cb39b303a5b626c6cd8d5a8d9ad186d8d635ac63671ad86cd8d681ccd9b0d99cd82d8d6ce1b366c1b383726b6616c74f30d9b00e9b6469c73a3630
  decide +kernel

theorem part_lrrrllllrrlrllrllr : start.l.r.r.r.l.l.l.l.r.r.l.r.l.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.l.r.l.l.r.l.l.r (by decide +kernel) part_lrrrllllrrlrllrllrl part_lrrrllllrrlrllrllrr

theorem part_lrrrllllrrlrllrll : start.l.r.r.r.l.l.l.l.r.r.l.r.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.l.r.l.l.r.l.l (by decide +kernel) part_lrrrllllrrlrllrlll part_lrrrllllrrlrllrllr

theorem part_lrrrllllrrlrllrlrl : start.l.r.r.r.l.l.l.l.r.r.l.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1ccd8d9b0b6cc6b6c1369b45ba2356c9b334d9b1ac16b5a23366c725ad8d6c26d8d6c2e9d11b2db1366c6b1b63582e5c9ad8d96c118db31b6173a25b8b649b2d366c6b0b96c9b2d9b04b5a5a46d8db0ba744b9d16c9366c6b1b63585b2d9b0d99b6096b635b0bb276120
  decide +kernel

theorem part_lrrrllllrrlrllrlrr : start.l.r.r.r.l.l.l.l.r.r.l.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1ae6366ce0d731b39c0da6d874e83696b589b3635a366c6ad0738d8dc6c399b361b38d9b00dc70e66d86ce361b3670e66cd81ae6366ce0db1b981d2db134d6c6ad1b35a30d96d89b38d6c366c6b406e3836c70d9b1ad86cd8d685b3366c3666cd825b3366c3666d82db31b67049b36395c8d6c72b94366c6ad4d6a1b3635a5ad40ad9b1cb91ad8e5721b36359b0d9b1acb6051b3635a366c6b42d99b361b3366c13666d86ccd85b6636cd8235b1cae51ce397231b36365b4366c6b4b6416cd8e5c8d6c72b90d9b1acd86cd8d96c08e0
  decide +kernel

theorem part_lrrrllllrrlrllrlr : start.l.r.r.r.l.l.l.l.r.r.l.r.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.l.r.l.l.r.l.r (by decide +kernel) part_lrrrllllrrlrllrlrl part_lrrrllllrrlrllrlrr

theorem part_lrrrllllrrlrllrl : start.l.r.r.r.l.l.l.l.r.r.l.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.l.r.l.l.r.l (by decide +kernel) part_lrrrllllrrlrllrll part_lrrrllllrrlrllrlr

theorem part_lrrrllllrrlrllrr : start.l.r.r.r.l.l.l.l.r.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1ccd3671b0b99c9b38d9b04d696b92356ccd14d8d9c6c6e361ce366c3671b605ccd8e71b0b99b3873366c11b4b6b1366c6b1b3635682d99b638d8470d99b26cd8d9b056cb64d9b1b360a6b64adc946cd8d4b66c6c929b36366c366c6b60b666cd86ccd9b04b65b361b3366c16d936ce09366c72d1b36395c86cd8d5a9b0d9b1ab535a8171b636358b66c6c6cd848365b16b649ad1ad4a66d92b94d58d569435b1b1b3638d6c1ab51acda89b2c6cd8e366c366c71b360d6a355b29356cc96b549a84
  decide +kernel

theorem part_lrrrllllrrlrllr : start.l.r.r.r.l.l.l.l.r.r.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.l.r.l.l.r (by decide +kernel) part_lrrrllllrrlrllrl part_lrrrllllrrlrllrr

theorem part_lrrrllllrrlrll : start.l.r.r.r.l.l.l.l.r.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.l.r.l.l (by decide +kernel) part_lrrrllllrrlrlll part_lrrrllllrrlrllr

theorem part_lrrrllllrrlrlrl : start.l.r.r.r.l.l.l.l.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6c
  decide +kernel

theorem part_lrrrllllrrlrlrrl : start.l.r.r.r.l.l.l.l.r.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6b4db1ad839b47383656d61b2d983699b31ad369b606d2b9c58d95cb0396c8e636c6b61b4db0738dc1ae4ce66c6c8d6c69ad8d9b01b36366c35cc6cdc0da6d86cda0e7459e399cc1b4ce66c6c81b8e371c1b8e0dc6e1b361b2d9361b4d9b4371b0d95b4c72e41cb64731cda39b0d9b0d69ad366c1b60d98db1ad86d36c1ce3706b4cd6c8d69ad366c06cc3670356cd8c6cadc61b64da1ab5963656d2c36b1ad606731cda36371b33660dc59b5b0356cc66b4e66c361ab660dc6b859d36c361cda2cf1b06cb399b1b8d8635c966b4d9b0d80d68e69b06b4cd5ca3568d6a9b0d34d5ca6b36986b5a1aab670d5a86c9ac0
  decide +kernel

theorem part_lrrrllllrrlrlrrr : start.l.r.r.r.l.l.l.l.r.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1b8dc36359369b4db06e361b2b94d6835c8d8dc6e1b1ad689b4db0da6d8371b835a66cd8d91ad681ab661ad83666c999ad68b5a36530d56a6c749672b6a358d5a93584
  decide +kernel

theorem part_lrrrllllrrlrlrr : start.l.r.r.r.l.l.l.l.r.r.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.l.r.l.r.r (by decide +kernel) part_lrrrllllrrlrlrrl part_lrrrllllrrlrlrrr

theorem part_lrrrllllrrlrlr : start.l.r.r.r.l.l.l.l.r.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.l.r.l.r (by decide +kernel) part_lrrrllllrrlrlrl part_lrrrllllrrlrlrr

theorem part_lrrrllllrrlrl : start.l.r.r.r.l.l.l.l.r.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.l.r.l (by decide +kernel) part_lrrrllllrrlrll part_lrrrllllrrlrlr

theorem part_lrrrllllrrlrrlll : start.l.r.r.r.l.l.l.l.r.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6
  decide +kernel

theorem part_lrrrllllrrlrrllrllll : start.l.r.r.r.l.l.l.l.r.r.l.r.r.l.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1b66c369b61b68366cd8d86cd8d8366c6cd86ce38d9b06cd8d9b0d9b1c6cce0366c6cd86ccd9b06cd8d9b0d99b286cd8d9b0d9b1b360d9b1b361b36366c0366c6c6cd8d9b072e1b36366c366c6cd83706ccd9ce86e360d9b361cd83671b1b36367381cd8e701b3366c6cd836738366c6cd8d9b06b835b8d8d986cd8d9b0e6c1b3367386cd839b361ce00dad16b3657289cb660
  decide +kernel

theorem part_lrrrllllrrlrrllrlllr : start.l.r.r.r.l.l.l.l.r.r.l.r.r.l.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1b36366c3666cd8366c6cd86b38d98366c6ce706cd8d9b06cd8d9b0da6d1b360366c6cd86cd8d86cd8d9b0d9b1b3606cd8d9b0d9b1b370366e1b361b36366c03666cdc366c1ce3986cd36366c6cd8367381ae71b86cd8366c6cd878d836666ce9d0e71b81b36366c3c7806b64d9c68d99b36366c1b6360d96c6c6ce26cb98d5b0e71ce1b1b363600d69b32e519cad4e6d1b16ce231b4e36b1c0
  decide +kernel

theorem part_lrrrllllrrlrrllrlll : start.l.r.r.r.l.l.l.l.r.r.l.r.r.l.l.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.l.r.r.l.l.r.l.l.l (by decide +kernel) part_lrrrllllrrlrrllrllll part_lrrrllllrrlrrllrlllr

theorem part_lrrrllllrrlrrllrllr : start.l.r.r.r.l.l.l.l.r.r.l.r.r.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x6b670d9b0d9b3361c3b31b368d86b66c39b1b03a6cd1ad98d9b06cd8d9b0e668d9b1b361b33940d9b1b1b636166cd8d9b0d9b60b1b36366c6c36366c6c6cd8d9b07072e4e3671b6361635b26c73366c6c36039b1b1c3666b6361c6cd8da6b60b1ad9b0d9b0d99b36361b06d98e366cd870f31b36361ad9c366c06d8d6c39b0b39b61b858d9b1b361b36366c16c6cd8d9b0db1b360b8366c6c6cdb059b635b0e6d0b1b36366c6cd836366c6c6cd8d9b05b01b8e30
  decide +kernel

theorem part_lrrrllllrrlrrllrll : start.l.r.r.r.l.l.l.l.r.r.l.r.r.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.l.r.r.l.l.r.l.l (by decide +kernel) part_lrrrllllrrlrrllrlll part_lrrrllllrrlrrllrllr

theorem part_lrrrllllrrlrrllrlrll : start.l.r.r.r.l.l.l.l.r.r.l.r.r.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1b34d9b1b360d9b0d9b1b1b36366c1b0d6e363661b36366c361b3366e1b360d9b1b361b035b36361b66c361b34d9b1b360d9b07666c366c6cd86b6366c0d6cd8d986d8d6c36d80366c6cd86cd8d9b071b36366c36c6cd82d86cd8d9ce0d69b1b360e5b60d9b1b361b36366c1b81b36366c366c6cd8370d9b1b361b36366c1c366c6cc6cd8d9d36c06cd8e706cdc366c366c6cd8396d80396c9ad0
  decide +kernel

theorem part_lrrrllllrrlrrllrlrlr : start.l.r.r.r.l.l.l.l.r.r.l.r.r.l.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6ad9b1b3435b1b361b0d9a6cd8d9b06d6c360db38e61b36366c366c6cd81ab9c6c6ce0d6c6cd86d8d6c036cd361b636c369b606b366c6b0d9b46d81b36366c366c6c6b4da0d9b1b361b36363671c0366c6cd86cd8d9b06d86cd8d9b0d9b1b360dc1ce36366366c6cec6d80dc6e1e370367386e361b36366c1cd8f1e01b3636366c6cd839c738366c6cd86cd8d9b06b836666cec6d839d1ce06cd8d9b0f1b81b36366366c6ce9b60366cd878f003696d5a26ce60
  decide +kernel

theorem part_lrrrllllrrlrrllrlrl : start.l.r.r.r.l.l.l.l.r.r.l.r.r.l.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.l.r.r.l.l.r.l.r.l (by decide +kernel) part_lrrrllllrrlrrllrlrll part_lrrrllllrrlrrllrlrlr

theorem part_lrrrllllrrlrrllrlrr : start.l.r.r.r.l.l.l.l.r.r.l.r.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6cd8d8d9b1b360e35b1b361b635b063671b36366c1b361b34d8d9b1b360d8399b36361c6cd8d6c6cd8386b59b0db61b0d99b36361b360369b61b859cd8d8b1b36366c366c6cd838d9b1b361b4d6c1706b6366c39b42cda6b61ce16366c6cd86cd8d9b071b36366c366c6cd8380d998da6d873859cd8d8b1b363668d9b1b360e366c6cd86b6366c1c1ad36366d82cdb1b4736163671b36366c1b1acd8d9b1b360e06e38b3654db1b361cd859cda370b0e6d1b166e362c6cd8d9b0db1ad82e36c6cd87368581b28
  decide +kernel

theorem part_lrrrllllrrlrrllrlr : start.l.r.r.r.l.l.l.l.r.r.l.r.r.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.l.r.r.l.l.r.l.r (by decide +kernel) part_lrrrllllrrlrrllrlrl part_lrrrllllrrlrrllrlrr

theorem part_lrrrllllrrlrrllrl : start.l.r.r.r.l.l.l.l.r.r.l.r.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.l.r.r.l.l.r.l (by decide +kernel) part_lrrrllllrrlrrllrll part_lrrrllllrrlrrllrlr

theorem part_lrrrllllrrlrrllrrll : start.l.r.r.r.l.l.l.l.r.r.l.r.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1ce366c6c3671b36366c0e66d361ccd9b1b0366ce1ccd9b076635b380d9b1b361b36366c1b36366c3666c86ce70d9b0d9b1b360d9b1b361b36366c06cd8d6c366c6cd8366c6cd86cd8d9b0366c6b46cd8d9ce06cd8d9b0d9b1b3600d66cae5172ad5366c6e15cd8d8a1b52d72b510d9b1b36366c1b3636366c6cd81b38d9b1b34366c6cd8d9b01ce35a6c3671b3635a0d6cd87335a6c06d9c39c6e0d6cd86e360d9b1b361b36366c1b36366c3666cd80d9b1b361b2d9b06cd8d9b0d95b21b36366c366c6cd8366c6cd86cd8d9b006d62d66ad1396d20
  decide +kernel

theorem part_lrrrllllrrlrrllrrlr : start.l.r.r.r.l.l.l.l.r.r.l.r.r.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1ccd66c3671b36358366ce1ccd66c0d731b36706d8d7303b1b386e63661b36366c35b360d9b1b361cb506b4d8d5a366c6b46ad4366c6cd8d9b06cd8d8d9b1b3600dac5b395a89cb64359b1ab46b66356a1b38d9b1ac366c6cd8d9b01ccd66c3671ad98366ce1ccd66c06e6366c366cd863cc738d86b670dc6c0ec6cd86b98b1b36366c3568d9b1b361cad406d35ab439c30
  decide +kernel

theorem part_lrrrllllrrlrrllrrl : start.l.r.r.r.l.l.l.l.r.r.l.r.r.l.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.l.r.r.l.l.r.r.l (by decide +kernel) part_lrrrllllrrlrrllrrll part_lrrrllllrrlrrllrrlr

theorem part_lrrrllllrrlrrllrrrl : start.l.r.r.r.l.l.l.l.r.r.l.r.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b36366c6cd83669b1b36366c0d99b3635a1b38d9b1b360399acd86ce366c6c1ad9b0d9b360366c6cd86ccd986ccd9b0d666cc1b36366c366c6cd8366c6cd86b3366c06cd8d9b0d9b1b360d9b1b361b3366c0d9b1b361b36366c1b36366c366c6cd80359cae5172b539c716e3889b4b5ab44366c6cd1b36366c1b36366c396cd81b36366c6cd83669b1b36366c06cd8d9b1b360d99b1b36366c0e66cd361b38d9b1b3406b59b0d9b1b0d99b363586d8d83b31b4db0e6c1ad66c39b1ce03b31ce3706b66c371b06cd8d9b0d9b1b360d9b1b361b3366c01b52d9cad44e5b20
  decide +kernel

theorem part_lrrrllllrrlrrllrrrr : start.l.r.r.r.l.l.l.l.r.r.l.r.r.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b34d8d6cd8366c6cd86b43671b3636686b36366c6cd80e66cd8d86cd8d9b1b3606cd9b0e66cd36036ce1b8d86cd9b0d9b0798e6c73835b38738dc076366c35b31b360d9b1b361cb66c1b36366c399c80dac6ce56a1cd863b1b361ae70d9b06cd8d635b360d9b1b361cb41b363635b360d9b1b361ad43671b3636686b36366c6cd807335a6c33671b4d8635b386da361ccd69b0d9b036cc6cd873366c38798e6c6e0d6ce1ce3601b36b0dc30
  decide +kernel

theorem part_lrrrllllrrlrrllrrr : start.l.r.r.r.l.l.l.l.r.r.l.r.r.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.l.r.r.l.l.r.r.r (by decide +kernel) part_lrrrllllrrlrrllrrrl part_lrrrllllrrlrrllrrrr

theorem part_lrrrllllrrlrrllrr : start.l.r.r.r.l.l.l.l.r.r.l.r.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.l.r.r.l.l.r.r (by decide +kernel) part_lrrrllllrrlrrllrrl part_lrrrllllrrlrrllrrr

theorem part_lrrrllllrrlrrllr : start.l.r.r.r.l.l.l.l.r.r.l.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.l.r.r.l.l.r (by decide +kernel) part_lrrrllllrrlrrllrl part_lrrrllllrrlrrllrr

theorem part_lrrrllllrrlrrll : start.l.r.r.r.l.l.l.l.r.r.l.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.l.r.r.l.l (by decide +kernel) part_lrrrllllrrlrrlll part_lrrrllllrrlrrllr

theorem part_lrrrllllrrlrrlrl : start.l.r.r.r.l.l.l.l.r.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1a
  decide +kernel

theorem part_lrrrllllrrlrrlrrll : start.l.r.r.r.l.l.l.l.r.r.l.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x7353731b30d9b1a9b36399a0dc69b38d0d99c99cb64e13a5a68d9b1b1b26cd9b0d69b06cd8d8d9367386cd86b3606ce364d9c6c873364d9c68ec9b3636426b2d96e3133573324e50
  decide +kernel

theorem part_lrrrllllrrlrrlrrlrl : start.l.r.r.r.l.l.l.l.r.r.l.r.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1acd8d9935a6c6cd8e35a70366c6c6b49b36366c365b346cb60366c6c9b366d0d8d90d9b1c6c9cd8d1ad9c4da9b1b2135a6ab9466b6526c8d6cd8d86d8db0d9b606cd9b1b360da6d87381b36366c366c6d1b2d83566cd86cd8da366c701b366c366730d9b1b34cd98366c6ce741b2d8d61b36366c365b1ab601b363670d9b1b0e71ce0d9b1b361b36366c1ce39c0d99a6cdb1b60e6d1ba06cdb0dd1b81b8d8d98d9b1b3b1b60366c78f00d99b26cd8d8d9b1b073634d9ce0764d738e70d836a6c6c9b4da8dc6e006d5a2d66cae518e674c0
  decide +kernel

theorem part_lrrrllllrrlrrlrrlrr : start.l.r.r.r.l.l.l.l.r.r.l.r.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6b9366399b36361b360dc9b638d1ad9a6c366d1b80d69a9d36668366c6c9c6cd8d8d9384e5a68e66cd8d86cd86ce366c6cd8386b669b0d9b1b0e66cd8d86cd81ad98d9b0d9acd86cd836cc7368dc1ad9c39c6c06cd8d9b0e70b6c6d87384d8d9b1b361b36361c6cd8d9b0db1b360e0d9c69b36366c16c6b3364d9b1b1b360d9c06b9360
  decide +kernel

theorem part_lrrrllllrrlrrlrrlr : start.l.r.r.r.l.l.l.l.r.r.l.r.r.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.l.r.r.l.r.r.l.r (by decide +kernel) part_lrrrllllrrlrrlrrlrl part_lrrrllllrrlrrlrrlrr

theorem part_lrrrllllrrlrrlrrl : start.l.r.r.r.l.l.l.l.r.r.l.r.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.l.r.r.l.r.r.l (by decide +kernel) part_lrrrllllrrlrrlrrll part_lrrrllllrrlrrlrrlr

theorem part_lrrrllllrrlrrlrrrl : start.l.r.r.r.l.l.l.l.r.r.l.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6b4d9b3835a6cd9c0d9b0db1a6ce344e5c9a399b361b38d9b073366c399b363606b98d9b3835cc6ce701d3636c68d9b61ad1b36396a0d9c69b63561b63364d9b1ad8072d935a0d9b1b1b26cd8d9b0d9b056cdc36364d9b1b361b3636c0d86d8d8d92b66c6c6c946cd8e5359b1b2389b36366c366c36c6d872d82d9b1b361b36366c1b36366c35b1b3604e366c6cd86cd86d8d9b0d9b05b363668d9b1b0d9b1b361b6366c09c366c6cb946cd8d99b286cd8d9b0d5a9ab4366c6cd86ad4d5a069b36354d9b1cae436c6c6c9b36c3569ad40ce80
  decide +kernel

theorem part_lrrrllllrrlrrlrrrrl : start.l.r.r.r.l.l.l.l.r.r.l.r.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b38d9b1b360d9b1b36366c0d99b36366c1b36366c6cd80e66cc738d9b1b06b66366b6360366c6cd86ccd86cd8d9b0d699b306cd8d9ba0d9b46c366c6cd86b4d68d9b406cd8d9366c6cd8366c6c6c9b39c366c359b00d5a738e2b6651cab54da6d86c57368d8a1b355a8d6ad20d9b1b1b36366c1b3635a366c6cd81b36367386cd835a6c6cd8d9b01b38d9b1ad8366c6cd8d9b0399b363686ce366c6cd806cd8d9b0d9a66cc366731b3633660d9b1b361ad35a366d06cd8d9b0d9b1c6d35a0366c6cd86ccd9b06cd8d9b0d99b306cd8d9ce0d9b1b360d9b1b361b36366c01b3956a3569b8e2b950e5b520
  decide +kernel

theorem part_lrrrllllrrlrrlrrrrr : start.l.r.r.r.l.l.l.l.r.r.l.r.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1ce366c6c3671b36366c0e66d361ce366c6c0d731b366c1ae4d9b380e9b31ad98d9c1b36366c396c366c6cd86cce41b38d366c6b0d99b26cd8d9b00dac5ad5a272e43669b1ad9b06cd8d9a35a1b38d9b1b360d66c6cd8d9b01ccd9b1b0d9c6cd8d9b0366cd873366c6c06b66371b0d9b361b360f31ce39c1ad9c39c6c0ec6cd86b98d9c1b36366c396cd8366c6cd872e406cb6c4d720
  decide +kernel

theorem part_lrrrllllrrlrrlrrrr : start.l.r.r.r.l.l.l.l.r.r.l.r.r.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.l.r.r.l.r.r.r.r (by decide +kernel) part_lrrrllllrrlrrlrrrrl part_lrrrllllrrlrrlrrrrr

theorem part_lrrrllllrrlrrlrrr : start.l.r.r.r.l.l.l.l.r.r.l.r.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.l.r.r.l.r.r.r (by decide +kernel) part_lrrrllllrrlrrlrrrl part_lrrrllllrrlrrlrrrr

theorem part_lrrrllllrrlrrlrr : start.l.r.r.r.l.l.l.l.r.r.l.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.l.r.r.l.r.r (by decide +kernel) part_lrrrllllrrlrrlrrl part_lrrrllllrrlrrlrrr

theorem part_lrrrllllrrlrrlr : start.l.r.r.r.l.l.l.l.r.r.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.l.r.r.l.r (by decide +kernel) part_lrrrllllrrlrrlrl part_lrrrllllrrlrrlrr

theorem part_lrrrllllrrlrrl : start.l.r.r.r.l.l.l.l.r.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.l.r.r.l (by decide +kernel) part_lrrrllllrrlrrll part_lrrrllllrrlrrlr

theorem part_lrrrllllrrlrrrll : start.l.r.r.r.l.l.l.l.r.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrllllrrlrrrlrl : start.l.r.r.r.l.l.l.l.r.r.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1b358d9b32d0db1b582cdb1b361cda168d9b16a6cda36c339b1b186e362e56366c6cda1c9b3639b0c1acd9723969b6362d9066d86b4dc6c5c8d56a736363371b10d9cb46ce5c82d8359b362d46ad4d9a5ca86cd635ac171b3568d66ab50db1b360b873370cdc716366cd86cc6ccd9b0c35b19b362c74d98d6cc60d9a5ac6cd8d8b6c6c46b2d5399a6738dc20d39b0d959ca9b3639b0ce6c6e186cd8b36716366cd867339b0c1acd9b16c8d66a736362d9b1069b80
  decide +kernel

theorem part_lrrrllllrrlrrrlrrl : start.l.r.r.r.l.l.l.l.r.r.l.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x733a53a74a35ca7364355aa6d8cd9b1872b65399b4a0d98e3715ae29d336c51cae94ec74a1ab5366c5ca8d56a9b63367141b263666c6d8d61b366c3666d81ae6366d836c6b66074cd7318e9b361d8d9b039a74b1b38d636b181b36c370c74d98db163cc6cd68c371b1b589ccd9b0d9c6b0367319b362c6e6366c35b3861d335b163a6cd86e62c0dc6c360
  decide +kernel

theorem part_lrrrllllrrlrrrlrrr : start.l.r.r.r.l.l.l.l.r.r.l.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1b32b9535b19b3630db15ae29d336c60d69b362d9c46ad4d9b16cd8834cd5a9b362e546cab9535b19b38a1b35a359b362d41a63b1b361ae631d366c3b1b3607363b1b0ec74d81ce362b71b14d9b3619ce366c30d73866cdc2c76366c35b38606e389b363366c536c6cd86b98c3b19ad8c74d9b0db1b360366c5ca9b38e70e4e71b861ccd8cd9c5366ce1b387339b0c0d98e0
  decide +kernel

theorem part_lrrrllllrrlrrrlrr : start.l.r.r.r.l.l.l.l.r.r.l.r.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.l.r.r.r.l.r.r (by decide +kernel) part_lrrrllllrrlrrrlrrl part_lrrrllllrrlrrrlrrr

theorem part_lrrrllllrrlrrrlr : start.l.r.r.r.l.l.l.l.r.r.l.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.l.r.r.r.l.r (by decide +kernel) part_lrrrllllrrlrrrlrl part_lrrrllllrrlrrrlrr

theorem part_lrrrllllrrlrrrl : start.l.r.r.r.l.l.l.l.r.r.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.l.r.r.r.l (by decide +kernel) part_lrrrllllrrlrrrll part_lrrrllllrrlrrrlr
