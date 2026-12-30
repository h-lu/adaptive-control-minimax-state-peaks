module

public import PeakReview.Proofs.MixM4.Part0097

/-! Mixed root 4, leaves 1924312 through 1944234 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrlllrrllrr : start.l.r.r.r.l.l.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1ab71b168e8d9c5a6d36b439c2dc711b43aa5ab67168e82d7538744d6b1b35686b917368dc29ad358e569ccb4366c6b4d60d366c6b3586d35ac11ace55a8d569b8d8ce54365b58e0cd6b1acd5a1b4dac14dc6c67389b3639367186cd8e6d0e6371b8635b1b8d86cdb0e606ad3996a371b19ca9b6363367181ca6ad395a36716a6cd8d3990d66b46ace568341b8e2b95369ad61ad16b4e88da6b587385738e29acd68d5a732d0d96b622d96d26b9105caad9ad86e15b8e28e746e15a9b36359ad0db1ad82ba6d873a143cab472ab9b46e15b2a08
  decide +kernel

theorem part_lrrrlllrrllr : start.l.r.r.r.l.l.l.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.l.l.r (by decide +kernel) part_lrrrlllrrllrl part_lrrrlllrrllrr

theorem part_lrrrlllrrll : start.l.r.r.r.l.l.l.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.l.l (by decide +kernel) part_lrrrlllrrlll part_lrrrlllrrllr

theorem part_lrrrlllrrlrllll : start.l.r.r.r.l.l.l.r.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1bca3972e45b3c9e703ad1aad668733b1c0f1ae70e81b3639e546c73a360d98d9cb70f871b06ce335371cc7330db1b866ce2c7636c6c36c6ce0355aad1cacd4d9b19ca81d8eb26ab6719cb06ce9d0077916e2939726b45e9397670f20ec9d90e9ab5873a1e38365b2d00
  decide +kernel

theorem part_lrrrlllrrlrlllrll : start.l.r.r.r.l.l.l.r.r.l.r.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1d93ae4d836753a0e9d86e1a39726c39b1b1ce1d9c39cc3c7606b2d9b0e666c7363606b4d68d5a73334365b36381e70da5d383b2766c0e5ad8e1ae40db16d8d9b0dc878e5c36c3b1b3636c1d8e71b01d53b235a5b8d8d639581ab568d95a6ce2d990e9ab5839d1e073e48d8e746c39c788766c3b360f1e0eb36c1da6c1ced035b1b361b38c7670e7306d8db1b0d6c6cd83b361d9b00e566a9b363367186d8e2cd996366c6d86c6d8d8c1b363a3569ab46b580ece1c770ec1da6c3b383d87701b2e6c6c3671b1b1cd9b0f1ce01b36368e566a9b32ce560d699b363a00
  decide +kernel

theorem part_lrrrlllrrlrlllrlrll : start.l.r.r.r.l.l.l.r.r.l.r.l.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6e9da19e236cd86cd6c36c1ab6c36c6c1d9ad1b60e6d8d81d4d9b1b361ad8d9b03b346d8d6c36d80eb3668d9ad81d9ad1b601b636c34d9b18d9b46d8d86cd8d9c0d66cc6cd686d361b35a366c3586d9b0d69b361b5a0d5b361b35a3600d5db0ee0dc3b46d861b4d8d9b0d9b18e9b6361d8d9c0d5b3587368d86cd36c366c1d9b361b360e9b636c03959aa6ce339986cd8db0d36716369b61b361b636300
  decide +kernel

theorem part_lrrrlllrrlrlllrlrlr : start.l.r.r.r.l.l.l.r.r.l.r.l.l.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1ec3e0dc3a7618ee3871d66d83b4d81e69ce0ee383d6876d00dc6c5b1b38b1b36366d0d9b0d9b1b61c1b3639b0e371b16c359b635b06da361b36369b4366c072b4e65ca35ac367166cac6d36c36d83639b1b1680e5e26e47c939766e0f206b2dc71672b0d9c59ac6cd8e6c38dc6c5c0ea746ae5728d6b00
  decide +kernel

theorem part_lrrrlllrrlrlllrlrl : start.l.r.r.r.l.l.l.r.r.l.r.l.l.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.l.r.l.l.l.r.l.r.l (by decide +kernel) part_lrrrlllrrlrlllrlrll part_lrrrlllrrlrlllrlrlr

theorem part_lrrrlllrrlrlllrlrr : start.l.r.r.r.l.l.l.r.r.l.r.l.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x792f47703b361c6f03d9c3872ecd87640e556ce33546ce2ce54db1b19b3630763a356b46d80f27e11bc874e8ead1d835d380d678ec363c7861b38e63998e731cd0d9b1b8d86cd8d9c1b6c6c3a6ce0365a6ccd86cd8ce54d9c731ce301acd63a5b8770e8d8359a6b346ce33998f1cc6cd06ad68d5a6ccd00
  decide +kernel

theorem part_lrrrlllrrlrlllrlr : start.l.r.r.r.l.l.l.r.r.l.r.l.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.l.r.l.l.l.r.l.r (by decide +kernel) part_lrrrlllrrlrlllrlrl part_lrrrlllrrlrlllrlrr

theorem part_lrrrlllrrlrlllrl : start.l.r.r.r.l.l.l.r.r.l.r.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.l.r.l.l.l.r.l (by decide +kernel) part_lrrrlllrrlrlllrll part_lrrrlllrrlrlllrlr

theorem part_lrrrlllrrlrlllrr : start.l.r.r.r.l.l.l.r.r.l.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x6cedc1c7b0f81ec3d83d87b00
  decide +kernel

theorem part_lrrrlllrrlrlllr : start.l.r.r.r.l.l.l.r.r.l.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.l.r.l.l.l.r (by decide +kernel) part_lrrrlllrrlrlllrl part_lrrrlllrrlrlllrr

theorem part_lrrrlllrrlrlll : start.l.r.r.r.l.l.l.r.r.l.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.l.r.l.l.l (by decide +kernel) part_lrrrlllrrlrllll part_lrrrlllrrlrlllr

theorem part_lrrrlllrrlrllr : start.l.r.r.r.l.l.l.r.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1acde4738baec1c0d96f238d9c361b2dd1c6ea8e1b072e4e5c8d9b0f4e1cbd8707b13e4875a3ac3572b51ad683a74753a81bc8e37470dd47601d93b2365b8e3670d86cb71c6e3a1b00e71b8e1b38ddb11c0
  decide +kernel

theorem part_lrrrlllrrlrll : start.l.r.r.r.l.l.l.r.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.l.r.l.l (by decide +kernel) part_lrrrlllrrlrlll part_lrrrlllrrlrllr

theorem part_lrrrlllrrlrlr : start.l.r.r.r.l.l.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x72f64ec84b9e978878bc92d6c6e361d35b06b6366c39ad81d3b0ba7610f49bb1c1bc874e36ad0d74c1cb9686ccd98e71b1ce360d69ad1acd366c1acd8d69ad0396c72d1d397306ad8d5ac396b5803e8ba49cb94b65b1b3639c1eb41ad93a1e8ba407d9c6ba3a110
  decide +kernel

theorem part_lrrrlllrrlrl : start.l.r.r.r.l.l.l.r.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.l.r.l (by decide +kernel) part_lrrrlllrrlrll part_lrrrlllrrlrlr

theorem part_lrrrlllrrlrrlll : start.l.r.r.r.l.l.l.r.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1f2e70ec71d8db03c9cbcc701de4706e8cd3cc71cec1ae6366c370399b1d3c31cb98ec71b806d8d9c37439d863b3871d9b0f381d9b0f30db1adc03973872e781f28ead9b180dd3b0ce46b39c73b07636c301d3aa75a46cea838e73639c3cc73474e0d5b1b33539c07a72e61d3a80e6b2ec731b43c731b1d9b0e7303cac9acb66c71cac077a476074ecd87986d98d9b606cdb0e66c3a7981b8e63953cc743b1b361b6398771b0ece00f2f31c3cc71dc3a0d56cd1acb2f31cd000
  decide +kernel

theorem part_lrrrlllrrlrrllrlll : start.l.r.r.r.l.l.l.r.r.l.r.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1dd198ecd874d9b06cd9a6c3671ce07339b0d9b1cc3b31ad9b01b36366c367170ed1b8d86b6366c0db1b361ad8d9b06e6c7383a6e3600db3876398d658ecd874d9c0ecd874e61d9b0ecd80e566b1b363670d9c586ce2ce563b1b361ad8d9c00eb1b6686789d9b1b60e6e360db361b3666b03666cd8d9b06b3639b360758dacd01ad9b0e66d839d0ec6d9c1b0ecda39b074dc6e0769b0ece079b1ce0e9b8d8359b33661b34d9a6cc00
  decide +kernel

theorem part_lrrrlllrrlrrllrllr : start.l.r.r.r.l.l.l.r.r.l.r.r.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1af45a74b0d6c6cd86cd8e61cdc6c3a6ce076366c35b1b360f38dc1cd9b01b32ce54d9b1cc6ce34366c6ce1b38b1ab6c371b0d9b1b3803b1cacb6c731ae34366c731cac74d9b0ec6ce03aad472b2d9b1cc72b00e7336b0d9b1b0e760db361acd99ac1b839a6c74e1cd9c39cc366b3586cd8d8077163a71b6366c1d9c3cc3b1b606cd398e69ac74e00
  decide +kernel

theorem part_lrrrlllrrlrrllrll : start.l.r.r.r.l.l.l.r.r.l.r.r.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.l.r.r.l.l.r.l.l (by decide +kernel) part_lrrrlllrrlrrllrlll part_lrrrlllrrlrrllrllr

theorem part_lrrrlllrrlrrllrlr : start.l.r.r.r.l.l.l.r.r.l.r.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x74dcc33c63b361d9b06b66c399b606cdb0d9c6c3a6e603b1c74ec1d8d6c361d9b0f23b361d9b03b361d9b075b0ece00ee2d1adb1adc19cec3035e635b38370dd186e8ccecd87987635ce06e635b837406ea0
  decide +kernel

theorem part_lrrrlllrrlrrllrl : start.l.r.r.r.l.l.l.r.r.l.r.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.l.r.r.l.l.r.l (by decide +kernel) part_lrrrlllrrlrrllrll part_lrrrlllrrlrrllrlr

theorem part_lrrrlllrrlrrllrr : start.l.r.r.r.l.l.l.r.r.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlllrrlrrllr : start.l.r.r.r.l.l.l.r.r.l.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.l.r.r.l.l.r (by decide +kernel) part_lrrrlllrrlrrllrl part_lrrrlllrrlrrllrr

theorem part_lrrrlllrrlrrll : start.l.r.r.r.l.l.l.r.r.l.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.l.r.r.l.l (by decide +kernel) part_lrrrlllrrlrrlll part_lrrrlllrrlrrllr

theorem part_lrrrlllrrlrrlr : start.l.r.r.r.l.l.l.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1f9397670e0d9d641e47b361e4766c3b381d9c3cc3731adc06b4bb1b361e3660ec6ce1b1d9b0e9b3600ef3870f25d9b0ec0ec9f31c01ec9c766c3b307670f23c7606b2f1b31ac366c766c3b300f937670e0d9d3a03b98d9b0dd0dd18ec74d1d9b0ecc1d9c3b0dcc6b7007b1d1e3a1e3a39d81acbb1d0e69b1d9c3b001cb972366c36c6d9c66b0e565b36366c367183a9d1b95a36b01e36753a1d80ec753a356ad1ad9836753a06e4e476366c71cac76366c35b1b36076366c35b1c3b361d366c072b2d9b1c6cac3671672b1b3638d9b1c03b1d9c66b0d5976366c360ea751e54ea003bb8ec13d897e49cbb8741cf920f20f27646cb9c365e371c3600
  decide +kernel

theorem part_lrrrlllrrlrrl : start.l.r.r.r.l.l.l.r.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.l.r.r.l (by decide +kernel) part_lrrrlllrrlrrll part_lrrrlllrrlrrlr

theorem part_lrrrlllrrlrrrl : start.l.r.r.r.l.l.l.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x7d38e70ece1d1d8e0d97346b8d363a701e9cb9c1cec81e719e26ce70e66e03b38f1b618d9b1b3601cece1d1b635b06b70d9b0e760734d98e9c3a6ce1d8d1d9c3cc03cb9c3a71ae6366c0d57346b2e9c035b6366c38e9b618738cd39c7361ce37006cf2790eb46ad668753a836c8ead1b36399cc366c6b4d81d8d6c6b361d8d6c0372cd86ce336371a6cc366c6ce1cb1d3670ec730355acd1caad9c69ccc0763ac9b5c69b06cea074e9c731e63a36c6d81b34e639a6b1d380ec6d363a71ce0da6c6cd39800f92eb635b0e9ad81dd1c0f93d2379071d9b1d8db0c6b6399b03d35cc3a7403e9d1e0e1e4bab6365cc3a7581dd1c00
  decide +kernel

theorem part_lrrrlllrrlrrrr : start.l.r.r.r.l.l.l.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1ce5e7a46c38766760ec3cbb361d0ec9766c3b380f2d26cb5c6ce1b01de4701e5d89366c5b38d9d91d836c03b3c8ec0
  decide +kernel

theorem part_lrrrlllrrlrrr : start.l.r.r.r.l.l.l.r.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.l.r.r.r (by decide +kernel) part_lrrrlllrrlrrrl part_lrrrlllrrlrrrr

theorem part_lrrrlllrrlrr : start.l.r.r.r.l.l.l.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.l.r.r (by decide +kernel) part_lrrrlllrrlrrl part_lrrrlllrrlrrr

theorem part_lrrrlllrrlr : start.l.r.r.r.l.l.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.l.r (by decide +kernel) part_lrrrlllrrlrl part_lrrrlllrrlrr

theorem part_lrrrlllrrl : start.l.r.r.r.l.l.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.l (by decide +kernel) part_lrrrlllrrll part_lrrrlllrrlr

theorem part_lrrrlllrrrllllll : start.l.r.r.r.l.l.l.r.r.r.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlllrrrlllllrl : start.l.r.r.r.l.l.l.r.r.r.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6e38ae54da5b3626b645cda38a3a6d61b1c9738d8c9acd68e8e5729b632e51ad835b16cd8c2d9b1ab395a86cdb07890
  decide +kernel

theorem part_lrrrlllrrrlllllrr : start.l.r.r.r.l.l.l.r.r.r.l.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1b638d5cad1d0e5b48b66d61b8693956a6ccae546da38ad994d9b1b361b19b68e286cd8e3569ab4741a6cd8e3956a6e32b950da5b3638235a6ccb946b61cad4dc6c5b388d6b41b5a3a359cad1ad819ad5a35a6ccb9439b50e747a0c6b6366c39b60b366d86e16366c6cd86cd8d9b066cd8d9b0d9ad82c366c6cd61b6366c17386b6366c39b60b61b4d8d9b0d9b1b36836366c6cd86cd8d9ad060dc65ca6d8e2dc646b61b636c370b39c6c58d9b1b361b366c166b6366c39b42c0d9c371c56cca6d366c36c2cdb47146d36c370b39c6c58d9b1b361ad8d9b05c6cd8d9b0d9b60b06ad395a3a3665ca6da38b7191ad81b20
  decide +kernel

theorem part_lrrrlllrrrlllllr : start.l.r.r.r.l.l.l.r.r.r.l.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.l.l.l.l.l.r (by decide +kernel) part_lrrrlllrrrlllllrl part_lrrrlllrrrlllllrr

theorem part_lrrrlllrrrlllll : start.l.r.r.r.l.l.l.r.r.r.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.l.l.l.l.l (by decide +kernel) part_lrrrlllrrrllllll part_lrrrlllrrrlllllr

theorem part_lrrrlllrrrllllrl : start.l.r.r.r.l.l.l.r.r.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlllrrrllllrrl : start.l.r.r.r.l.l.l.r.r.r.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6d8e332e761c5366c71ad46a5b362d9b1c396c88da9d1a696b2d6936355aa70d948
  decide +kernel

theorem part_lrrrlllrrrllllrrrl : start.l.r.r.r.l.l.l.r.r.r.l.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b2b664d8d9b1b1a5b636c39c26cd8399966cd8d2d0d6ca7134d95ca6c74db0dc2e746c4d86ccb664d8db1b61ce16d8db0dc26d381acd95a8db0d96ad926b606366c6c6c99b635b0d9b431b3636364d6366c6cd86d8d86b06b6368d93a3671b1b26ad06cd8cb366c6989acc6d36c35b0cd9b1b361b4d6c16366c6cd86d8d6c1a6cd8d9b0d9b60c36c6cd686d39a1c6cd8d9ad0d9b1b360b9c1b36369b0da6c6b43968d9b1acd86b6365b06b0366d86c5b6389b1acd9b0d8b66d86d1361b3634d9ce1ce0b6366c69b36366c19ac0d9c0
  decide +kernel

theorem part_lrrrlllrrrllllrrrr : start.l.r.r.r.l.l.l.r.r.r.l.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b38ae54d9ad86c56d8e28e71966ccb1b3636c39c2cdb1ad873858359ab4746cb5a4e0cd69cad47472b4dc716cc8d6c1b63359ab4741366c6cd86c66cd8d9b0d89b36366c3669b360cd9b1b361b366c186cd8d9b0d9b0cd9b1b361b46366c6cd86cd8d869b36366c366c6cd83072ae54d9b1a5ca8d96d3166cb6c62d06d26d8e2b66535a6cd86cd9a16cd9b0d88d9b1b361cd6166cd9b0db0b1b36366c366c6cd83366c6cd86cd8d9b060d56a72ad51b8cae54db1c56d328390
  decide +kernel

theorem part_lrrrlllrrrllllrrr : start.l.r.r.r.l.l.l.r.r.r.l.l.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.l.l.l.l.r.r.r (by decide +kernel) part_lrrrlllrrrllllrrrl part_lrrrlllrrrllllrrrr

theorem part_lrrrlllrrrllllrr : start.l.r.r.r.l.l.l.r.r.r.l.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.l.l.l.l.r.r (by decide +kernel) part_lrrrlllrrrllllrrl part_lrrrlllrrrllllrrr

theorem part_lrrrlllrrrllllr : start.l.r.r.r.l.l.l.r.r.r.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.l.l.l.l.r (by decide +kernel) part_lrrrlllrrrllllrl part_lrrrlllrrrllllrr

theorem part_lrrrlllrrrllll : start.l.r.r.r.l.l.l.r.r.r.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.l.l.l.l (by decide +kernel) part_lrrrlllrrrlllll part_lrrrlllrrrllllr

theorem part_lrrrlllrrrlllr : start.l.r.r.r.l.l.l.r.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1b8d2d36658db1d1b5a36c1cb917368dc39239996ce26b46d68ec369c364b6b1b5a1ce86e37043599aab951acd590b959a9ce362cd9c586ce2d3656369b5a1ce169ce362d06b55a359a9b32ce5604
  decide +kernel

theorem part_lrrrlllrrrlll : start.l.r.r.r.l.l.l.r.r.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.l.l.l (by decide +kernel) part_lrrrlllrrrllll part_lrrrlllrrrlllr

theorem part_lrrrlllrrrllr : start.l.r.r.r.l.l.l.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1ab4dc6572a365672a72d98d68b71c50e6d560b6a6acd9572a1e1365ad89ae45ad93a26b4d635a6ad4369acd682d6b1ad35a1ada11ad3568d56a6cab950da5b3622db16cd8e1cb691355a9b38b9c46cd9b0d8b95366b46d85ad8db086b4d68d5a6ad05ad39968e55a9b6362d9c4359ad1ad35a086b695d28db46572a6cb66c4d68b5b274416b4ad5369ad61d16d28e5b49ae45b8e29acd68d69ab4365ad22d96b626b910e9aab5a572a08
  decide +kernel

theorem part_lrrrlllrrrll : start.l.r.r.r.l.l.l.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.l.l (by decide +kernel) part_lrrrlllrrrlll part_lrrrlllrrrllr

theorem part_lrrrlllrrrlrllll : start.l.r.r.r.l.l.l.r.r.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlllrrrlrlllrllll : start.l.r.r.r.l.l.l.r.r.r.l.r.l.l.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360e366c6cd86b6366c1c366c6cc6cd8d9b06cd86cd8d9b0d9b1b360d9b0366c6cd86cd8d9b06c6cd8d9b0d9b1b360e1acd36738738d836cd86c366c6b1b36366c1b36036c6cd8736859cda370b1b36366c366c6cd83366c6cd86cd8d9b061b36366c36c6cd82dc35b1b361cda16366c6cd86cd8d9b06c6cd8d9b0d9b1b360e035a6d0
  decide +kernel

theorem part_lrrrlllrrrlrlllrlllr : start.l.r.r.r.l.l.l.r.r.r.l.r.l.l.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360d9b0d9b1b361b36366c1b0d969b3639d1b06cd8d9b0d86ccd98d9b1b37036cd86c0d9a6cd8d9b06cd86cd8d8d9b1b360d9b06b9c6c6cc366c6cd86cd8d9b036666ce70e71b06cd8d9b0d80d9b1b361b36366c1c6cd8d9b0d9b1b360c6cd8d9b0d9b1b360e58d9b1b361b36366c1b06cd8d9b0d9b1b35a0dc366c6cd86cd8d9b070d9cd86d36c39c1b36366c1b63781b36366d8db0366c6d360e5b00e5c9ad0
  decide +kernel

theorem part_lrrrlllrrrlrlllrlll : start.l.r.r.r.l.l.l.r.r.r.l.r.l.l.l.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.l.r.l.l.l.r.l.l.l (by decide +kernel) part_lrrrlllrrrlrlllrllll part_lrrrlllrrrlrlllrlllr

theorem part_lrrrlllrrrlrlllrllr : start.l.r.r.r.l.l.l.r.r.r.l.r.l.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x6d36c370b39c6c58d9b1b361b36366c1c6cd8d9b0d6c6cd83835b1b361b635b066d36c370b1b363668d9b1b360e366c6cd86cd8d9b0703671672a6d8d6c39c2ce6d1b161ce362cd9c58d9b1b361b4db05c6d8d6c39b0b0394d9c572a6d35b0e70b39b1b161cd8d8b36714d9b1b361ad8d9b071b4d6c39b0b06b4d95ca36b0e56a6e362d9c46d6068
  decide +kernel

theorem part_lrrrlllrrrlrlllrll : start.l.r.r.r.l.l.l.r.r.r.l.r.l.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.l.r.l.l.l.r.l.l (by decide +kernel) part_lrrrlllrrrlrlllrlll part_lrrrlllrrrlrlllrllr

theorem part_lrrrlllrrrlrlllrlrl : start.l.r.r.r.l.l.l.r.r.r.l.r.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360cd9b1b361ad366c18d99b31b36366c1b361b36366c366c6cd8366c0d9b1b361b36366c1b361b36366c366c6cd8386ccd98d9b1b360db361b0d99b31b36366c1b36035a6cd86c66d8e29b36366c366cd83369b361cda186cd8d9b0d9b1b360cd69b361b616366c6cd86cd8d9b069b36366c366c6cd83035a6c369b361b36866d8e29b36366c366cd83366b61b6186cd8d9b0d9b1b360cd6c6b61b4db06366c6cd86cd8d9b06cd86cd8d9b0d9b1b360c1cab54e6c6e19ca8e6d1b15b8e29b36366c369b360cd9b361b6181b4e0
  decide +kernel

theorem part_lrrrlllrrrlrlllrlrr : start.l.r.r.r.l.l.l.r.r.r.l.r.l.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1b38ae54d6c6cd86d8d6c19cd8d8a39c6c59b38a6cd8d9b0d9b1b360cd6c6b61b636c1835a6cae51d1cab539b46c59b8e2834d5a6ce2b951cab539b1b166ce286d6335ab47418
  decide +kernel

theorem part_lrrrlllrrrlrlllrlr : start.l.r.r.r.l.l.l.r.r.r.l.r.l.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.l.r.l.l.l.r.l.r (by decide +kernel) part_lrrrlllrrrlrlllrlrl part_lrrrlllrrrlrlllrlrr

theorem part_lrrrlllrrrlrlllrl : start.l.r.r.r.l.l.l.r.r.r.l.r.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.l.r.l.l.l.r.l (by decide +kernel) part_lrrrlllrrrlrlllrll part_lrrrlllrrrlrlllrlr

theorem part_lrrrlllrrrlrlllrrll : start.l.r.r.r.l.l.l.r.r.r.l.r.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6cd8d9a366c6cd8366c6cd86ccd9b0359b1b36366c1b34d8d9b1b360366c6cd8d9b06cd36366c6cd81ccd9b1b0d9c6cd8d9b00d6cd8d86d8db0d9b41b3366c6cd0d9b1b607598db1ad86d36c0db3361b368e6c07668d9b1ce0d6cd361ce370366c6cd86cd8d9b06cd8d9b0d666cd8035cad16ad371c5b289b4b6b443b31b8d86b66c366c1b363668d9b1b360d9b1b361b3366c06cd8d9a366c6cd8366c6cd86cb4366c6cd8d9b06cd36366c6cd806b366c6cc36cd86c366c6cd8d9b06cd83b3346b6366c36c6b606ad9b1b30da6d86da035b3361b4db0d86ccd9b1ac366c6c1d98da6d86cda0db3361b3639b006d2d6b44e5b20
  decide +kernel

theorem part_lrrrlllrrrlrlllrrlr : start.l.r.r.r.l.l.l.r.r.r.l.r.l.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6d98e71b0d9b361b8d83a738dc1b670d9b03b1b361ad98d9b06cd8d635b360d9b1b361cb40d69b1ad8d9b066d36369b60c6ccd9b1ac36d86c366c6cd8d9b06cd81ccd9b1b0d9b0d9c6b635a18d6cd86d36c361ccd9b1b0db1b00e6c6c6366cd86cd873366c31b66366c6c366cd86e3606e6371b0d9b386cd83a738dc1b670dc6c06d368e6c339c6c535a6c6b6366c1c6b4d8da6d830d9b1b4db066cd8dc2c6ccd9b1b0d9b0d9b1ad8d68701b8d88
  decide +kernel

theorem part_lrrrlllrrrlrlllrrl : start.l.r.r.r.l.l.l.r.r.r.l.r.l.l.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.l.r.l.l.l.r.r.l (by decide +kernel) part_lrrrlllrrrlrlllrrll part_lrrrlllrrrlrlllrrlr

theorem part_lrrrlllrrrlrlllrrrl : start.l.r.r.r.l.l.l.r.r.r.l.r.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6d9b0e6c73835b36361ce360d9b1b361ab66c1b36366c365ac0d9b1b361b33661ad9b0d99b306cd8d9b0d9b1b360d9b1b361b36366c03666c6cd8d9b06d9b0d86cd8d9b0d9b1b360d9b06d9b0d9b1b361b366c0d9b33661acd9b0dad01acd9b1b360d6c6cd86c359b1b36366c1b6c360eb346cd8d9b0d6c6cd81ad99b30db1ad86cdb00365b589ae435acd86cda361ccd69b0dc6c1d366d1cd836cd1ce3701b668e6c738366cd86e360d9b1b361b33586cd8d9b0d99b301b36366c366c6cd8366c35b1b361b4d6c18d69b33661ad8d9b0d86cd8d66cd0d9b035a6c6cd8d9b06cd86cd8d68d9b1b360d9b06b666cc366c6cd86d6c0d669b3636686d8d6c3601ad935a0
  decide +kernel

theorem part_lrrrlllrrrlrlllrrrr : start.l.r.r.r.l.l.l.r.r.r.l.r.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6cd8db1ad0d9b0d9b1b368635ad361b4db0d86ccd9b1ac36c6c0e66cd86cd8738da6c366c1d98d9b1cd835b361cd8d80da6d86cda19b8d8a6cd8d9b0d9b1b360d9b0d6c6cd86d8d6c186b635b0db1b60cda6d873618d9b1b1b36366c1b361b3635a366c6cd8380dc7139b1ce19b8d8c6ce369ad0d9b0d9b1b36861b38d9b0ce6c7386366cd86d8d873366c366c06ce2b95369b61b36866e3628dc6c56ce29ad8d9b0db1ad83369b61cda181b28
  decide +kernel

theorem part_lrrrlllrrrlrlllrrr : start.l.r.r.r.l.l.l.r.r.r.l.r.l.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.l.r.l.l.l.r.r.r (by decide +kernel) part_lrrrlllrrrlrlllrrrl part_lrrrlllrrrlrlllrrrr

theorem part_lrrrlllrrrlrlllrr : start.l.r.r.r.l.l.l.r.r.r.l.r.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.l.r.l.l.l.r.r (by decide +kernel) part_lrrrlllrrrlrlllrrl part_lrrrlllrrrlrlllrrr

theorem part_lrrrlllrrrlrlllr : start.l.r.r.r.l.l.l.r.r.r.l.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.l.r.l.l.l.r (by decide +kernel) part_lrrrlllrrrlrlllrl part_lrrrlllrrrlrlllrr

theorem part_lrrrlllrrrlrlll : start.l.r.r.r.l.l.l.r.r.r.l.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.l.r.l.l.l (by decide +kernel) part_lrrrlllrrrlrllll part_lrrrlllrrrlrlllr

theorem part_lrrrlllrrrlrllrl : start.l.r.r.r.l.l.l.r.r.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlllrrrlrllrrllll : start.l.r.r.r.l.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6ccd366c6cd8366c6cd86e0d9b1b31b36366c1b66c3703738d8e7186cd8d9b0d9b1b3606cb4d9b1ce8d8366c6cd86cd8d9b00d66cd8d9b06cd8d9b0d6c6cd81acd366c6cd835b1b361b06e71b1b30d9b1b361b36366c0d5ce8e70d9b06cd8d9b0d6c6cd80366c6cd86cd8d9b06d86cd8d9b0d9b1b360d86cd8d9b61b0d9b1b360d69b4366c6cdc1b36366c1b4d81b3636738359b1b360e71cf0366c6cd86cd68d9b41b7039d1c6cc6cd8d9d8db01b36366c371b681b636c370e71b0d9b1b360d9b873700365b589ae60
  decide +kernel
