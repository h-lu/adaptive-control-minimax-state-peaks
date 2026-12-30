module

public import PeakReview.Proofs.MixM5.Part0000

/-! Mixed root 5, leaves 21929 through 43579 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M5

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lllllrrrlrlrrlrrlrl : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1b36366c366c34d9a6cd1ad18d99a3666c6a746ccd98d68c6b3360d5a69acd466d3639b431cb46b34d6a3390b6b1b466a6cd1b33668d68cd9b18d9b0738f0cd4d9b0da6c6da8673331b3604
  decide +kernel

theorem part_lllllrrrlrlrrlrrlrrl : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1ad8e66c366c7339837646e0db1b361b36366c1b360d9b1b361b36366c19b33668d68c3b1c6c74bb1d81e38e70f8787381d9a3b360ec9d6681ad8db0e66c738e60e71ce06cd8d9b0d66c6b4d83ce0d9b1b361ad18366c6b35a1b3a6cd06ce1b4db0e46cd9a36c3a6d9a0cda71e186cd8dc6c35cd6c1bd41aec3780d9b1b361b3568d9a6b03a9d9a1ba8359ad1b8d8d9a1d8d9b0d9b1b3606e360d9b1b361b34d9b06ae5366c6cd81c6b3668d6b0e6cb668302
  decide +kernel

theorem part_lllllrrrlrlrrlrrlrrr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1e38e70f31dc1ad8db03cc71ce1d99b360f6036c6cd86d365a6c1d3668e6ac0d9b1e3c39873398f1c78e06d9a36cd8366d9a0399b1ccd86ce35a36686b4d8d5b26ad06cd8d9b0d66c734d60d5ce03a761b4ec1d3a1d9a3c273697a26b0dd2d0dcac4763b0ec760e9d1d8ec0f87878e1d9c9ec0f380dacd87b45a6c1d59b0ecce62c07336398e69356ccd350d9b1b361cd3539a1d5b26b40399b346cd873626da31b3539a6cd839ad1b366c0dc706cd8d9b0d9b0e6c4d68d9b1b361cd86d935a6c1c1ae70d5b3c0d6d1ae8366c4ec75868d66c6c9ce2d364740d668
  decide +kernel

theorem part_lllllrrrlrlrrlrrlrr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.r.l.r.r (by decide +kernel) part_lllllrrrlrlrrlrrlrrl part_lllllrrrlrlrrlrrlrrr

theorem part_lllllrrrlrlrrlrrlr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.r.l.r (by decide +kernel) part_lllllrrrlrlrrlrrlrl part_lllllrrrlrlrrlrrlrr

theorem part_lllllrrrlrlrrlrrl : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.r.l (by decide +kernel) part_lllllrrrlrlrrlrrll part_lllllrrrlrlrrlrrlr

theorem part_lllllrrrlrlrrlrrrl : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6cd9b1b0ecd8d6c0da6c6b1b33583b27661ad93b03ba2733b11dd8ec1dd03675381d93ad43d8ec36366c1ead406d9a3b2703668ed8da1d986cd8d6c1d8e8ec7607a6367383cc6b60eb637307ac1da6c30e9b361d27698f43b3181366c6b61ab46da35686b62d46ad35b0d61ad93c35b34d9a1f03699d68c3a9e1d2c16cd8cd58d6c66c36b471b5a31d8ad4759b0f83ac58eb15d8a08
  decide +kernel

theorem part_lllllrrrlrlrrlrrrrl : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1d366c39c366366c6cd86cd46cd6a1b360d9b36366c1ccc6cd66b0c6cd68cdb186b66c6b0d9a760d6b35870dab466da303668d9a6c6cd361b5a336c635a36b466da31aad04
  decide +kernel

theorem part_lllllrrrlrlrrlrrrrr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1b3635b0d9b1b360db1b46cd8d9b0366c6cd86cda86cd8d9b0d9b0369b1b36366c1b366c6cd81b3635b0d9b1b360d6c6d1b340ecec760e676c3b01b94e66c36cd1b66c075d8ec1aec740dc753b206e71b1ccd835a6b1d5b20db3635b06f01e9d1d8ec1ba766036731b361b59b0ecd80ebb1d8376c3b01ccecc76680d74ec3639c73a06cd39b2d81aec71b1ce360f5a80366c6cd0d99b36366c1adad81b3635b0d8db46c1ad9b1ad83b6368369b1b1b3607670d9cea0ec6cd83b361c75a30f98e1b3a741e98d9b0769b43e0ecd8606cd0
  decide +kernel

theorem part_lllllrrrlrlrrlrrrr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r (by decide +kernel) part_lllllrrrlrlrrlrrrrl part_lllllrrrlrlrrlrrrrr

theorem part_lllllrrrlrlrrlrrr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.r.r (by decide +kernel) part_lllllrrrlrlrrlrrrl part_lllllrrrlrlrrlrrrr

theorem part_lllllrrrlrlrrlrr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.r (by decide +kernel) part_lllllrrrlrlrrlrrl part_lllllrrrlrlrrlrrr

theorem part_lllllrrrlrlrrlr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r (by decide +kernel) part_lllllrrrlrlrrlrl part_lllllrrrlrlrrlrr

theorem part_lllllrrrlrlrrl : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.l (by decide +kernel) part_lllllrrrlrlrrll part_lllllrrrlrlrrlr

theorem part_lllllrrrlrlrrrll : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lllllrrrlrlrrrlrll : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1ad8e5b4da36366c0d9d8b91b3d3b0727620b6c6d86b58d72d04ec5a76c6d8366c3d3a11d2d3b63d21b279886d8db0d9b1b398393b1d86b6366c1399e38733987c38d9c3b8d87b06d66cd1b0e06cd86cd8d9b0d9cc78ce70236c6ec7606cfc1c3a67d0e06cd1d8e8d9b1b3609b398d9cc3b35a1ec1d99b31ab50ecd81d6c3d83b33361ec035366c6cd87b0cf61c3d19ec30416cec5a366b437474db05cd89b36366c370b69b1b11ccd6c6cd82f4da1366c6b61ce17336208
  decide +kernel

theorem part_lllllrrrlrlrrrlrlr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6d8db0d6b1b39682e9d874ec1359e6d83670ee861ce4d3b636c1b361db1b6086e8dad0b9c4e6cd86d685e388ec761ad8d9b05ce8e9b609b36399cc366c6cd8366366c6cd86b4d9b0416cf168d9e9c2ec4359ab1b362d366b61b178e208
  decide +kernel

theorem part_lllllrrrlrlrrrlrl : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.l.r.l (by decide +kernel) part_lllllrrrlrlrrrlrll part_lllllrrrlrlrrrlrlr

theorem part_lllllrrrlrlrrrlrr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1ba6f182ee137626d1b3636c398d9b5b0761b05b33b1c6c7633608eec7437485e626ccd6da1d86c769b0ec366c6b602d9d2d8d6c10
  decide +kernel

theorem part_lllllrrrlrlrrrlr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.l.r (by decide +kernel) part_lllllrrrlrlrrrlrl part_lllllrrrlrlrrrlrr

theorem part_lllllrrrlrlrrrl : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.l (by decide +kernel) part_lllllrrrlrlrrrll part_lllllrrrlrlrrrlr

theorem part_lllllrrrlrlrrrrl : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lllllrrrlrlrrrrrlll : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1e4f630d97586b86ba89ae8d70d7951ae035e8fb109ec761f5a383e701d8e5cc0753a8e70eb49d5139c73876694f4a39c03a6ccd1d93666836cd86d1d3d09d38c7b6703759b3603c783751ab6513a9d51b1c84e96cd8dc6b8366c6c1ec761ec31d8e8ec7603d8e8d8d6c0e9c74e86cd81d2d9b1b31b360f4e8d8dd07a5b1b60738e4d9b01af1c366b4db03ac7b1e074f6036c6e61bd0ea7ccc039b86c6e30fb60fc06f366c3d807d91f3603ec9d9b0073c3ad8cec60d65b3634d6c6c0e9d9b1a1aad9b1a07e1c3f4703ec387d9b0ec0399e586d61e63b0ecd8e70e6c780d6cd8da8d9b1b500763b0f1c399b036763b06ec1d4f660e9e06b4cd1f438fb21f6039e0f2766c6c7306d9b1b1ab41e3a8399a034
  decide +kernel

theorem part_lllllrrrlrlrrrrrllr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6d36c366c6a6cd8d68366cd8d4379344e66cd8d68d9b1b06d38d9b1ad1b3635a06f63879d0728de70d90354
  decide +kernel

theorem part_lllllrrrlrlrrrrrll : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.r.l.l (by decide +kernel) part_lllllrrrlrlrrrrrlll part_lllllrrrlrlrrrrrllr

theorem part_lllllrrrlrlrrrrrlrll : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x78dd1c39c8e6d8d9b06cd8e673835a6cd81b6c6d8371b03d8f3074d730dd0774371c1af1c78e1e9d0ec3dc1f00e71ce1cce707339c3ce2747a744e03b36399e30753a39d00db1b61b36366c1c9d36c35a6cd826cd8d9b0d9b1b360dd1c366c6cd86b4d9b0721ae635e38399ce1d33d1e037470db1b61b36367307239c7387e0f0ddd07c0738d9b0dd1b86cd606b98e67383a6e073398f1c78e0d9b1b38d9b0371b00d98
  decide +kernel

theorem part_lllllrrrlrlrrrrrlrlr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1dce1e780d9ce1ace9c1b98dc0f4f8e074d730dd037473398e7878f01ce39c3c9d1b93a0e71ce1d53a81e35b1e38e70399ce1ce39c1b3639c73803ba26b8e9d0e743c47763b06e9d80d738733a7074dd01e70cf1e684ed2fa11da5eb421f24f648794ea23c99d8ec3cd8770369d879723add801f168f8b43e62c7acc5d20f2b47561d9b19b8e13b363369d080366c6e1b274e31b6399cc366c74e8371873398e78364d9ce1a366c738e706cce9b606ce63c06cf1e0de0e9c4e718f386e707c37606cd89ce3a9d439039a68
  decide +kernel

theorem part_lllllrrrlrlrrrrrlrl : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.r.l.r.l (by decide +kernel) part_lllllrrrlrlrrrrrlrll part_lllllrrrlrlrrrrrlrlr

theorem part_lllllrrrlrlrrrrrlrr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6d8e39b31b0da761b3635366c6b40d9e4d3d8ec11bc9a0d935b1ccda61b3ba1788d9e9d834ee1068
  decide +kernel

theorem part_lllllrrrlrlrrrrrlr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.r.l.r (by decide +kernel) part_lllllrrrlrlrrrrrlrl part_lllllrrrlrlrrrrrlrr

theorem part_lllllrrrlrlrrrrrl : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.r.l (by decide +kernel) part_lllllrrrlrlrrrrrll part_lllllrrrlrlrrrrrlr

theorem part_lllllrrrlrlrrrrrrl : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1d2eb63687660db0d9c9ce706cd8d8d4d9b1ad86b41d3666c8353749b1d8e369b46c6cd83cc67336c3b013ad8da1da61b366c6c3b3635b01d3a3b276606cd8d8d9366cd86cd0d9b1ba326d8dd8e867630366c6c9b363506a74bb4d87660dd8c366c6b61ac6d8da361d8d9b0e91ad8da36c3666c366b46cd6808
  decide +kernel

theorem part_lllllrrrlrlrrrrrrr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1bce8760ddcc6e90f303c66d8d6c36cd83a6d86c1cd8f0d6c6cd86cd8d86d8d6c35b1b3600d9c3c9d1b66c6d835d368db60d9b013ad8d763b01db1b41b4d8d9b1b360d9b36366c07763a1ba43b30d9b36366c1d9b1ad806cd8d9cc3746da0d9b1b361cd83bc70dd9cc3b01cce6367a30e71ce1d9b0ed83a701ec7c60d9b1b361b36399cc0366c6cd86cdd1b0f1b06cd8d9b0dd1b3607339c36730dd9c3b63a07599b0f60ecd8766c06f27983d3a1d50366c6cd86eb1d0e66c3d26b401acd8d9a1e63a35b3635b076c6d03a5da6d0ecc0d6c6b61b1b636c361d8d69ad1b839b3606cd8d9b0e635b1b46c3a6cd8d86e80d9a0
  decide +kernel

theorem part_lllllrrrlrlrrrrrr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.r.r (by decide +kernel) part_lllllrrrlrlrrrrrrl part_lllllrrrlrlrrrrrrr

theorem part_lllllrrrlrlrrrrr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.r (by decide +kernel) part_lllllrrrlrlrrrrrl part_lllllrrrlrlrrrrrr

theorem part_lllllrrrlrlrrrr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r (by decide +kernel) part_lllllrrrlrlrrrrl part_lllllrrrlrlrrrrr

theorem part_lllllrrrlrlrrr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.r (by decide +kernel) part_lllllrrrlrlrrrl part_lllllrrrlrlrrrr

theorem part_lllllrrrlrlrr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.r (by decide +kernel) part_lllllrrrlrlrrl part_lllllrrrlrlrrr

theorem part_lllllrrrlrlr : start.l.l.l.l.l.r.r.r.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r (by decide +kernel) part_lllllrrrlrlrl part_lllllrrrlrlrr

theorem part_lllllrrrlrl : start.l.l.l.l.l.r.r.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l (by decide +kernel) part_lllllrrrlrll part_lllllrrrlrlr

theorem part_lllllrrrlrrllll : start.l.l.l.l.l.r.r.r.l.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1e9e84d76623d8f0e70e9e1d8f01b6d386d99b00f4e361ae9c0da74e1cee1c1cec61ce39c35a6c6c6b31b38d69983a673363670d9981b335a36668d9b1a35a69ac1b3639d19b30b5b2cd1365a6b4b41bb18db0dd8c6e60d96c9ad368d99d2c72d03666cd86c6cd8366c6b1b362e6635b06cd8d9b0e71c66b4c6d2e6606acd69b1acd35a06ccd62da66b387406ec6335b363663561d64376331e987656cd1aad80d5a6a5b3589acd4db035b1c6ce2d986b54759a69a86b4b66603719b26b4d1acd8d9b1a1ad3b1a1ab33598d6a35a6b50d669a6ccd3503b1d86d8e35a6c3671b2d81acd358d668db1c1acb93566ad05d2d9a6366b343b50d65ac8d66c26acd3699aa2d5ac4365d8cecc355b4c29aad6ca44
  decide +kernel

theorem part_lllllrrrlrrlllr : start.l.l.l.l.l.r.r.r.l.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1e9d944db866cba5ac42
  decide +kernel

theorem part_lllllrrrlrrlll : start.l.l.l.l.l.r.r.r.l.r.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.l.l (by decide +kernel) part_lllllrrrlrrllll part_lllllrrrlrrlllr

theorem part_lllllrrrlrrllrll : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1e4ad9b1a73c37052
  decide +kernel

theorem part_lllllrrrlrrllrlrl : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1ce4bc761d9b31b0ecdc39c06d356a16b633731c35a399d1b1d368d874f20d6b08
  decide +kernel

theorem part_lllllrrrlrrllrlrrll : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6cd8f470dce3b3340d93763b19d9b01b63ba80dd19ec6763876339c1e334e643aa1ecd0e3ae716732c1dab00f179723ce1f4c0d1b363e31f1e035d5437668635e464d6cf30e4e746e0d69a6d3683a56a3b31d91ad3861d972640
  decide +kernel

theorem part_lllllrrrlrrllrlrrlr : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6f3c8639b33e3c3c0e5d41cd6c7c71e381d3a3acda6807366c7c63e3c0738f34d01d4d788ed8d8f1b0ea6c1d9c6b1ae0765a836ce70f31e701db1d86d8ec0ecd6703ad39b1a6d34359b34e403733c7076c6763b03b3634d9c0f36398d3669a806ce70f0f6862f3b06e70738769b0e843e8739dc1cf074ec3b3a1ee006dd686eb603cf036b63cb90ed1d672d01b9bad00db363ae6079c73872e61b35a35b01cb5c974b0766c79c7380f63a3b1c3a71d8e0ec5c9d8b91cb39680dab9725d2039ba1bc1f431ce346b3ce1f03743755a86374f307ad607c3075d8e0db3983c760f63a3435d8e8e6343b63b0e9b0769c6b81d4ea1e5a7549acd1b06e6768e1b39873369c399b3606b935a37000
  decide +kernel

theorem part_lllllrrrlrrllrlrrl : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.r.r.l (by decide +kernel) part_lllllrrrlrrllrlrrll part_lllllrrrlrrllrlrrlr

theorem part_lllllrrrlrrllrlrrr : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1f1e1e0ec3ccf1c1dd40f8cf1e076b40
  decide +kernel

theorem part_lllllrrrlrrllrlrr : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.r.r (by decide +kernel) part_lllllrrrlrrllrlrrl part_lllllrrrlrrllrlrrr

theorem part_lllllrrrlrrllrlr : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.r (by decide +kernel) part_lllllrrrlrrllrlrl part_lllllrrrlrrllrlrr

theorem part_lllllrrrlrrllrl : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.l (by decide +kernel) part_lllllrrrlrrllrll part_lllllrrrlrrllrlr

theorem part_lllllrrrlrrllrr : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6
  decide +kernel

theorem part_lllllrrrlrrllr : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.l.r (by decide +kernel) part_lllllrrrlrrllrl part_lllllrrrlrrllrr

theorem part_lllllrrrlrrll : start.l.l.l.l.l.r.r.r.l.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.l (by decide +kernel) part_lllllrrrlrrlll part_lllllrrrlrrllr

theorem part_lllllrrrlrrlr : start.l.l.l.l.l.r.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1e4b75e22d731e9d044bca5a6ecd8f8c7981da1d9a74c3b66c06d9b0de99d3a0f33603b31e8f40db1f38e70d0753e67273200fa33a73183d8ed83b1e0e9e86f06e3c07d471ce1b8e39c01bb475b060d74e8c78ed838db1b61d0eba89ad90da4d99b1ad986b216e99c8e5c9d3a39d073d9b1839b3b20dea1cf650396ce35872dc06e5c8e751a72cd606ae718f38d86b60da6e370d6371a81ce370d98d9ab650e67386b1b350d99a6b61b334d6680f4e8ec70dd06ad9b1ad1b00
  decide +kernel

theorem part_lllllrrrlrrl : start.l.l.l.l.l.r.r.r.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l (by decide +kernel) part_lllllrrrlrrll part_lllllrrrlrrlr

theorem part_lllllrrrlrrrllllll : start.l.l.l.l.l.r.r.r.l.r.r.r.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1e6726ce6c0d9e1b3364d99b360366b46cd8d83cd8e472e66d873213b6361e2d9b31b60738e9c36c66cc1e6c6d8dc1ce39b03c7873c1b36c3a66d8359b3a036731ad3661ace4d98d69ab500e66d89b36c61ad361ad35b2369b643661ad1cd8e39b31369ad90d96a6ccd46cd826b638e4e7198e56a39b1c6cd98db06b399b306cd6c8e706cd6359ad0db1b58397486b33366039c69b8db06b4e635b1b81ab634e61b35366c6cc1b4cd6730d62736370e5c8d6c3966a6ce39394369c7386cd339c61ad86ad34d4d66c6b346a06b2cd69b4698d68d66b2c4d6a9ad1acda5635a80
  decide +kernel

theorem part_lllllrrrlrrrlllllrl : start.l.l.l.l.l.r.r.r.l.r.r.r.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1b751b878dc1e70ec0de71c3a836a6d46ce1b8b86cd1b363364d8ea746b46e26c1b663a3669cc39c71b8359b2359b469a73398d6630379c3361b9c6e1b06ccd4d99b30d669ce29acd396680
  decide +kernel

theorem part_lllllrrrlrrrlllllrrl : start.l.l.l.l.l.r.r.r.l.r.r.r.l.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x74f3a3703e1c7a9d30f380e71accd99b078da1b8b6346cd69c36c36c6369726b0738d99b646ccdb3039c6ccd740e71b47386cb0d9b1b5a1d8e363a78cd81ad58e71b34d9a06b4e3669b50da7581b3638e751c365c80
  decide +kernel

theorem part_lllllrrrlrrrlllllrrr : start.l.l.l.l.l.r.r.r.l.r.r.r.l.l.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6cf5b0ee07b476680dce1e713d8e8e603c7b06ccdb343c671d366c073c36671b336cd01b66c3b360d9b1d4ec83671b61d3a06cd8eb4399ce1b60d99d366c3835a66cd8dad06d6b20e9c6cd8e1ad1d636c35b2c1ad8e8dd474076c38ee1e1cc6cd8d9b1b86c1e63b83b1c366cd8d80f1e1b339b360f199d39c66c03b361d86ccd698ecc6d073b4366c3b27640ece1b66c1cd874e89e63c8e6c3ce3707661b3c701b39c69a36c366b31399b361b38d9c7266b01b33535a6cd0d69b343699d3a1acd4d9ac00
  decide +kernel

theorem part_lllllrrrlrrrlllllrr : start.l.l.l.l.l.r.r.r.l.r.r.r.l.l.l.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.l.l.l.l.l.r.r (by decide +kernel) part_lllllrrrlrrrlllllrrl part_lllllrrrlrrrlllllrrr

theorem part_lllllrrrlrrrlllllr : start.l.l.l.l.l.r.r.r.l.r.r.r.l.l.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.l.l.l.l.l.r (by decide +kernel) part_lllllrrrlrrrlllllrl part_lllllrrrlrrrlllllrr

theorem part_lllllrrrlrrrlllll : start.l.l.l.l.l.r.r.r.l.r.r.r.l.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.l.l.l.l.l (by decide +kernel) part_lllllrrrlrrrllllll part_lllllrrrlrrrlllllr

theorem part_lllllrrrlrrrllllr : start.l.l.l.l.l.r.r.r.l.r.r.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1ece0f6c3b03b4786e33987334d99c86d666cce0ecd660f1d9b06b637073a3a70366d8d61ad86d8e1b39c39c36c603d1ece06cd8d9b0ed8786e3398738d366c036a763c36e1c1b3b36b076c1b9c3b01b6334d63669b34366d469cb1b346d2d36371c726c06cd9b0d7638d8356a6b46ccd4d5b20399e386ce58763c36cda61db0366c6cd8d81b358d68d69c749ce3361ad41b3635a3c678e1b399835a66b358d681ccd8d66c35a6cd0e731b4d86d8e706b4e3937186b539c69ac0d9ac66cd3a59b0da0d9ad1b1ccd8d9b0d69b341acd6a680
  decide +kernel

theorem part_lllllrrrlrrrllll : start.l.l.l.l.l.r.r.r.l.r.r.r.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.l.l.l.l (by decide +kernel) part_lllllrrrlrrrlllll part_lllllrrrlrrrllllr

theorem part_lllllrrrlrrrlllr : start.l.l.l.l.l.r.r.r.l.r.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1e4f383c79c0e6c738d9c6e361b8de0ec6c78e601ce373366c371c73637003a5e70dce381d33a6cd3666c13c9b1d8cd9e1b3c1b38d9c1b3636c36738c00
  decide +kernel

theorem part_lllllrrrlrrrlll : start.l.l.l.l.l.r.r.r.l.r.r.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.l.l.l (by decide +kernel) part_lllllrrrlrrrllll part_lllllrrrlrrrlllr

theorem part_lllllrrrlrrrllrll : start.l.l.l.l.l.r.r.r.l.r.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1f12d9f1e0db360e6c3d86d84ec6e47366c1ee1e0db30d9b301d8cec760d9b1b61b2c6cd8d9b0ec6d806e363744e6c71cd88e71b61cc9cb5365b206f9c1b61b365a1e8da23b19b3364db18239db18f3069b634db1b60d69b361cce7035719ccd8359a69d33586b43699acd86b442
  decide +kernel

theorem part_lllllrrrlrrrllrlrl : start.l.l.l.l.l.r.r.r.l.r.r.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1d9c36d368366cc3b1b6721369d1a73346c6b4e39c62366c6e3706ce8d3c706cd86ccd69b0d69a6d82733368d8dc66d10
  decide +kernel

theorem part_lllllrrrlrrrllrlrr : start.l.l.l.l.l.r.r.r.l.r.r.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6ec3636cd8cd91b99b36381b3399d2366d9b06ce581ad35a366c9c1b366747388db1a6d8cda365a08ddc6e06f27c7601b5ad30ed839b686d61b8d0db1d1b386cd8cd60e71b363a399cc6d81e3599b3636b01b66c36c399c6b4e36c0dad1b66c1ad8dd406b638d935c8e66cd8e1ad83666e273a1ae98e371c00f2e707668d6ccd41a6d8d8d9356a6c36c6cc6d8d86b58dd035669b46cd8b7035a6c6c6b2d90d9b1a6b34e986b4b9846e71cc3cdc1db0738d9ae0f1b360369e6c69cd8db035c9acd366c039b1b3661d386cdac3986d2cd874d8ce718e9672c1b36639b0d9ac753a0db31b661b63703669726e3703969cc6b58e741b38d69d06acb6500
  decide +kernel

theorem part_lllllrrrlrrrllrlr : start.l.l.l.l.l.r.r.r.l.r.r.r.l.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.l.l.r.l.r (by decide +kernel) part_lllllrrrlrrrllrlrl part_lllllrrrlrrrllrlrr

theorem part_lllllrrrlrrrllrl : start.l.l.l.l.l.r.r.r.l.r.r.r.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.l.l.r.l (by decide +kernel) part_lllllrrrlrrrllrll part_lllllrrrlrrrllrlr

theorem part_lllllrrrlrrrllrr : start.l.l.l.l.l.r.r.r.l.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1f13cf0746d9cc42
  decide +kernel

theorem part_lllllrrrlrrrllr : start.l.l.l.l.l.r.r.r.l.r.r.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.l.l.r (by decide +kernel) part_lllllrrrlrrrllrl part_lllllrrrlrrrllrr

theorem part_lllllrrrlrrrll : start.l.l.l.l.l.r.r.r.l.r.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.l.l (by decide +kernel) part_lllllrrrlrrrlll part_lllllrrrlrrrllr

theorem part_lllllrrrlrrrlrlll : start.l.l.l.l.l.r.r.r.l.r.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6f0be61b780f69871bac27337a46c1cce70e6726ce60d69ad86b535ac0e6d1b0e7276363ae11ace64d999b321371c6b636c1d33a7072e98c73a70e70f1b1d9c730e706cec6c0d9d331ad61acd99a35b30359a6b4d46da00
  decide +kernel

theorem part_lllllrrrlrrrlrllrll : start.l.l.l.l.l.r.r.r.l.r.r.r.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1e3b60e783671b63ac1cd9c0e9b3635b0d9b4e1ad80ee61d7c381ec3b606cce63b3c8356c6ee87879c6e00db1d61b63cce01dd1b4735e8e0e578cd06ce371b503d876c1e8f607366c36c39ce34e661cda719d320da9c7366c36c00
  decide +kernel

theorem part_lllllrrrlrrrlrllrlr : start.l.l.l.l.l.r.r.r.l.r.r.r.l.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1db0ee38f1e03b61d6c0d6c7661b8d8ee1e0f8cece01b63b0e678c76700f8f0e7a0734f2d8730d9e343a6726b98d98d98738db361b00dce39c3ce1dc06e7c701d99d8e0f38d8f3ec079e00738e70f3c1dc0e7743bb035cd8e700e71ce1f1e0f8f01cf6347566a0371b8763b07c78771c0738e70f38760e9ec6d9b03cec0ecd5c39c006eb4e86bce06d61d4dd942738db30eb4e1ce3ab6636cc072ec700ec6763b81b363ce0dce34399b435d946b5a139ad1ce56a1b5366c6d3a1b8dc3a740e6d3369800
  decide +kernel

theorem part_lllllrrrlrrrlrllrl : start.l.l.l.l.l.r.r.r.l.r.r.r.l.r.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.l.r.l.l.r.l (by decide +kernel) part_lllllrrrlrrrlrllrll part_lllllrrrlrrrlrllrlr

theorem part_lllllrrrlrrrlrllrr : start.l.l.l.l.l.r.r.r.l.r.r.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1aee8d83ce31e99d03d9b06ecd80
  decide +kernel

theorem part_lllllrrrlrrrlrllr : start.l.l.l.l.l.r.r.r.l.r.r.r.l.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.l.r.l.l.r (by decide +kernel) part_lllllrrrlrrrlrllrl part_lllllrrrlrrrlrllrr

theorem part_lllllrrrlrrrlrll : start.l.l.l.l.l.r.r.r.l.r.r.r.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.l.r.l.l (by decide +kernel) part_lllllrrrlrrrlrlll part_lllllrrrlrrrlrllr

theorem part_lllllrrrlrrrlrlr : start.l.l.l.l.l.r.r.r.l.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1e8f66c0e7b03671e31e974c1e3d839e0e66d8e1ce60e6cd8db0d9b1ad806b638dc71e31e974c03c9e707c86cf4636730f2669b8e366c6d83a71b4e0d6c61acf271b00
  decide +kernel

theorem part_lllllrrrlrrrlrl : start.l.l.l.l.l.r.r.r.l.r.r.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.l.r.l (by decide +kernel) part_lllllrrrlrrrlrll part_lllllrrrlrrrlrlr

theorem part_lllllrrrlrrrlrr : start.l.l.l.l.l.r.r.r.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x7b0e4f6706ecd80f19e8ec1b63364ec66d8e0735a6b41d8cd9d86e2273d0dc399d8e1b9836b6368d9b1ad80ed8761ec3b606d8eb4399cc760db1c6d8eb601dc36726cd86b364d9b3400f1c733c4d9ad3686b9869b35a369ad083b3c1e70749dc33bc879d80d9b1d8f079c1cec2738f1c3b3c839c6e1dc3b81ec7600ee3639c478ce6c6e1b3620e73a1a763cf0374da0d72444
  decide +kernel

theorem part_lllllrrrlrrrlr : start.l.l.l.l.l.r.r.r.l.r.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.l.r (by decide +kernel) part_lllllrrrlrrrlrl part_lllllrrrlrrrlrr

theorem part_lllllrrrlrrrl : start.l.l.l.l.l.r.r.r.l.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.l (by decide +kernel) part_lllllrrrlrrrll part_lllllrrrlrrrlr

theorem part_lllllrrrlrrrrl : start.l.l.l.l.l.r.r.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6ee760db81dce39c0ee71ce00ddb1e0ee9d836e00dd9ce1e38ed8703ae70d73806f4e3b38770374ec075d8e1bb1d801bce71ce076b41dce39c0ed7200e71d38ed68770768f0366ce635cc3c6ce0f4da1d80d99a6d9b18dc86cd36cd8c6e40d9e4e1b3b2706cda367301b39b8d8dc6e0ec76073671ce1ce06f1e1d8f06cd8d9b03738f1c39b3806ccdb235b90d7631adc80d9b7386c36c3738e70d86e6731b035c6c6e3600
  decide +kernel

theorem part_lllllrrrlrrrrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1bb476738e075a0de738e703b9c7380ece371e1b3701d731ce3c7800d9e784f63c3d87c0e9d874f006f3a20db866b9c63657523738e707638d9b1c36cd8766036cc6ce2ec439c71b31b35a1ce39c36c369acd81b8cd98dac06e718dce398763b1d83b3876701b66c3b366c1d9cc06d98d9e1b86ce387670eb036b1d8f0dc6e0f31e601ce39c36366cd836c6c6d98399b1b47366c1ad3636cc01cb7630db31d8b91b668ec7878f076381b4d9721b3364da8d9a6c6d983569d300
  decide +kernel

theorem part_lllllrrrlrrrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.r (by decide +kernel) part_lllllrrrlrrrrl part_lllllrrrlrrrrr

theorem part_lllllrrrlrrr : start.l.l.l.l.l.r.r.r.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r (by decide +kernel) part_lllllrrrlrrrl part_lllllrrrlrrrr

theorem part_lllllrrrlrr : start.l.l.l.l.l.r.r.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r (by decide +kernel) part_lllllrrrlrrl part_lllllrrrlrrr

theorem part_lllllrrrlr : start.l.l.l.l.l.r.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r (by decide +kernel) part_lllllrrrlrl part_lllllrrrlrr

theorem part_lllllrrrl : start.l.l.l.l.l.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l (by decide +kernel) part_lllllrrrll part_lllllrrrlr
