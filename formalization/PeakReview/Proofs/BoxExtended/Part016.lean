module

public import PeakReview.Proofs.BoxExtended.Part015

/-! Appendix B, extended tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7843 leaves, numbered 124046 through 131888 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.ExtendedProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllllrlrrrrrllrrllrrrlrlr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x763b0cec3b1d866e38f1c39c7386ce3700dc787638738de0e6c6f01d38e9c367a61b36c06e4e3e1c369c6e8e0d9b1e6c3b606b3636e4e5b21b6c035a7638d69d35a1e3c3b1d806b4e66b4d69ac399e3c01b3c78763b06793c8ec760c3678f0ed1e8364f2791d8ec1d8ec200
  decide +kernel

theorem pass_llllllrlrrrrrllrrllrrrlrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l pass_llllllrlrrrrrllrrllrrrlrll pass_llllllrlrrrrrllrrllrrrlrlr

theorem pass_llllllrlrrrrrllrrllrrrlrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x6cf478353ce1dc1d63ac1d8ed0e58372d1d86ce3670d9c7386ce39c0db1d876386cd635cec0d9e31b9c00de386d86cdc366e0ece1d9c0ed1ec1d8ec07638e71ce1b38dc3671b81d8e39c35d31b61b98ec00
  decide +kernel

theorem pass_llllllrlrrrrrllrrllrrrlr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r pass_llllllrlrrrrrllrrllrrrlrl pass_llllllrlrrrrrllrrllrrrlrr

theorem pass_llllllrlrrrrrllrrllrrrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l pass_llllllrlrrrrrllrrllrrrll pass_llllllrlrrrrrllrrllrrrlr

theorem pass_llllllrlrrrrrllrrllrrrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x763a3b1d0eb1d1d8f3035ba60
  decide +kernel

theorem pass_llllllrlrrrrrllrrllrrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.r.r.r pass_llllllrlrrrrrllrrllrrrl pass_llllllrlrrrrrllrrllrrrr

theorem pass_llllllrlrrrrrllrrllrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.r.r pass_llllllrlrrrrrllrrllrrl pass_llllllrlrrrrrllrrllrrr

theorem pass_llllllrlrrrrrllrrllr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.r pass_llllllrlrrrrrllrrllrl pass_llllllrlrrrrrllrrllrr

theorem pass_llllllrlrrrrrllrrll : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l pass_llllllrlrrrrrllrrlll pass_llllllrlrrrrrllrrllr

theorem pass_llllllrlrrrrrllrrlrlll : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x7d1e87b3c83dc079c0d9c6d9b90dcb64d9738e03b1db039cb718d96e381b3999ccd8738d8f1c73806e6c36cda03796c9b06f30796c935b8e3a71b0e5b883c9d9c00
  decide +kernel

theorem pass_llllllrlrrrrrllrrlrllrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x78e371b83ce0e5e70f3839c6cdc06d4ec8f3876706d39c35a6cd806b71c73b0dc1ce3746e03678e398ec71cc3b1c738770e3c7006e4f23cd8766cc1b4e6c369cd980d5a9b38e66c1d9c3b3835a6b361ad3666c0371e3b839e0e6d6d073c0e9e7073b07636e4dc83c7601cd8ee1c78c6db0cf186d9b90d8ec70dab5365b341b1dc3801bd8ec23771b8793a3a741ce39c03e3b09cb670f23b4756861e71bb2374136677270db60ec760db2d9c361b6c1e63b0366e1b3a76000
  decide +kernel

theorem pass_llllllrlrrrrrllrrlrllrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x7f847e487e3c3ce03e71ce1e70079c0
  decide +kernel

theorem pass_llllllrlrrrrrllrrlrllr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.l.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.l.l.r pass_llllllrlrrrrrllrrlrllrl pass_llllllrlrrrrrllrrlrllrr

theorem pass_llllllrlrrrrrllrrlrll : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.l.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.l.l pass_llllllrlrrrrrllrrlrlll pass_llllllrlrrrrrllrrlrllr

theorem pass_llllllrlrrrrrllrrlrlr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1f384f25bd8f3839c7380de5b272e700f8ee09af3879c1b370d9ce01dc935ce38e71b0dc71ce370039c6f8f08de71ce100f9c272de706f074db3720e760738dd91ba00
  decide +kernel

theorem pass_llllllrlrrrrrllrrlrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.l pass_llllllrlrrrrrllrrlrll pass_llllllrlrrrrrllrrlrlr

theorem pass_llllllrlrrrrrllrrlrrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x6e4f23b1d1d8e1d6f183bb03b8ec1e700d97326cce71c1b8dce390e6b3535a6b40e746d9ab580db1d86d66b4d681ccdad5a039c6cdc36783ce1e701cd8d9c9ae4798f301b3c67386e38de1e03672d3968e66c7339806d37239d1ce1db0ed80db51ae4d723b31e603672d371b86e3c06cd69ad1cce4e6720039c738e63e1e1d8f01cd8e76c1cf06cdd839e0766c36cda83b1d836b9721b56a6ae507c3b800
  decide +kernel

theorem pass_llllllrlrrrrrllrrlrrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1af1e1d8f07a3c3d707c0366e46d726b90dab5356b40ee1e70366ce71ce0735a6b46b4d681bb90db36a036cd86e9d1d8f301e70db37206cf1b37078ee0367936723cc7980db93721b56a6cb99b000d7339c39c7c3c06ce786e1e3b0e7073b0dc3b1e7073c00
  decide +kernel

theorem pass_llllllrlrrrrrllrrlrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.r pass_llllllrlrrrrrllrrlrrl pass_llllllrlrrrrrllrrlrrr

theorem pass_llllllrlrrrrrllrrlr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r pass_llllllrlrrrrrllrrlrl pass_llllllrlrrrrrllrrlrr

theorem pass_llllllrlrrrrrllrrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l pass_llllllrlrrrrrllrrll pass_llllllrlrrrrrllrrlr

theorem pass_llllllrlrrrrrllrrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1b9c3ce0d9b0
  decide +kernel

theorem pass_llllllrlrrrrrllrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r pass_llllllrlrrrrrllrrl pass_llllllrlrrrrrllrrr

theorem pass_llllllrlrrrrrllr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r pass_llllllrlrrrrrllrl pass_llllllrlrrrrrllrr

theorem pass_llllllrlrrrrrll : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l pass_llllllrlrrrrrlll pass_llllllrlrrrrrllr

theorem pass_llllllrlrrrrrlrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x738d8ec7474e8366cd83673a1b61b636c1d8e8d69cad68738e4dc6e1b8e0399b635ce390399ad668d738e41b3b1d01ae6368e9c399cb36c761d8e0ea1adcb186b72c635cc039c6d8763b0ec6d81b3639d1ce06d8d8d9b0d9ce86cdc1b398d9b03a66c6b98d6c35a6b00
  decide +kernel

theorem pass_llllllrlrrrrrlrrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x739c3673a0e6e1cdc0dc6e1b63706e3b368371e0e71b72e41ccf01b6368da6d0e66cec71ce0e86cec61b372c6367300
  decide +kernel

theorem pass_llllllrlrrrrrlrrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x6e63738371b0d9b36738e606cdd81b3b1b9720d9ce06cdce390e6c6e370dc78371b6c1cf06cdb60e78039d86ce6731ce38dc6e00db91b961b4db2371c78e1b36d8366e0d9b86e01e3a3672d371e1b8e006cd67638e707435d8c35b968c6b98372c66e70ec3731d83672d3671b3839c9ec3c06cdcb91b99c81b36738e706cf1ce035d8ec03a71d26db18f30f4c74074ce9c731b9c36c3731d81ae9c7481d33b1d1d8e1b372e46e58373835d386d81ae9d1d20e672cdb1d1d383a00
  decide +kernel

theorem pass_llllllrlrrrrrlrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.r.r pass_llllllrlrrrrrlrrl pass_llllllrlrrrrrlrrr

theorem pass_llllllrlrrrrrlr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.r pass_llllllrlrrrrrlrl pass_llllllrlrrrrrlrr

theorem pass_llllllrlrrrrrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l pass_llllllrlrrrrrll pass_llllllrlrrrrrlr

theorem pass_llllllrlrrrrrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x773879c0e6b64d9738d03b9c3ce06d9b5039c738e70f1e1e3c06ce71c9b8d87638e63c787380738e71cd878f0dc6e0366ad68d69cb900df1c6f0d879c06ed9a3ce01e71e8f4139c763b0e70ec761d8e0dd1b8793cc3a7600f38f1e09cce6731e38e61b8d8e9c73800
  decide +kernel

theorem pass_llllllrlrrrrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r pass_llllllrlrrrrrl pass_llllllrlrrrrrr

theorem pass_llllllrlrrrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r pass_llllllrlrrrrl pass_llllllrlrrrrr

theorem pass_llllllrlrrr : extended.l.l.l.l.l.l.r.l.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r pass_llllllrlrrrl pass_llllllrlrrrr

theorem pass_llllllrlrr : extended.l.l.l.l.l.l.r.l.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r pass_llllllrlrrl pass_llllllrlrrr

theorem pass_llllllrlr : extended.l.l.l.l.l.l.r.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r pass_llllllrlrl pass_llllllrlrr

theorem pass_llllllrl : extended.l.l.l.l.l.l.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l pass_llllllrll pass_llllllrlr

theorem pass_llllllrrll : extended.l.l.l.l.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x73b1da1f078f08e6f23dc90dbc2f1e11b9725cba4f203ce0ec74758e878f8039da3b50f1e0f1e11cde3b0bc7846e5a5d334c1ce699cb0dac1ce391d63a3a743c40
  decide +kernel

theorem pass_llllllrrlrl : extended.l.l.l.l.l.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1d3a3b1d0e71d3a0d366c73c370d98e9d1ce1d3a39c06cd8dc69e386c73398d681ad37199ce363435a738cd399cc681b35ce36390d738d8f1c360d9b1ad0d9ad961b35a03666d723366c6b5986ccd46b35b30d99a876334e746c0d74ae968d83666ad4c6a35c9b919ad366cc359ad0d9b3561b366b039d1ac6e8d81aed4c669d96633586e941d2b94cd96b334750d683b31d1a7698e8e980
  decide +kernel

theorem pass_llllllrrlrrl : extended.l.l.l.l.l.l.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x6ccdc6738ec6d8371cec0e71ce86e39c07c5d89e2ec46c1b6336c6b61ad8d6cc1b4dcc35a6b66074e8ec7439d1ce80d798ba4ecc5d988d81acdc73b06dc1b8e70e6e03cbb139788e5d272e903659cdb30d66b660e761b36b039d1ce86e8dd01af38c5d9b189e5a2edc38d8474ae97480772e463a3b94c743b4d8c7475c9b18e80
  decide +kernel

theorem pass_llllllrrlrrr : extended.l.l.l.l.l.l.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x738e743c7383366c6b39c6e1cf0dc06cd8d9c69d3a39c3c7873806cd9cb435a6b39c71b206db9c30d6e370dc3660d6b9c73878f01ae71ce1e3c1d2b0366d686cd72d00
  decide +kernel

theorem pass_llllllrrlrr : extended.l.l.l.l.l.l.r.r.l.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.r.l.r.r pass_llllllrrlrrl pass_llllllrrlrrr

theorem pass_llllllrrlr : extended.l.l.l.l.l.l.r.r.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.r.l.r pass_llllllrrlrl pass_llllllrrlrr

theorem pass_llllllrrl : extended.l.l.l.l.l.l.r.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.r.l pass_llllllrrll pass_llllllrrlr

theorem pass_llllllrrrl : extended.l.l.l.l.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1f38e708f9c7384379c2e7a1b58db2d9079c06f25f8e708f436b951b0c0
  decide +kernel

theorem pass_llllllrrrrlllll : extended.l.l.l.l.l.l.r.r.r.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x7c786d8ec1371bc87363a6b960738f1c1b36399ce1b370d9b0359b1cccd68d726d0371b5c86d8e9ab9600e9e8cd633b34e5a365b3419acb1d72a33580e71c96d63b0d8e71c8736334f168e66c669cd8cd06b6366c0
  decide +kernel

theorem pass_llllllrrrrllllr : extended.l.l.l.l.l.l.r.r.r.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x6d8ec36c760f1e1b8f03b1d1d8e86d8e8db1d035b1b1b39b0da6b606cd8d69ad1b81d363ce1ccd9b0371b1ad6c366d01b336366c6c6cd8d9a0d66c6b4e360d66c6ce36366c6b41b3635cc6d1b4c0366c756a6ad433658eb3669b3419e2c3ab53a866a9d9a6cd1ab50cd96036e1c69cda3c35876638d36cc74686cccb66c668d596cd3341b38e60
  decide +kernel

theorem pass_llllllrrrrllll : extended.l.l.l.l.l.l.r.r.r.r.l.l.l.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.r.r.r.l.l.l.l pass_llllllrrrrlllll pass_llllllrrrrllllr

theorem pass_llllllrrrrlllr : extended.l.l.l.l.l.l.r.r.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1f384f1ce16e39b439b1d360e786e37403a6bd19ac72d035b8e34e51b334e536665b63341d3703f247a1b5cb4c360
  decide +kernel

theorem pass_llllllrrrrlll : extended.l.l.l.l.l.l.r.r.r.r.l.l.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.r.r.r.l.l.l pass_llllllrrrrllll pass_llllllrrrrlllr

theorem pass_llllllrrrrllr : extended.l.l.l.l.l.l.r.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1e70b6b1c6d98e1ce3c780
  decide +kernel

theorem pass_llllllrrrrll : extended.l.l.l.l.l.l.r.r.r.r.l.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.r.r.r.l.l pass_llllllrrrrlll pass_llllllrrrrllr
