module

public import PeakReview.Proofs.BoxHigh.Part007

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7621 leaves, numbered 62027 through 69647 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrlrlrrlrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1f61dc366d81ee0ee37381ce369cd600dcec1e3b1dc06d8e4dc668d9b61b8e1cdc363640f61e70ee36c07ce0fe0f81f1d8e473b0db1ac01ce369b360e6d1b0e6c78ce6686ad686b5a383786f60734d9636c6c9b8e390736399ce34356b41d8e6366c6c8f31b3686b58d9839669b4cce58359a6cb3586d01dc366c39c6d61b630ecdcc1b8d6d06e37383669cb358369b361b03659cb1ab5a38e4da580
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrlrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.r.l.r pass_llllrrrrrrllrlrlrlrrlrrrrlrl pass_llllrrrrrrllrlrlrlrrlrrrrlrr

theorem pass_llllrrrrrrllrlrlrlrrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.r.l pass_llllrrrrrrllrlrlrlrrlrrrrll pass_llllrrrrrrllrlrlrlrrlrrrrlr

theorem pass_llllrrrrrrllrlrlrlrrlrrrrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1f30e9b9b1c0de8399ad39b06b4e6c361cd8dc356b0d6a706e71c39c66ad0d6b1b340d6d39a1b4e68d8738e35a8da61d98e66b0d6c6cd06cb358d59c726ac0f31ccd586d8d9a1ba39b06acd8d9359a359b1b341acd8d4d9a359b1b30d69acd03c6736c3a6c371b073a39b0f1b0d669b346cd36073639b0d9a6c6cd8399b1b346cd3503659cb1acd4e393561b586d631ad359b0d8d91b34d3668d9a6c35a6b360d69b361b0d9b1b26ac6acc0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrlrrrrrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.r.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1bb8f03cc6b66c73603d1bcc0dc786cd366c1b34d9b0d86cd8e6c359ad0d66b4706b66c73839b1ce1acd90dc66cb46acd80dc71ad366c1ad366c361b3639c356b4356b1c1b9b1b0e71c6b350e66ac6acd81b2ce58d66a71c9b2c0dce38738e3669a86b563566c1d36c3a6b06cd3536364d99a3669ac6cd81b33536364d99a3669ac6cd0d69acd80e71e1e4d6b0da6b0dc736074d6c3a6b0dc7360d9a6a6cd1b363581b8e6c371b0d9b1ac6b360d9a6c6b361acd8d980
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrlrrrrrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.r.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x74df8c3a6b9b1ce03c6e80f8dd0f06f43c3ce31b8cd99a1ad63668736c3a6c03f1e079e0dc78d8d9b00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrlrrrrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.r.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.r.r.l.l.l.r pass_llllrrrrrrllrlrlrlrrlrrrrrlllrl pass_llllrrrrrrllrlrlrlrrlrrrrrlllrr

theorem pass_llllrrrrrrllrlrlrlrrlrrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.r.r.l.l.l pass_llllrrrrrrllrlrlrlrrlrrrrrllll pass_llllrrrrrrllrlrlrlrrlrrrrrlllr

theorem pass_llllrrrrrrllrlrlrlrrlrrrrrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.r.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x79c371c399b61b4c3a6b6c1d9b836786c0e59ac6b68cd365839669b6334d961b50da6c6c726b5a33478e356b435b4639a7361b46c86b4e59a1ad359a383d9c1e6399ab681e8e79981b3c36364d5b471c8e66b39a1b39a38738e368d90738d8d935b471c8d6ce61b36386ccd8d90d69cb341ae69cc39a6c6d0e66ac6ace0e9ad874d60da59cb1b334d9a0da59ac6ccd36686b580
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrlrrrrrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.r.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x7e870e676370ed1b23db07670e71b00d7b4d83b8f078e36b03f1c1e4d734e7007b83e38733683e61d3b4d80e71c726d63347335b435b46369ce1b1b203a7e61d8d6b681e8dd9807d1bcc1e0de8786e69c399c6d0e5ac6cc3a6b61d3600
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrlrrrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.r.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.r.r.l.l.r.l pass_llllrrrrrrllrlrlrlrrlrrrrrllrll pass_llllrrrrrrllrlrlrlrrlrrrrrllrlr

theorem pass_llllrrrrrrllrlrlrlrrlrrrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1f9838ef71c0fa07f183e0ecd86ce3878e36b0db18798e66b6835b4e706d370d807d0e3cc7335a7341ae6c73839b1b86b5a073ce3703b8e1e33669b3600e9ada73079c6e0dc786b5a07b8e0f31ccd9a73601b4e68d8d935ad19a371e1ab5a1ab5a386cd39b0da36901f18e66f33703b8e1e38d66b40de61d37363600d6f239b9c7039e81e8dd9839e0d6cd39b0734e70da8738cd5a35670798e5ac369ac00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrlrrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.r.r.l.l.r pass_llllrrrrrrllrlrlrlrrlrrrrrllrl pass_llllrrrrrrllrlrlrlrrlrrrrrllrr

theorem pass_llllrrrrrrllrlrlrlrrlrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.r.r.l.l pass_llllrrrrrrllrlrlrlrrlrrrrrlll pass_llllrrrrrrllrlrlrlrrlrrrrrllr

theorem pass_llllrrrrrrllrlrlrlrrlrrrrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x73c68e761b70d983669b2ce5835a6b3586c36669b2c738d8d935ad1c721acd686ad68e0e9dc1d9b839c6d07b3c0f8e1ccd69b3406b68e39369639c786d61b531ad3668d8d906ce34d9639c6d1b49b39a38e4359b341e3c359b34366b470d9b1cd86d61b530d6cd8e6c1cd8e70dac1ce38d69a8d669b03966b1ad68cd36583966b1b58cd36586d40d9672c6b359a38e4dac5a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrlrrrrrlrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.r.r.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x771e0f1c6b35a0e66cd8e6c1b3639b0da83b1ae6c73606e6c6e0e71b86b4d9b00d66cd1c726d633473639b0dac36b18d69b361b1b20d66b471c9b52c73639c36b0dac635a6cd86c6c86b359a0e6c7386b4d9a1ad3668d86cd63673435ad0d6b461b8ce66c6cd8366c6cd86ad683c6c7386b34d9a1b34d98da06cb358d5ad1c726d2c1b2cd635ad1c69b4b0dac0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrlrrrrrlrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.r.r.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1b36c3718d9b46c6c8ed39b07370d8738f0d5ad0d5ad1c0d669b2ce58359a6cb3961b0d6b471c9b4b1b34d9b0da8da4d69b3471c86b35a1acd68e0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrlrrrrrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.r.r.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.r.r.l.r.l.r.l pass_llllrrrrrrllrlrlrlrrlrrrrrlrlrll pass_llllrrrrrrllrlrlrlrrlrrrrrlrlrlr

theorem pass_llllrrrrrrllrlrlrlrrlrrrrrlrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.r.r.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x7f3070e67c6399b36835cd39b0734e70da839e6c6e0771e0dc71ad3668035d3cd8dc0f3c3c1b8e366c6ce680fc61d35cd8dc01ee3c0f8e1e3366c6cd80f91cdce380e6c6e1ad36686b4d9a386cd8d9b0d6b436b1878cd9b1cd8366c7361ad6839b1e1b34d986cd353600
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrlrrrrrlrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.r.r.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1f1f381bf1e00fc1f607634d9b1c8f386cd8738d6b435b4700fcc1c771b839c6b5a0f1c6cd366c1b4d9b0d83e38733669cd81ad9cc7360e6c7361ad366807639b835b4db07370d83a766d81e6c6e0dc786b35a036d19a6cb1cd39b0da369359b3471c80
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrlrrrrrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.r.r.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.r.r.l.r.l.r.r pass_llllrrrrrrllrlrlrlrrlrrrrrlrlrrl pass_llllrrrrrrllrlrlrlrrlrrrrrlrlrrr

theorem pass_llllrrrrrrllrlrlrlrrlrrrrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.r.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.r.r.l.r.l.r pass_llllrrrrrrllrlrlrlrrlrrrrrlrlrl pass_llllrrrrrrllrlrlrlrrlrrrrrlrlrr

theorem pass_llllrrrrrrllrlrlrlrrlrrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.r.r.l.r.l pass_llllrrrrrrllrlrlrlrrlrrrrrlrll pass_llllrrrrrrllrlrlrlrrlrrrrrlrlr

theorem pass_llllrrrrrrllrlrlrlrrlrrrrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x770d9cd839c6d8e6cd073730d6b40f3ec0738db1cdc7207c38ec6c6cd8d91d8d6d0ece68736380dd8d1ec3b86ce06b34d9672c0369cd86c6c9ad68cd1cce58ec726e38e4356b4356b470d669b4b3961b46d20
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrlrrrrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x7e7d803fdc0fa00ef18f8763981cdc35a6cd606ec6e0f87635b6039672c6e36364d6d19a0d9cb1b8e4dc6686b5a07d879e0dc6c1f30e9d9b00de36c1bdb01ccd3658d6d1b26cd8e3903d1ed3701fc6073356d0d6d1c39a7386d1b48f3370733c36a1e38d69b3435a734701db0dc70e786d1b23b3c1ce36a1ccd69cd0d69cd1c0e59a6d4b39600
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrlrrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.r.r.l.r.r pass_llllrrrrrrllrlrlrlrrlrrrrrlrrl pass_llllrrrrrrllrlrlrlrrlrrrrrlrrr

theorem pass_llllrrrrrrllrlrlrlrrlrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.r.r.l.r pass_llllrrrrrrllrlrlrlrrlrrrrrlrl pass_llllrrrrrrllrlrlrlrrlrrrrrlrr

theorem pass_llllrrrrrrllrlrlrlrrlrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.r.r.l pass_llllrrrrrrllrlrlrlrrlrrrrrll pass_llllrrrrrrllrlrlrlrrlrrrrrlr

theorem pass_llllrrrrrrllrlrlrlrrlrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1ffa183e81f71bc701f8770e6c1ec3cf06e35b4037c1bc7606ce58e6c6c9b8e3407e3b1cd83d874db36803f383cc6b9a73603d1f38c078f9b80df30366b686e386d39b0da3691e6c738369c6d4399ab1ab36000f63ef9c703e03f0c733a6b61b4d61b8e6c03d876373639b000
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.r.r pass_llllrrrrrrllrlrlrlrrlrrrrrl pass_llllrrrrrrllrlrlrlrrlrrrrrr

theorem pass_llllrrrrrrllrlrlrlrrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.r pass_llllrrrrrrllrlrlrlrrlrrrrl pass_llllrrrrrrllrlrlrlrrlrrrrr

theorem pass_llllrrrrrrllrlrlrlrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r pass_llllrrrrrrllrlrlrlrrlrrrl pass_llllrrrrrrllrlrlrlrrlrrrr

theorem pass_llllrrrrrrllrlrlrlrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r pass_llllrrrrrrllrlrlrlrrlrrl pass_llllrrrrrrllrlrlrlrrlrrr

theorem pass_llllrrrrrrllrlrlrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r pass_llllrrrrrrllrlrlrlrrlrl pass_llllrrrrrrllrlrlrlrrlrr

theorem pass_llllrrrrrrllrlrlrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l pass_llllrrrrrrllrlrlrlrrll pass_llllrrrrrrllrlrlrlrrlr

theorem pass_llllrrrrrrllrlrlrlrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x6cb358d5ad19a6cb0d8da9359ab4672359a6d2ce586c6c9ab5a3346b4d9a38e4da963672c734d86d46b589ad39668e390d5ad0d5ab4639669b52ce586c6c86ad5a1acd668c6cb35356b45a6cb0d8d90
  decide +kernel
