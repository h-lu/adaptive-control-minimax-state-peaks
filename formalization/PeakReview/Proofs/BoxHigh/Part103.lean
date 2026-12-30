module

public import PeakReview.Proofs.BoxHigh.Part102

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7569 leaves, numbered 798130 through 805698 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrrrrrlllllrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x763ce0ecde3907370d6cd80f3e0771bb1b01e761e70d9b07ce0ee37073c366b40378ec1f0ee1b39b01b34d96366c6c9b368e3900e6d8746d49e54b1cf1c8f1e1b36c371835a72cd835a72cd61b0d966cb1cdb0d8d9359ad1c721d61ab5a20
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllllrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x7df803fd8380edc1b8dcd41bf036d350d9e339721c1f1d3b81bd9b803f07dc078d3671c8ee1b3873c36a36c40fcf01f981db439b87439e1c76623b8f078f0d69b341e38d9a6ce720d9b1ce6875a01dc366d0e71ae686cdb0e0f31ada73606b9b1cd839b1cd86ad680da59a6b4d9b0d8d935ad17200
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllllrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.r.r.r.r.l pass_llllrrrrrrllrlrrrrrlllllrrrrll pass_llllrrrrrrllrlrrrrrlllllrrrrlr

theorem pass_llllrrrrrrllrlrrrrrlllllrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1fb81f9b9d800f8ec366d86e383b86ce6c1ce36c73583c6d86d600
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.r.r.r.r pass_llllrrrrrrllrlrrrrrlllllrrrrl pass_llllrrrrrrllrlrrrrrlllllrrrrr

theorem pass_llllrrrrrrllrlrrrrrlllllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.r.r.r pass_llllrrrrrrllrlrrrrrlllllrrrl pass_llllrrrrrrllrlrrrrrlllllrrrr

theorem pass_llllrrrrrrllrlrrrrrlllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.r.r pass_llllrrrrrrllrlrrrrrlllllrrl pass_llllrrrrrrllrlrrrrrlllllrrr

theorem pass_llllrrrrrrllrlrrrrrlllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.r pass_llllrrrrrrllrlrrrrrlllllrl pass_llllrrrrrrllrlrrrrrlllllrr

theorem pass_llllrrrrrrllrlrrrrrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l pass_llllrrrrrrllrlrrrrrllllll pass_llllrrrrrrllrlrrrrrlllllr

theorem pass_llllrrrrrrllrlrrrrrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x1e39c8ee1e737206e3736839f0f1c8795035b9a2e4d439669cdcc3b30d734635cb93945d4870e55cf878e43a8d72e4d44dcb345a19e548
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l pass_llllrrrrrrllrlrrrrrlllll pass_llllrrrrrrllrlrrrrrllllr

theorem pass_llllrrrrrrllrlrrrrrlllrllllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x72cd8dac666cb0da8da935a72cd61c6c8d69cb3586c6c9acd68e391b334d58d669b34359ad0d66b470d66c6cd86d61b5306b4e59a86b4e59a361b58ccd96359a6c6c9b334356b435ad1c0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrlllllllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x73c38ec6b61b4d61b8e6c0e9ad1cd86e39a1b34d8d9a366c6b0371cd1ce1b36358d9b06cd36366c366c6cd035cd8dc1ce3c366c6cd078cd9a723669a6ac0d9a6b1b346cd8d61acd8d99b06b34d66c36a1acd8d9a35a6a35a6a6c1b336366c366c6cc3669a9ab0d969ac6cd0359a6cc6cd361acd366c1ad366c3686cd8d98d668d59c1b363668d9a6a36669ac359b1b341b4b3658d59b1b26b340
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrlllllllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x6eb83cc733683d1ceb03671c726d8cd1adb0da6359b1b20d71c69b4b1ada364d66c6a1ad359a0d6cd1ad361b363661d35a366c1b2cd6359a6cd072cd6359a6b0d6b40e7871d8d9b0d69b0dc736074d68d9b0dc7343566b1b34d81b8e68e6c3669ac6cd83669b1b361b34d980d69acd1b1b26b5a38e46cb358d9a6b0d5ad0d6b470d669b346d46d20
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrlllllllrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1d35b4d83b8f06e38d6b40df1874d734d0369b1b1b26b5a38e478cd66b4356d1c366c731b46d30366c6c726d68e347335b435b470e69a6c6c86b4e59b0399b34e686cd39a368734cd58d66c1d6366c35b1ac1b5333658d66c6a6b341b4b3963669a6cd0d5ad03c6e86e1b9a63999b0d9b1b343a6b47360758d66c35a6b0e6c7360d99a6b1acd36607368e6c3c6c359b1b346cd360d9b1ac6ccd86b3636680
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrlllllllrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1f1c399bb383e3878cdb03798736cc035ba39b99839e81e8dd60e7835ad3986d34d86b363661d8d9b0da6c039e6e8781f18e66e39b0f1b00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrlllllllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.l.r.l.r.r pass_llllrrrrrrllrlrrrrrlllrlllllllrlrrl pass_llllrrrrrrllrlrrrrrlllrlllllllrlrrr

theorem pass_llllrrrrrrllrlrrrrrlllrlllllllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.l.r.l.r pass_llllrrrrrrllrlrrrrrlllrlllllllrlrl pass_llllrrrrrrllrlrrrrrlllrlllllllrlrr

theorem pass_llllrrrrrrllrlrrrrrlllrlllllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.l.r.l pass_llllrrrrrrllrlrrrrrlllrlllllllrll pass_llllrrrrrrllrlrrrrrlllrlllllllrlr

theorem pass_llllrrrrrrllrlrrrrrlllrlllllllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x6b35a38e4dac668e59ac6ce34d61ad686d631ad359b0da36435a72cd0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrlllllllrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1ad359a36364d6b471c8d9672c6b353639366686b5a1ad68e1acd359ac36a3690
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrlllllllrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.l.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1cf38f03e31cb66c7340f46eb039b1e1ad366c1ad366c361b3639a359a8d5a9c1ad9b1cc39a69ab43666b1b360371c6b4d9a1ad3668d86cd398d68d9c1ae69a3999ac366c6cd06cb39635671c9acd03734c7333586cd8d9a1d35a39b06acd8d98d668d9a6c6cd06cd8d4d668d66c6cd0d669acd80
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrlllllllrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.l.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x79b1b839b1b86d68371e1b34d9b06b4d9b0da0f8c733669cd81ae6c73839b1ce1ad36680d6b471c9b4cc6cd39b0dac3698d69b361b1b20dac669b2c6b4e6c368d9359ad1b1c86b4d9a0d9b1cd86b4d6686b35a386b358d9b0d6b436b470738e366c6cd8366c6cd86b58366c731b3351ab4d81b2ce58d5ad1c726ccd072cd636a71a6cb0d6b40
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrlllllllrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.l.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.l.r.r.l.r.r pass_llllrrrrrrllrlrrrrrlllrlllllllrrlrrl pass_llllrrrrrrllrlrrrrrlllrlllllllrrlrrr

theorem pass_llllrrrrrrllrlrrrrrlllrlllllllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.l.r.r.l.r pass_llllrrrrrrllrlrrrrrlllrlllllllrrlrl pass_llllrrrrrrllrlrrrrrlllrlllllllrrlrr

theorem pass_llllrrrrrrllrlrrrrrlllrlllllllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.l.r.r.l pass_llllrrrrrrllrlrrrrrlllrlllllllrrll pass_llllrrrrrrllrlrrrrrlllrlllllllrrlr

theorem pass_llllrrrrrrllrlrrrrrlllrlllllllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1b358e69b2c36b436b18d69cb3586c6c8ec6c9ce38e4798e66c35ad86d8e06cd3659cb06b4e59ac3686d8e34d963671b46d26b4e4d8e435a6b34359ad1c0e59a6d2cd960
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrlllllllrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x6cb39639c71c9b633435ad0d6b470d669b2ce586d1b48d6d86d8c6cf0d8d91d9c39c6d0e66b4e686ce6381cb34da59b2c1acd3659cb0da86b368e3936b19a39b1b86b5a1b5a31b34d9b0da36435a72cd835a6b346c0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrlllllllrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1f61dc36707b83cc733680de3878e9d81acd63671c9b4b03d8798d6cda06f71c0738da36935a7346c7235b4e706d36361b8f0d5ad0d6b4701ad8d939b1c723b4d8738e1b8e36b436b183669b2ce580fa376780de81bd9c0fa0ed86d31b38d8d91e6399b0d6cd86b63807d0f0f8e1e3359b41b39b1cd839a7386d6074f38dc0ee31b8cd69b3600f31ccd6d06b9a6e0da6e1b41bb3c0f8c7335a7301ada38e4da6639c786d61b58c6b4e68d8d900
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrlllllllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.l.r.r.r.r pass_llllrrrrrrllrlrrrrrlllrlllllllrrrrl pass_llllrrrrrrllrlrrrrrlllrlllllllrrrrr

theorem pass_llllrrrrrrllrlrrrrrlllrlllllllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.l.r.r.r pass_llllrrrrrrllrlrrrrrlllrlllllllrrrl pass_llllrrrrrrllrlrrrrrlllrlllllllrrrr

theorem pass_llllrrrrrrllrlrrrrrlllrlllllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.l.r.r pass_llllrrrrrrllrlrrrrrlllrlllllllrrl pass_llllrrrrrrllrlrrrrrlllrlllllllrrr

theorem pass_llllrrrrrrllrlrrrrrlllrlllllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.l.r pass_llllrrrrrrllrlrrrrrlllrlllllllrl pass_llllrrrrrrllrlrrrrrlllrlllllllrr

theorem pass_llllrrrrrrllrlrrrrrlllrlllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.l pass_llllrrrrrrllrlrrrrrlllrllllllll pass_llllrrrrrrllrlrrrrrlllrlllllllr

theorem pass_llllrrrrrrllrlrrrrrlllrllllllrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x6ad363663666c3669b1b343966b1b34d60d66b1b34d86d60d9a6c6b361ad36686b4d98d8366c6b1b361acd8d9a1b363668d69a86cd35356359b036b19a6cb1ad3536364d99a0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllllllrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x6cd8d98d668d59b0d66c6b0d59b1b346b360d966b1acd3583659ac6cd3586d60d669b31b34d86b4d9b06b4d9a360d66c6cd1b34d86cd36366c1b336366c35a6c86cd8d98d99a3566c0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllllllrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1ba37660e7835b3639c1cd8e63669a8738cd99a3566c1e635ac36c6cd035cd8d873638d99a873356359b074d6c3a6b06cd35356359c3669ac3669ac6cd80e9ad8763586e39b06cd8d6366c359b1b306cd358d9b0d9b1ac3669ac6b360399ba39b0e6c1b8e6c39c366c6b1ccd81ce3c39a6c6cd8366c6cd1b34d40
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllllllrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.l.l.l.r pass_llllrrrrrrllrlrrrrrlllrllllllrlllrl pass_llllrrrrrrllrlrrrrrlllrllllllrlllrr

theorem pass_llllrrrrrrllrlrrrrrlllrllllllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.l.l.l pass_llllrrrrrrllrlrrrrrlllrllllllrllll pass_llllrrrrrrllrlrrrrrlllrllllllrlllr

theorem pass_llllrrrrrrllrlrrrrrlllrllllllrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x6b4d9672c36364d66b471c8d6a71c9b2c6cd8d4d9a1acd686b35a386b358d66c36b0dac60
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllllllrllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.l.r.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x6e8e799839e0d6cd8e686cd8e635a87333563566c1d8d9b0d69ac0d736398734d3686ccd6366874d6c369ac1ad38d3658d9a6a6cd03a6b61d3586e39b06cd358d9b0d9b1ac1b34d8d9a366c6b0d66b1acd80
  decide +kernel
