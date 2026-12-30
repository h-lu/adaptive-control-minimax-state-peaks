module

public import PeakReview.Proofs.BoxHigh.Part111

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7778 leaves, numbered 867472 through 875249 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrrrrrlllrllrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1f67b0ec6b73401dc7a3a773403f07e7806d353b9a1ce70e1b70cea407bf1b1bd00fe3803bdc780fcc07f1c0fa0f38f07c3c369a9d3c39c81e3c3669b8dc8399b1bb0e6b079507c6399bcc3cc6ba0e6ee380367a37839bcc07377039ba0f46b626e2e479c399ab9b0366b9b0734e6c3a8000
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.r.l pass_llllrrrrrrllrlrrrrrlllrllrlrll pass_llllrrrrrrllrlrrrrrlllrllrlrlr

theorem pass_llllrrrrrrllrlrrrrrlllrllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1fcf8ec03b3dc1dc3b7401f0fb80e9a9dc371d0db98751ae6880fd8f381f71bc007e61d3ec3b86ce0f9874eb6006f7e381f400fbc3ec01fe8701dcc78ec720e6e1b4d9b0374f06f6c072ce58d6c6c9ad8e3906ce58f1c9b8e390d6b40fa3a760df301bd83ec0e66cb1d8d9399c7207e60f0ece1ae3878cdb0db187635b60ed3706cdc3603b86e3873368da474d6d83b3c1b3c36072cd636c669b2c000
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.r pass_llllrrrrrrllrlrrrrrlllrllrlrl pass_llllrrrrrrllrlrrrrrlllrllrlrr

theorem pass_llllrrrrrrllrlrrrrrlllrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l pass_llllrrrrrrllrlrrrrrlllrllrll pass_llllrrrrrrllrlrrrrrlllrllrlr

theorem pass_llllrrrrrrllrlrrrrrlllrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r pass_llllrrrrrrllrlrrrrrlllrllrl pass_llllrrrrrrllrlrrrrrlllrllrr

theorem pass_llllrrrrrrllrlrrrrrlllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l pass_llllrrrrrrllrlrrrrrlllrlll pass_llllrrrrrrllrlrrrrrlllrllr

theorem pass_llllrrrrrrllrlrrrrrlllrlrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1f786f1d803fc3b8739c0f61d3b636c003b639d8e41cdc359b341bb1b0e761e70d9b03966b1b8cd36960d9ac6cd36586d607c761b36c371c1d35cd83b639b07370da80dd8dc1ec3b86cda072ce58dc71c9b4b03e70771e0e71b4d9a07e3c0f8e1ccd9b1ce680736c368da4d69b3471c8dc786b4d9a1ad3668d86cd8d9cd0d6b435ad1c06cda364d9b471c8e71b4d9a1b368d873639b0d6b436b460d69b2cd600
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrlrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x7e7e01fb81fc700fc1f41e370d9b61b8c3b86cdb073369b360d9b61b401fdc0fa03f438733cc6b69cd81e7347360e731ce1ad36681f363703cf0f078f0d9b1b39a000
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrlrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.l.l.l.l pass_llllrrrrrrllrlrrrrrlllrlrlllll pass_llllrrrrrrllrlrrrrrlllrlrllllr

theorem pass_llllrrrrrrllrlrrrrrlllrlrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x7f0ee1e6e03dc1e7e03b98f1d8e400
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.l.l.l pass_llllrrrrrrllrlrrrrrlllrlrllll pass_llllrrrrrrllrlrrrrrlllrlrlllr

theorem pass_llllrrrrrrllrlrrrrrlllrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x7be0de3b00fc3b86ce6e03dc1e7d80e71b639b8e401f60fb80ec731b8d8d91e6e0dc6c39b986b35a1b368e00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.l.l pass_llllrrrrrrllrlrrrrrlllrlrlll pass_llllrrrrrrllrlrrrrrlllrlrllr

theorem pass_llllrrrrrrllrlrrrrrlllrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.l pass_llllrrrrrrllrlrrrrrlllrlrll pass_llllrrrrrrllrlrrrrrlllrlrlr

theorem pass_llllrrrrrrllrlrrrrrlllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r pass_llllrrrrrrllrlrrrrrlllrlrl pass_llllrrrrrrllrlrrrrrlllrlrr

theorem pass_llllrrrrrrllrlrrrrrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l pass_llllrrrrrrllrlrrrrrlllrll pass_llllrrrrrrllrlrrrrrlllrlr

theorem pass_llllrrrrrrllrlrrrrrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x7f0f1ce0f9c1d9bc780e71b3c672c00fc3c723d9f0f1ce01d9f0f1ce0367c3c76c06b9c789d2c01f0f1e0f9f8079f700f8da3b876e06e36d836e61d400e672729cfb80d9ce371371720dc76370d9d1b887950d9db0db1d0db1d1d887546b6c5c9a880
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r pass_llllrrrrrrllrlrrrrrlllrl pass_llllrrrrrrllrlrrrrrlllrr

theorem pass_llllrrrrrrllrlrrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l pass_llllrrrrrrllrlrrrrrllll pass_llllrrrrrrllrlrrrrrlllr

theorem pass_llllrrrrrrllrlrrrrrllrlllllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1e54
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllllllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x6b4d3666c6b0ea36b4d136968e6cc6b474d8e686b2d69a1b34d8d99b1ac356c86ad64cd983cac355acb5a68e3a93584
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllllllrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.l.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x7ca958
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllllllrlrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.l.l.r.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1b34d8e6c6b0d5b23596b4d1c36668e6c6d1b8d86b2d69a1b34d8d9a6c356a1ab64cd983572d350ea59a6b2d9a38d6a6366870
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllllllrlrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.l.l.r.l.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x78d9359c8e761d63660db2ce50d59b2cd61c3959acd35a1c7548dd1ce1cf06ccd358e69ac1acd3668e69ac359ad0736358d9b0d669b34366c6cd1d035ab5a2e4e9439669acd9a38e4da5a1c3a9669b2d4e366366871d588f19b3636686cd8e68d9a6a1cd34d58d59b0796359b0d69ac1b34d4d8d93666a3669ac6cd81b33536364d99a3669ac6cd0d69acd81b34d6366c366c6b0d69a6b360d9a6c6b361b5035ab59ac2e4ea50
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllllllrlrlrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.l.l.r.l.r.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x74ab69a9ce3687546d69a26d4b433ca93aa53c6c7386b4d366c1b34d8d9b0d5b21b2d93369872d9a68d9a69ac359b1b3074b34d599ac6b41b33538d935a359a6b1b360eac1ad34d9a6b0ea356b310
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllllllrlrlrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.l.l.r.l.r.l.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1e33a6e6c781f18e66cd39a06e8e7580ddc61d35b363981e3760738e39a6c6cd8366c6cd86cd350d9b1cc6ad1ab360d7334733361b3636603c6ec1b86b5a39670e66c3a6b46cd81e663666c35c6cc3a6d1cd83666c6b46b363580
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllllllrlrlrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.l.l.r.l.r.l.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1ba39e71e039ba0e66cd39b073639b83b341cd8dc3b235734d861e7870dc67358e68dc736035b34e6c1b8d8e70d96c80d73639e81cde0dc372729d8d70dc6c81b8cda6a6e36839b1cd1b8e706d69a07c6396ec3a6b0f1b80de3637073c3c39b1ac6cd806af1c9ad0cea93aa539b61cd86e8dc1cb34d669ac1b334d63669ac3ac1ad34e69b0ea356c903cc6b65cc1b8d661bb30e9ae06d339353971c6d4c6cd06cd39c36a356c9c399a3c66cb661b34e6c36a1ad339835cb4d40
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllllllrlrlrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.l.l.r.l.r.l.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.l.l.r.l.r.l.r.l.r.r.r pass_llllrrrrrrllrlrrrrrllrllllllllrlrlrlrrrl pass_llllrrrrrrllrlrrrrrllrllllllllrlrlrlrrrr

theorem pass_llllrrrrrrllrlrrrrrllrllllllllrlrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.l.l.r.l.r.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.l.l.r.l.r.l.r.l.r.r pass_llllrrrrrrllrlrrrrrllrllllllllrlrlrlrrl pass_llllrrrrrrllrlrrrrrllrllllllllrlrlrlrrr

theorem pass_llllrrrrrrllrlrrrrrllrllllllllrlrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.l.l.r.l.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.l.l.r.l.r.l.r.l.r pass_llllrrrrrrllrlrrrrrllrllllllllrlrlrlrl pass_llllrrrrrrllrlrrrrrllrllllllllrlrlrlrr

theorem pass_llllrrrrrrllrlrrrrrllrllllllllrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.l.l.r.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.l.l.r.l.r.l.r.l pass_llllrrrrrrllrlrrrrrllrllllllllrlrlrll pass_llllrrrrrrllrlrrrrrllrllllllllrlrlrlr

theorem pass_llllrrrrrrllrlrrrrrllrllllllllrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.l.l.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x6dc9ca2e4e53a6e87a3711be383e31ccd5cd01ab5e1c752752c1d8b4d4f1c6b6686cd39b0e8734e6c3a3b3443a86e2e4e535ae4734dc3a1acce43a8dd92d3510ea37b3459a2d35136d69a2d35168
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllllllrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.l.l.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.l.l.r.l.r.l.r pass_llllrrrrrrllrlrrrrrllrllllllllrlrlrl pass_llllrrrrrrllrlrrrrrllrllllllllrlrlrr

theorem pass_llllrrrrrrllrlrrrrrllrllllllllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.l.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.l.l.r.l.r.l pass_llllrrrrrrllrlrrrrrllrllllllllrlrll pass_llllrrrrrrllrlrrrrrllrllllllllrlrlr

theorem pass_llllrrrrrrllrlrrrrrllrllllllllrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.l.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1ea562cd3c726b473b0e6c1d586ab599d26b09aad69a2ea46e8dc39e0d669ac736635a0db46b31ccd1d35b439cc1aad9a6c0e69b1b8d86b51acb5a68e06dac969a8752ada99a6a72d336a635a1d51ad69a26d4b90c6ab99a6b0cea90
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllllllrlrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.l.l.r.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x6ee30e9ad5c83c6f3039c786ad91b2d9a386d3361ae5cc39b1b86ad90d99b303c6734d8dc6c1b8da3c6c3596b4d0733636356c9879c70dc6734d8dc6c0d6ae46cce63606ad9339358d96cd1c6ad931b340
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllllllrlrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.l.l.r.l.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1f18e5be30e9ae69ce03c6f300de370dc1cf43c3b1ace1b361d36b0e7300ddc61d35ba39c39e00dd9e076399d06e8e79606d8b935396ae46cd39b0e86cce41e38ea356cd84d5c975235cd8e707363c355cd341ccda8d97260dd92d3506b3935a39ac6cd0dacc355ccd35861cf0f0ecc78cd5b21ae369873733c0ec6b80f26b71b1cd81b96399c6d41be30e9b581b34e6c368d5b26399a3719ab51b34d4d86d33980de1cd873706cd34d9b1ac1ace635a3c6cc6cd0d96b300
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllllllrlrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.l.l.r.l.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1cdd0f0f3c3c1b8ce9ae878d91bcc3a6e01adc6d1cd8371ce1cf06b4d39b1ac074dcdd0dc0ee31e339c6d1e3600
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllllllrlrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.l.l.r.l.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.l.l.r.l.r.r.r.l.r pass_llllrrrrrrllrlrrrrrllrllllllllrlrrrlrl pass_llllrrrrrrllrlrrrrrllrllllllllrlrrrlrr

theorem pass_llllrrrrrrllrlrrrrrllrllllllllrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.l.l.r.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.l.l.r.l.r.r.r.l pass_llllrrrrrrllrlrrrrrllrllllllllrlrrrll pass_llllrrrrrrllrlrrrrrllrllllllllrlrrrlr

theorem pass_llllrrrrrrllrlrrrrrllrllllllllrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.l.l.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x6f383cc6cd73603d1bbc3c039c7479a279a2d1b39a7360e6c73706dc9ca0e6c6e1ada6a1b34e71cd0e0399ab9b0734e6c3a8734e70ea36d3511e6f06e0de1e1e39358e76c1dc39c700dc71cd368dd873606f0f1b237473c0d5b38e935806ab669e35359d21c7a5627958b035ae70734dc3a86b38d6c91f18e5b363c6c0dad1cce3606ab65b3471d49ac1b668b9394dc6c7386ab69a1ad34e6c6b0ea1ab64cd90ea0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllllllrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.l.l.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.l.l.r.l.r.r.r pass_llllrrrrrrllrlrrrrrllrllllllllrlrrrl pass_llllrrrrrrllrlrrrrrllrllllllllrlrrrr

theorem pass_llllrrrrrrllrlrrrrrllrllllllllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.l.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.l.l.r.l.r.r pass_llllrrrrrrllrlrrrrrllrllllllllrlrrl pass_llllrrrrrrllrlrrrrrllrllllllllrlrrr

theorem pass_llllrrrrrrllrlrrrrrllrllllllllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.l.l.r.l.r pass_llllrrrrrrllrlrrrrrllrllllllllrlrl pass_llllrrrrrrllrlrrrrrllrllllllllrlrr

theorem pass_llllrrrrrrllrlrrrrrllrllllllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.l.l.r.l pass_llllrrrrrrllrlrrrrrllrllllllllrll pass_llllrrrrrrllrlrrrrrllrllllllllrlr

theorem pass_llllrrrrrrllrlrrrrrllrllllllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1d2ada6a6f0f1b887546dc5c9ca26b71749d28b90cf2a4f2a58
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.l.l.r pass_llllrrrrrrllrlrrrrrllrllllllllrl pass_llllrrrrrrllrlrrrrrllrllllllllrr

theorem pass_llllrrrrrrllrlrrrrrllrllllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.l.l pass_llllrrrrrrllrlrrrrrllrlllllllll pass_llllrrrrrrllrlrrrrrllrllllllllr
