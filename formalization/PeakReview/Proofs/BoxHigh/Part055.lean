module

public import PeakReview.Proofs.BoxHigh.Part054

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7556 leaves, numbered 425934 through 433489 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrrlrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.l.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1f1c399b3639b035e398e7073639c359a6cd80e9b9b1e07c6396cd8e680d9b1b39a1b5a1b5a31acd366c36364736370d9a6cd83669b361b0d9b1b346b351acd4e0366c7361b5a1b5a31b34d9b0d8d91ce38d9a6cd83669b361b0d9b1cc6ad1ab381acd3659cb039c71cd36366c1cd36366c359ac1b36398d99a8d969b06e69a3999ac366c6cd06b358e39365a3566c6cc6b341acd4e3936668d9a6b1b34359ab40
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrrlrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.l.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.l.r.r.l.l.l pass_llllrrrrrrllrlrlrrrrlllrlrrrrlrrllll pass_llllrrrrrrllrlrlrrrrlllrlrrrrlrrlllr

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrrlrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x79ba1e0dc71e635cd8e6c0dcd8dc1cd8f0d9a6cd80ddc61d35b34e40399bb8c3a6b9b1cc0f1ba06f239b99839ba0f19b3639a1b3639a359a8734d3563566c1e66359b0d69ac03a6bc6e86e07718f19cd8e6c371b00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.l.r.r.l.l pass_llllrrrrrrllrlrlrrrrlllrlrrrrlrrlll pass_llllrrrrrrllrlrlrrrrlllrlrrrrlrrllr

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1e37c60e70d737c60e781cde4370ee3c1b8e366c6ce681e33674d478dc0dc74d473706ad359ac074d78d8e703ce386e3366c6cd006e33a6bc6e1ce079c63c66cd8d9b01bc8e6e66039b9c781f18d6cd8e681ba37607370dc3669ac6cd839a6b1b361acd68366c7346cd351b34d4d835b34e4734d3561acd8d9a01e635bcc39b5839ba0373d0f073c38ec6b46cd86e39a00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.l.r.r.l pass_llllrrrrrrllrlrlrrrrlllrlrrrrlrrll pass_llllrrrrrrllrlrlrrrrlllrlrrrrlrrlr

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrrlrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.l.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1ae6f306f039e86e1e70e66d0e66d39a1b4e68e0e9ada6c1e71e0dc71ad6803719d35cd8e703738e1b8cd9a6cd037c61d36b01d3ce3703e31ccd9a73037473ac0e6c6e1ad686b5a31b34d9a368da46b669a3669a6c359b1b300
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrrlrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.l.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x733798798d6b681e8dd9e00de61d36b607379c07338e4d6c668eb61ae31b3c368da40e6ee381cde606b9a73839a6e1b4371e1ad36686b4d9a383b8e1e38d69b341ccd9b1cd839b1cd86d680767836786d0f1c6b4d9a1ad39a383cc7335a7341ae6c7360e6c6e1ad680da59cb1ad39a38e4d6b46680
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrrlrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.l.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.l.r.r.r.l.l pass_llllrrrrrrllrlrlrrrrlllrlrrrrlrrrlll pass_llllrrrrrrllrlrlrrrrlllrlrrrrlrrrllr

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrrlrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1f30e9ae6f3073d00e6f8c0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.l.r.r.r.l pass_llllrrrrrrllrlrlrrrrlllrlrrrrlrrrll pass_llllrrrrrrllrlrlrrrrlllrlrrrrlrrrlr

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x6b7c70798e67a3a79c6e039be3007a39e78700
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.l.r.r.r pass_llllrrrrrrllrlrlrrrrlllrlrrrrlrrrl pass_llllrrrrrrllrlrlrrrrlllrlrrrrlrrrr

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.l.r.r pass_llllrrrrrrllrlrlrrrrlllrlrrrrlrrl pass_llllrrrrrrllrlrlrrrrlllrlrrrrlrrr

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.l.r pass_llllrrrrrrllrlrlrrrrlllrlrrrrlrl pass_llllrrrrrrllrlrlrrrrlllrlrrrrlrr

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.l pass_llllrrrrrrllrlrlrrrrlllrlrrrrll pass_llllrrrrrrllrlrlrrrrlllrlrrrrlr

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x6bd1bb8c1cf03c6e86e1b9ba1b839e878771c3c66cd8d9b035b3639c1cd8e70d69a839b9c70798d6c03c673ce383cc6b583d1ba06f8c3a6d839b83719b2d1ab361acd3586d8d6359b00e9add1b873c079c63719cd8d8d9b00371c74d78dd0e703b8c78ce6c7346cd80dd1cdce38073cf0e0f26b71b1ce03d1bcc0e6e8786d8d98d66c39b1cc1d358d9b0e71b0d9b1ac6b3606e398e6c359b1b34359b1b346cd3506b66c73839b1b1b34d43719ab1ab3600
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrrrlrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.r.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1d35b8e639c0f38e1b8cd9a6c837c61d36b0371cd1cd86b36366c1acd8d9a35a86cd8d98d58d59b06e336668d969b0d669ac0f1b1ce1acd8d9a1acd8d9a356a1b34d4d58d59b06b563566c3669ac1ad4cd3658d9a6a6cd035b3346cb4d86b34d61d8d6366c1b34d6366c366c6b06cd358d9a366c6b0d669acd80
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrrrlrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.r.l.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x7635b0da6b0dc7360d969ac6b34d60d99a6b1b34d61ad68366c6b1ccd86b34d9a1acd3668da0f1b1b86ccd8d9b06cd8d9a3669a86cd3663563566c0d6b4669b4b1b34d4d8d936668356b46726d2c6cd3536364d99a1ab5a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrrrlrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.r.l.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x78e378770d986ec3a760378763587376072cd6359a6cb03d1bb3073741b36364da6c71c8ecc6b386b63581da364d99c723b1ae1b4d60d69cb35035cdd839c1cdd0f0ec6c9acd1d3639b01e33a6c7361b8e60dc7361e361b34d6359b00e59a6cb4d961b46d26b4e59a38e476364d671a3b1ac6cd0d69acd0d69acd470d59ac6cd361ad686b5a303966b1cd36586d46d49ad3966b0e36476364d668e71cd835a6b35835a6b3586c3669ac6cd86ad686ad6306b4e59ac0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrrrlrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.r.l.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.r.l.r.l.l.l.r pass_llllrrrrrrllrlrlrrrrlllrlrrrrrlrlllrl pass_llllrrrrrrllrlrlrrrrlllrlrrrrrlrlllrr

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrrrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.r.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.r.l.r.l.l.l pass_llllrrrrrrllrlrlrrrrlllrlrrrrrlrllll pass_llllrrrrrrllrlrlrrrrlllrlrrrrrlrlllr

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrrrlrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.r.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1dc63c674dcd8f03e31ccd9a683746ec035ba375839e078dd0dc36b1acd86cd35874d639b00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrrrlrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.r.l.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1cf43c3cf0e1b8ce9ad874d61b8e6c06b71ce1ce0f1b87386cd8d6366c073738f03e31cb669a03e31cb747361e3606e6c6e0e71e1cd36366c06ee30e9ae69a073b0e9ac3c6e0d99a6b1b34d60d669ac6cd361ab5a0d9a6b1b361b3636686cd8d98da0e71c6cd8d9a1b363668d99a86cd34d58d59b00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrrrlrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.r.l.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1cb79874d7379839e01e37980f473cf43c073741b3c6e1cdd80e6f073741ace58f1c9b2c0e6e86e1d8d9399c723a6b874d6076364d71b239d1cd835a72cd603cf0e1b8ce9a9d346e39b01adc7361cd8371b1ce1b34d6366c00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrrrlrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.r.l.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.r.l.r.l.l.r.r pass_llllrrrrrrllrlrlrrrrlllrlrrrrrlrllrrl pass_llllrrrrrrllrlrlrrrrlllrlrrrrrlrllrrr

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrrrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.r.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.r.l.r.l.l.r pass_llllrrrrrrllrlrlrrrrlllrlrrrrrlrllrl pass_llllrrrrrrllrlrlrrrrlllrlrrrrrlrllrr

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.r.l.r.l.l pass_llllrrrrrrllrlrlrrrrlllrlrrrrrlrlll pass_llllrrrrrrllrlrlrrrrlllrlrrrrrlrllr

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrrrlrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.r.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x6e6e87839e1c7718f19ce39a39b035cd8e707363c366c6cc0e79c707935ab00e673ce30e9ad583c6e81bcc3a6d60e6e83c66cd351b334d61acd8d986d8d9a359b00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrrrlrlrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.r.l.r.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x6f1ba1b839e8787998d99b0d6c6cc39b473603c67368e6c371b06e8e6c3c6c359b1ac6cd3603a6b71b1ce079c70dc66cd8d980dcd34733361b36366874d68e6c1b2cd6359a6cd06cb358d669b30dad06b363668d9a6c359a6cd8359a6cd1b06e39a39b0d9a6c6b360d9a6c6cd86cd364366c6cd1b3346cb4d80
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrrrlrlrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.r.l.r.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1ba3771839e0d6f30e9b99839ba06e8dd60e7835b34e61b34e4d8733363661d8d9a359b01cf0e3b1b361b4d61ce39b03a6b47361b8e686b363668d9a6c07c6399ce39a3c6c0d78d8dc1cd8f0d66c6cd00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrrrlrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.r.l.r.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.r.l.r.l.r.l.r.l pass_llllrrrrrrllrlrlrrrrlllrlrrrrrlrlrlrll pass_llllrrrrrrllrlrlrrrrlllrlrrrrrlrlrlrlr

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrrrlrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.r.l.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1e339e7a1b81dc70f19cecd83b8f078cd6b40df1874dcb401be30e9b9ba1b8037c707c6396f30e9ad9b039bb006e8ddc606e3c3b1ae1b68da46ec3ce1ce36039e1dc3711bb83cc6cd81cb34dc59b2c0de707c6399ab681ba39d606cf0e364d5ad19c8d6ad1ad31acd8d90738d8d9366d1c7235b346cce1b3636435a72cd035bcc3a6d60e6e81e8dd60e7835b1b26b38e476366359a073c38ec6cd1acd8738e683a6b46cd86e39a1ab358d9a6c00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrrrlrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.r.l.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.r.l.r.l.r.l.r pass_llllrrrrrrllrlrlrrrrlllrlrrrrrlrlrlrl pass_llllrrrrrrllrlrlrrrrlllrlrrrrrlrlrlrr

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrrrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.r.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.r.l.r.l.r.l pass_llllrrrrrrllrlrlrrrrlllrlrrrrrlrlrll pass_llllrrrrrrllrlrlrrrrlllrlrrrrrlrlrlr

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrrrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x6f8c3a6f1bc86e039ba0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.r.l.r.l.r pass_llllrrrrrrllrlrlrrrrlllrlrrrrrlrlrl pass_llllrrrrrrllrlrlrrrrlllrlrrrrrlrlrr

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.r.l.r.l pass_llllrrrrrrllrlrlrrrrlllrlrrrrrlrll pass_llllrrrrrrllrlrlrrrrlllrlrrrrrlrlr
