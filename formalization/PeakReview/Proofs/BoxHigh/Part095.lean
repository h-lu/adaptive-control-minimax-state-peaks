module

public import PeakReview.Proofs.BoxHigh.Part094

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7997 leaves, numbered 736249 through 744245 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrlrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.r.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1b34de1e343a8dcb4d44dab4e51723d1baf01cde606b8e93b163b3c1e38db341e38db34357361c075b0d9e1d0d9c7476688f8e1ccd9a73607339a7360e6c73781adc9ca0356ad9b0e3a93a96075c39c750e67479a23c9ae69cf01b99e0e71c6ad980d5b39b0e3a93a960f345a6a73637835b4d43669cd8e68743669b361d1d6487503ea562cd0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrlrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.r.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1dc6e0dc786ad9b03c71ab66d06cd371cc3aa0f38733761d35c1cde7006bd1bc1cdd039bb81cf078f13963cc7337341ada35b1c00ecd169a9b8e723d1cf6035b2e93a50e59a6ec35b8635e19d4870d669e35c6366721d1ea59a20
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrlrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.r.r.r.r.l.l pass_llllrrrrrrllrlrrrrrllllllrrllrlrrrrlll pass_llllrrrrrrllrlrrrrrllllllrrllrlrrrrllr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrlrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x7a3a79b1b80e6f8e0399ab9a1cd39b0e1cd39c3a3b34479b1b8378786e4d4de878dc40dc786d34de1e3641b8e7237987635e680db8b93a500d73639e0736370d5e34d60738dc3573360da69bc3c721d41dc783c71be0ee1b8c37987635b368039c6ee0ec6ce0f473ccdc01bcc3a6b5b039be380d9c749d2c6e69b839c6e1d60dc786d9a1ab66c300758b34e69b91bce0f38733b01b717272874ace71c6c9ada2e43872b36761ae6c26b70ba90e3d4ac40
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.r.r.r.r.l pass_llllrrrrrrllrlrrrrrllllllrrllrlrrrrll pass_llllrrrrrrllrlrrrrrllllllrrllrlrrrrlr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x76358dd2376781dc399d036b8b9350e9578e3a8d5cd1357345c863956ce8dcd136c5c871e548
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.r.r.r.r pass_llllrrrrrrllrlrrrrrllllllrrllrlrrrrl pass_llllrrrrrrllrlrrrrrllllllrrllrlrrrrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.r.r.r pass_llllrrrrrrllrlrrrrrllllllrrllrlrrrl pass_llllrrrrrrllrlrrrrrllllllrrllrlrrrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.r.r pass_llllrrrrrrllrlrrrrrllllllrrllrlrrl pass_llllrrrrrrllrlrrrrrllllllrrllrlrrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.r pass_llllrrrrrrllrlrrrrrllllllrrllrlrl pass_llllrrrrrrllrlrrrrrllllllrrllrlrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l pass_llllrrrrrrllrlrrrrrllllllrrllrll pass_llllrrrrrrllrlrrrrrllllllrrllrlr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x78de60e70d736398736363666a1ccd58d59b074d6c369ac0dce387333561ad6366874db0e9ac1b334d8d9a3666c3669b1b340e9b61d3586e3706cd358d9b0d9b1ac1b34d8d9a3669ac3669b1acd80
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1e339b1b1b360e71cc7361accd9b039a6e1b51b2d9383738e1b8cd99a1ad58d66c0d5b266d31ad1b34d4d8d66399a0d66c6cd1ab51b335361b3361ab4d8d9a359b06b4d359b1ac0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrllllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.l.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1bcc3a6d839b83666ac6b361b34d61b4d6366c0e5ac6cd1b34d874d6366c1b334d9a3669ac0e9ac6cd8738d86cd8d6359b06cd358d66c366c6cd03719cd8e6366c1ce3639b0d66c6cd073639c3669b23669a9ab03669a9b346cd8d61ab59b06b4d66c386b2d9a38da91acd8d9b0d9a6a3669a9ab0d59b1b340
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrllllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.l.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x7c63c673ccc3c9ad83c6e80d78dc39c1cdc3c36c6b1acd873639a039e71c1d35b3639c03a6e6c6c1d6399ac1ba39d0736398d6a365a9c3666c366c6cd1acd81ce38d968d59b0d66c6b0d6c6cc6b360d99a6b46b3636606b36635a39b1b343596b4d0d9a6c6ccd86ad9073c3c39b1b3473360e6c6cd1b361b34d8d9b0366c7361b3636686cd8d98d9680
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.l.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.l.l.l.l.r.r pass_llllrrrrrrllrlrrrrrllllllrrllrrllllrrl pass_llllrrrrrrllrlrrrrrllllllrrllrrllllrrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.l.l.l.l.r pass_llllrrrrrrllrlrrrrrllllllrrllrrllllrl pass_llllrrrrrrllrlrrrrrllllllrrllrrllllrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.l.l.l.l pass_llllrrrrrrllrlrrrrrllllllrrllrrlllll pass_llllrrrrrrllrlrrrrrllllllrrllrrllllr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x6e787839c67935ba39d0e780dcf0f0738ce9b1b346e36037c61d373638035bcc3a6e6c780e6e81ba39dc60e7835b8d8e6c1b3639c359b1b341ce38d9a6a3669a9ab07c6399ab0d6c6cd00e9b9ba1e07c6399ce8e9b0f1b00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.l.l.l pass_llllrrrrrrllrlrrrrrllllllrrllrrllll pass_llllrrrrrrllrlrrrrrllllllrrllrrlllr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x78de60dc35e37c60e7073743c373c3c1ce38f31ad97306d8d661bb0e9b601adc734737037473873c1b34d8e6c6b4074dcdc3703b8c78ce71b1cd801e33a6e69e07636706e8e76039e71874d6cb9078de60738f0d5b2369a6cd86d43699cc35cd39c1cd8e365a86ce36601d35ba39e660e780dcf0e1b8ce9ad86d8d61b8e6c00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.l.l pass_llllrrrrrrllrlrrrrrllllllrrllrrlll pass_llllrrrrrrllrlrrrrrllllllrrllrrllr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1af46f8c1ce0e6e86e1b9ba1e0e7871f18e66b4372d1acd8375874d60399bac3a6b43c6e06e8e6c39b8366c6b1b361cd8d980e9af1b86e07718f19cd36366c00dc674de370dc0ee31e339a6c736037473ccc073cf0e0f26b66c7380f46f3039e1e1cd8d9a39a6c1cd8d6366c359b1b341b3639b0d9b1b30d9a6c9ab06b66c730e6c6c6cb43666b1acd00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrlrllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.l.r.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1ccd9b1cd839b1cd86b5a0e6c73c1acd366b06cd366c36837363c1ce38d9a6cd81ccd9b1cd0d9b1cd1ad35036b4669b4b1b34d9b0da36935a6a71c835ad19a6d2c6cd366c368da4d66a71c86ad6839a6c6cd86b4d9a1ad3668e1b34d4d63598734cd58d59b0d9a6b072cd636669ac1cb358d99a6b0dac0e9ae69a1d98d9b06e8e6c1b36398d5a35670d9a6b0d9b1b31acd81cd3356359c3669ac35a6b1b360e59ac6cd3581ad8d6359b0e6c6cc3669ac6ccd83669ac6b361ad36680
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrlrllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.l.r.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x72de61d35cd8dc073740f46ee381cf41ae6c7360e6c6e1ad6839b1e1b34d9b06cd366c3683b8c78cd9a6cd81ad9b1cc39b1b1ab4039e1e1dc63c6734d8d9b035cd8e61cd8d8d99a839e661d8d6c0798d6cd8e6c0dce387333560de61d35b0366c7361ad3661ad35386ccd363661b3358d66c3669b00ee31e339b9987635b07a3701af46e1ce0f1b86e1b4d6366c39b1b00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrlrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.l.r.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.l.r.l.l.r.l.l pass_llllrrrrrrllrlrrrrrllllllrrllrrlrllrlll pass_llllrrrrrrllrlrrrrrllllllrrllrrlrllrllr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrlrllrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.l.r.l.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x6e7a1e0e7871e635b3639a0dcd31cccd60dd874d680e5bb0e9ad0f1b81ba39d0e78366c6cd1acd873636680
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrlrllrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.l.r.l.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x78cddc781f18f19b8ec6a3746e01ba39e71c037c70798d78e639b807a37c6078e366c6ce68366c6ce61b5a0dc74d473706b34d66b06b34d9ac36835e3639c1cd8dc3669b3606e339a6c6cd8399b1b361ad36600f1be307386b746e1cf03c6e1b86cd3668e69b03719cd36366c1cd36366c3669b303cc6b66c7341b9a63999ab01b9e1e0e7871cd358d9b0399b3639b06cd8e68d9a6a0e9ae6c6c1d98e66c0e69b31cd361ad36686b4d9a386cd366358d661b36398d99a8d5a6c359b1b300
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrlrllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.l.r.l.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.l.r.l.l.r.l.r.l pass_llllrrrrrrllrlrrrrrllllllrrllrrlrllrlrll pass_llllrrrrrrllrlrrrrrllllllrrllrrlrllrlrlr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrlrllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.l.r.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x6f8c3a6e6e86e039ba0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrlrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.l.r.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.l.r.l.l.r.l.r pass_llllrrrrrrllrlrrrrrllllllrrllrrlrllrlrl pass_llllrrrrrrllrlrrrrrllllllrrllrrlrllrlrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrlrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.l.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.l.r.l.l.r.l pass_llllrrrrrrllrlrrrrrllllllrrllrrlrllrll pass_llllrrrrrrllrlrrrrrllllllrrllrrlrllrlr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrlrllrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.l.r.l.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1ccde61e635b4e681e8ddc7803761d36d360737c6073368da4da731c723b4d86ce386e38d6b435ad180f1be3073c1ae6c73839b1b86b5a0dc66cd366c1b34d9a3683e31cb669cc1b99a3999b01dc78371e1ad683c66cd39a1b34e68da0e9ae69a1d6359b035ad19a6d2c6cd34d8d9366680
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrlrllrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.l.r.l.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x6f43c3cc6ce1adb436c61ced83b3c1ce3680e9ae1db0dc61bb83ce1ccda072cd635c669b4b0376781f1c3c71ad36681bcc3b1ae6c738073370d8da4d69b3471c8f1c6b4e686b4e68e1cd8e6c35ad0d6b4606ce368da4d69cd1c72366d39a1b4e68e1cd8dc35ad0d6b460d69cb3580
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrlrllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.l.r.l.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.l.r.l.l.r.r.l.l pass_llllrrrrrrllrlrrrrrllllllrrllrrlrllrrlll pass_llllrrrrrrllrlrrrrrllllllrrllrrlrllrrllr
