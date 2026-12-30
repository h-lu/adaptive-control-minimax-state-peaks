module

public import PeakReview.Proofs.BoxHigh.Part217

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7367 leaves, numbered 1688133 through 1695499 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrrlrlllrllrlllrr : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.l.r.l.l.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1f3e0771bc6079e1b63661d8db0d9cda1b8d80dcc6ec781b36366672c07ec1f603cf0db8730ec7706ce6e0d9b00f9c367360d9b639c1ce35ac0ec6b71c1b66366b01ec3b1ada0f61d36c0dc6c726d3347335a3670d9a6a00f61e70d9b36c07ce0ef837381ce39b1ccd9a01ce366cd0d6d1c39a6cd61b51b4c371bc781b358e669b2c1cd3672c36a1e39366636c6cc6b4d0d69acd0d66cd1b00
  decide +kernel

theorem pass_llllrrrrrrrlrlllrllrlllr : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.l.r.l.l.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.l.r.l.l.r.l.l.l.r pass_llllrrrrrrrlrlllrllrlllrl pass_llllrrrrrrrlrlllrllrlllrr

theorem pass_llllrrrrrrrlrlllrllrlll : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.l.r.l.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.l.r.l.l.r.l.l.l pass_llllrrrrrrrlrlllrllrllll pass_llllrrrrrrrlrlllrllrlllr

theorem pass_llllrrrrrrrlrlllrllrllr : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.l.r.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1fe63b8dc07b1e600fe74380
  decide +kernel

theorem pass_llllrrrrrrrlrlllrllrll : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.l.r.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.l.r.l.l.r.l.l pass_llllrrrrrrrlrlllrllrlll pass_llllrrrrrrrlrlllrllrllr

theorem pass_llllrrrrrrrlrlllrllrlrll : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.l.r.l.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x7fe1c0fb00fd83e07f0c6ce747346c1ae66366cb074db0e9b00
  decide +kernel

theorem pass_llllrrrrrrrlrlllrllrlrlr : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.l.r.l.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x7fec1f9c00ff983ec003fcf8e3c07d803fd83e007f73878f00fb8e01f60fa0f386cd9b41ce39b1ccd60d9b61b581de1c399cd8e66c0d9ccd8e6c1ce3635a6cc01f60f83e39c3707339a6cc734d81cce69b1b360e6c731b363660798d9b3639835ccd1acd603b1dc706dc70d9b3341d3b0ec6b60733639b0d69b360d69b346c3669a9ab1ace0d99b3346acd86cd35807ec1f40f871d8d9cd8d835b31b3583a6d86d8d603e19d8dac36c6b439b47341ce8e9b0f1c3669ac6cd86cd8d800
  decide +kernel

theorem pass_llllrrrrrrrlrlllrllrlrl : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.l.r.l.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.l.r.l.l.r.l.r.l pass_llllrrrrrrrlrlllrllrlrll pass_llllrrrrrrrlrlllrllrlrlr

theorem pass_llllrrrrrrrlrlllrllrlrr : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.l.r.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrrlrlllrllrlr : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.l.r.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.l.r.l.l.r.l.r pass_llllrrrrrrrlrlllrllrlrl pass_llllrrrrrrrlrlllrllrlrr

theorem pass_llllrrrrrrrlrlllrllrl : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.l.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.l.r.l.l.r.l pass_llllrrrrrrrlrlllrllrll pass_llllrrrrrrrlrlllrllrlr

theorem pass_llllrrrrrrrlrlllrllrr : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1ff0fb00fdc0fcf801f1d879c366d0770f360ee378c1ce369b3400fee07e7c007fd83e807f8700f9f03b98f1d8d03cf0ee1ce0ec770798d9b01bc373b0366b1ce3936580fd0f81e761d8d9c1cec3a6d01e761d368738e60f1ce1b1ad8d98d9a366c6c000
  decide +kernel

theorem pass_llllrrrrrrrlrlllrllr : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.l.r.l.l.r pass_llllrrrrrrrlrlllrllrl pass_llllrrrrrrrlrlllrllrr

theorem pass_llllrrrrrrrlrlllrll : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.l.r.l.l pass_llllrrrrrrrlrlllrlll pass_llllrrrrrrrlrlllrllr

theorem pass_llllrrrrrrrlrlllrlr : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrrlrlllrl : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.l.r.l pass_llllrrrrrrrlrlllrll pass_llllrrrrrrrlrlllrlr

theorem pass_llllrrrrrrrlrlllrr : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrrlrlllr : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.l.r pass_llllrrrrrrrlrlllrl pass_llllrrrrrrrlrlllrr

theorem pass_llllrrrrrrrlrlll : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.l pass_llllrrrrrrrlrllll pass_llllrrrrrrrlrlllr

theorem pass_llllrrrrrrrlrllrllllll : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x79ce39a0e6e706d66839b86d91ad9a383ce39b0f1cc1b8e3669b31b3606e38d669b34366c731b2d903ab169a9b34d6366c6c35ad34359b361d0d6c99a0d7361c72752c6cd8e6c35a6cd8366b1b0d99a6d1ac87a543699c96accd9899d523b8c6cd9a686cd6366c1d368d9b06cd8d9366c6a3669a6cb43599a35a6b46cc1cb3666359ac35a6b0d9b1b0d59c6c9a9b34d06b362d93355a98355ab52d2d66933aa48
  decide +kernel

theorem pass_llllrrrrrrrlrllrlllllrl : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1cf1c3a8dacd136968e6c6d1cdc366c1ad34d9a6c1b34d8e6731ad0d5ac86cb5933643b52a3956b33669b0ea3ac93513539b61b39873a39b06ccd8d63666b1ac1b38d63668d9b1ac35a5b3486b2d9335a4738cd99b1a8d9a69b2c3599a86cb59334b65a6691b36358d99b0d96c8d65b26353566ac6cc6a355aa1ad0
  decide +kernel

theorem pass_llllrrrrrrrlrllrlllllrrl : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x7cc7c7361e381f1c6c3666cd3366074ec3b1ad80f61d8d6cc1e39d07c3369b1b361ccd839c6c731b34d8d9a0d9b1a6cb46cb3435cb1b3586b4d603d87361e386ccd98b59b11b635a35a399b0d696b20
  decide +kernel

theorem pass_llllrrrrrrrlrllrlllllrrr : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x7b1e78e0770d9ad9079f03e39b0f873603b3c706cf1c365ad203dc1d8d9b39c07f0e0f386ce71b1cd80737835cd360d9cd35a1d0d731c6d48f1ce1b9c1b398d68db1b31b341e36366c39b1b360d9a6c6cd8d606d34e6c6c356c8d96b2603d87361ec39b06ccd98b666cc47363670d68d9ad1acd86b4355ad20
  decide +kernel

theorem pass_llllrrrrrrrlrllrlllllrr : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.l.r.r pass_llllrrrrrrrlrllrlllllrrl pass_llllrrrrrrrlrllrlllllrrr

theorem pass_llllrrrrrrrlrllrlllllr : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.l.r pass_llllrrrrrrrlrllrlllllrl pass_llllrrrrrrrlrllrlllllrr

theorem pass_llllrrrrrrrlrllrlllll : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.l pass_llllrrrrrrrlrllrllllll pass_llllrrrrrrrlrllrlllllr

theorem pass_llllrrrrrrrlrllrllllrllll : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1b38d3598d69b1b3435a6b360d69b346c359ac6b361ad686b5a2366c6c6cd1b33636686cd8d935a86cccd96359b03a55ad3538e4d43659ca6d38d3598750
  decide +kernel

theorem pass_llllrrrrrrrlrllrllllrlllr : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1cdcec0d9cb1e393666836c7361b35a0ec69b36391b98d9c366c6ce06b363659cb06b4e59ac36c0dcec1e39d06cdb0d98e66c6c8d6cc6cd86cd8d6078cdc68ec6e1b4d8359a6cb3581b635b0d69b0e9b1b360d9b1a6cd1b363660d666b1b34d86b4d6680d69ad1b1b26b5a38e472cd636669ab0d6b436b18d69acd86d1b20dac71c9b3346b4d66c368d98d66b46c721ab59a0
  decide +kernel

theorem pass_llllrrrrrrrlrllrllllrlll : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.l pass_llllrrrrrrrlrllrllllrllll pass_llllrrrrrrrlrllrllllrlllr

theorem pass_llllrrrrrrrlrllrllllrllr : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1b3a36636d172371b4e6c1cd8d8736399cb0d5ad0d6b47035b4b4e50d65b2ce586355ace59ac3a8e936ac5a17548
  decide +kernel

theorem pass_llllrrrrrrrlrllrllllrll : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l pass_llllrrrrrrrlrllrllllrlll pass_llllrrrrrrrlrllrllllrllr

theorem pass_llllrrrrrrrlrllrllllrlrl : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x7dc1fc1f40e71b98e71b4d01f383f0e1b39c7361e39803ee07e6079b8366d0e6e1ad36686cda360ee639cd0738da6cd06e370d66b1acd83669b361ad6803d8ee381e9d81f0e3b1b61b635a1cda366c0f1cd878e61cb358d9a6cc0e71cd878d86cd8d98d99b06cd36366c359b1b36036738e639b06e38d99b1b306ccd998d59ab01f1e0d9b4e6c0d9b3636686d8d35a6a0f31ae6986b58d68366c6cd86cd686d6386b4d9a36b0d986cd8d3669a8d666c359b1ad00
  decide +kernel

theorem pass_llllrrrrrrrlrllrllllrlrr : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x7c7636e07b0f386ce6d8039f607633671c8ee1ce1b8da36603dc3b701f387731e39c01b8db4371d0db61d1d48e7c1cdc68ec71b363641b8de30d69b36078f0db1b30e6d1b4d8396729b3634d9a0d66b1b33661ad6807636c366da1b383ce1b36c1ce369b360d9b46d03969a9b35a36364d6b471c80
  decide +kernel

theorem pass_llllrrrrrrrlrllrllllrlr : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.r.l.r pass_llllrrrrrrrlrllrllllrlrl pass_llllrrrrrrrlrllrllllrlrr

theorem pass_llllrrrrrrrlrllrllllrl : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.r.l pass_llllrrrrrrrlrllrllllrll pass_llllrrrrrrrlrllrllllrlr

theorem pass_llllrrrrrrrlrllrllllrrlllll : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x6b4d9a36b0d98d599c8d59ac6cd86cd358356cccd43669ab35863596cd345d523669ac6cd86cd8d61b34d98d99b06cd36366c35a6cc1acd353568d9660
  decide +kernel

theorem pass_llllrrrrrrrlrllrllllrrllllr : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x7b0ec6ce6683d87636c0dc71b336366c1b3639a35a6cc1b34d8d9a6a3566b0733669a8d66b0d66c6cd036736361ccd86cd6366c1b6366c3669b06b3536364d9c72366c6b1acd80d9ac6cd86cd8d61b4d6366c1acd8d98d9a35a6c6cd06cd358d9b0d9b1ac3669a9b34d80f1cd878f06cd8d9a359b0d9b1b306d36366c39b1b0d66c6cd1b33606cd8d8d98d9a6c6c8d66c6a6cd340
  decide +kernel

theorem pass_llllrrrrrrrlrllrllllrrllll : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.l.l.l pass_llllrrrrrrrlrllrllllrrlllll pass_llllrrrrrrrlrllrllllrrllllr

theorem pass_llllrrrrrrrlrllrllllrrlllrll : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x7c635b34d0d9ccc6b360ec6b61ad8d68366c7346cd351b334d586acd8d9a1acd8d9a359b03666ac6b361b34d61b34d6366c1acd8d9a359b0d66c6cc0d9b1ad1acd86cd8d86b3635366686cd8d98d9a35a5b20
  decide +kernel

theorem pass_llllrrrrrrrlrllrllllrrlllrlrl : high.l.l.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1b2d9a368d5b270e66c3669a6cb46acd86ccd83669a7336350da66c6b1b38d635a1ab590
  decide +kernel
