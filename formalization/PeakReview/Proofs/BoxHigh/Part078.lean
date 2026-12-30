module

public import PeakReview.Proofs.BoxHigh.Part077

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7864 leaves, numbered 603809 through 611672 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrrllrlrrrlrrrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.l.r.l.r.r.r.l.r.r.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x733cc6b561b636686e8e6c0e9b61d35878e6c1acd8d9a359b0d66c6cd03d1cd87386b363668e69b06cd8d6366c3666c6cd80
  decide +kernel

theorem pass_llllrrrrrrllrlrrllrlrrrlrrrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.l.r.l.r.r.r.l.r.r.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1e9dc703ec0f8676368d9b0e6c7341ce39b0f1b0d66b1b336078d8e6c3669b1b360d66c6cd1b3636606e6c738371e1b3636683c66cd351b334d603b8f073366c6cd81b366c73439a69acd0798d9cd3435ac6cd81acd8d9b0d6b435ad1c3669a9b1b30d9a6a6ccd1ab361b3635a03b8e1b3669a1b356359b074db0ec6b06cd8d98d99a8d59ac359b1b34359b1b346b3607334d6366c3669ac3669ac6cd8366c6a6cd1acd8d980
  decide +kernel

theorem pass_llllrrrrrrllrlrrllrlrrrlrrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.l.r.l.r.r.r.l.r.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.l.r.l.r.r.r.l.r.r.r.l.r.r.r pass_llllrrrrrrllrlrrllrlrrrlrrrlrrrl pass_llllrrrrrrllrlrrllrlrrrlrrrlrrrr

theorem pass_llllrrrrrrllrlrrllrlrrrlrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.l.r.l.r.r.r.l.r.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.l.r.l.r.r.r.l.r.r.r.l.r.r pass_llllrrrrrrllrlrrllrlrrrlrrrlrrl pass_llllrrrrrrllrlrrllrlrrrlrrrlrrr

theorem pass_llllrrrrrrllrlrrllrlrrrlrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.l.r.l.r.r.r.l.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.l.r.l.r.r.r.l.r.r.r.l.r pass_llllrrrrrrllrlrrllrlrrrlrrrlrl pass_llllrrrrrrllrlrrllrlrrrlrrrlrr

theorem pass_llllrrrrrrllrlrrllrlrrrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.l.r.l.r.r.r.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.l.r.l.r.r.r.l.r.r.r.l pass_llllrrrrrrllrlrrllrlrrrlrrrll pass_llllrrrrrrllrlrrllrlrrrlrrrlr

theorem pass_llllrrrrrrllrlrrllrlrrrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.l.r.l.r.r.r.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1ab59ac38e93a96369a6cd1b363586b4d66c1ad366c3686b36366c36c8d5a9c0dd2cd0d5b2ce5870d5b4ce4d61c752366c6cd86cd8d9a1b34d6359a1b334d58d9b06ccd356359b0d9a6b06b4d4d8d936668d9b1ac6b3606acd8e4d99a3669b1b360d69acd606cd358d9a366c6cc359a6cd360d99ac6b361d60356ad59ac3393a943a59a6b4d66c38d9356b46721d0
  decide +kernel

theorem pass_llllrrrrrrllrlrrllrlrrrlrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.l.r.l.r.r.r.l.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1ad3668d8d935ad19c8d9672c6e38e4da6686b35a1ad68e1acd3659ac36b0da60d5cb350
  decide +kernel

theorem pass_llllrrrrrrllrlrrllrlrrrlrrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.l.r.l.r.r.r.l.r.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x6ae59ac3393a9636b19a6cb1ad3966b0da364d66b46c721ad36686b35a3872ce58dad1c69b330eb436b460
  decide +kernel

theorem pass_llllrrrrrrllrlrrllrlrrrlrrrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.l.r.l.r.r.r.l.r.r.r.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x7e1b6361ce8e6c0dcc6f06cd8d99ac0f1ce1b86cd3663669b0734d6366c35a6cd80f8e639c1b8e399b1b36078e366c6cd0d9b1cc6ccd40e59ac6b34d9a1acd686b5a386b34d66c36b0da61b36358d66c359b1b360d9a6cd1b50d9a6a6b346acd80e69b361b586d31ad3668d8d91b3639a35a6cc35a6a6c3566b1b36072cd636999b2c0
  decide +kernel

theorem pass_llllrrrrrrllrlrrllrlrrrlrrrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.l.r.l.r.r.r.l.r.r.r.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x7ce1f1b980f98f8e6c3c7300dc6d39b07370da1b6399b6390d69acd0d69b346c1cf83c66ce3476370d6c6a0db1ce9a1ad359a0e9b61b4d8738e6c1b2cd63669b306b358d9a6b0d9ad00ee1cd86e366d0db1c1e6e0dc6cda0f1c6cd8e66c1b4e6c36b01b2ce58d69b346c726b5a38e40
  decide +kernel

theorem pass_llllrrrrrrllrlrrllrlrrrlrrrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.l.r.l.r.r.r.l.r.r.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.l.r.l.r.r.r.l.r.r.r.r.r.r.r.l pass_llllrrrrrrllrlrrllrlrrrlrrrrrrrll pass_llllrrrrrrllrlrrllrlrrrlrrrrrrrlr

theorem pass_llllrrrrrrllrlrrllrlrrrlrrrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.l.r.l.r.r.r.l.r.r.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x79d83d8ee03c726e38d1cdb0dc70e6d86d1b20e731e38d9b1b21ad359b03ce1b361cdc35ad0d6d1c1dc6f1a0e71b35a0de31e39b072cd636669ac1b34d9ac36b01cb34d69b346c6c9ad68e3906cb39635b471c9b4cd0eb40
  decide +kernel

theorem pass_llllrrrrrrllrlrrllrlrrrlrrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.l.r.l.r.r.r.l.r.r.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.l.r.l.r.r.r.l.r.r.r.r.r.r.r pass_llllrrrrrrllrlrrllrlrrrlrrrrrrrl pass_llllrrrrrrllrlrrllrlrrrlrrrrrrrr

theorem pass_llllrrrrrrllrlrrllrlrrrlrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.l.r.l.r.r.r.l.r.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.l.r.l.r.r.r.l.r.r.r.r.r.r pass_llllrrrrrrllrlrrllrlrrrlrrrrrrl pass_llllrrrrrrllrlrrllrlrrrlrrrrrrr

theorem pass_llllrrrrrrllrlrrllrlrrrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.l.r.l.r.r.r.l.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.l.r.l.r.r.r.l.r.r.r.r.r pass_llllrrrrrrllrlrrllrlrrrlrrrrrl pass_llllrrrrrrllrlrrllrlrrrlrrrrrr

theorem pass_llllrrrrrrllrlrrllrlrrrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.l.r.l.r.r.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.l.r.l.r.r.r.l.r.r.r.r pass_llllrrrrrrllrlrrllrlrrrlrrrrl pass_llllrrrrrrllrlrrllrlrrrlrrrrr

theorem pass_llllrrrrrrllrlrrllrlrrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.l.r.l.r.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.l.r.l.r.r.r.l.r.r.r pass_llllrrrrrrllrlrrllrlrrrlrrrl pass_llllrrrrrrllrlrrllrlrrrlrrrr

theorem pass_llllrrrrrrllrlrrllrlrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.l.r.l.r.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.l.r.l.r.r.r.l.r.r pass_llllrrrrrrllrlrrllrlrrrlrrl pass_llllrrrrrrllrlrrllrlrrrlrrr

theorem pass_llllrrrrrrllrlrrllrlrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.l.r.l.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.l.r.l.r.r.r.l.r pass_llllrrrrrrllrlrrllrlrrrlrl pass_llllrrrrrrllrlrrllrlrrrlrr

theorem pass_llllrrrrrrllrlrrllrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.l.r.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.l.r.l.r.r.r.l pass_llllrrrrrrllrlrrllrlrrrll pass_llllrrrrrrllrlrrllrlrrrlr

theorem pass_llllrrrrrrllrlrrllrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.l.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x74ab5c9a9ce35b394366d87435e34e5a1c7521d46e96689ba9668b90cea93ca94
  decide +kernel

theorem pass_llllrrrrrrllrlrrllrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.l.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.l.r.l.r.r.r pass_llllrrrrrrllrlrrllrlrrrl pass_llllrrrrrrllrlrrllrlrrrr

theorem pass_llllrrrrrrllrlrrllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.l.r.l.r.r pass_llllrrrrrrllrlrrllrlrrl pass_llllrrrrrrllrlrrllrlrrr

theorem pass_llllrrrrrrllrlrrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.l.r.l.r pass_llllrrrrrrllrlrrllrlrl pass_llllrrrrrrllrlrrllrlrr

theorem pass_llllrrrrrrllrlrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.l.r.l pass_llllrrrrrrllrlrrllrll pass_llllrrrrrrllrlrrllrlr

theorem pass_llllrrrrrrllrlrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1d52a
  decide +kernel

theorem pass_llllrrrrrrllrlrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.l.r pass_llllrrrrrrllrlrrllrl pass_llllrrrrrrllrlrrllrr

theorem pass_llllrrrrrrllrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.l pass_llllrrrrrrllrlrrlll pass_llllrrrrrrllrlrrllr

theorem pass_llllrrrrrrllrlrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x7eca952a54
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1cec36730e761d3660d99c9ac6d335a634366d1b4e1b346e396c8e66cc6d0d686ad690d65aa668f61cd9873b4366b06ccd54b699a46ce5c8e678c635a39c6d2d91cd8ce698c6b4355aa1ad0d56b48e596ad933525d49a6b2d64cd2d65ac99a4cd56a924
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x754a
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x755cb34d9a6b0e3a4ea51692
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x6
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlllrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.l.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x6ad64cda4d4d666b4d1b1ab64c6b43aa355b2d344
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlllrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1b969a8b9394d5b266cc6b46ccd98da3566399a1ab5a686b34d99b1ac3a1ab5933a43a8dd668b4d44dad345a359b1b31acd86b3636686cd363669b06cd8d6359b0d65b341accd9a368d5a98734d8d9b0d9b1b30d9a6a6ac36669ac6cd06ad933935365a6c6cc6cd06b363668da8d5a70d99a3566c6cd1acd835ad3506cd363666c6b0d6c8d65ad3460f54a8
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlllrrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1e9668b34d5ac99b49ad1ad34e69a36356c98d9a1b5a686ab6669ac31ab64b90
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlllrrrlrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1ae5a399e1b50d99cc3a6b9686e3660e669b1b4cd8d60d96c99b531ad1cd336356636686b2d69a0
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlllrrrlrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1d37370f03e31ccdc6c78d80dd1bb8c0f1b86e1b36358e6c6d06e3663668e9b87360d699b34d06d34d9b0da8d96b261adc7347360dc6e1ce1b36358e66c0e71c6cb646cd3668da039e1c76399b4359cc3761cd6074d6ac3b1b30dd1cd835671b31b346b3636681b8e68e6e0d69a734d8366c6b1cd361ab641af1b86e0e6c78734d8d9b03c66cd8e686cd8e68d99a81ccd358d99b1ad0d5ac8d666b4d1b0da99b0d9b1ac6cd86b336686cd8d9a35686ad4cd980
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlllrrrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.r.l pass_llllrrrrrrllrlrrlrrlrlllrrrlrrrll pass_llllrrrrrrllrlrrlrrlrlllrrrlrrrlr

theorem pass_llllrrrrrrllrlrrlrrlrlllrrrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1b2d938da98d9a399c6d46cb64e1ccd8355ad3435a69b5336358750
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlllrrrlrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1ccda8d9731c399a372e1b8cd5b21acda60d56ccd3583a969a9b2d9a38d6c98d9a1d43599ad34746d923a6e6781d8d9c1ba39d81ad33698d68d6d1b2e4e1ccd81ce38d5b2365b346d0da66c35cd3707363c356c86ce36983669b1b53363581b36358e6c6d0d5ac8d666cd346d0355accd69a38ea4d60
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlllrrrlrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x78ce6e1cd86e8dc0dd61d35878dd81acce4d68d6d1acc6cd03c6c6e1acce69b06cd3639b1b4356b20dcf0e1b8ce9ada1b3986ec39b01adc6c7360dc6c73c1ad34e69b00d669acd8d61d4759a26d2d1e3663668e787360d666cd34399a6b1b3398d686b590d96c9c6d4c0
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlllrrrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.r.r.r pass_llllrrrrrrllrlrrlrrlrlllrrrlrrrrrl pass_llllrrrrrrllrlrrlrrlrlllrrrlrrrrrr

theorem pass_llllrrrrrrllrlrrlrrlrlllrrrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.r.r pass_llllrrrrrrllrlrrlrrlrlllrrrlrrrrl pass_llllrrrrrrllrlrrlrrlrlllrrrlrrrrr

theorem pass_llllrrrrrrllrlrrlrrlrlllrrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.r pass_llllrrrrrrllrlrrlrrlrlllrrrlrrrl pass_llllrrrrrrllrlrrlrrlrlllrrrlrrrr

theorem pass_llllrrrrrrllrlrrlrrlrlllrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r pass_llllrrrrrrllrlrrlrrlrlllrrrlrrl pass_llllrrrrrrllrlrrlrrlrlllrrrlrrr

theorem pass_llllrrrrrrllrlrrlrrlrlllrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.l.l.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.l.l.r.r.r.l.r pass_llllrrrrrrllrlrrlrrlrlllrrrlrl pass_llllrrrrrrllrlrrlrrlrlllrrrlrr

theorem pass_llllrrrrrrllrlrrlrrlrlllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.l.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.l.l.r.r.r.l pass_llllrrrrrrllrlrrlrrlrlllrrrll pass_llllrrrrrrllrlrrlrrlrlllrrrlr

theorem pass_llllrrrrrrllrlrrlrrlrlllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1cacdb345c9ca78d8e6e0d578e4d683726a76397436721d50da69b8d8751b5a6887951b6e4b9351727289ada5a6a2e438f2a4f4a94
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.l.l.r.r.r pass_llllrrrrrrllrlrrlrrlrlllrrrl pass_llllrrrrrrllrlrrlrrlrlllrrrr

theorem pass_llllrrrrrrllrlrrlrrlrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.l.l.r.r pass_llllrrrrrrllrlrrlrrlrlllrrl pass_llllrrrrrrllrlrrlrrlrlllrrr

theorem pass_llllrrrrrrllrlrrlrrlrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.l.l.r pass_llllrrrrrrllrlrrlrrlrlllrl pass_llllrrrrrrllrlrrlrrlrlllrr

theorem pass_llllrrrrrrllrlrrlrrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.l.l pass_llllrrrrrrllrlrrlrrlrllll pass_llllrrrrrrllrlrrlrrlrlllr

theorem pass_llllrrrrrrllrlrrlrrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x752a
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.l pass_llllrrrrrrllrlrrlrrlrlll pass_llllrrrrrrllrlrrlrrlrllr

theorem pass_llllrrrrrrllrlrrlrrlrlrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x754ab669733499aad524
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x739e1b60e7878736358d9b0371cd86cb6686cd3668d5a83673639a1b639a3669a8734d36663566c0e69b1ccd86ad91acb668d86ccd86cd8d98d96a36669ac3599cc0e69b1b361acd8d9a1b36366365a86cb53635986ccd356359b0d9a6b06ad4cd98d63671ac6b40d5a99cc6a6ccd6351aad51b34b66930
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x78e68f1b835a69b34d60d9b1ac6ce635a1b2d660d96cc6c6b530f8673635a371cd074d70e6c3747383669b1b363581b3639c356c8d65b4d1b035b26726b1acb5a68d8d5b26366835a69b34d86d46ad663873346ccd8d6359b1b343596b4d0d69a6cd361ad90d6a67306ad99a6a0d9a69b336351b51acb5a48
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.l.l.r pass_llllrrrrrrllrlrrlrrlrlrlllrl pass_llllrrrrrrllrlrrlrrlrlrlllrr

theorem pass_llllrrrrrrllrlrrlrrlrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.l.l pass_llllrrrrrrllrlrrlrrlrlrllll pass_llllrrrrrrllrlrrlrrlrlrlllr

theorem pass_llllrrrrrrllrlrrlrrlrlrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x6ad938da63668d9a7386d46ad9387334356b48d669b4cd8d61356a5a366cb91b339a3686d3361e39b0d99b4d0d9b1b361ab64356c99b306cd2d99a46ad9336635a3596cd1b1ab531ad0d56b21aad52d0
  decide +kernel
