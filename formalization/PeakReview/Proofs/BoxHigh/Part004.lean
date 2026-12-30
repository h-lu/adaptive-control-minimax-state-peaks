module

public import PeakReview.Proofs.BoxHigh.Part003

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7619 leaves, numbered 31020 through 38638 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrllrrrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1ef81b3e1ce6c1ee0ec6cd806e3c69ce30f87347b0e686cd2d6907e1c3673b0da6b0e71b0399cd8cd1e38cd65a80ff381b9d01f1cd878e703e871d8d9ab0d99a3a6c6c07b8c3cc6ce66078f1b9b03c7636b039cdc1cf0e5b21b4cd6986ce6c730db1c9b2d0e599b303e3c1ce39b1b36078e396c8e69a9ad06f1a399b2c3669ad0736366c356a365b2635a36666ac6acc6b40d9b4c6a6b358d46aa6cd2d64c3d1cd86c6cd35a366359a1b4d6358d98d9a69a86cd34cd5980
  decide +kernel

theorem pass_llllrrrrrrllrlrllrrrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1fb07dc03e3b9dc0f1cf3c00f8f1b9e03e1d8e6d8e6c01f70373e380f3c1b8e6e1ce701cf0e6c6e39a0e6e1b361cd36359b01bc783c786e36366c0f1e1b363661b36364d9a6a00ec7c78de3c078ec6d601f61d8d9cb07b0e9b03c73b078f06db1a39a6ccc359a6b435a6b1ac00
  decide +kernel

theorem pass_llllrrrrrrllrlrllrrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.r.r.r pass_llllrrrrrrllrlrllrrrrrrrl pass_llllrrrrrrllrlrllrrrrrrrr

theorem pass_llllrrrrrrllrlrllrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.r.r pass_llllrrrrrrllrlrllrrrrrrl pass_llllrrrrrrllrlrllrrrrrrr

theorem pass_llllrrrrrrllrlrllrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.r pass_llllrrrrrrllrlrllrrrrrl pass_llllrrrrrrllrlrllrrrrrr

theorem pass_llllrrrrrrllrlrllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r pass_llllrrrrrrllrlrllrrrrl pass_llllrrrrrrllrlrllrrrrr

theorem pass_llllrrrrrrllrlrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r pass_llllrrrrrrllrlrllrrrl pass_llllrrrrrrllrlrllrrrr

theorem pass_llllrrrrrrllrlrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r pass_llllrrrrrrllrlrllrrl pass_llllrrrrrrllrlrllrrr

theorem pass_llllrrrrrrllrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r pass_llllrrrrrrllrlrllrl pass_llllrrrrrrllrlrllrr

theorem pass_llllrrrrrrllrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l pass_llllrrrrrrllrlrlll pass_llllrrrrrrllrlrllr

theorem pass_llllrrrrrrllrlrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1ad39668ce4da96356b45a6cb1b2cd356ad169b2c38d9356ad1686c6d49ad3659a2e438d5a93956d4b3945a36966a6cd9a33936a5871b49ab568b46cd364d8d9359a3666c6cd0d5ab4359acd18d669b31b1b21ad61ab95a26cb35365a6b0e3646cd363668d963666a68d566b0d59a6c359a6a3659a9b270d659a6a1ab5686ad3659a89ab2d358d64e3646ab353635354d6598d5a1ab5472b4d59a26aad2a8
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x79d0e367336346ccd961b34d61b4d63583b1ae586d358738d86cb3535a358d660e71b1a6b34c6b34cd5835cb1acd1acd0d966a6ad1ac6b31ad34c6b34d34d51aad3586b348d9a6b1ac6b31acd34d46cd34d4d586acd3586b34d86accd4d6350
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1cd8dc6c8e6d86d8d983569b2cd4359a6cb35870d969cb1b34d4d9a1b51ad623b1cd61cd35874d636686b334d63669b06ccd358d9a6c356b41b34d8d9a35a6a3669a9c0e59a6b58b3960d966a6ad68cd36586c35a6cd1c726cb1ab34d4d9a1ab5a1ab5a30d9b1ac6cd86b34d91acd364d586acd3586acd358d61ab335358d661ab34d4d9a359a356a1acd3354d56839669ab52cd60da59a9ab5334d586c359a6a71b26ad1ad346ad46ad48d9669ac6b1ac9acb1acd3351acd0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x7d0e35ce31b336586b4d61d36360ec6b961b4d61ce386cb34d58d63590e71c66b2c6b33350
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrlrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1f4736878e0f866d8d9b0d69ac39b1b03673636391ce3359983b1ad61b4d60d9b34d1ccd3586b34d61ad358d86acd358d9a359a1acd358d63598d669a86b33354d5686cb34d63583a6d86cd878e1b34d6358d661acd8d6364d669a86cb354d5a1b34d63586b34d4d8d9359a3669a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrlrlrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x6cde0d9a6b358369b361b0e66b1cd3661ab586b58c3c786e1b34d63669b0734d639a6c356b41ccd8e68d9a6a3669a9b03659a9ab5a334d960d966b1ab5a334d961b50d69b31c726cb1ab34d63661ab5686ad5a30d9b34d1cd34d586b34d61ad358d61ab34d4d9a359a1ab34d4d9a359a359a86b34cd5355a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrlrlrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x7e7079c366d8e6c07cc3b1ae71b00fb07d81b366e0dc6c39b86b586b630d9cd8e706ce356b41ccd99a8d669b00fb07c1b399b1ce0dc71ad3660e66cb472cd83731b3586b4d6076366cd0d6b1b360e9b61b4d8369c9c726cb1acd358d603ec39b60f1e07c336cc6cd586b4d61d363606ce9b1b1a3c719accc0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrlrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.l.r.r.r.l pass_llllrrrrrrllrlrlrlrlrlrrrll pass_llllrrrrrrllrlrlrlrlrlrrrlr

theorem pass_llllrrrrrrllrlrlrlrlrlrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.l.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1f438ef0e1cce6c6b1b3606cd9a68d99ab074d6b0da6b03b1dc61d8d9ac1ce8e7078d8dc359a6c8d669b26ac35669ac3669ac6b039d1ce1b1ad358d63646b4d6358d9359a60
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrlrlrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.l.r.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1e3e39c3c7303e398dc1cce66c6cd03b1dc61d8d9ac0f1cd878e686cd3668d9a6c1b34d9a3669b0d69b341b34d8d9a3669a8d9a6a6c1cd8d8d9a6a3669a9ab0d59a6b03e1c734d639a6c1cd358e66c35a6cd06cd8e63666a36669b06cd9a68e669ab0d669ac1ad3668e393658d59a6b1b340
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrlrlrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.l.r.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1f83ec0f8f81b8dc76351cdb0db1b301b37878dc1cdb0da6b03c7361f0e6c1b34d63669a9b3407e1f039f0736c369ac3a6c6cd039c7363668e69b078e68e6c3669b1b3403c7c731e39b01f1ce1e39c0f87c1cd358d9a6cd01d8fb0e6c3c7303e398dc1b33669b1b34078e68f61d8e60d669b2cd60d669cb3586c3669ac6d34d9a1ad61ad630e761d358738e686ccd358d9a6c1b334d63669b0d5ad06cd363668d9a6a3669a9b00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrlrlrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.l.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.l.r.r.r.r.l.r pass_llllrrrrrrllrlrlrlrlrlrrrrlrl pass_llllrrrrrrllrlrlrlrlrlrrrrlrr

theorem pass_llllrrrrrrllrlrlrlrlrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.l.r.r.r.r.l pass_llllrrrrrrllrlrlrlrlrlrrrrll pass_llllrrrrrrllrlrlrlrlrlrrrrlr

theorem pass_llllrrrrrrllrlrlrlrlrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1fe61d8d738e07a39b600fe38c0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrlrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.l.r.r.r.r pass_llllrrrrrrllrlrlrlrlrlrrrrl pass_llllrrrrrrllrlrlrlrlrlrrrrr

theorem pass_llllrrrrrrllrlrlrlrlrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.l.r.r.r pass_llllrrrrrrllrlrlrlrlrlrrrl pass_llllrrrrrrllrlrlrlrlrlrrrr

theorem pass_llllrrrrrrllrlrlrlrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.l.r.r pass_llllrrrrrrllrlrlrlrlrlrrl pass_llllrrrrrrllrlrlrlrlrlrrr

theorem pass_llllrrrrrrllrlrlrlrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.l.r pass_llllrrrrrrllrlrlrlrlrlrl pass_llllrrrrrrllrlrlrlrlrlrr

theorem pass_llllrrrrrrllrlrlrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.l pass_llllrrrrrrllrlrlrlrlrll pass_llllrrrrrrllrlrlrlrlrlr

theorem pass_llllrrrrrrllrlrlrlrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x798f3a398d0eb1b35839d1cc3a6b4734731acd34d46b34d353561aad3586b34d83c666cd3634734d8d36586b34d61b358d86cb34d6358d90d69ac6b1b26b2c6b2cd0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrlrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1ccd8d9a3669a8d9a6a6ac35669ac35669ac6b0d59a6b1b346b3435669ac6cd1acd1ab4d4359a66a9aad0d9669ac6b0d5a6a6726ac6b30
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrlrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x7c3b1b9b1cc0f61d368371b8e68dc6c1cd8f1b0d9a6c6b341cd8e68d669a8d9a6a6ac1ccd9a68e69a6ac3569ac0dcd8e6c1e370e69b1b341e363669a8d9a6a6ac1b998e66ac35a6b0734d8d9a3669a8d9a6a6ac35669ac35669ac6b037331ccd586b4d61cd361ab34d6358d91ab34d6358d9359a60f1c66cd36351cd3634d961acd3583669b1acd1b34d46cd353561ab34d61ab34d63586acd35358d646acd353668d66359a86b34cd5355a1b2cd358d60
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrlrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.r.l.r.l pass_llllrrrrrrllrlrlrlrlrrlrll pass_llllrrrrrrllrlrlrlrlrrlrlr

theorem pass_llllrrrrrrllrlrlrlrlrrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1b6364dc5a39ada1b631cd8d8d90d5ab4359acd18e59a6b334d61b1b48d9cd34734d361acd3586cd358d9a1b2cd4d9a6c1b2cd63669b0da1b34d8d9a356a359a9835a6cb3439669b52cd470d5ad19a6cb1ab34d4d61b51b523669ac6b346cd351acd353561ab34d61aad358d61ab2d358d646accd358d64d86b2cd4d560
  decide +kernel
