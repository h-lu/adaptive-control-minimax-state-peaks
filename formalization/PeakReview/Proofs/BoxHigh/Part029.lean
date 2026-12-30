module

public import PeakReview.Proofs.BoxHigh.Part028

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7976 leaves, numbered 225734 through 233709 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1bcc3b86ce6ec1ce700e79e07c78371e39b0dc6c0371e1f18d733639a0dcd8e4738e3560e7961d8d9a073cd8f03e31ad960dd1cda0d9b1ce1b34d46cd35361ab34d986cd8d98d66c06e8e6d837874d8399b1b346b361b336366836b1acd1b3361b3636686b36358d66c078f0e747361cd8d9a0dc74d86e39a1acd8d63669b0371cd1ce361b34d8d9a1b34d8d66c3669a80
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.l.r pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrlrl pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrlrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.l pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrll pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x754ab59a9acd871b526ad4b90
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x79c70f19b34d435ab1acd83a6d874d60d9a6a6c6cd1acd86ccd8d9a0d9a69ac6acd1b3361b33636686ad358d66c0d669ac6cd1b34d61ad3636686cd363668d9a6a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x6b3635a39a6c3596c8d66c6cd1b0d5a99c8d9a726ac6acd1b3358355acd3583569726a6b34d68750
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1e37c60dc35b3639b073639c36a1ce38d5a36669b0766399b0d69b303ce3c1b8cd69b21ad99a3669a6c1d36b0ec6cc1ab52d3658d669a9b340e9b58763661ba39c1ab34d63668d66c6b06b34d6359b0d66c6b0d669acd80e5ce39b0f1b06e39c39b0d9a6b1acd81cd8f0d66c6cd0d9b1b346ccd40da9672c6ccd35871b526ad668b91b34d6359b0d69a8d69b270d969b1b20d69b31c726cb46b34d4d9a1b5a1ab5689acd6359b0d8da91acd8d6366c3669b2359b1b31b0d9a6a6c6cc1ab966a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.r pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrllrrl pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrllrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrllrl pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrllrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.r.l.l pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrlll pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrllr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x79a6c371c750d99b48e9ad9721d8d98355ab4cd350d5b345d49a9cd8d8d58d598d99a1c35a69b34d871d648dd874d873706b3358d68d9a6b06b4d63668e6c6b0d669b341cd358d9b0d5a8d65b3460dab64b9350ecb351669b34d8d66c3a8d5a93565c84d669b334d617548dc66cd8d9a1b363668d9686cd34d58d59a1b58d668d99ac1ab336635a359b1ac1b334d8d98d66c359b1ad0d56b3606ccd8d63669b0d5b2359a6cd1c0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1b3791cf34c1cdd80f1bcc1b706b66c73439b1b1b3350dc66ac6acd0ec6b61cd3580db873707635b0e66b0e9ac6b36074ec3a6b0e6c6cd83666b1b346cd3580
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1be30e9b99cc0f1bcc0e71e1b2da4734d8dc6c36a1ab933986b669cd0e6c6e1b2d43599b3035ce368f1b06e8e70e70d9a6c6cd360738f0d5b23699b347079c70f19b34d435b2d1ccd3606b2d64cda935a3669a9b1ab31b340
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.r.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1e4d6f8c3a79b1b039ba03cdd0f06e38ecc72d586d8d9873a39b00df1874de3639c039e6c781f18d6cd3981ba39d6073639c35ad0d69b346365b26723c66ac6cb4d86b34d606e33669b360d9b1b361b0d9b1cc6ac6acc372d1cccd86cd3583959b2cd606d68e59c36668ec6b1cd83566cd360d6669ad1b34d61d41cf43c3a6b1acd1cd8d83a6b1cd86e361b34d6359b0371cd1cd86b3636686b363668d9680
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.r.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x73c3c3cf43c1b8cf8c6b669cd81b968e6786d41bce383c9ad601ade1cd1e37037473873c1b3398d639b31ad01d378dc39e03cf0e1e339b1b1b3600
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.r.l.r.r.r.r pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrlrrrrl pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrlrrrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.r.l.r.r.r pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrlrrrl pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrlrrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.r.l.r.r pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrlrrl pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrlrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.r.l.r pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrlrl pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrlrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.r.l pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrll pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x6d68b3658d669b4d961c6c9ace59a2e4368dac4d5a6d4b3961723b1b26cce4763c3b1ac86ad686b4e59a31b4b356359a6b4368dac46e8e6c3c6c3566a6b4d83569ac734d86d439a6c6cd86b4d46b4d4e06b4d966a1cad36b459b2c386ad3668e393565a35669b26b3436b4356ad10
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1bb8c3a6dc6c7380f1bcc0e787874d63668e69b074d63668d9b0d669b341b8d8e6c359b1b2359b1b31ab06b66c73439b1cc6cb0d99ac6acd039738e68dc6c1b8e6c39b0d9a6c6b3607363c359b1b34366c6cd1ab079c70f19b3350d6ac6b341acd8d66c368da9356672365a6c6cc6b340
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1cf43c3b8f078ce99d8d91bb0ec6b01add61d8d687a37037473b073c1ccce4d963669b34074de8dc39c0f38e1e339a6c6cd803cc6bd1bc1cdd8079ba1b839e1c76364d66a3a71cd01bb8c3a6b66c73806f0ec6a3d1ce83569b2cd60d966a6d3561c35b1b26ccd1d358d9a1ab5a1ad359a30e6e1e1b34d68e69b0734d9a399b0d5ad06cd8e6c3669a8d9a6c9b00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.l.r.l pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrrlrll pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrrlrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x6ec3cc6b83d1d3ad80d96729ccce4db4583659b2c78da4d9c6721b50d6b686cd8c738dc368dac4799e0f19b50d6ac6ad381ad3659a872b4da966cb0e0e6f8c1cf06b68d6c4e6671b23ac6ce1ad3581d70e718d6c6c8e9b61d35835a6cb35074db0e9ac371ce0d969ac6cd3583666a6b46cd3586b5a03659a9acd5a2e4da960
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrrlrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x770e6635b46d88e9da1da6c36787035a6cb39439669b62cd961c369b871c9ab5a2d1e38d6b4359ad13669c9b1b21b5a1ab5688dd9e07c6396b506e8e7606cd8ce4da96399b1b26ccd0738e364d6699c8d6ac6b31b3350d6b41b563966c3669ac3a6b1b343966a6b4d83659ac6cd3586c0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrrlrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x771e0f1c74f0eb61ce30ddc1f1c399b40399bb3c0f8f07335a6cd0379874dcd8d806f30e9e69ce039be303c71b46d89ad39b0e391ad69cd0da73870e71c6c6ac80f31ade61d3b4d07374079ba1e0e7871d6399b0d69ac39c73600
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.l.r.r.l.r pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrrlrrlrl pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrrlrrlrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.l.r.r.l pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrrlrrll pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrrlrrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x7a379e86e039be380e66cda39d3073639b0d5ad0737839bb035672c73937160da6cb1d8d4d6721b5079bc1cdd80e7a1b86ce58f1c9ab40dc7876364d71b23b1e1d6c367181d3c3b46e23770798e67035a6d2ce5803cd8de06e3c35a6cd81e3c3c69b1b3b1b20d9e391bc3b1a86ad5a07c78399b368d9d8d40e66ec3cc6b83d1d3b407a3760e6f303659cb1e393596806b4d9a8ce4dad16369b1b3c721b51ad689cb34d969b4b0e3640
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.l.r.r pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrrlrrl pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrrlrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.l.r pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrrlrl pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrrlrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.l pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrrll pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1dc70f19d368e9ac371cc0d6e39c39b078dc370d9a6b1b36039e6c781f18d6cd340eb1b346b361ce39a1ab358d69b06b34d63669b0dac1b34d8d66c35a6a3669a9c1b3639c3669a8d9a6c9ab0d99a6c6cc0dd874d878d86ccd3668d9a6c1acd3668e69ac35a6cd0734d6366c3669a8d9a6c9b06e3366c6cc366c6cc6ac3669a6c6cd06ad68b4d9635669a9b340
  decide +kernel
