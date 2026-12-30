module

public import PeakReview.Proofs.BoxHigh.Part173

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7609 leaves, numbered 1347924 through 1355532 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrllrrrrrlllrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1f4a956cdc8de1ed0e7842d5b8b3944e55cf0bad13b34514dd7341e6c7360f1e1b5073cd8e7303ce63c6c1f0f0d6a6cd8072b4d69b35169b5a2c1e3c2da935a6cd168f1f06d686b4d9b09ccda399b0e356b44387e0f8356cd4366c74ce686399b473361d46ab59a23e1e1b4d8d9a1ccd8d9b0d586cd8d9a356365983ca8dab459ca6b34d4b935610bb95a2ce513ab52d35356669ac2ea9351454a
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1da952
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrrllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1e783d0ead9a1cd8e6c23e3c1d69b360766c7633c6e20e71cde06e5680d5b52b943673459b529cd8e6c38dad136729b93716172139b1ce1d46ad9b289abd1ce2738ba42f2a47376d039bcd39b00d95ca73c2e4d5ad160f1b89ce2e475b439e13c78751ad3668870f34e6c1cf0e1e3c356b439a6cdc8479cc7c3b860f1e1ad367283c7c1b937163c6e278f0b6a41b3c6e239da1da7343c787036a07a95a1ad68b3a94d9b1b36c85b5272b4e71726d68b0b9085cab56d4ad167288
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrrllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x6cd3b866ed10bca93e68a94
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.l.l.r.r.r pass_llllrrrrrrllrrllrrrrrlllrrllrrrl pass_llllrrrrrrllrrllrrrrrlllrrllrrrr

theorem pass_llllrrrrrrllrrllrrrrrlllrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.l.l.r.r pass_llllrrrrrrllrrllrrrrrlllrrllrrl pass_llllrrrrrrllrrllrrrrrlllrrllrrr

theorem pass_llllrrrrrrllrrllrrrrrlllrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.l.l.r pass_llllrrrrrrllrrllrrrrrlllrrllrl pass_llllrrrrrrllrrllrrrrrlllrrllrr

theorem pass_llllrrrrrrllrrllrrrrrlllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.l.l pass_llllrrrrrrllrrllrrrrrlllrrlll pass_llllrrrrrrllrrllrrrrrlllrrllr

theorem pass_llllrrrrrrllrrllrrrrrlllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x752a
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.l pass_llllrrrrrrllrrllrrrrrlllrrll pass_llllrrrrrrllrrllrrrrrlllrrlr

theorem pass_llllrrrrrrllrrllrrrrrlllrrrlllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x6ab6a59a9b2d3585c9d4a2
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrrrllllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrrrllllllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x7d83ec0ecd36478e3561cd34d598763598d66c0f1e69a1e58e668763a3a6b06cb4d35359a359a6b03b1d61cd9874e39a1ad34d6686ccd635a359a6b0d65b20f87c1cd8d68d69b074e39a399b0d66c6c8738d8d9b0d9a6a359b1b26c0d5a6a6b4d85d49a9b34d4d364d9a0f1c6ac6cb346accd86ccd635a1ab4d6686ad358d66c386b4d8d9a38d5a46cd358d668d58d9a6a68d599ac1d50d69a6b3466ad4c6b46ccd4cd635a1d46b4d35a688
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrrrllllllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1b8ea39a6cdc84e69cda179523c7c1e8e784e785d48f3639b078f0d56cc1e3c38d96c906eb9b03ae6c1cf0ea0e79b1cd81e6c7360f1e1b2d40ea55b36366c2da936506eb439b30e75c873660d56b4d0e719ad926b4738cd96a635a10ea8f2a55e3c3a8d5b344d5b3617523c786b4d9a1b363668e1b36364d8d590b56d4b351355b2d34513aa55ad2d69a2d5a93514
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrrrllllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.l.l.l.r.r pass_llllrrrrrrllrrllrrrrrlllrrrllllllrrl pass_llllrrrrrrllrrllrrrrrlllrrrllllllrrr

theorem pass_llllrrrrrrllrrllrrrrrlllrrrllllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.l.l.l.r pass_llllrrrrrrllrrllrrrrrlllrrrllllllrl pass_llllrrrrrrllrrllrrrrrlllrrrllllllrr

theorem pass_llllrrrrrrllrrllrrrrrlllrrrllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.l.l.l pass_llllrrrrrrllrrllrrrrrlllrrrlllllll pass_llllrrrrrrllrrllrrrrrlllrrrllllllr

theorem pass_llllrrrrrrllrrllrrrrrlllrrrlllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x732cda539e1c6d689b4d9b0b90b6a4e55ab95a2ce945a3c786ad7286cd366e426cdb239e1db439e10da8d69b8b39447c3f03726e2c7a8dc4e65b20e678dc473b43ad1ccc1b50e75b41e69a3c71b0763ac3a6cc1cad3569ac1cf0b6a4d5963669a9b34381b568752b4e569ce2d36585c9b568b09cf0b936b458f1e1c6ad49b34d4b42da9395a6acd45c8e669b31acd1acd3586d46b35359a26b36364e356438d72b442
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrrrlllllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1cab95a6adad16728b36a5172795a28
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrrrlllllrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.l.l.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x7c3e0ed1ce278f0e36b44769b343c7870f1c6ac6cd3520dda1da7360f1e1c1cf34e683cd8e478e35606ad356a59ca0e79b1cd81e6c7343c786cb078f34d0eb1b341ad3668b9359635666a6b41e3c36a35a6cd13669a99ab2399b1ab31acd0da83ec1f41d9639a68d666b0e9ac6b341e3ac3b1b30ec747360d5969ad1ad360763a39ac39c7343669ac6b343666c6b46b4d86cd35036a56a6ad359b0b935960
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrrrlllllrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.l.l.r.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x79e0f50eb4d9a1cd8e6c23e3c1d69b360766c6cd0e6c7361b0356d62ce50d9cd166d4a73639b0e36b44d9a6a5c84e6c7361b51ad36689b36364e364736398d8d598d99a1d472b4d59a88f8e1d961b563966876368d9ac1ab2d358d9a6c1cd34d3564d668d669ac36b41accd8d68d69b0d69a8d66c6c9c0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrrrlllllrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.l.l.r.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x73ec3b8769cd03e781f1e0f3636403f3c0f8f079b1b340fc707c63ab01f0fb03cd8e6c1e3c36a1e3c356a3669a987669a8f1a6c3669a6cc03c7f1c1e63ab07b0e9c07d876387a39c0fb07c1d366359a39a6b00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrrrlllllrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.l.l.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.l.l.r.r.r.l.l.r pass_llllrrrrrrllrrllrrrrrlllrrrlllllrrrllrl pass_llllrrrrrrllrrllrrrrrlllrrrlllllrrrllrr

theorem pass_llllrrrrrrllrrllrrrrrlllrrrlllllrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.l.l.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.l.l.r.r.r.l.l pass_llllrrrrrrllrrllrrrrrlllrrrlllllrrrlll pass_llllrrrrrrllrrllrrrrrlllrrrlllllrrrllr

theorem pass_llllrrrrrrllrrllrrrrrlllrrrlllllrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.l.l.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1bcd8e76303e3c63d8770eda01e3e0d9b29e37139e172039f70770f07cf03e3875a6a01f9e07c783b34d41f30ec740f87d81d6b439e13c71c6ac8eac6d346b335803669b361726ada5728b1dc33c6da23cf078756a39a72436a395a6b68b365139a7361726acb1cd34d35356866d620
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrrrlllllrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.l.l.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1f0f83cd8e78d078fb0356b41f703f8f00d9ca6b69369cd1683c66e91e70ced46d39b08707d879c3707cdb03b639a1b356a03f3c07f1c06b4db458e71ada2734e4b903f8f01f981cdad0da736139b1cd1c6ad48d9ab1cd34c6b33507c783b5a0ecd351cd8e68e0f8c7561b63598395a6cb3500
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrrrlllllrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.l.l.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.l.l.r.r.r.l.r pass_llllrrrrrrllrrllrrrrrlllrrrlllllrrrlrl pass_llllrrrrrrllrrllrrrrrlllrrrlllllrrrlrr

theorem pass_llllrrrrrrllrrllrrrrrlllrrrlllllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.l.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.l.l.r.r.r.l pass_llllrrrrrrllrrllrrrrrlllrrrlllllrrrll pass_llllrrrrrrllrrllrrrrrlllrrrlllllrrrlr

theorem pass_llllrrrrrrllrrllrrrrrlllrrrlllllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1e3c3c6e273c2ea4769cd0f1e18f1f81b5a1ad366c20dda1da7343711bb4e6c0f3639cc1e3c36b406adac59ca0de69cd81d9cd83787506f8e63c78f00f8e7a0f61d8f3639b401e3e0f1b89cf0b91d73439e13c786d46b4d9a201d9a2ad9b91dc33c6d8871b95a272ad9cd85c9ab66a2c2e41bc3a8da7344e69b372179523c786ce53726e2c1b37236768e710e1bc3ada1cf08dda7341e6c7360f1e1b50356d4ad43716729e3c2da935a6cd17210ea0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrrrlllllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.l.l.r.r.r pass_llllrrrrrrllrrllrrrrrlllrrrlllllrrrl pass_llllrrrrrrllrrllrrrrrlllrrrlllllrrrr

theorem pass_llllrrrrrrllrrllrrrrrlllrrrlllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.l.l.r.r pass_llllrrrrrrllrrllrrrrrlllrrrlllllrrl pass_llllrrrrrrllrrllrrrrrlllrrrlllllrrr

theorem pass_llllrrrrrrllrrllrrrrrlllrrrlllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.l.l.r pass_llllrrrrrrllrrllrrrrrlllrrrlllllrl pass_llllrrrrrrllrrllrrrrrlllrrrlllllrr

theorem pass_llllrrrrrrllrrllrrrrrlllrrrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.l.l pass_llllrrrrrrllrrllrrrrrlllrrrllllll pass_llllrrrrrrllrrllrrrrrlllrrrlllllr

theorem pass_llllrrrrrrllrrllrrrrrlllrrrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x6e2e4d4f1e1dc9a86cd366dc426cd39b642eca90be568a93d54a94
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.l pass_llllrrrrrrllrrllrrrrrlllrrrlllll pass_llllrrrrrrllrrllrrrrrlllrrrllllr

theorem pass_llllrrrrrrllrrllrrrrrlllrrrlllrllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.r.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x73c39b1ad1cd360f1cd1cd86b3636683c6d1b361b34d46b36364d83c786cd351b363668d586cd3534d660d9a6a66acc6b46b34d60d9a6b1acd1ab1b34d4d1ab33586cb3358d9a1acd359a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrrrlllrlllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.r.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x1bf60de03bd0e6e06e3a6c6cd1cd8d680de6e1cd81e6c7360f1e1b4d8d9a037987636686e8e6b06b3353668d669ac1cd8d663666c3666c6b43569b341b3358d9a3669ac359a6a35a6c6cd1ab06e39a399b0d66c6c8d69b1b346ac359a6a69ab3036798ec369ac3a6c6cd07b0ec743d1ce0d666b1b346cd3581e8e9c3c734359a6b1acd839b1ad1ad361b34d41cf0e69ac6cd83c7347361acd350e6c6cd86cb1acd35341ab4d6359b0e36a4d965a365a9a6a6b340
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrrrlllrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.r.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.r.l.l.l.l.l pass_llllrrrrrrllrrllrrrrrlllrrrlllrllllll pass_llllrrrrrrllrrllrrrrrlllrrrlllrlllllr
