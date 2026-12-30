module

public import PeakReview.Proofs.BoxHigh.Part223

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7442 leaves, numbered 1734496 through 1741937 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrrlrrrrrrlrrlrrrrl : high.l.l.r.r.l.r.r.r.r.r.r.l.r.r.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x7e6d0bc6cd84e6c6b4d16cd63588d9ac6b16ccd26b2d41e6c6cd16cd8d989b334b5991acb53581f6366c1ec6cd80fb07d81d9b1b360ecd8d980d66696b26ad1acc3ec6cd83d8db01f43e0ecd3475981ab4d341fb07c0f871d9a3b303569a68f38733a706b30ecd8d61d9a68758ea1d3a361a9d98e8e98d9b0c0
  decide +kernel

theorem pass_llrrlrrrrrrlrrlrrrrrll : high.l.l.r.r.l.r.r.r.r.r.r.l.r.r.l.r.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1fb07d80fb07d81d9b1b360ecd8d9b00e5c9ab46cc5ab534d26b32d51ab5343f60fb01f60f83b363661d9b1ac06cccb593563583ce36366c1d9b1b360766c6cd83b363660766c6b0ecd343ac7506accd1d9b1b360ecd8d9a0ecd8d8766683b331d61d30d60
  decide +kernel

theorem pass_llrrlrrrrrrlrrlrrrrrlr : high.l.l.r.r.l.r.r.r.r.r.r.l.r.r.l.r.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x79cf61879b433c6d39684d9b472d3585b4d68d59883be18f3685e369ad08e6d1cb935685b4e5a35a689cb4d6358b5666903f87d83e83d8d9b0766c6cc03fb07d03e1c75b1a3b3401fcc703f380f5b1ac3b4d0eb1d43a746c1f31e1d31b3601d9b42ec6d35a1366d1acc5b4d8d6235a69a5b3326ab507f870e676381f31b3980fb07d81e71b1b360ecd8d9b00e6d1ad345b4d63589accd2d646b2d4d80
  decide +kernel

theorem pass_llrrlrrrrrrlrrlrrrrrl : high.l.l.r.r.l.r.r.r.r.r.r.l.r.r.l.r.r.r.r.r.l.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.r.l.r.r.l.r.r.r.r.r.l pass_llrrlrrrrrrlrrlrrrrrll pass_llrrlrrrrrrlrrlrrrrrlr

theorem pass_llrrlrrrrrrlrrlrrrrrr : high.l.l.r.r.l.r.r.r.r.r.r.l.r.r.l.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llrrlrrrrrrlrrlrrrrr : high.l.l.r.r.l.r.r.r.r.r.r.l.r.r.l.r.r.r.r.r.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.r.l.r.r.l.r.r.r.r.r pass_llrrlrrrrrrlrrlrrrrrl pass_llrrlrrrrrrlrrlrrrrrr

theorem pass_llrrlrrrrrrlrrlrrrr : high.l.l.r.r.l.r.r.r.r.r.r.l.r.r.l.r.r.r.r.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.r.l.r.r.l.r.r.r.r pass_llrrlrrrrrrlrrlrrrrl pass_llrrlrrrrrrlrrlrrrrr

theorem pass_llrrlrrrrrrlrrlrrr : high.l.l.r.r.l.r.r.r.r.r.r.l.r.r.l.r.r.r.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.r.l.r.r.l.r.r.r pass_llrrlrrrrrrlrrlrrrl pass_llrrlrrrrrrlrrlrrrr

theorem pass_llrrlrrrrrrlrrlrr : high.l.l.r.r.l.r.r.r.r.r.r.l.r.r.l.r.r.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.r.l.r.r.l.r.r pass_llrrlrrrrrrlrrlrrl pass_llrrlrrrrrrlrrlrrr

theorem pass_llrrlrrrrrrlrrlr : high.l.l.r.r.l.r.r.r.r.r.r.l.r.r.l.r.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.r.l.r.r.l.r pass_llrrlrrrrrrlrrlrl pass_llrrlrrrrrrlrrlrr

theorem pass_llrrlrrrrrrlrrl : high.l.l.r.r.l.r.r.r.r.r.r.l.r.r.l.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.r.l.r.r.l pass_llrrlrrrrrrlrrll pass_llrrlrrrrrrlrrlr

theorem pass_llrrlrrrrrrlrrrl : high.l.l.r.r.l.r.r.r.r.r.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x7f60f66c07b1b360ecd8d9b03b363672b41d9b1ad00fd83e6c0f6366c1e6c6cd80ecd8c766c4766c63b3480fb1ccec6cd85d8d9b083b363676362e640fb0bb3613b1b3616cd8d988d9b1b316cd349accb541ec6cd85d8d626cd34b5991accb54d580f635b0b9b1366696b32355aa6b07969aad46a87569a68eb301f336366b41d9b1b3607a697326ab51ab30eb34d076693aa3a9c03d33a6366c1d9b1b3607676366c2ec6cd847b0bd84d9b1b316cd8d620ecec6b6173623c5a6b34b5403554
  decide +kernel

theorem pass_llrrlrrrrrrlrrrrl : high.l.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1d8cba535a72b515aaa2
  decide +kernel

theorem pass_llrrlrrrrrrlrrrrrl : high.l.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x7cd8d9ac1d9b1ad07d85ec26cd8d9b0b66c6cd846cd8ad4d9a56a0fb0bd1366c6cd85b363523541d3360f66c63b348eb4d9b15ad289d6a90d9b03d9b1b3616cd8d9a26cd8d8b66691aab53543b363662d9a64d665aa30fd83e07c38ed8d1d9a06b2d4d8d87e1c399e638356660f9c17b09e638e98d9b0b9c6c6cd841eb2b5356274798d9ce0d4ec6cd8687b0bd84d9b1b3616cd8d9b080
  decide +kernel

theorem pass_llrrlrrrrrrlrrrrrrll : high.l.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1fcf8607b8f619d9b081ef861e6c33c6cd84e6c6cd85b36366883b8f61766c239b1b3616cd8d9a26cd8d62d99a407cd8678d9b09cd8d9b0b66c6cd846cd8d9b0b66c6cd1366c6c5b33483d8d9b0bb1b361366c6cd16cd8d62366c6b16ccd26b2d40ecd8d9a2d9b1ac4d99a5ac8d65a9a1d99a5ac9ab46b00
  decide +kernel

theorem pass_llrrlrrrrrrlrrrrrrlr : high.l.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1fce7c303e39f0c79b433c6cd84079cf87079b0bc6cd84e6c6cd85b36366c20f3e18f3619e366c30e6c6cd85b36366c26cd8d9b0b66c6cc40f9b0cf1b3618e6f11d2e64d56a16d3a5cc8e5a6b08d9ad1acd16cd636626accd2d6641e6c6cd85b36366c26cd68d662d9ac6b11b34d2d664d56a00
  decide +kernel

theorem pass_llrrlrrrrrrlrrrrrrl : high.l.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.r.r.l.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.r.r.l pass_llrrlrrrrrrlrrrrrrll pass_llrrlrrrrrrlrrrrrrlr

theorem pass_llrrlrrrrrrlrrrrrrr : high.l.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x7fc0f9be107b3cd85e366c200fec1ecd81ec6cec6cd85d8d9b083b36367635b0ba74400
  decide +kernel

theorem pass_llrrlrrrrrrlrrrrrr : high.l.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.r.r.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.r.r pass_llrrlrrrrrrlrrrrrrl pass_llrrlrrrrrrlrrrrrrr

theorem pass_llrrlrrrrrrlrrrrr : high.l.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.r.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.r pass_llrrlrrrrrrlrrrrrl pass_llrrlrrrrrrlrrrrrr

theorem pass_llrrlrrrrrrlrrrr : high.l.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r pass_llrrlrrrrrrlrrrrl pass_llrrlrrrrrrlrrrrr

theorem pass_llrrlrrrrrrlrrr : high.l.l.r.r.l.r.r.r.r.r.r.l.r.r.r.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.r.l.r.r.r pass_llrrlrrrrrrlrrrl pass_llrrlrrrrrrlrrrr

theorem pass_llrrlrrrrrrlrr : high.l.l.r.r.l.r.r.r.r.r.r.l.r.r.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.r.l.r.r pass_llrrlrrrrrrlrrl pass_llrrlrrrrrrlrrr

theorem pass_llrrlrrrrrrlr : high.l.l.r.r.l.r.r.r.r.r.r.l.r.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.r.l.r pass_llrrlrrrrrrlrl pass_llrrlrrrrrrlrr

theorem pass_llrrlrrrrrrl : high.l.l.r.r.l.r.r.r.r.r.r.l.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.r.l pass_llrrlrrrrrrll pass_llrrlrrrrrrlr

theorem pass_llrrlrrrrrrrl : high.l.l.r.r.l.r.r.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llrrlrrrrrrrrll : high.l.l.r.r.l.r.r.r.r.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1d9c696cd8d26ad513b3634b66c724d56a88e71ce1b361a9ce39c371b0e50ec6cd85d8d9b09b38d2d9b1a42ecd8d98b66c6c4d56a89d9a696ccd26ab511ce3c9d90e71b0d94e71d93b30738d86ca1d8d9b0bb1b361366c696cd8d484
  decide +kernel

theorem pass_llrrlrrrrrrrrlrl : high.l.l.r.r.l.r.r.r.r.r.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1d9ec2f611ad366c56cd8a0ecf617b08d69b362b5a503e4f23a9d4366c2e71d3a1b361366c6cd85b36366c2366c56cd8a6ccad9941d9b1b3616cd8d9b09b36366c2d9b1b3446cd2b54d56a0366c2
  decide +kernel

theorem pass_llrrlrrrrrrrrlrr : high.l.l.r.r.l.r.r.r.r.r.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x7b2747ce0d3e70687b0bd84d9b15b36283b3d85ec23d85e26cd8ad9b140fb1b0f6360eccc76660e9d46c2f6361ec6c1d998eccc1d3a3613a746c6cd85d3a36366c2366c56cd8a6ab541f6361ec6c1d998eb306cd85e70f30ecc758366c274e8d8d9b0ba71b1b3611b362b66c536656cca0366c2
  decide +kernel

theorem pass_llrrlrrrrrrrrlr : high.l.l.r.r.l.r.r.r.r.r.r.r.r.l.r.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.r.r.r.l.r pass_llrrlrrrrrrrrlrl pass_llrrlrrrrrrrrlrr

theorem pass_llrrlrrrrrrrrl : high.l.l.r.r.l.r.r.r.r.r.r.r.r.l.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.r.r.r.l pass_llrrlrrrrrrrrll pass_llrrlrrrrrrrrlr

theorem pass_llrrlrrrrrrrrrlll : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1e2e9365aa355a2e65aa6ac64d66c6a5b34c8c
  decide +kernel

theorem pass_llrrlrrrrrrrrrllrll : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1fc3e03a7476362ec6c4732e64d56a869d33a6c5cd88d69ab50c6cccb664d5a3662d65aa6c6cc46ad334b6669356a0fe1f01b39973235a6ad0b672d1acd84d56a6c6c5ab4d348d99a5b326ad40
  decide +kernel

theorem pass_llrrlrrrrrrrrrllrlrl : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1ecd8d9b0766c6cd81d9b1b360ecd8d981d9b1ac3b34d0eb1d41ab4d34766c6cd83b36366c0ecd8d987669a0eccd1d661d3a0d9987669a3b3343a9d0e66c353b31d474c6cd86874e8d8d9b0cd9b1b361366c6cc5b3636620
  decide +kernel

theorem pass_llrrlrrrrrrrrrllrlrr : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1fc3e0f34799a0ecc747307e1c7663b3074e3607a9d1b1b360f4e8d8d9b01d9b1b360ecd8d9b03b36347669a06cccb664d5a8d9879c758e8738d83cce9c366c0ecd8d9b0766c6cd80ecd8d9a1d9b1b3076668eccc0d56a9b1ac1d9b1b30ecd8d983b33476660ea751b0d663b363661d9b1b07663ac1d3a361ac1d663b30e9d0d9b0d4ea751b1b361a366b46cd85b35a366c20
  decide +kernel

theorem pass_llrrlrrrrrrrrrllrlr : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.l.r.l.r.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.l.r.l.r pass_llrrlrrrrrrrrrllrlrl pass_llrrlrrrrrrrrrllrlrr

theorem pass_llrrlrrrrrrrrrllrl : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.l.r.l.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.l.r.l pass_llrrlrrrrrrrrrllrll pass_llrrlrrrrrrrrrllrlr

theorem pass_llrrlrrrrrrrrrllrrllll : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.l.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1d9ad1b3583b358d9b03ab536347566683b331d61d3836663b363661d9b1ac1d998eb0753a361ac3a9d46cd8d9b0b66c6cd84763662ec6c4d665ac869d38d9b1b316b636623a6c5cd26ab5430
  decide +kernel

theorem pass_llrrlrrrrrrrrrllrrlllrl : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.l.r.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1f479a1e366c353b1b361a1d8d9b0d3b1b361366c6cc5b3635883d98eb0ec6cd869d8d9b08ec6cd85d8d9a26cd34b666903b36366c2d9b1b344d99a5b3348d996b26b0766c6cc5b363589accb591aad4d80eccd2d99a4d56a359875996b26ac6cc1ec36663d86b0355a9b1a3d4e8ec6cd85d8d9a23b1b174d89accb5907676358bb1b11ccb9355a81d9a696ccd26ab51ab30eb32d64d58d981d56a6c6c3ab3343d86a7b0d06accd0
  decide +kernel
