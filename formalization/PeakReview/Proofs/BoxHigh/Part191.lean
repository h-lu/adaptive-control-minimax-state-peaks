module

public import PeakReview.Proofs.BoxHigh.Part190

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7829 leaves, numbered 1480064 through 1487892 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrrrlllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.r.l.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1e4fa3a79a6c0e6e80f3743c1b8cee31ccd586e359873a39b00df1874db8e639c0376781f1c399ab5a06f239d606b9a2e4ea5371c6c6d26accd41e38e369369cd19c8d6b346d34c6b34d43ad06b68e5a63668ec6b1b343acd0e566b34d611cdd0f0da6b1b34734d60e9ac6cd8738d86b34d66c0e71cd1cd86b34d986b363668d580
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrrrlllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.r.l.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.r.l.l.l.r.r.l pass_llllrrrrrrllrrrlrllrlllrrlrlrrrlllrrll pass_llllrrrrrrllrrrlrllrlllrrlrlrrrlllrrlr

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrrrlllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.r.l.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x7c70d9b3c723e1d3035bb0f31e0f46eb601cddc0e7cc0d59b4b1e364e719c80e9e6ec1cdd8079bb0783719d63998d69b23a71cd80399b1b3c6c86d46b5a26cb35399726d8b0e3646f0ee1a8f61d3b03569b2ce583659ca73935961c36c6d26b33474d636686ad686b4d66a20
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrrrlllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.r.l.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1cde60de0f370e6ee01bd0f0d9cb1e3935681b8f0ec6c9b38da4798f0eb686cd8839e1db0dc46ee0f38733606b4da59ca077a1e0f19d8cec6c8dd8758d980d6eb43ac72d83747381bcc3a75839b839c6726cb1b4d4d9a00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrrrlllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.r.l.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.r.l.l.l.r.r.r pass_llllrrrrrrllrrrlrllrlllrrlrlrrrlllrrrl pass_llllrrrrrrllrrrlrllrlllrrlrlrrrlllrrrr

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrrrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.r.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.r.l.l.l.r.r pass_llllrrrrrrllrrrlrllrlllrrlrlrrrlllrrl pass_llllrrrrrrllrrrlrllrlllrrlrlrrrlllrrr

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.r.l.l.l.r pass_llllrrrrrrllrrrlrllrlllrrlrlrrrlllrl pass_llllrrrrrrllrrrlrllrlllrrlrlrrrlllrr

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.r.l.l.l pass_llllrrrrrrllrrrlrllrlllrrlrlrrrllll pass_llllrrrrrrllrrrlrllrlllrrlrlrrrlllr

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrrrllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.r.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x7636cd8e6c0dcd8e6878da365a83b8739a686cd639668399b1b361b2d46cd35361ab3361b33536366359b039c786b363646cd8d9a3561b34d4d8d661b34d635668d99b06accd353669ac0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrrrllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.r.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x78df1839bb035d3ac3b1ac3747381bb0e7439b83599a6ac6cd3581cdc3c366c6b1b4d839b1b3473361acd36681e6c783c786cd8d9a0f1e1b34d4736364d580f3743c1e33ac6b1b34738e681ae71cd1b360dc731ce1b34d8d9a07636cd8e6c0dcd8e6878d8d581ad8d9359a39b1ad0d5ab435a6b344d66c6cd1b1b48e66c6cd1b2d1b34d4d86acd3580
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrrrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.r.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.r.l.l.r.l.l pass_llllrrrrrrllrrrlrllrlllrrlrlrrrllrlll pass_llllrrrrrrllrrrlrllrlllrrlrlrrrllrllr

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrrrllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.r.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x6b66d1ba39c0f46f073741cab71ad26b40e6c786ab69a1cd358e71b0ea0f370f078cec6b1b34738e681ad9a7360dc6c7386cb5903ca956cd358e6c6b0ea355ad344d9683c6e272c7670e5d4366d21d51ab59c9726a26ad69a2d1cec39ac371ce0d969a9b34d83599a9b346cd3586d6835a69b361b1b2d921e950
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrrrllrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.r.l.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1e38e66e46f0ec6c8371d8d47a3a781ab966a0f61d3d0737678072ae671b49ae68b41e364db163b61ce278e38da43a835bb83cc6b83d1d3b3407375c0e6f20d5a6d2c76371366672073790f0eb686d3631b3363591d635a366b03ce1ccd86d58d661cec3a6b072b4d59ac03a956cb394e71726cb0e369356b351720
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrrrllrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.r.l.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1bbc3c0f8f073366e46ef03b86ba00df1874df239e69a0e6e8039b1cde07727286d353b1a9ab909b4d3c66e42f4a91bd0f0ec6e27333a479c35c35ab46d34c0e9e1d6c36711bae0ece1cb606acda59ca0dd6e0758e5c1bc8e741e4ab59c6c9ad078e38da935697236c6b31b3343a80
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrrrllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.r.l.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.r.l.l.r.l.r.r pass_llllrrrrrrllrrrlrllrlllrrlrlrrrllrlrrl pass_llllrrrrrrllrrrlrllrlllrrlrlrrrllrlrrr

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrrrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.r.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.r.l.l.r.l.r pass_llllrrrrrrllrrrlrllrlllrrlrlrrrllrlrl pass_llllrrrrrrllrrrlrllrlllrrlrlrrrllrlrr

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.r.l.l.r.l pass_llllrrrrrrllrrrlrllrlllrrlrlrrrllrll pass_llllrrrrrrllrrrlrllrlllrrlrlrrrllrlr

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1e63e8e79bce06f600e6f8c03cdf1839e06f0f0f3e43c1e33ce1ae86e8d6c474f34d83ac72d806b9c7346e39837473873706cb4d4d9cc6b01d36e8e70e6e03cf0f078ce6c6b1b360039e78781be1bc0f1e1be383e3c1b39a6a0e798798e66c00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.r.l.l.r pass_llllrrrrrrllrrrlrllrlllrrlrlrrrllrl pass_llllrrrrrrllrrrlrllrlllrrlrlrrrllrr

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.r.l.l pass_llllrrrrrrllrrrlrllrlllrrlrlrrrlll pass_llllrrrrrrllrrrlrllrlllrrlrlrrrllr

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrrrlrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.r.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1b9cc737039b1bd06b4d9ca0e7cc1e1b93658ec6c9acd0763539c8e9c73435ad03cdd0f06e339c9ab1ccd81ae71cd1b360dc731cd86b34d9a03572b45a6d4b1b358e69ac38da93569b319c836729b361c6d26b4d66a2e46ce68dc730d5ab435a6b344d69b1b346c6d486d60
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrrrlrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.r.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x6f8e0f8e1ad9b1cd80f61d3cd8e6e00e71b86d1b5a26cd366c38e478e35a6cd0d9a6cd870d9b478e986d686b36688399acd9a1b4e6c31cd8e6c36a356b4479b1cd839c6e1b58378786b4d9ac1b34d9b0e06b4d966a0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrrrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.r.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.r.l.r.l.l.l pass_llllrrrrrrllrrrlrllrlllrrlrlrrrlrllll pass_llllrrrrrrllrrrlrllrlllrrlrlrrrlrlllr

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrrrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x763b60ed39b06cf0e0de66e0771e0f1c6ad680d966a6d39a2e4dac5835b169b52c78e38da935a7346721b0f1e1ab5a1ad36689b3636730da36b44733669b360e6c7361b50f1b1cde06b4d59ca1b35369b2c381ab966872b4d6b459b2c30
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.r.l.r.l.l pass_llllrrrrrrllrrrlrllrlllrrlrlrrrlrlll pass_llllrrrrrrllrrrlrllrlllrrlrlrrrlrllr

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1f1c35bce0f8e1ad6d03e61d3cd39b0035f30f31e6c73603c6f3e0dc01cdf1e039f3035cd39b073639c361cd8de0d5ad0d69b361879b1b8371e1ad36683c786cd6399b906cda3678d436a00e9e6ee3c0737c70079be3073c0dc78771e0e66cd8d9ce40e5b8ec6c8dd1d381e8e70e6e0e569ab3580f26f1cc736079b1e0f19cd36366800
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.r.l.r.l pass_llllrrrrrrllrrrlrllrlllrrlrlrrrlrll pass_llllrrrrrrllrrrlrllrlllrrlrlrrrlrlr

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrrrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1de8783c71d8f34e6c0f3639b06e3c35a6cd40de71b81de1e0f1c6cd8d9cd00399bcde0de80f3e60f078cec6a763691d3b0e9b300df1874db8e70e6c01f30e9f46ec1cdd00f1be303c786cd58f19b906cda3676350dac1bc3b1ccc3761d3a0e569b2cd60d96729ace4d58706b71d351b8e703d874e1cdc1cad359ac0e6e1e1acd358d9b0734d6366c356a00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrrrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x79bb8f01cdf1c037a1e1d9b0e71c39c6d686b3688f8e1b35ad06b669cd839b1cd86c03c787c78399ad366c0d6cd39e3073639b836ad03cc79b1cd81f46f0737700e7b06e1b3963c6c9ccb401bcd8dc0f38dc1e38d9a6cd80df1e07c70d9b3c6c8de1d8c039b1cd871b526b4d9ca2e4736378356b435a6cd8639a6c74cf1b21b51ab56880
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.r.l.r.r.l pass_llllrrrrrrllrrrlrllrlllrrlrlrrrlrrll pass_llllrrrrrrllrrrlrllrlllrrlrlrrrlrrlr

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1cf9837a0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.r.l.r.r pass_llllrrrrrrllrrrlrllrlllrrlrlrrrlrrl pass_llllrrrrrrllrrrlrllrlllrrlrlrrrlrrr

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.r.l.r pass_llllrrrrrrllrrrlrllrlllrrlrlrrrlrl pass_llllrrrrrrllrrrlrllrlllrrlrlrrrlrr

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.r.l pass_llllrrrrrrllrrrlrllrlllrrlrlrrrll pass_llllrrrrrrllrrrlrllrlllrrlrlrrrlr

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1f52a54
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrrrrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.r.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1e69b83c786d9a0f1c6d9a1b34dc730c3e3c1ccde1e3711bce0f31adb401ade1e3647cc3a7a03c6f60737981b2d353b9a1cd3709acba403a956d353a7a1e8d710e8dae2d3a5136e2e4d4583669bc3c686796689d6629ec3a7a0e6ecf00dc59a9b38d936731720e726b8b1db0dc4e71c6d21d43d86bc26e2ea47c78399ab5a0d6ae4734d8e07a951cab69cd1726cb08750
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrrrrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.r.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1e8e9e69ce039bb8f00f1c751ab9b09ab9b0ba91ad9b4739839b1cd86ad6839b1cf606ab9c9e286e4e53b1a9e390e80f34e6c1ce370dad06e3c35b343669b36861dc783c71b34d9b03c71ccdc8dc763641b3b1a8f473c0d672cd01d2ad69b3519c9b5a2c0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.r.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.r.r.l.l.r.l pass_llllrrrrrrllrrrlrllrlllrrlrlrrrrllrll pass_llllrrrrrrllrrrlrllrlllrrlrlrrrrllrlr

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1b37237707635d03ca8e55b3a35cd135cd17213957a35b135b1685e548
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.r.r.l.l.r pass_llllrrrrrrllrrrlrllrlllrrlrlrrrrllrl pass_llllrrrrrrllrrrlrllrlllrrlrlrrrrllrr

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.r.r.l.l pass_llllrrrrrrllrrrlrllrlllrrlrlrrrrlll pass_llllrrrrrrllrrrlrllrlllrrlrlrrrrllr
