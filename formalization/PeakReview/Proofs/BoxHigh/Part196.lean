module

public import PeakReview.Proofs.BoxHigh.Part195

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7401 leaves, numbered 1518818 through 1526218 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrrlrllrllrrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x6f9874dcdd839e01cdf180e6ee381cde06bd1bb60737c6039be381bd07b0d784d9e19d48f8f0738d9a6cda0733669b360e6c7370754039ba1e1dc39c6366748e9ad97341d8d660798d6b9b036b91cd3c3a0e79c781e635ab903a959cd8dc3a8d5b4d1365a03cf0f078ce9af473c1cdd01e6c783719cd358e71b406f8c3a6f1b1ce006cde61d37078dd80f46eb073706b65c8d9a7386d43599cc3cce1e3356c86b369800
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.l.r.r pass_llllrrrrrrllrrrlrllrllrrllrrl pass_llllrrrrrrllrrrlrllrllrrllrrr

theorem pass_llllrrrrrrllrrrlrllrllrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.l.r pass_llllrrrrrrllrrrlrllrllrrllrl pass_llllrrrrrrllrrrlrllrllrrllrr

theorem pass_llllrrrrrrllrrrlrllrllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.l pass_llllrrrrrrllrrrlrllrllrrlll pass_llllrrrrrrllrrrlrllrllrrllr

theorem pass_llllrrrrrrllrrrlrllrllrrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x6e39b60ddc1dc3672e40db91ce631b3346f0e5b239a6cd1c3568378dc1cf0d9a73341cf0d8e5b261b8e6c6e36839b878e70734d3669a0e6c73469b2d9306ad933635365ac99c90
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1e3c3761e39ce39b01cde3780de3c1cf0dc6d1b8da00de1cde39e01bbc0ef06e39b86f0e6c01cf46e1cdc0e7a1cde06e3598d68ec6cc6cd03c7361b4b691b8d8e6c6b0d5a839e1bc3c6c39e707636606e39b60ddc1d8e72e40db46d31ccd1bc35b239a6cd1c366681e39c3787360d69a6b4d0e6cc6b47335a635a1ab500
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.r.l.l pass_llllrrrrrrllrrrlrllrllrrlrlll pass_llllrrrrrrllrrrlrllrllrrlrllr

theorem pass_llllrrrrrrllrrrlrllrllrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x78cec79a736079a73839c7876681bcf0f03e31ae66c73600df1e07c70e66cda37873807a39e6e1e01cd8de0ecd0d5e33721359ccda17548f19e3535a39d873606eb83b1ac3d1ce0e956ccda4d681b8d8e70d56b23669a734d61c0379874eb41cdd81ccda8d96c935a36b472cc6cd06b669cd83c6c6e1ab6439666ad4c3e31ccd96c86ccd7260ea55ab5334d40
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.r.l pass_llllrrrrrrllrrrlrllrllrrlrll pass_llllrrrrrrllrrrlrllrllrrlrlr

theorem pass_llllrrrrrrllrrrlrllrllrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1ec3c6f1be30737803dc1de0d9e39b780dd878e6e39b000
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.r pass_llllrrrrrrllrrrlrllrllrrlrl pass_llllrrrrrrllrrrlrllrllrrlrr

theorem pass_llllrrrrrrllrrrlrllrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l pass_llllrrrrrrllrrrlrllrllrrll pass_llllrrrrrrllrrrlrllrllrrlr

theorem pass_llllrrrrrrllrrrlrllrllrrrllllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1ce760f1ce0dac6cc6ccd1cd358d9a0ec7361b34d61d358d9a1acd8d63669b039ac6b46cd8d61acb591b34d359b0da0dc7361b8d86cd358d66c1b34d6359b0d9a6a1acd8d9a3658d969b035a69acd1c6ad931ad1b34d4d8d6635a0d99b1b346cd361acd36686b363668d586cb533661b34d935635668d99b072ad669a0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrrlllllllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x6b34d936364d99a359a6b1b34356b435a6b344d69a6b3471b523669ac6b361b34d46cd35361b2cd3660
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrrlllllllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1e8de71c0e6ec0f19cd8d8d9b06e3639b0d66c6cc1cd8dc3669a8d9a6a6c1e698d99ab0d9b1b30378d8e70738f0d9b1b341e33669a8d9a726ac1e635ab0db1b341acd8d9a3563566359a6a35669ac6cd03cc6b6586d6359a1d8e68d99b06acd366359a359b1ac1cb4d8d98d66c359b1ac3669ac6b36039ba1e39c1b6366359b0d9b1ad076368d99b0e6c6cd0d669ac6b36074d63668d9a6b0d66c6cd0d9a6c6cd1b3340
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrrlllllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.l.l.r.l pass_llllrrrrrrllrrrlrllrllrrrlllllllrll pass_llllrrrrrrllrrrlrllrllrrrlllllllrlr

theorem pass_llllrrrrrrllrrrlrllrllrrrlllllllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x7935b8e70e6c0f363c1b8cd9b1b340df1c1e6366b03a71cd1b8d86cd3636686cd36359b0d66a1acd8d98d58d598738e3658d969b0d59a6b03c6e1b86cd358d9b0734d6366c3669a86cd8d9a365a3666a6c1b3669a3669a6c359a6b06b4d4ce4d9636669b340d9b34d1b34d3561cb4cd986cd8d98d66c1b334d63669ac1ab34d63668d669ac355b20e761d8d9a1cda366c1b34d63668d669ac1b34d98d66c359b1ac3669b1acd06b3635a3669b0d66c6cc359b1b346ac0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrrlllllllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1f1e0d9bcf0e0f26b66c7340f1cec0371b8e6e60de1d8da073760e6ec0f3631b8e3561ccd8d9a1b63668d99b00f8f06e371d8da1ba39b01e3c3761d3586e39a0f1ce1b8e686cd8d9a3669b00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrrlllllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.l.l.r.r pass_llllrrrrrrllrrrlrllrllrrrlllllllrrl pass_llllrrrrrrllrrrlrllrllrrrlllllllrrr

theorem pass_llllrrrrrrllrrrlrllrllrrrlllllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.l.l.r pass_llllrrrrrrllrrrlrllrllrrrlllllllrl pass_llllrrrrrrllrrrlrllrllrrrlllllllrr

theorem pass_llllrrrrrrllrrrlrllrllrrrlllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.l.l pass_llllrrrrrrllrrrlrllrllrrrllllllll pass_llllrrrrrrllrrrlrllrllrrrlllllllr

theorem pass_llllrrrrrrllrrrlrllrllrrrllllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1f18d6ae6836c6b30e799e0763583a9572e4cda4d68366c738751ab69a26cb478cd96c8e669cd86d435a66c1d50d9a6c6cd358751aad648f46ec1cde07338d5c98d68ec6b31b341b99b0e71c6ad90d99b4c3cc6b65a1ccd660e669b1b4cd8d607363639b1ad0d5b235a69ad347036ab5a4ba9350e55acb64cea4d45d2729b4cd9a38d5b2635a39a69b1acc6cd0d5ad23969a6b363586356c99c84
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrrllllllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x6ae55acd668b936a585c9d528
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrrllllllrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.l.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1e33e31ad587635986e8e6b039e661d8d687a37072d36364d668d66c6b40f46e1cf06cd3639a6c1b358d68e69b0d65b20de3639c1ce3c39a6c6cd078cd9b1b30d9b1cd1ab0356669a9acd8d61d46d6689b52d1ad363668d968d99a9c356668399b1b31acd1b3636686ad359b06acd4d66c386b4d8d9a3a8d5a91cd36366c3669a8d9a6a6b0d59a6cc1aad966a0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrrllllllrrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.l.r.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1cde780e6e835c6d26cd8ce475b0d9c63c66d46b483b86e27338da4798d6c36cd1b4ce06b396683e31cb56d06d9a7239b1c6c1ceb0ec6b41b5a2cd963599a9ab41b4e68ce4d96366c6c9acd0da83c6798d6c36c6cc371cd81ceb0ec6b0f46e0d659ac6b34d607a370e70d669ac6d360d9b1ad1cd361ab4d980d6b459b2c6cb3535a6b0e36935a6c9720
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrrllllllrrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.l.r.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1e635bcc3b1d6d039bb8e00de8de71e039e81cdd0f0f34e706e3c36a1e335a6a35a69c1e635ab0ec6cc039e7a1e07c635ba39b0f1b00dd6c1d9e0f1c6d06f383cc6b5a73406d2ce58d9e1c726ad62d0738b936c58e66d1b689cd398e36436a1ccd69b3435a7361c39b1cc6d46ad48f34d1cccd86cd8d98356cb350e59a9ab2d358707a375839e0e66c6ad26b34d474d6359a0ed34733386cd351d358e6c1ab4d66b03a6b1cd86e39a1b34d6359b06b34d6359b0d5a80
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrrllllllrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.l.r.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.l.r.r.l.r.l.r pass_llllrrrrrrllrrrlrllrllrrrllllllrrlrlrl pass_llllrrrrrrllrrrlrllrllrrrllllllrrlrlrr

theorem pass_llllrrrrrrllrrrlrllrllrrrllllllrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.l.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.l.r.r.l.r.l pass_llllrrrrrrllrrrlrllrllrrrllllllrrlrll pass_llllrrrrrrllrrrlrllrllrrrllllllrrlrlr

theorem pass_llllrrrrrrllrrrlrllrllrrrllllllrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x6cd8de1e343ca8d5aba4e944d5ba4d45c8f46eb81cdd07333cd13c94f34e70738f0ea1b33569075b8371e1d43c6751ab6688f8c6b669cd81b9730e6c71ab035ab668b935076358d9a39d87360d6b4d0da5a6a6ccd98d6860f54a8e55ab668b9394e6c7361b46d49ab4ce433ad13acd144
  decide +kernel
