module

public import PeakReview.Proofs.BoxHigh.Part175

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7886 leaves, numbered 1363487 through 1371372 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrllrrrrrlllrrrllrllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1e3c3e6873c273c2ea479b1ec39c0fc1f606ae6b926b40f1e1ab69a1ccda39c6d0ea0376736079cd8371d41cf8e7a0f70770f2e403e370f87381e3e0e6c9ad1cd98d680752af19b91f1e0ead90e6e487951cab71cd866ad926a26ab5a68b40de7381da3986f3639b03cb91ce30752ad96c99b26a1cea39a736139725a3c786cb646e3639c6c356a1b2d9336430
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrrrllrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.l.l.r pass_llllrrrrrrllrrllrrrrrlllrrrllrllllrl pass_llllrrrrrrllrrllrrrrrlllrrrllrllllrr

theorem pass_llllrrrrrrllrrllrrrrrlllrrrllrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.l.l pass_llllrrrrrrllrrllrrrrrlllrrrllrlllll pass_llllrrrrrrllrrllrrrrrlllrrrllrllllr

theorem pass_llllrrrrrrllrrllrrrrrlllrrrllrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1f0cde23bc1d6cda075b23c78703d4a8f1578f83aa35734d684d5b25d484e55b334d617548fc3e079c6d1ce3681d96c8e6c7361b07e1f03738da39c6d03b2d91cd8e6c356a06d34da68ba935369a6b4d19ab531ad07370f1ce0d69a6b4d0e6cc6b4736635a1d90da5b499ab523e1ce1e8e706b4d35a68736635a39b1ac365b21b4b693356a60eb4d06b9336358e5c99b1ac3a8d69a6b4d10
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrrrllrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1bcde83c73cd8f1b003cdc3c7381cf0f473c26cb479723c786c366680e7de07783e36371b01fc3e03e3c1e71b1ccd801f7076387e3c0ec703e1f701e5b23c786c36668ecb6473639b0d86b4cd00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrrrllrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.l.r pass_llllrrrrrrllrrllrrrrrlllrrrllrlllrl pass_llllrrrrrrllrrllrrrrrlllrrrllrlllrr

theorem pass_llllrrrrrrllrrllrrrrrlllrrrllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.l pass_llllrrrrrrllrrllrrrrrlllrrrllrllll pass_llllrrrrrrllrrllrrrrrlllrrrllrlllr

theorem pass_llllrrrrrrllrrllrrrrrlllrrrllrllrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x6b5a2ce5366c6cd85b526ad352e42e4eacd453669b269ab26b346ccd8d686d46ad359a26b363668e3642
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrrrllrllrllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1d5acd16728
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrrrllrllrllllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r.l.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1e39e69c83e1d8ec0f1e1b34d46cd8d9361b34d4d3586cd34d98d6683cd8e6878f0d9a6a1e38d58d96a68758e668d99ac1ab2d358d9a6b03cb473346cd35874d98d6686b34d6359b06accd635a3669ac356a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrrrllrllrllllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r.l.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1cde69ce6039cf8e639b00f1e16d689ab668a78f0d5ab43669ccd84e66c6cd8746b3520ed39b073c3878f0eb43669b368479b1e360f1e1ab6683c786d3636686cd8d9b0d81ea5683cd3c6c1e3c3b4d073c38e5b2479b1cd83c786cd350f1e1b1b2d4c1d5969a86cd366c2eb344e5366c6cd1ab1b2cc6ccd08
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrrrllrllrllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r.l.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r.l.l.l.l.r.r pass_llllrrrrrrllrrllrrrrrlllrrrllrllrllllrrl pass_llllrrrrrrllrrllrrrrrlllrrrllrllrllllrrr

theorem pass_llllrrrrrrllrrllrrrrrlllrrrllrllrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r.l.l.l.l.r pass_llllrrrrrrllrrllrrrrrlllrrrllrllrllllrl pass_llllrrrrrrllrrllrrrrrlllrrrllrllrllllrr

theorem pass_llllrrrrrrllrrllrrrrrlllrrrllrllrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r.l.l.l.l pass_llllrrrrrrllrrllrrrrrlllrrrllrllrlllll pass_llllrrrrrrllrrllrrrrrlllrrrllrllrllllr

theorem pass_llllrrrrrrllrrllrrrrrlllrrrllrllrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1b639bc0dcad0d729b9371613c6c9b8b91d6d0e784f1e1c6ad9a21c6ae5688e6ed39a078e79b1cd806e2cea53c785b526b4d9a2e41e8dc4f1e16d48ed39b078f0e1e3c36a35a6cd10ea1e6c7360f1e1b50f1e1ad3646cd8d9a383cd8e6878e3561e33635660d5b2cd435a6cd1726d4b1b34d4cd9356843a8
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrrrllrllrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x7e1f80ecd8e678dc40f33b47388ec76d079a7360f1e1c07376d039bcd39b00d95ca73c2e4d5ad1603f703f8f007b1e1d6d0e78479e0ed36683cd8d9b078f0da807bc1e69cd81e6d1b360f1e1ab4d907c783b3636683b34d478d8d6039cf3639b01e39e69a078f0ea35a6cd1366c6cd16d48f1e1ab1b34d4c6accd4035a6cda5172795a29e36d139a7361723ab668734e6c27398e6c36a35a6cd10e356d4ad44d5ad166d4a6cd353364d5a17520
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrrrllrllrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r.l.l.l.r pass_llllrrrrrrllrrllrrrrrlllrrrllrllrlllrl pass_llllrrrrrrllrrllrrrrrlllrrrllrllrlllrr

theorem pass_llllrrrrrrllrrllrrrrrlllrrrllrllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r.l.l.l pass_llllrrrrrrllrrllrrrrrlllrrrllrllrllll pass_llllrrrrrrllrrllrrrrrlllrrrllrllrlllr

theorem pass_llllrrrrrrllrrllrrrrrlllrrrllrllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x7c33788f8f0756cd075733720f1b61d40f2a3c55e3c2da9356ce517213c55e39f40f2a357a364e5d21357a39397485e95217aa548
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrrrllrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r.l.l pass_llllrrrrrrllrrllrrrrrlllrrrllrllrlll pass_llllrrrrrrllrrllrrrrrlllrrrllrllrllr

theorem pass_llllrrrrrrllrrllrrrrrlllrrrllrllrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x7c3ec0fcf03e3c1b56cd40fc6e07c7360e6d36366807f1e03f8f00dc6b689cd39b0b6a46d69b3439b1cd8639b1cd86c6b4d481fc780fe380db35369b07398e6c3a878d8e6c3a8d9a6c91b3669a8e6c7346ac39a69a6b303f0f0766c6cd81e66c6cd0e6c7361ad3507c783b34d436ac734d341ad3668b394d599a9ad01de6c7341e69c8dc6ac1bac3b1b303f307d06cd96a39a69a39669ac399a6cc6b340fb06dc1ccd3598d668d669ac1d8da366b0e9b1acd0d669ac6b3600
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrrrllrllrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1f781e783f8f03e39c1cd96c8379b1cd81e6c734371b2c01f8f03e3e077968758d9a1ba39ac00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrrrllrllrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r.l.r.l.l pass_llllrrrrrrllrrllrrrrrlllrrrllrllrlrlll pass_llllrrrrrrllrrllrrrrrlllrrrllrllrlrllr

theorem pass_llllrrrrrrllrrllrrrrrlllrrrllrllrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1cfb0ec7e1dc31ee0f8f06da803e781f1e0fe3703b8e6c1b35a6c8379b1c879a68d9b000
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrrrllrllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r.l.r.l pass_llllrrrrrrllrrllrrrrrlllrrrllrllrlrll pass_llllrrrrrrllrrllrrrrrlllrrrllrllrlrlr

theorem pass_llllrrrrrrllrrllrrrrrlllrrrllrllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1be39ed03c78f3639cc00f37cd03e1e3cd8f781de0f5001e3e0f9a1cf09cf0ba91e6c7b83bc1e03f07e7806adc9b68b03f07f1e01ab751ae6c26b9b0ba9078cdc8f8f0756b41d5ccd0e71cd8740f2a00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrrrllrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r.l.r pass_llllrrrrrrllrrllrrrrrlllrrrllrllrlrl pass_llllrrrrrrllrrllrrrrrlllrrrllrllrlrr

theorem pass_llllrrrrrrllrrllrrrrrlllrrrllrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r.l pass_llllrrrrrrllrrllrrrrrlllrrrllrllrll pass_llllrrrrrrllrrllrrrrrlllrrrllrllrlr

theorem pass_llllrrrrrrllrrllrrrrrlllrrrllrllrrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x6dcc4db14ecd399b41cd8f1cc3aa1cd8f1b0ea369a6cd10bb35369ac2e4ea513b2d3453ccd8d9a1e3639b0d9a6a1cd8e68d58d9a6a61b658e69a68d666b06acab669ac1b36364d8d59365a3599b1ad0ea1b334d63669ac38d56c90
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrrrllrllrrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x7e1f7803e3ae683ae6873c23b879b473681f1b46cd83e1e1acd366803ceb90e6c8ef0796c8736607379720f1cf2e40e785b649a9e3c36365b2636680ff1e03f301f8f0766c6cd0766c6c8f1c6ac1f1c3ab0ec6b301f8e1d96a1cd698763a39ac0f8763ac1ec3b1c1e393635663668d99b1ad00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrrrllrllrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r.r.l.l.l.l pass_llllrrrrrrllrrllrrrrrlllrrrllrllrrlllll pass_llllrrrrrrllrrllrrrrrlllrrrllrllrrllllr

theorem pass_llllrrrrrrllrrllrrrrrlllrrrllrllrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1fe1f600ff60fb0036cd3cf06ea1b8e5c907b83b863f1f01f1e0ecb640f34e6c2ea4e507b0e63d87383ad3436c9a9ce5c98d6846cf3639b06e369a6cd06e36397261e6c7343c786cb0f1c6c6cb303f1e07c783b2d907e383cc6d6078da39b0d5a8d669b2636a5a3669a9a6acc6b340f61ce1ec39cc1b34d3669a1ce5c98d68da6cc6b4355ac80
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrrrllrllrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r.r.l.l.l pass_llllrrrrrrllrrllrrrrrlllrrrllrllrrllll pass_llllrrrrrrllrrllrrrrrlllrrrllrllrrlllr

theorem pass_llllrrrrrrllrrllrrrrrlllrrrllrllrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1ff07d803ff1e03f8f000db363c66b69073c63d879c30da87b83b863f1e07c7c0eb4d9b00d56d39a2cea50dd26e68a76a369cd84e6c7361c6d68846f361b1b6b4369cd8479b1cd8366ad68366cd4d9b073639b0e03e781f1e0ed681f8f03e3c1d9a6cd806da2ce539a73685c9ab668b03f1f01f8783ccda366c07e3c0f8f07669a81cd8e730e35ad1366a6b345c8e6c7361ab1acd3526cb33507669b360e6c739870f1cc7361ab51b3536688ecd8d9a1cd8e6c3561cd8e68d58d9660d5b2b500
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrrrllrllrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x7fc1f7007e1f9b8037334f3706ea1ba8e69cd8407f71cd80dbcd8e6c00ede6e1cd80e6f3639b0073cd8e6e0735a6d3581b369ad1b4d83c731cd86b581e6c7360dc6d36366839e1b34d47363668d5800
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrrrllrllrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r.r.l.l.r pass_llllrrrrrrllrrllrrrrrlllrrrllrllrrllrl pass_llllrrrrrrllrrllrrrrrlllrrrllrllrrllrr

theorem pass_llllrrrrrrllrrllrrrrrlllrrrllrllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r.r.l.l pass_llllrrrrrrllrrllrrrrrlllrrrllrllrrlll pass_llllrrrrrrllrrllrrrrrlllrrrllrllrrllr

theorem pass_llllrrrrrrllrrllrrrrrlllrrrllrllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1e6c7bc0ef07a80fe07f1e01abd46b9b09ae6c2ea40fe07e7806af51ae6c26b9b0ba907c33788f3c1d5b372075b3720f1be81e540f52a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrrrllrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r.r.l pass_llllrrrrrrllrrllrrrrrlllrrrllrllrrll pass_llllrrrrrrllrrllrrrrrlllrrrllrllrrlr

theorem pass_llllrrrrrrllrrllrrrrrlllrrrllrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1e3e0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrrrllrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r.r pass_llllrrrrrrllrrllrrrrrlllrrrllrllrrl pass_llllrrrrrrllrrllrrrrrlllrrrllrllrrr

theorem pass_llllrrrrrrllrrllrrrrrlllrrrllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r pass_llllrrrrrrllrrllrrrrrlllrrrllrllrl pass_llllrrrrrrllrrllrrrrrlllrrrllrllrr

theorem pass_llllrrrrrrllrrllrrrrrlllrrrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l pass_llllrrrrrrllrrllrrrrrlllrrrllrlll pass_llllrrrrrrllrrllrrrrrlllrrrllrllr
