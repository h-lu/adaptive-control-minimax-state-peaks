module

public import PeakReview.Proofs.BoxHigh.Part183

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7908 leaves, numbered 1425254 through 1433161 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrrlrlllrllrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x6de1cdc0f1e1ce39a39a6b03c78736358d91b8d8d93599837363478d36586cd3583a6b1b34734d86b36351b34d8d936586cb34d61aacd4d60dd1cd86e361b34d63591b36358d66366986b34d354d561b2cd358d61b2cd358d63590
  decide +kernel

theorem pass_llllrrrrrrllrrrlrlllrllrllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x7c7c0f1e1bcc3cc6cd839d874d603c7873b0e9ac39c7341bc3c6c371cd83669ac6cd1b34d80db70e6c1e3c39b1b34734d078f0e69b1a8dc6c6c9b2c0ec6e69a1b58d9a1d8e68e66b0733534d98d668d669ac1cd35635668d66c359b1ac3669ac6b341b33635a35a6c359a6a359b1b26ac1cd635a369a359a6a359b1a9aa35669ac0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrlllrllrllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x78e6f86f00f878dcd8e680d9e39e683c78da073760e6e83e38738d961ccd8d5986d63668d66c073760e6e0eb1b346b361b363583b1b4734d61d358d9a1acd8d6359b01b3747361b8d839b878e61b36358d6683c731cd1acd34734d353540
  decide +kernel

theorem pass_llllrrrrrrllrrrlrlllrllrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.l.l.r.r.r pass_llllrrrrrrllrrrlrlllrllrllrrrl pass_llllrrrrrrllrrrlrlllrllrllrrrr

theorem pass_llllrrrrrrllrrrlrlllrllrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.l.l.r.r pass_llllrrrrrrllrrrlrlllrllrllrrl pass_llllrrrrrrllrrrlrlllrllrllrrr

theorem pass_llllrrrrrrllrrrlrlllrllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.l.l.r pass_llllrrrrrrllrrrlrlllrllrllrl pass_llllrrrrrrllrrrlrlllrllrllrr

theorem pass_llllrrrrrrllrrrlrlllrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.l.l pass_llllrrrrrrllrrrlrlllrllrlll pass_llllrrrrrrllrrrlrlllrllrllr

theorem pass_llllrrrrrrllrrrlrlllrllrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1dc3734d0e6a6ac3a6b1ac366669aac6b1ac8e6c69aa6cb346ad1ac9acb0d5a699a6ab0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrlllrllrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1f0de0ec6cc6b361cd8d60e747361ce35a1acd358d6439c7346d346b34c6b4d3535436c726cb1b2cd1acd0d9a6c6c9b2c6cccd1acd1ab4d0d66c6b1acd1acd346b34d4d51aad351acd346b34d350
  decide +kernel

theorem pass_llllrrrrrrllrrrlrlllrllrlrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1e3e0ec6e6c721b9a68e69b0798e6b0e69ac0df1c1f18d9ab073b0e9b3078d8d963666a68d599ac3599ac6cd03761d8d9a1ce8e6c1acd358d9a3669ac1b34d66359a359a6b0d9a6c6cd03e1bc1d358d9a39a6c1ce39a39a6b0d9a6c6c8738d6364d658d666683669a9ac6acc6b361acd8d61b34d8d9a1acd358d66c3669a86b36364d58d96686b3635354d9668d5a0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrlllrllrlrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x7373760e6ec0373760e6e07c3e0ec6d61cd3661d366359a03b1b9b878e606e7387343787361cd358d40f1cf363907c3b1b41b8d9b1b239b1cd1ab0e69a69ab30e66c6acc6b341dc7343c786cd350f1c6ac6cb3436b1b346ccd60d9669ac6b346b34d60796399a3669ac369ac6cd0d669ac6b343599b1ad1ad361acd3506e8e9b0dc734359a6b1acc366b1ad1ad346b34d43669a6a6a9aac0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrlllrllrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.l.r.l.r.r pass_llllrrrrrrllrrrlrlllrllrlrlrrl pass_llllrrrrrrllrrrlrlllrllrlrlrrr

theorem pass_llllrrrrrrllrrrlrlllrllrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.l.r.l.r pass_llllrrrrrrllrrrlrlllrllrlrlrl pass_llllrrrrrrllrrrlrlllrllrlrlrr

theorem pass_llllrrrrrrllrrrlrlllrllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.l.r.l pass_llllrrrrrrllrrrlrlllrllrlrll pass_llllrrrrrrllrrrlrlllrllrlrlr

theorem pass_llllrrrrrrllrrrlrlllrllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1f1e0d9bcf03cf06cf1cda1ba39b00df1e07c78371b8da3640366f8f03e3c1b8dc7346cd037c61e6399aa078f1b6e1cd80f61d8dac0d9bc3a6c371cd07370e730d9ac6cd1b34d0739c39b0d9a6c6a39a6b1b26cb0738d9a639a69aa3566a03f0f81b39f1876366873a3681b8e747346d343d1cd1cd1acd34d40
  decide +kernel

theorem pass_llllrrrrrrllrrrlrlllrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.l.r pass_llllrrrrrrllrrrlrlllrllrlrl pass_llllrrrrrrllrrrlrlllrllrlrr

theorem pass_llllrrrrrrllrrrlrlllrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.l pass_llllrrrrrrllrrrlrlllrllrll pass_llllrrrrrrllrrrlrlllrllrlr

theorem pass_llllrrrrrrllrrrlrlllrllrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x6f0e6c39ac6b46d3439b1b34734d1acd350e69ac6a6a9b2cd0e699a6ab1ac359a669aac6b1ac8d9a6c6a6a9b2cd1acd1ac9acb0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrlllrllrrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x6f0e6ec0f8e1b8d961b3563598763668d66c0e6e69a1b96399a1d8da366b0734d34d598d668d669ac0f1b46d35874d8d9a1acd8d6359a1b3358d68d69b0d669a839b87361b36358d6473635a369a359a61cd34d4d5355835669ac6cd1b34d86b34d91ad36366361b34d4d3561b2cd358d60
  decide +kernel

theorem pass_llllrrrrrrllrrrlrlllrllrrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x763737983c73a03739d0f1ce06f839b83b1b346b361cd8d603cf073c7361b8d81cf1b1b239b1cc6b330379c1e639ac1bb0e9b3078e356365a68d599ac3599ac6b41b9a6a39b1c9ab0e59a6b0d9a6b1b34359b1ac6b360734d66359a359a6b0d69b1b23669ac6b26cb06e39a399a35a69a8d669ac6c9b28d659a6a0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrlllrllrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.l.l.l.r pass_llllrrrrrrllrrrlrlllrllrrlllrl pass_llllrrrrrrllrrrlrlllrllrrlllrr

theorem pass_llllrrrrrrllrrrlrlllrllrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.l.l.l pass_llllrrrrrrllrrrlrlllrllrrllll pass_llllrrrrrrllrrrlrlllrllrrlllr

theorem pass_llllrrrrrrllrrrlrlllrllrrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x6e73878e60de1cdc1cd63668e69ac0db87361cd358d9a1ce358d9b0d9a6a0d9b36366c1cd8e6c359a6a1cd8e68d963666a683669ac6b4d86ad46ad3649b2d4cd91b34d4d366359a0e71cd1cd3586b34d9a1b34d6359a3686b34d935635661b36364d58d59a3666c1cad359a8369b1b346ac6cb346b33586accd636686ad358d6686b34d6359b0da8371b2c734d346b33586cd358d9a1acd358d66c1b33635a35a6c359a6a1b34d8d93658d99a68356ad16729b34d4cd93560
  decide +kernel

theorem pass_llllrrrrrrllrrrlrlllrllrrllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x78e70f1cd836669ad1b34d83a6b1b346cd3586ad3660e69ac6b361b34d46b34d4d8371b1b361b34d46b36364d586cb34d60d5a966a6b34d60d669b3471b526acb46acd3536686d43659a6b1b346b34d61ab646b34d9a30d99a9a6b1acd1acd3586b4d8d91b34d8d668d586b34d4d35660
  decide +kernel

theorem pass_llllrrrrrrllrrrlrlllrllrrllrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.l.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1f0f83ce1ce69a87358e59a1d8d9a3666b039f1c1e6399ac1cec3a6b07363935635668d66c359b1ac0e761d358738e686b33635a35a6c1b34d63668d9a6c359b1b20
  decide +kernel

theorem pass_llllrrrrrrllrrrlrlllrllrrllrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.l.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1e3c39e6e873701b9b87360f1e1cd8d68da6c076373639b0373639a1e36c3669a80ddc1dc378e63c6c06f8f03e3c1b366c6c81e3c3b1b1b361cd8d60dd1cd86e39a1acd358d66c0dc7346cd86b363646cd363668d583c6e1b4d8d9a1ccd8d9a36586cd35358d5980de781e7839cd8d9a06f8e0f31b356078f0e69b1b34366c6cd86cd350d9b1b26ac6acd0dc731ab1b2cd1b336073c6c7360e6c7361b3636439b1cd1b2d1b34d4d0d9b34d4734d361acd3583669a9b1ab31acd86b363580
  decide +kernel

theorem pass_llllrrrrrrllrrrlrlllrllrrllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.l.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.l.l.r.l.r.r pass_llllrrrrrrllrrrlrlllrllrrllrlrrl pass_llllrrrrrrllrrrlrlllrllrrllrlrrr

theorem pass_llllrrrrrrllrrrlrlllrllrrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.l.l.r.l.r pass_llllrrrrrrllrrrlrlllrllrrllrlrl pass_llllrrrrrrllrrrlrlllrllrrllrlrr

theorem pass_llllrrrrrrllrrrlrlllrllrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.l.l.r.l pass_llllrrrrrrllrrrlrlllrllrrllrll pass_llllrrrrrrllrrrlrlllrllrrllrlr

theorem pass_llllrrrrrrllrrrlrlllrllrrllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1cd39b0e36a4d5b345a39e346f0ec686b5686ad359a89ad3658d9a6b438da90da3572b44da966a6ad3668b936585c8dd1cd86e39a1ab35359b07334d635a6c386cd363668d58d66a473363668d963669a9a35666b06ad3566a1ad4b3536669ac31ab33535a3669b0da8d5a90
  decide +kernel

theorem pass_llllrrrrrrllrrrlrlllrllrrllrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.l.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1e3e0ee1bc73878e606f1ce1e360de1cd8734d6366c07c78366e36366c0d9b3636473639a36580df1e07c78366e39a366c073e3703e37073c3669a81bc39b83a6a6cd1cd35839c7347363586ad366839c6b1b4d86b34d46b36364d839b1cd86b34d46cd8d93561b34d4d366037c781f1e0dc6cd8d9073e343b473341b639b0d9b1b2369b1b346ac3669a9a6acc39a69b1ab31acd81b8d9b1b3439b1cd86cd350e6c731ab1b2cd0f1c6ac6cb346accd60d969a6b1acd1acd3580
  decide +kernel
