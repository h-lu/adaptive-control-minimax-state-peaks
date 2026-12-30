module

public import PeakReview.Proofs.BoxHigh.Part160

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7659 leaves, numbered 1247442 through 1255100 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x7fcc1f403fc3c0371f1cc7360f878734d6359a0f1e1acd8d91b363668d583cd8e478e3561e334d5981f3639b03e3639b06cd9b1b20f9b1c879a68e66839c6d1b361b34d46b36364d1b34d4d3586cd3534d6359a07cd8e683cd34738d583d61d3660d9a6c9a6acc6b346b34d60dc6cb51cd393472cd3587334d6359a1acd358d6681e3c3a6cc6b347363583761d3586e39a1acd358d668371cd1b361acd8d46b34d6359a3540
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.l.l pass_llllrrrrrrllrrllrrrlrrlrrllrrlrlll pass_llllrrrrrrllrrllrrrlrrlrrllrrlrllr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrlrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x73c3cd8e6c1e3c359a6a1e3c3658d9a6a68796399a3666b03e6c736079b1cd0e786cb06f2c3ac6cc1b363668d58d96635666c35666b1ad03e69a1d6399a1ba39ac1b2ccd63668d9a6b0738d58e598d99b0d99b1ad0d69b1b340
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrlrlrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x7cdc39b80f370e730739b1ad1b4d80fc6c736079b1cd0dc6cd3503b1d1cd61d38e686cd358d6686ccd8d68d69b0d5a86cd358d668d58d9a6a61ccd8d9a3563669a9a35666b0374d98d668e69ac1e8e70f1cd0d9a6b1acd078e639b0d66c6c8e69ac6b346ac1b366c6c8e6c7346ac39b1c9b1ab306b36364b64d58d99a6b40
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrlrlrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x6cfce0f8f076a0fc61d8e81fc780fcc0e6da26d39a2e475639a693599a81f983e83ab1cd34c72ccd474d6359a0f8e1d961d58d98763a39ac1ab2cd4d69b01f61d3878e683e87c1cd635a3669ac0f878734d6359b0738da399b0d9a6a03e6ed3907374079bac1cdc0de58e668d99ac3a6b1acd01f370f1cc0f398f1b06ce69ac6cd8079e0f0ead47388f8c7561d3660d5ab4371674a732d4d5a13999ab26ad1acd35871ab59a23b1c7361ce3686b4d8d9a1acd358d66c361acd8d9a356365980
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrlrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.l.r.l.l.r pass_llllrrrrrrllrrllrrrlrrlrrllrrlrlrllrl pass_llllrrrrrrllrrllrrrlrrlrrllrrlrlrllrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrlrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.l.r.l.l pass_llllrrrrrrllrrllrrrlrrlrrllrrlrlrlll pass_llllrrrrrrllrrllrrrlrrlrrllrrlrlrllr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrlrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x7ff0f01fc7003fd83e00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.l.r.l pass_llllrrrrrrllrrllrrrlrrlrrllrrlrlrll pass_llllrrrrrrllrrllrrrlrrlrrllrrlrlrlr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x7f1cfe383cc7560f61d38078f1f1cd1e36007c73e8e70f1cd01f0ec79b1cd00d9f61d8e1e39c0fb07c1d3598d668e69ac0f87c1cd8d68da6c1d38e68e66c359b1b20f8da39b078f0d66c6c878f0d9a6a366c6c9b007ec3b1e6c7340f9c1e63ac03ee0f31d60f61d8e073c3cd3478e3561ccd3661d366359a00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.l.r pass_llllrrrrrrllrrllrrrlrrlrrllrrlrlrl pass_llllrrrrrrllrrllrrrlrrlrrllrrlrlrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.l pass_llllrrrrrrllrrllrrrlrrlrrllrrlrll pass_llllrrrrrrllrrllrrrlrrlrrllrrlrlr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrlrrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x763598d99b0e6c6b435a6c6cd0d669ac6b361ab0d69b1b346ac6cb30da6c6cd1ab1b2cd1ab3360e569acd0d669a9726ac6b34d618
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrlrrllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.r.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1d69b360e6c7361c39b1cd86c6cd3523b2c734d3472ccd60dab436b459ca6acb53584d599a9ad1b34d61c6ad688e9ac6b34734d61acd3646b4d8d668d86b34d934d590da8
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrlrrllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.r.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x7cd8f1b0735a6cd07366c6cd0e6c7361b079b1cd0d9b2c371ab1cb303f1e07c783b3636681f8e0f31d581cd8e6c2da935a6a5c8e69a69ab26b340fc781f1c3ab07b0ec7073639a36356636668d666c6b41d9a6a39b1cd1b0e69a69b30e9acc6b343566a6b3603758e668d99ac39ac6b41ec3a70f1cc359a6b1ad3607a39c3c6c35a6c6cd0e69ac6cd86cb503a95a6acb4d61726d68b1ad36359a38d5a93565a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrlrrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.r.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.r.l.l.l.l.r pass_llllrrrrrrllrrllrrrlrrlrrllrrlrrllllrl pass_llllrrrrrrllrrllrrrlrrlrrllrrlrrllllrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrlrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.r.l.l.l.l pass_llllrrrrrrllrrllrrrlrrlrrllrrlrrlllll pass_llllrrrrrrllrrllrrrlrrlrrllrrlrrllllr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrlrrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1da8e713c785b5a23ad366c1e370e1e39b8356ad0d9a9b4d6843a8d5a6ad68b3944d6a6e4d961726ad5a2c73535a39a6b0e356cd13669a96c85b523ccda399b07370e6c356cd073639b0d669a8da6c6cd1b0766c6c8e6c7346ac39b1c9a6acc1cad3569ac1b4d6366c2da93565a3669a9a6a6b34386cd3534d598d668d669ac36a3566a6b34438d5b568b3944
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrlrrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1d9a6cd839b1cec61c3e1dc31f383e3c1dad01ab695a86cd94f1b89cf0b908f6339b688ed39b06e1b56b439a736107b83cf0783e781f1e0eb4d9a0395a6b68b3a941f8f03e3e07669b3680fe1e07c783ccd8d9a0369cd85c9ab5a2c73639b0e356cd1366c6c96c83ab5a1cdb09b8e6c38d5b3511d9b1b360e6c7361b50e6c7361ad351b36364e06d40d5d4ad0d5ae5167529b937163d46ce689cd8e6c2da90b6a4ea569ad3668b936585c84
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrlrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.r.l.l.l.r pass_llllrrrrrrllrrllrrrlrrlrrllrrlrrlllrl pass_llllrrrrrrllrrllrrrlrrlrrllrrlrrlllrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrlrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.r.l.l.l pass_llllrrrrrrllrrllrrrlrrlrrllrrlrrllll pass_llllrrrrrrllrrllrrrlrrlrrllrrlrrlllr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrlrrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x7f60f81f31d874d9874e39a07b1c7361ce36839b873986b34d6359b01f8783ccd8d9b03b36366873639b0d9603e1d8f8e68f1b407b83cf079b1b340737439b83666b1b346cd3583b1b31b3361cd8d686b4d8d9a0e6b1b34734d61acd351ad363668d583c731cd86b34d46d363668d586cd3534d5980
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrlrrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1ff703ec01fe1e00fec1f603e3cd39b03cd8e6878f0d583b87961d636603d8f34d0eb1ccd0ec7473581cdd60e6e0f1c6b1ab31b3346ccd8d680fd0f81ec747358738da07a71cd1ccd839b878d86b4d8d9a00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrlrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.r.l.l.r.l pass_llllrrrrrrllrrllrrrlrrlrrllrrlrrllrll pass_llllrrrrrrllrrllrrrlrrlrrllrrlrrllrlr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrlrrllrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.r.l.l.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x7e6c736036f34d03e1e1ad36686cd8d9b0e1b363668d8d96478e3563669a9a35666b03cd8e6c1cd9a6cd06cd9a6a39b1cd1ab079b1c8dc6ac3669acc1b52cd4d5a6b03cd8e686cd961b8d58e598758e668d99ac1ab33535a35a6c1cd34d3566359a359a6b0d5ac0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrlrrllrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.r.l.l.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x7e780fb8e6c039e1726ad68b1e3c38d5b344d9b1ccda16d483b8678d73447c6d836d436b4d9ac1cd8e6c381b50f8dc1b56cd41b726ac734d60e731e3986d41e6c7360db4d6366c0e6cd8d9a1cd8e6c356072b4d5a6cd1726cb073639b0b6a4d69b345c8e6c7361b51ad36689b34d4cd90e0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrlrrllrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.r.l.l.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.r.l.l.r.r.l.l.l pass_llllrrrrrrllrrllrrrlrrlrrllrrlrrllrrllll pass_llllrrrrrrllrrllrrrlrrlrrllrrlrrllrrlllr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrlrrllrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.r.l.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x739fc781f87c0ecd8e66c07e3c0f8f0766c6cd003c73f8e0f31d583d874e00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrlrrllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.r.l.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.r.l.l.r.r.l.l pass_llllrrrrrrllrrllrrrlrrlrrllrrlrrllrrlll pass_llllrrrrrrllrrllrrrlrrlrrllrrlrrllrrllr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrlrrllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.r.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1f8f81ddb41da7360f1e1c1cf34e6c0f363c7307c3e0d5b3500779b1ce607e1d8c78e703f07c1b35369ac073e398f1b03e3639b078f0d9b1b3403fc39b807e6c73601e3e8356b43669b3684f19b51ce39a1c6ad6688f8786d358d9b073368e66c36a1ccd8d9b0d58d9a6a601fc1f603cf398e6c0f3639b078f0d9a6a0ec79b1c879a68f19a03e3cd8e683cd3478e3560ec75874d981b79a6839ba0f1e1b2c6cd35346cb33587334d6359a00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrlrrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.r.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.r.l.l.r.r.l pass_llllrrrrrrllrrllrrrlrrlrrllrrlrrllrrll pass_llllrrrrrrllrrllrrrlrrlrrllrrlrrllrrlr
