module

public import PeakReview.Proofs.BoxHigh.Part163

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7939 leaves, numbered 1270329 through 1278267 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x7f0f80fc3c1e71b46cd80fc781f1c3b34d40f473878e61b34d6359a1cd635a369b0d9a6a1cd358d9a3563669a9a1cd8e68d58d9a6a68d599a83ce39a399b07c3c359a6b1acd078f0d66c6c8e66c6cd1ab0766c6cd0f1e1b2c3c66c6acc1acd8d934d598d668d99b1ac0f336366878f0d9a6a1e38d58d9a6a68754e668d5a86accd4d63591b36364d3566359a36669ac35960
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrllrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x7c783b363643b34d473639343cc761d3660d99a9a6a6b346b34d60e6c7346ac6cd35346accd61accd635a1ab4d9a0e69a69ac6b346b34d61acd351ad363668d583a71cd1ccd86b363646cd358d668d586b36364d35660da95a9ab4d60
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrllrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x779b1cd81e6c7343c786cb506f34d0eb1ccd03f8e07d81e3c3669b2366c6cd1ab0d9a6c9a6acc3c669ab31acd03ec1f41e38d58d96a68d599ac3666b1ad0798eac3a6b30e9c734359a6b1acd80f3a39ac39c7341f0f83666c6b46b4d81f0f0d69b1acd0e71b46cd86cd350369b1b346ac6cb31ab3361ab3358d686ab6686ad358d66c26b4d8d9a3635646b4d8d668d58d9a6a68d599ac0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrllrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.r.r.l.r.l pass_llllrrrrrrllrrllrrrlrrlrrllrrrllrrlrll pass_llllrrrrrrllrrllrrrlrrlrrllrrrllrrlrlr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrllrrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.r.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x6b4d9b28b4dab4539a6b46d361c6ad49b34d4b42da9395a6acd458d9a6a69b26b346b34d61b51ab5359a26b36364cd590
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrllrrlrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.r.r.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x779b1cd079a68f1c6ac1ceb0e9b303f307d078f0d963669a9a36599ac3666b1b340fb07c1ccd3566359a359a6b0763a39ac39c7343669ac6b340
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrllrrlrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.r.r.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1f9b1ce6079d31e39c0fb07c1b35369ac06f8e639b03e3639b078f0d9b1b203fc3e01fc78078fa0dad0d9a6cda13c66d4738e6871ab59a23e1e1b4d4d9a1ccda366c36a1ccd8d9a3563669a903f8f01fc607c3e0e69ac6d360e9c73473361ab50e66c6cd86cb51acd8d930f1e1b34d46cd8d9361b34d4d36607e1e0f3368d9b03ccd8d9a1e3639b0d9a6a0f8e1d9a6a1d58e69a68359a9acd16d49ab2c6accd4d680
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrllrrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.r.r.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.r.r.l.r.r.l.r pass_llllrrrrrrllrrllrrrlrrlrrllrrrllrrlrrlrl pass_llllrrrrrrllrrllrrrlrrlrrllrrrllrrlrrlrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrllrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.r.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.r.r.l.r.r.l pass_llllrrrrrrllrrllrrrlrrlrrllrrrllrrlrrll pass_llllrrrrrrllrrllrrrlrrlrrllrrrllrrlrrlr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrllrrlrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.r.r.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1f8f03e387669a83e61d8e8366c6cd1ab1b34d4d1ab33586cb3358d9a0ecd8d91cd8e6c3561cd8e68d8d59875639663599b06cb4d635a6c0eac734d346b33587358d9a1ad36359a1b33635a35a6c356a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrllrrlrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.r.r.l.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1ec71cd8738da0e6e1e3986ad358d66c0e73878d86b4d8d9a1cd358d9b0d583ccd8d9a1e3639b0d9a6a1cd8e68d58d9a6a68356cd166ca6acb535a0e9a9acd1cd3586d46ad359a26b34d9335646cd8d934d598d668750
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrllrrlrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.r.r.l.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1f8fb00fd83e81ec6736474e39a03f87c07e1e0f38da366c039b91cec7321c6ad95a89b8b365365a9ad0ba91ba39ac371cd0d5acd0d969ac6b4d84d69b1acd1b1ad3520ecd3c66d073639b0ea1cdc39ce0e569ab350dc9b2c735366847a673473360f1ce1e3986ad4d6683c731cd86b36364734d63668d581ab6a56a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrllrrlrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.r.r.l.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.r.r.l.r.r.r.l.r pass_llllrrrrrrllrrllrrrlrrlrrllrrrllrrlrrrlrl pass_llllrrrrrrllrrllrrrlrrlrrllrrrllrrlrrrlrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrllrrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.r.r.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.r.r.l.r.r.r.l pass_llllrrrrrrllrrllrrrlrrlrrllrrrllrrlrrrll pass_llllrrrrrrllrrllrrrlrrlrrllrrrllrrlrrrlr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrllrrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.r.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x7e3c0f8f077d1ce1e3981f1cc7360f8786d3636681bcd8e683cd8e478e35600fc7c07c7c0eeb0ec6cc39c73600
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrllrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.r.r.l.r.r.r pass_llllrrrrrrllrrllrrrlrrlrrllrrrllrrlrrrl pass_llllrrrrrrllrrllrrrlrrlrrllrrrllrrlrrrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrllrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.r.r.l.r.r pass_llllrrrrrrllrrllrrrlrrlrrllrrrllrrlrrl pass_llllrrrrrrllrrllrrrlrrlrrllrrrllrrlrrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.r.r.l.r pass_llllrrrrrrllrrllrrrlrrlrrllrrrllrrlrl pass_llllrrrrrrllrrllrrrlrrlrrllrrrllrrlrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.r.r.l pass_llllrrrrrrllrrllrrrlrrlrrllrrrllrrll pass_llllrrrrrrllrrllrrrlrrlrrllrrrllrrlr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1e3c7f7079c3cd3507cc3b1d01fc61e63a1ec3a7039d6399a3666b0e6b1ad01fa39c3c7303e398e6c1b8e69ac6cd003d8763f3639a0f36391e38d583d61d36600
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.r.r pass_llllrrrrrrllrrllrrrlrrlrrllrrrllrrl pass_llllrrrrrrllrrllrrrlrrlrrllrrrllrrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.r pass_llllrrrrrrllrrllrrrlrrlrrllrrrllrl pass_llllrrrrrrllrrllrrrlrrlrrllrrrllrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l pass_llllrrrrrrllrrllrrrlrrlrrllrrrlll pass_llllrrrrrrllrrllrrrlrrlrrllrrrllr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x772b454
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1cde6c720e6ec0f1e1b34d46cd8d9346cd3534d61cd34d98d6683cd8e6878f0d9a6a1e38d58d9a6a68758e668d99ac1ab3358d68d9a6b03cd3478cd1cccd61d366359a1acd358d66c1ab3358d68d9a6b0d96a0e73878e61acd358d66c1cd63668e69ac359a6a1cd358d9b0d96359a6a68359a6b1acd866ad49b29b2ccd4d9a0d9b1b26c6acc6ccd86b33635a1acd36686b34d6359b0d86b363668d8d9646b4d8d9a35636598d599b06ad5a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrllrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x6e568b394d669b345b26acb0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrllrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x737960e6e83c71ab1b2cc6accd86b3358d683cd3478e3561ccd35661d366359a1acd358d66c0eb1b31b3361cd635a1ad3636686b34d6359b0d960
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrllrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1fd1ce1e3980e6f3639b00fb07c1b2b4d5a6b078cda3a67343874e39a399b0da8d66a6b3447c3c359b1b34399b1b361ab0da6c6cd1ab1b2cc0fc3b18f47381b8d9aa6d3581cf0e69ad1b4d83c7346cd86ad907c731cd83c786d3636683c786cd351b363668d581ab568b394d669a96c9ab40f8e639b078f0e69ac6cd078f0d9b1b2366c6cd1ab079b1cd0f1e1b2c3c71ab1b2cc1acd8d938d59365a356669ad06e368d9b0d9a6a359b1b26c3669a9a6cc3669a9a6acc6b34356b340
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrllrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.r pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrllrlrlrl pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrllrlrlrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrllrlrll pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrllrlrlr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrllrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x7d1b26cb64758d98d99a0f70798f07b0e9c1ab566a0f61d8e1e39c1b2d358d69b074d64d668e69ac36a0f358d68e69ac1e398f1b0d66c6cd078d8e6c3669a8d9b1b346c0e569ad352e4d583726b2c73535a16d49ab4d668b91cd358d9b0d8d9a6a4d599a870e6c6b46d361ad351acd8d931b34d4d351b34d4d366359a1b5686cb3535a6b08ecd351cd8e68d58734d34d5986d3598d6686b34d6359b06cb3358d9a359a6b0d5a86b34d6359b0d96359a6a60
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrllrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1ff0f807f1e00fc7c0ecf1b239d1cd603ce8e6b0e71cd07c3e0d969ad1ad3603f0f079c6d1ccd81e66c6cd83c786cd3500fe1f03ce39a399b03ce368d9b078f0d66c6c83e3c1d9b1b341d9a6a3c71b01b7c6c736039bcd340f8786cd358d668738da366c3669a873358d9a3563669a9a1e3c3563669a9a35666b00ff1c0fb01f8f07669a87658e668763a3a6b01f31d5874d661d38e6839ba1e39c1b3358d9a359a6b00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.l.r.l.r.r pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrllrlrrl pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrllrlrrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.l.r.l.r pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrllrlrl pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrllrlrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.l.r.l pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrllrll pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrllrlr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1d2ae6c7c3ae68685ab59b4a26ad6b49a8a2d2f69a1d639a1e8e6b06cad35a6b06cd935968d99a9ad0e1b3358d68d9a6b0ea359a6cd11e39a366c359a6c8d69b1acd1ab0d669b269ab307546ad5a2ce53669a96a6ad09ab52d35359a6b0baa42
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrllrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1ead2a54
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrllrrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1e6c7360de1b2d90dc672e4c3cd8e6c1e3c365b21ce3365b260d969a9b334d60e6c6cd86d46b4b5931b346cd8d9a356365a98d99a1d50
  decide +kernel
