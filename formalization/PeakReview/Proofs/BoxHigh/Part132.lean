module

public import PeakReview.Proofs.BoxHigh.Part131

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7902 leaves, numbered 1023357 through 1031258 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrllrlrrrrrllrrlrllrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.l.l.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1f0ec79cc73603dc1e7837363903c7c1cd8d9a39a6b06e39a366c35a6c6cd06e368d9b0d9a6a359b1b26ac1e3c3669b2366c6cd1ab0d9a6a69ab303cdc39cc1e3c39b1ac6cd81f0f0da6c6cd0e66c6cd86ccd41b9b1cd0f1b86cd350dc7346ac6cb4d06cd358d668d58d9a6a635669a8d9669ac6b340
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrrlrllrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.l.l.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1b8e77b07374079ba1cdc0f1e1d8d8d9a39b1ad01cf370e6c0f3639b07c3c39a6c6cd00f1cf370e6e01f0ec79b1cd8078f0f19ae474d366839d8d1ba39b06ad5a0dd1d361b8e686acd4d66c1b34d68d9a6c360f1e1cd8d6369b06e39a366c359b1b21b36366c3669a8d669a9b00
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrrlrllrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.l.l.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.l.l.r.l.l.r.r pass_llllrrrrrrllrrllrlrrrrrllrrlrllrllrrl pass_llllrrrrrrllrrllrlrrrrrllrrlrllrllrrr

theorem pass_llllrrrrrrllrrllrlrrrrrllrrlrllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.l.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.l.l.r.l.l.r pass_llllrrrrrrllrrllrlrrrrrllrrlrllrllrl pass_llllrrrrrrllrrllrlrrrrrllrrlrllrllrr

theorem pass_llllrrrrrrllrrllrlrrrrrllrrlrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.l.l.r.l.l pass_llllrrrrrrllrrllrlrrrrrllrrlrllrlll pass_llllrrrrrrllrrllrlrrrrrllrrlrllrllr

theorem pass_llllrrrrrrllrrllrlrrrrrllrrlrllrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x7b0ec79b1cd03dc1e636b03c786cd8d9a1b363668d961b36364d58d59878e3563659a3599b03cd8e6c1e3c3669b21e3c365a8d9a6a6c1b9a68e69b0d669ac1b34d4d366359a359a6b03734d1e363561b4d34d986d8d66359b06ccd8d68d69b06cb34d63668d669ac359b1b20
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrrlrllrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1e6e1cdc0f1e1d363668e69ac0f1f073635a369b06e39a399b0d66c6c83ce639b078f0d9b1b341e3c3669a8d9b1b26ac0d9ac6cd1b34d61acd3646b363668e1b34d4cd591acd364d8d598d66c0dd1cd86e39a1b34d6359a1b34d6359b0d69a86b4d8d9a3563666a686cd8d9a3658d9a6a68d59a6b06cb353569ac0
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrrlrllrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x78e76ec1cdc03c78f370e6c0371e33c6c8ec761b4d607c3b1e0f61d8d8395a6cb3507b0ec6d0dd1cd8365a6b1acd3583b1b26b346cd8d686d681e3c3a6c6cd1cd3583747361b8e686cd358d668371cd1b361acd8d91ad363668d580fd836ec073c3b19cd91d8d8d9a81e3c3b1b46cd61d3636683d874d86e39b06cb4d63669b01e6e1cd83c787363668e69ac0f1e1cd358d9b06e368d9b0d9a6a06d3658e6c9ab438da93569acd1723669ac6b4d86ad46ad3649b33533640
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrrlrllrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l.r pass_llllrrrrrrllrrllrlrrrrrllrrlrllrlrlrl pass_llllrrrrrrllrrllrlrrrrrllrrlrllrlrlrr

theorem pass_llllrrrrrrllrrllrlrrrrrllrrlrllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l pass_llllrrrrrrllrrllrlrrrrrllrrlrllrlrll pass_llllrrrrrrllrrllrlrrrrrllrrlrllrlrlr

theorem pass_llllrrrrrrllrrllrlrrrrrllrrlrllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1bf0fc03f83ee01cf0e79b8736079b878d83e1e1cd358d9b01d8f3639b0373639a1e370d968039fb81cde601dbe30737603c7879c3734d0dac72cd0ec6d1ccd600
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrrlrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.l.l.r.l.r pass_llllrrrrrrllrrllrlrrrrrllrrlrllrlrl pass_llllrrrrrrllrrllrlrrrrrllrrlrllrlrr

theorem pass_llllrrrrrrllrrllrlrrrrrllrrlrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.l.l.r.l pass_llllrrrrrrllrrllrlrrrrrllrrlrllrll pass_llllrrrrrrllrrllrlrrrrrllrrlrllrlr

theorem pass_llllrrrrrrllrrllrlrrrrrllrrlrllrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.l.l.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x79b87360f1e1cd358da6c0f1e1cd3636686cd8d9b0d9a6a0f3639b078f0d9a6a1e38d58d99a9a0d9a6b1acd871ab526acb46cb34d6359a0dc7346cd86ad3646b4d8d9a386b34d4d8d591b36364d635663666c1ab59a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrrlrllrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.l.l.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x78e79b873700f1e3cd8e6c039e1ad369ac1cd8e7343873a68dc734356ad0d5a6b4d611e3c39a6b46d360dc7346cd86ad4366c6cd86cd351acd353603b8e6c1cf0d69b35078f0da6b1cd358367346e39a1b5a079b87360f1e1cd358d9b03c786cd8d9a1b363668d9606d68b394d669b345c9ab2c0
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrrlrllrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.l.l.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.l.l.r.r.l.l.l pass_llllrrrrrrllrrllrlrrrrrllrrlrllrrllll pass_llllrrrrrrllrrllrlrrrrrllrrlrllrrlllr

theorem pass_llllrrrrrrllrrllrlrrrrrllrrlrllrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.l.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1cde780e6f8f00d726b68b1b36a367344e6c7361c6d483b8726ce36d11e78366d0dc6b3668734e6c306d5a0f8f06cd5ad06e3669ccda0e6c73c61b41fc1b740e786cd8e69ad03c787634d9a39b1ad06e8e9b0dc7343569acd01b4ad4d69acd45c9b5a2c1b4e6c2e4d5ad1639b1b8e686d46ad66a26b358d9a6c38da90e0
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrrlrllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.l.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.l.l.r.r.l.l pass_llllrrrrrrllrrllrlrrrrrllrrlrllrrlll pass_llllrrrrrrllrrllrlrrrrrllrrlrllrrllr

theorem pass_llllrrrrrrllrrllrlrrrrrllrrlrllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1be3e03f0f81b37c781f1be039e1ad366b01cee39b80f370e6e078f0e69ad1cd35800df87d807f06f700e7878f370e6c0f3639b078f0d9b1b340ec79b1cd06e69a3c6c6ac00
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrrlrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.l.l.r.r.l pass_llllrrrrrrllrrllrlrrrrrllrrlrllrrll pass_llllrrrrrrllrrllrlrrrrrllrrlrllrrlr

theorem pass_llllrrrrrrllrrllrlrrrrrllrrlrllrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.l.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x7e1f03673e36e03bd0e6e078f0f1a6b4734d680e79b8736079b1cd83c78734d8d9a00d9cf370e6c0f370e6c1e3c39a6b1b3603c79b1cd81e6c7343c786cb501e3c79b1cd80f61d8f363903c787363668e69ac1b8e68dc6c359a6cd06e368d9b0d669a8d66c6cc6ac1e3c3669b2366c6cd1ab0d9a6a69ab300
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrrlrllrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.l.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x7c7836ee0f3c1cda0df1e07c78371ad3668039be3c0fc3ec06cd9b1e3372037f06f601dec1cdc0e78763366a3a6c6cd00737c7d803c73b7439b80366b3668734e6c31ce63e1d8c36a35a6ce511bc366c763366a0e78c7c3a686d683d876361b8e6c1cad35a6c1b4d58d9a6b0e00
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrrlrllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.l.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.l.l.r.r.r.l pass_llllrrrrrrllrrllrlrrrrrllrrlrllrrrll pass_llllrrrrrrllrrllrlrrrrrllrrlrllrrrlr

theorem pass_llllrrrrrrllrrllrlrrrrrllrrlrllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x78f0
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrrlrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.l.l.r.r.r pass_llllrrrrrrllrrllrlrrrrrllrrlrllrrrl pass_llllrrrrrrllrrllrlrrrrrllrrlrllrrrr

theorem pass_llllrrrrrrllrrllrlrrrrrllrrlrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.l.l.r.r pass_llllrrrrrrllrrllrlrrrrrllrrlrllrrl pass_llllrrrrrrllrrllrlrrrrrllrrlrllrrr

theorem pass_llllrrrrrrllrrllrlrrrrrllrrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.l.l.r pass_llllrrrrrrllrrllrlrrrrrllrrlrllrl pass_llllrrrrrrllrrllrlrrrrrllrrlrllrr

theorem pass_llllrrrrrrllrrllrlrrrrrllrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.l.l pass_llllrrrrrrllrrllrlrrrrrllrrlrlll pass_llllrrrrrrllrrllrlrrrrrllrrlrllr

theorem pass_llllrrrrrrllrrllrlrrrrrllrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1ec3b1bc73bdc0e6f8f001e3c79bb07374003dc1e7837b0ec6f1ce1e3980f7079e0dcd8e6800
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.l pass_llllrrrrrrllrrllrlrrrrrllrrlrll pass_llllrrrrrrllrrllrlrrrrrllrrlrlr

theorem pass_llllrrrrrrllrrllrlrrrrrllrrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1e3ce7f306dd803c73cdc39b003e39e6e873700f1e3cd8e6c01f83ec0edd839b81e3c3cc6d1b4d61d3636681e3c3a731acd1cd35837473586e39a1b34d6359a079b87360f1e1cd358d9b03c786cd8d91ccd8d9a35600
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrrlrrlrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.r.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1fb07dc0371e3cd8e6c0f3639b078f0d9a6a0ec79a686e58e69a039e1dc3cd8e60dcd34734d83cc6d61b4d981ee0f386e583798763683c71ab1b34d4d1ab33586b34d636680
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrrlrrlrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.r.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x7e1f0366fd837b00ef60e6e81cf0ec7586d3661d8d8d9b00e79b873701e6e1cd83c7c1cd8d68da6c00d9cf37439b80f3639b078f839b1ac734d603c79b1cd81f1b1cd83c786cd8d901e3c79b873980f61d8f3639b00f1e1d8da366c39b1ad06ec3a6c371cd0d669ac6b3606e39a371b0d69a6cd0d9a6b1acd86ad41f0f0e69b1b34366c6cd86cd350d9b1b346ac6cb4d00
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrrlrrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.r.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.r.l.r.l.l.l pass_llllrrrrrrllrrllrlrrrrrllrrlrrlrllll pass_llllrrrrrrllrrllrlrrrrrllrrlrrlrlllr

theorem pass_llllrrrrrrllrrllrlrrrrrllrrlrrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1e3e0
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrrlrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.r.l.r.l.l pass_llllrrrrrrllrrllrlrrrrrllrrlrrlrlll pass_llllrrrrrrllrrllrlrrrrrllrrlrrlrllr

theorem pass_llllrrrrrrllrrllrlrrrrrllrrlrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x79bf0fb00739fce06dd800
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrrlrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.r.l.r.l pass_llllrrrrrrllrrllrlrrrrrllrrlrrlrll pass_llllrrrrrrllrrllrlrrrrrllrrlrrlrlr

theorem pass_llllrrrrrrllrrllrlrrrrrllrrlrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1cf37c7c039bf0fb000
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.r.l.r pass_llllrrrrrrllrrllrlrrrrrllrrlrrlrl pass_llllrrrrrrllrrllrlrrrrrllrrlrrlrr

theorem pass_llllrrrrrrllrrllrlrrrrrllrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.r.l pass_llllrrrrrrllrrllrlrrrrrllrrlrrll pass_llllrrrrrrllrrllrlrrrrrllrrlrrlr

theorem pass_llllrrrrrrllrrllrlrrrrrllrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x6c
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.r pass_llllrrrrrrllrrllrlrrrrrllrrlrrl pass_llllrrrrrrllrrllrlrrrrrllrrlrrr

theorem pass_llllrrrrrrllrrllrlrrrrrllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.r pass_llllrrrrrrllrrllrlrrrrrllrrlrl pass_llllrrrrrrllrrllrlrrrrrllrrlrr

theorem pass_llllrrrrrrllrrllrlrrrrrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l pass_llllrrrrrrllrrllrlrrrrrllrrll pass_llllrrrrrrllrrllrlrrrrrllrrlr

theorem pass_llllrrrrrrllrrllrlrrrrrllrrrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1ccd8e731ac3a8d56b4d13968e6cc6b46cda635a1ab51ad34d69a31b3342d56ad4b4d44
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrrrllllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.l.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x6
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrrrllllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.l.l.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x77b073740f1e1d8db0d9ac8ec6d1ccd80f1e1cd8d68e6b1ad06ec39b0dc73435a69ad340f370e73078f839ac6cd1cd3581f0f0e69ac6cd839c6c6cd86cd35039b26b46d3663668746ab59a89ab529b34d6359b0d96a359a6c9c365a99c83761d8da1bb0e9b06d2d35359a6b06d8d936668d9ac6cd0ea1ccd635a3669ac3b235a69b3446e39a399b0d66c6cd0d9a6b1acd1ab0d66c6c9ab1ab341ab5659a8366c6cd86d1acb5931b3473363668d58d96a6366687591ad4b4d4d99a6b08
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrrrllllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.l.l.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x7b0e71399748f8f81b8d5ccdc81cd5ccd839b1e3987540f52a3a55cd8f878d83ca8d5b93651356e4d45c84e95734e6c38d5b24d685e548
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrrrllllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.l.l.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.l.l.l.l.r.l.r pass_llllrrrrrrllrrllrlrrrrrllrrrllllrlrl pass_llllrrrrrrllrrllrlrrrrrllrrrllllrlrr

theorem pass_llllrrrrrrllrrllrlrrrrrllrrrllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.l.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.l.l.l.l.r.l pass_llllrrrrrrllrrllrlrrrrrllrrrllllrll pass_llllrrrrrrllrrllrlrrrrrllrrrllllrlr
