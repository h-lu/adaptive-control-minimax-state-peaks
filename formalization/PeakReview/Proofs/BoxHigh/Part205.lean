module

public import PeakReview.Proofs.BoxHigh.Part204

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7570 leaves, numbered 1587863 through 1595432 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrrlrllrrlllllrrlrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1b366d1b3c6a0e731cd86ad5a0e6f07379c06cb394dc9b62c1b93658ec6c9ace436837b0e9c39bb01cdd837a0d9cb1e39371681bd83c3b46e2738e3647678399c366b5a1b4e6883cc7876c35b11bad83ccdc1e38e06b4da59ca036a59ca72b4d9672c33935ad160
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllllrrlrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x6f8f03e386b78770d47b0e9da00de61d8dcdd9b039be3800e7c1bd06b4d9b2c1b358f19b4387633c6d237875b0e710d5ab435a6cb394478f0f1b26ae47633b46d8836763711bb0f386b81ab95a0dd7079e0d9b507cc3cc769cd01b4b394d9e19c9ab5a2c1ccce4d6d1636d1ad89cd370e3690da80
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllllrrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.l.r.l.r.r pass_llllrrrrrrllrrrlrllrrlllllrrlrlrrl pass_llllrrrrrrllrrrlrllrrlllllrrlrlrrr

theorem pass_llllrrrrrrllrrrlrllrrlllllrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.l.r.l.r pass_llllrrrrrrllrrrlrllrrlllllrrlrlrl pass_llllrrrrrrllrrrlrllrrlllllrrlrlrr

theorem pass_llllrrrrrrllrrrlrllrrlllllrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.l.r.l pass_llllrrrrrrllrrrlrllrrlllllrrlrll pass_llllrrrrrrllrrrlrllrrlllllrrlrlr

theorem pass_llllrrrrrrllrrrlrllrrlllllrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x770e737c780f1cf8f800d9e39f1f00f1e36f0e6c01cdd839bb80f8f06e3787636c1bb0e9cc073c3761d8e61b8e6c0e73a1e39c1b4d63668d669ac07e1bc0f1e1b8e6c39c6c0f1e1ce368da6c1b8e68d9b0d66c6cc00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllllrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1d8dcdde8780e6f8e00dcdf1c0e6f8f006f0db83e3c1cce9da1da6c39e1c1bb383e3c1ccdad00733771e0771e0e66b4d9b01be383c9b9b1cd803d1cf3639c073771c078e36a356d139a7361c6d235ad39b073639b0e1cd8dc356b435a6cd101e78366f383cc79a73603d1cecd00d9e39dc6c0de1d8dac073760e6ec0f363706e3c356a1e38d58d969a1b5a399b0d9a6b000
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllllrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.l.r.r pass_llllrrrrrrllrrrlrllrrlllllrrlrrl pass_llllrrrrrrllrrrlrllrrlllllrrlrrr

theorem pass_llllrrrrrrllrrrlrllrrlllllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.l.r pass_llllrrrrrrllrrrlrllrrlllllrrlrl pass_llllrrrrrrllrrrlrllrrlllllrrlrr

theorem pass_llllrrrrrrllrrrlrllrrlllllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.l pass_llllrrrrrrllrrrlrllrrlllllrrll pass_llllrrrrrrllrrrlrllrrlllllrrlr

theorem pass_llllrrrrrrllrrrlrllrrlllllrrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x6e731cd839c6f06b4d9a837a1e1b3658f1b26ae41e3368d9d8dc436a0dcdd839bce01e3783726ac76393667207c39b83b8731b36a35a4798d9b0d9a6cc0e761e6367073b0db1b3072b4d659ac035ad1672c6ce535c9b4b0e364d5cb345a0d9a9b361c6c9ab95a2d1b39c8e787636436b4359cb344d9672c6ccd9356871b521b50
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllllrrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x6f8e0f31b66c73603761d8dcd8e6e00dc786c6d626b4d9b0ce478f0d69b343669b3618d9b46cf1a1b51ab568835acd9a1b4e6c31cd8e70da8d5ad11b9b1cd839c6e1b50dc7c1ad367286cd366c381ace59a0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllllrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.r.l.l.l pass_llllrrrrrrllrrrlrllrrlllllrrrllll pass_llllrrrrrrllrrrlrllrrlllllrrrlllr

theorem pass_llllrrrrrrllrrrlrllrrlllllrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x74ed83b4dc1cf0e0dd9e07c78399ab5a03966a6ce68b4da960d7169b52c78e38da4d69cd1721b0f1c6d686b4d9a26cd8e6c38da91ad9a6cd839b1cd86c39b1cf81ab5a1ad366ac306ae56872b4dad1672c30
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllllrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.r.l.l pass_llllrrrrrrllrrrlrllrrlllllrrrlll pass_llllrrrrrrllrrrlrllrrlllllrrrllr

theorem pass_llllrrrrrrllrrrlrllrrlllllrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1e636f383cc6d6d03d1bcd39c00de8e9e6c7380e6ef0f00737c7037a0f34e6c1ce370e1b8f0d5ad0d69b3461e71b83c786b36683c71b36366d06cd8e730da803b1b9bb8f01cde7801ce6f8e0739f1e00de1cdc1f1c399b36366d0366cf1a8f61d381cd8e6ec0d5a6ce503e3c1b3c74c6f0f1b806cdc78db41bb0ec6d039bb0739d81b8e4d9636c6c9acd000
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.r.l pass_llllrrrrrrllrrrlrllrrlllllrrrll pass_llllrrrrrrllrrrlrllrrlllllrrrlr

theorem pass_llllrrrrrrllrrrlrllrrlllllrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x7e1bc0f1e1d3cd39b03cd8e706e3c356b40e79c6e07786f039e1b36399b9003c7873ce37a03bd0f81e3c3b19ce473c3b46e2039f86de01b78737603c7873b60f39a1e3c383c6e69a1b58d9a006ec3b1b9bc1cddc00dd87637379c0f1cec00f1c6cd4e66c1b363678d43686e3b1a8f61d370359b2cd439669b4d961878f0e678d91cf0dada1ce20de1d8d1bb0ec6da06ad3659ca0dd87636b41bb83cc73581ce2e4da963c66c6c9b3341b8d939c5c8dac6cd31acd350dac00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllllrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1e6f8f01be603c787670e71c399b51ada23e386b6d0769cd839b1b8700f1c7c70d6b4e683cd8e73073639c36b40e9e6c736079b1cde0378786cd4dc9ab006ee3c0ee3c1ccd69b36037c70798d6cda3c74c039a7361c6d26b3668b4738dc356b435a6cd1366c6ce721b1b5880
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllllrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.r.r.l pass_llllrrrrrrllrrrlrllrrlllllrrrrll pass_llllrrrrrrllrrrlrllrrlllllrrrrlr

theorem pass_llllrrrrrrllrrrlrllrrlllllrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1b760e6ec0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.r.r pass_llllrrrrrrllrrrlrllrrlllllrrrrl pass_llllrrrrrrllrrrlrllrrlllllrrrrr

theorem pass_llllrrrrrrllrrrlrllrrlllllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.r pass_llllrrrrrrllrrrlrllrrlllllrrrl pass_llllrrrrrrllrrrlrllrrlllllrrrr

theorem pass_llllrrrrrrllrrrlrllrrlllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r pass_llllrrrrrrllrrrlrllrrlllllrrl pass_llllrrrrrrllrrrlrllrrlllllrrr

theorem pass_llllrrrrrrllrrrlrllrrlllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r pass_llllrrrrrrllrrrlrllrrlllllrl pass_llllrrrrrrllrrrlrllrrlllllrr

theorem pass_llllrrrrrrllrrrlrllrrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l pass_llllrrrrrrllrrrlrllrrllllll pass_llllrrrrrrllrrrlrllrrlllllr

theorem pass_llllrrrrrrllrrrlrllrrllllrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x6ad4b9356359a6b0e36b44d5a6c972359b1b26ac6acc6ccd0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x739b1cc39b1cd1b2c39a69b1ab30d9ab1acd1acd835669ac6cd1b34d83666a69b31acd1acd3586b4d8d9a0d66c6b1acd86cd351acd8d93560
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrllllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1b8da399b0d66c6c8d66c6cd1ab0d9a6a6c6b30d9a6a6c6acc6b360d599ac6cd1b34d83659a6b1acd1acd3586b4d8d9a0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrllllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1dbc1cdc0f1e1ce8da6b0e9b1b340f1f074d8d9a39a6b06e39b0dc6c3669b1acd0373639b07c370e69ac6cd81b8e6c366c6c8d9b1b346ac0ec6cd1b3361cd8d686cd358d6686b34d6359b0d9a6a1ad363668d58d969a1b34d8d9a3658d9a6a68d59a6b03761d361b8e686ccd8d68d9a6c1b4d63668d9a6b0d66c6cd06cd358d66c3669a8d669a9b0738d8d9b0d9a6a359b1b26ac365a69b306b34d9363564d99a3666c6b40
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.l.l.l.r.r pass_llllrrrrrrllrrrlrllrrllllrllllrrl pass_llllrrrrrrllrrrlrllrrllllrllllrrr

theorem pass_llllrrrrrrllrrrlrllrrllllrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.l.l.l.r pass_llllrrrrrrllrrrlrllrrllllrllllrl pass_llllrrrrrrllrrrlrllrrllllrllllrr

theorem pass_llllrrrrrrllrrrlrllrrllllrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.l.l.l pass_llllrrrrrrllrrrlrllrrllllrlllll pass_llllrrrrrrllrrrlrllrrllllrllllr

theorem pass_llllrrrrrrllrrrlrllrrllllrlllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x7363668d963666a68d599ac35666b1b34359a6b1acd83666c6b46b4d86b34d43669b1b346cb1b34d4d0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrlllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x73760e6e836b1b346ccd61b4d636683b1b58734d9874d98d6686ccd8d68d69b03b1b31acd87363586cd36359a1acd358d66c3669a83c73878d86cd358d668736358d9b0d9a6a1b4d8d9a3563659a0d669ac6b361ad351acd35386cb34d46cb4d366359a0d669ac6cd1b34d61acd8d986b4d8d9a3561acd353635661acd364d58d59a359b06cb3535a6b0359b1b346ac6cb346b33586accd636686b34d6359b06b36358d66c356a0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.l.l.r.l pass_llllrrrrrrllrrrlrllrrllllrlllrll pass_llllrrrrrrllrrrlrllrrllllrlllrlr

theorem pass_llllrrrrrrllrrrlrllrrllllrlllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x78f0ec6e6c7341b9b1c8f1b1ab076372c39b1acc0de781f1c36734d41bcc3b1b341e3c3669a8d9a6c9ab0d9669ac35a69ac6b340de61d8d9a1ce8e9ac1b34d8d598d66c359b1ac1b35639668d99b0d99b1ad0d669ac6b340
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrlllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1bb0ee1b9cc7360379e07c7836734d40f1e1ce39a39a6b06e39b0dc6c3669b1b341b8da366c359a6a359b1b26ac1e3c366c6c8d9b1b346ac3669a9a6b3037370e6c1f0f0e6c6b1b36078db0da6c6cd0e66c6cd1b2d0739b1cd0db1cd1b34d439b1c9ab1ab341b34d6359b0d9a6a3669a9b0d59a6b0d9669ac6b340
  decide +kernel
