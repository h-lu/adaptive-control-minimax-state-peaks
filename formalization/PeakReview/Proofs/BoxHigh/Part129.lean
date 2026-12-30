module

public import PeakReview.Proofs.BoxHigh.Part128

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7702 leaves, numbered 999806 through 1007507 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrllrlrrrrrlllrrrrrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x7e878367633c6e23761d9b0e7180d9bada0ece6c1e3c3a8379c6e0771e0e71ad366807a3769cd80f1cf38db00e785c9ab5a2c78e36a357344e6c7361c6d480
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlllrrrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.r.l.l.r.l pass_llllrrrrrrllrrllrlrrrrrlllrrrrrllrll pass_llllrrrrrrllrrllrlrrrrrlllrrrrrllrlr

theorem pass_llllrrrrrrllrrllrlrrrrrlllrrrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1e3e0
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlllrrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.r.l.l.r pass_llllrrrrrrllrrllrlrrrrrlllrrrrrllrl pass_llllrrrrrrllrrllrlrrrrrlllrrrrrllrr

theorem pass_llllrrrrrrllrrllrlrrrrrlllrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.r.l.l pass_llllrrrrrrllrrllrlrrrrrlllrrrrrlll pass_llllrrrrrrllrrllrlrrrrrlllrrrrrllr

theorem pass_llllrrrrrrllrrllrlrrrrrlllrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x79bf83c0737c7c00f1e1dc78399ad3668399b36399b907398f874c36a0f8f06cd9b1b3c6c81b371da3711bb83cf06e380e6f078e766d01cad399726d2c00
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlllrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.r.l pass_llllrrrrrrllrrllrlrrrrrlllrrrrrll pass_llllrrrrrrllrrllrlrrrrrlllrrrrrlr

theorem pass_llllrrrrrrllrrllrlrrrrrlllrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1f474eb9a07379b1b803f307876c3671367866d48f34e6c1e3c3878e356b43669b36103e1e1d73439e139e176688ee37b01e38d9a9ccda0733669e3378839b1f383cc7a07a54074f34e6c0f34e6c1e3c3ac0de6c73e01e6f06f9c03c71e364d5a3b8678db100ecd156cdc8e7630ea356ad1355ce4d6c585d480
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlllrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.r pass_llllrrrrrrllrrllrlrrrrrlllrrrrrl pass_llllrrrrrrllrrllrlrrrrrlllrrrrrr

theorem pass_llllrrrrrrllrrllrlrrrrrlllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r pass_llllrrrrrrllrrllrlrrrrrlllrrrrl pass_llllrrrrrrllrrllrlrrrrrlllrrrrr

theorem pass_llllrrrrrrllrrllrlrrrrrlllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.r pass_llllrrrrrrllrrllrlrrrrrlllrrrl pass_llllrrrrrrllrrllrlrrrrrlllrrrr

theorem pass_llllrrrrrrllrrllrlrrrrrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.r pass_llllrrrrrrllrrllrlrrrrrlllrrl pass_llllrrrrrrllrrllrlrrrrrlllrrr

theorem pass_llllrrrrrrllrrllrlrrrrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r pass_llllrrrrrrllrrllrlrrrrrlllrl pass_llllrrrrrrllrrllrlrrrrrlllrr

theorem pass_llllrrrrrrllrrllrlrrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l pass_llllrrrrrrllrrllrlrrrrrllll pass_llllrrrrrrllrrllrlrrrrrlllr

theorem pass_llllrrrrrrllrrllrlrrrrrllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x768dc636668f2e473c386ccd0d696b48e5b26731ac6cb64cd98d61ab50d65ac99c8dcb1b4d346b3346d358d9a1ad2d646accd635a3669b0d5a86b2d64cd983ad3435a5ad345d49a9acd3668cd598d684d65ac972359a6b1acd86cb1b34d4d1ab33586cb34d636686b4d359a1ab3358d68d69b0d5a86b2d64cd90ea8eb4d156b34d933564d44
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1d4
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1e6c7360f1e1b34d90f1e1b2d46cd35343cd3473361b34d60d9a6a69b26b346b34d60d9b1b346ac6cb346accd61ab3358d9a1ab4d6683659a6b1b346b34d61acd8d91ad363668d8369b31acd1b34d61acd8d986cd358d668d586b36364d8d59836b459ca6acb4d60d5a6b1ad361c6d49ab52d1b34d4d364d66870d669a9b1ab31acd1acd8d61ab5a1ab35359b08
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrllrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x6d5a2ce5359a6cd1726acb0b64eb34535666a6cd1b34d61b51ab4d9a26cd3533642f2b44
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrllrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x72b4d5b52cd459b52c2
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrllrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1b568
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrllrlrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.l.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1f1bd80dc6cd366b039e1e335a3a6c6cd07c3b1a371cd8356b340f370e6c1e3c39a6cd1cd3581e3c39a6b1b360dc6d1b361acd350356b5166d4b1ad358d69b0e36a4d5a96839b1ce6871ab5689b3535a6b0b91b8e68dc6c3569b34359a9acd86359b1b31b1ab21b50dd1cd86e39a1acd6359a1b34d635a6c36a1ad363668d58d99a986cd8d9a3658d9a6a68d599ac1ab4d59a86ad92cd9636669ad0e0
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrllrlrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.l.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1e70d8e6d46ce688f8f06cdad06cd69b360e6c73c61c0d5cad0da56a6d39a2e4dad16139b1cd871b526b4d9b28b91cec63d876360d5cad0d69b935613c6c9ab46cd35a1c6ad5a21c6ae5688
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrllrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.l.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.l.r.r.r.r.r pass_llllrrrrrrllrrllrlrrrrrllrllrlrrrrrl pass_llllrrrrrrllrrllrlrrrrrllrllrlrrrrrr

theorem pass_llllrrrrrrllrrllrlrrrrrllrllrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.l.r.r.r.r pass_llllrrrrrrllrrllrlrrrrrllrllrlrrrrl pass_llllrrrrrrllrrllrlrrrrrllrllrlrrrrr

theorem pass_llllrrrrrrllrrllrlrrrrrllrllrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.l.r.r.r pass_llllrrrrrrllrrllrlrrrrrllrllrlrrrl pass_llllrrrrrrllrrllrlrrrrrllrllrlrrrr

theorem pass_llllrrrrrrllrrllrlrrrrrllrllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.l.r.r pass_llllrrrrrrllrrllrlrrrrrllrllrlrrl pass_llllrrrrrrllrrllrlrrrrrllrllrlrrr

theorem pass_llllrrrrrrllrrllrlrrrrrllrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.l.r pass_llllrrrrrrllrrllrlrrrrrllrllrlrl pass_llllrrrrrrllrrllrlrrrrrllrllrlrr

theorem pass_llllrrrrrrllrrllrlrrrrrllrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.l pass_llllrrrrrrllrrllrlrrrrrllrllrll pass_llllrrrrrrllrrllrlrrrrrllrllrlr

theorem pass_llllrrrrrrllrrllrlrrrrrllrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x74ab95a6ad5a2cd945c9b568a2d2d9666a6ad1acd35871ab5a26b34d92e46b36364d8d59359a1d1ab55a89ab35359b0ba90
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrllrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1cf0f31d61b4d661d8d8d9b03e61d8da1ba39b06cd358d668d669ac0dd874d86e39a1acd358d66c1b358d9a3669b0d669b20f1e1cd8d6369b06e39a366c359b1b21b36366c3666a359a6a683666c6b46b4d86cd351acd8d93561b34d4cd986cd3534d66359a0dac6b346ccd86cd8d686cd36359a1acd358d66c3669a86b4d8d9a3563659a1ad363668d58d9668d599ac1ab33535a3669ac0
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrllrrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x6cd8d9b0d99a8d669a9b0d9669ac3666a69ac6b34355a9acd83565a6b1b34d870d669ac6b346ac6cd352359a6b1acd86cb51acd35346cb34d60
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrllrrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x6cf1e6c736079b1cd0f1e1b34d41d8f34d0f2c734d03e1d8f3639a07b0ec7581e3c366c6cd0d9b1b346cb0d9b1b26b1ab30f1c6ac6acd1b33603d8770f2c1ec3b1b41e38d58d9a6a68d599ac3599ac6cd079a68f1c6ac39a69b30da6b31acd0d99b1ad1ad3603c7876368da6b0e9b1b341ec3b1b0dc7360d666b1ad1b34d81ba39b0dc6d0d9a6b1acd0d9b1ac6b361b34d40
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrllrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r.r.l.r.l pass_llllrrrrrrllrrllrlrrrrrllrllrrrlrll pass_llllrrrrrrllrrllrlrrrrrllrllrrrlrlr

theorem pass_llllrrrrrrllrrllrlrrrrrllrllrrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1f0f1e6c73603d8770f34d03e1e1cd358d9b0738da366c3669a873363668d58d9a6a6878f0d963669a9a35666b03ce639b07c3c369b1b341e3c3669b2366c6cd1ab079b1c8f1c6ac39a6c6acc1acd8d9358d598d99a3599b1ad03cd8e6878f0d96878e35635668758d9a3599ac1ab3358d9a3669ac1b34d4d3566359a359b1ac35a6c6cd03e61d8da1e8e6c1acd358d9a359a6b0763598d66c366c6b435a6c6cd06cd63668d9a6c359a6a359b1b346ac0
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrllrrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1bf83ee00fdc0fb01b8ec79b1c879a68e66c1e63ac369b300ddec1cdc079b873703c7874d8d9a39a6b00
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrllrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r.r.l.r.r pass_llllrrrrrrllrrllrlrrrrrllrllrrrlrrl pass_llllrrrrrrllrrllrlrrrrrllrllrrrlrrr

theorem pass_llllrrrrrrllrrllrlrrrrrllrllrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r.r.l.r pass_llllrrrrrrllrrllrlrrrrrllrllrrrlrl pass_llllrrrrrrllrrllrlrrrrrllrllrrrlrr

theorem pass_llllrrrrrrllrrllrlrrrrrllrllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r.r.l pass_llllrrrrrrllrrllrlrrrrrllrllrrrll pass_llllrrrrrrllrrllrlrrrrrllrllrrrlr

theorem pass_llllrrrrrrllrrllrlrrrrrllrllrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x6ab569acd172728
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrllrrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1e6c7360f1e1cd3636683c786cd8d91b363668d583cd8e61e38d58734d8d598359b1b346ac6acd1b3361ab3358d68366c6cd86cd351acd364d86cb4d3586cd3534d98d6686ad358d66c0d9a6a6c6acc6b361acd8d61ad3636686b34d6359b0d5a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrllrrrrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r.r.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1bb0e6c371cd835a69b34d0d9b31ad1b34d61aad90d696b4d19ab52371b473361acd351acd8d9a3561b34d4cd660d56cb4d0d9a69acd19ab526a6acd358d684
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrllrrrrllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r.r.r.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x7c3b1da0f61d8da0d95a9ccb93560dc9b2c76364d99a1c3ac7331b3351b4d636686ad5a1b2b535a6c23761d361b8e686b34d6359b06cd63668d9a6b0d5b21b34d6359b0d968d9a6a68356d4b350
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrllrrrrllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r.r.r.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1fb06f980dc78ced1ce23b1d86d8d980e78770eb4366cc3b1b46cd607b0f31b60dd874d83999b26ad1acd3580f37439b81e3c3b1b46cd873635a078f0e6c6cd1cd358371cd1b8d86b4d8d9a03c6c9ce2e475a39a4d666a1c6ae5689cab5a6b0b91b4d6359a3669ac3569b34359b1acd1c359b1b271ab20
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrllrrrrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r.r.r.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r.r.r.l.l.r.r.r pass_llllrrrrrrllrrllrlrrrrrllrllrrrrllrrrl pass_llllrrrrrrllrrllrlrrrrrllrllrrrrllrrrr

theorem pass_llllrrrrrrllrrllrlrrrrrllrllrrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r.r.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r.r.r.l.l.r.r pass_llllrrrrrrllrrllrlrrrrrllrllrrrrllrrl pass_llllrrrrrrllrrllrlrrrrrllrllrrrrllrrr

theorem pass_llllrrrrrrllrrllrlrrrrrllrllrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r.r.r.l.l.r pass_llllrrrrrrllrrllrlrrrrrllrllrrrrllrl pass_llllrrrrrrllrrllrlrrrrrllrllrrrrllrr

theorem pass_llllrrrrrrllrrllrlrrrrrllrllrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r.r.r.l.l pass_llllrrrrrrllrrllrlrrrrrllrllrrrrlll pass_llllrrrrrrllrrllrlrrrrrllrllrrrrllr

theorem pass_llllrrrrrrllrrllrlrrrrrllrllrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1e398f7076383b4a8dc9ca7a8e6d1369684da69cd3617548de61d8d86e8e6b06b33535a359a6b06d8d66359b0e66c6b4355b341ccd358d9a6b0d8d65b260f52a3ca956ad358d66c38da935651355ad345371cd1ccd86b363646b4d8d9a3561acd364d8d5986cd8d9358d598d99b06b2d353669b06ccd4d364d668d669ac3a86cd34d69a33596c90
  decide +kernel
