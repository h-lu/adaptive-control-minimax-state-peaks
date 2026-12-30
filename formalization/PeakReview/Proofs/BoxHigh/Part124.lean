module

public import PeakReview.Proofs.BoxHigh.Part123

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7544 leaves, numbered 960924 through 968467 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrllrlrlrrrrrrlrrrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.r.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x7b0ee1d6d03f1e07c783b36366c036c59ca73639b0b6a4d69b345a0f1b89cf0b91da6cd0d9cd84dc7361b51ad3668870f34e6d078dc3878db0d5acd0d9a9b4d84766c6cd839b1cd86ad350e6c7346cb1b34d4d06ada59a86ad68b36a5366c6cd1c6c9b2d08fc781f1e0db34d907e30f31b6073639b0da8d69b24d9a6a66c8e69a69acc6b341b66c6cd0e6c7361b50e6c7346ac6cb4c36ac734d346b3358395a6b3506d968e69a68e59a6b0e69ac6cd0d5a6b1acd835666a6b46b4d86d40
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrrrrlrrrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.r.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x6fd83f3c00fdc0fe3c01b3b1e69cd81e6c7360f1e1ab5681e783cd8d9a0ecd8d91b639a35600dfe3c06f601df3073740e787c70db2c36c6b30ec6c733600
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrrrrlrrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.r.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.r.r.l.r.l.r pass_llllrrrrrrllrrllrlrlrrrrrrlrrrlrlrl pass_llllrrrrrrllrrllrlrlrrrrrrlrrrlrlrr

theorem pass_llllrrrrrrllrrllrlrlrrrrrrlrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.r.r.l.r.l pass_llllrrrrrrllrrllrlrlrrrrrrlrrrlrll pass_llllrrrrrrllrrllrlrlrrrrrrlrrrlrlr

theorem pass_llllrrrrrrllrrllrlrlrrrrrrlrrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x6f8fc03f83ee01cf19b91dc33b46e2037f381fc7801fe3c06fc700dc7c783b50eb4d9a1b639b0e0f8f06d9a6c86d9a6a39a726c00e6c73c61c6ad689b394dd26da2c2e47b0f38783e781f1e0dab5a03569ada2ce50da6d2c6e36d139a73617218ed46d39a273639b0e36b11b669b3439b1cd1c39b1c9ac6ac86d472b4d5a966a20
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrrrrlrrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1e3c3e3f01cd9a6cd81b3c66e4770ced46b9a20f87631ee0f3c1da81ab695a07f381bf1e00dc763371b48f3c1b86d5ad0e69cd840dc7c7836d436b4d9b073639b0e0f8f06d9a6cd06d9a6a39b1cd1ab01f8f03e3c1d69b3603f1e07c70db34d40da7345c9b5a2c73639b0e356a4d965a00
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrrrrlrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.r.r.l.r.r pass_llllrrrrrrllrrllrlrlrrrrrrlrrrlrrl pass_llllrrrrrrllrrllrlrlrrrrrrlrrrlrrr

theorem pass_llllrrrrrrllrrllrlrlrrrrrrlrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.r.r.l.r pass_llllrrrrrrllrrllrlrlrrrrrrlrrrlrl pass_llllrrrrrrllrrllrlrlrrrrrrlrrrlrr

theorem pass_llllrrrrrrllrrllrlrlrrrrrrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.r.r.l pass_llllrrrrrrllrrllrlrlrrrrrrlrrrll pass_llllrrrrrrllrrllrlrlrrrrrrlrrrlr

theorem pass_llllrrrrrrllrrllrlrlrrrrrrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x78e79bf60fcf001cddec1cdd000f1cf8e79b873603c73cd8e6800
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrrrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.r.r pass_llllrrrrrrllrrllrlrlrrrrrrlrrrl pass_llllrrrrrrllrrllrlrlrrrrrrlrrrr

theorem pass_llllrrrrrrllrrllrlrlrrrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.r pass_llllrrrrrrllrrllrlrlrrrrrrlrrl pass_llllrrrrrrllrrllrlrlrrrrrrlrrr

theorem pass_llllrrrrrrllrrllrlrlrrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.r pass_llllrrrrrrllrrllrlrlrrrrrrlrl pass_llllrrrrrrllrrllrlrlrrrrrrlrr

theorem pass_llllrrrrrrllrrllrlrlrrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.l pass_llllrrrrrrllrrllrlrlrrrrrrll pass_llllrrrrrrllrrllrlrlrrrrrrlr

theorem pass_llllrrrrrrllrrllrlrlrrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x7f83ec03f60fb806e3c7c73b760e6e01e39e6e1cd801f1cf370e6c07c3c79b1cd00fc1f701e6e1cdc0f1e1d363668e69ac0f1e1cd8d6369b06e39a366c359b1b20f3639b078f0d9b1b21e3c3669a8d9a6a6807637b0ec79b1c83dc1d8db00dec3b1d60f61d3606de60e6e83cd34734d86cd3586d358d9a003fcf01fc7801fe3c07d80f1e1e7837b0e9b0dc7340db8e68d9a1cdc39b0d9a69a83e31cd961cd35600
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.r pass_llllrrrrrrllrrllrlrlrrrrrrl pass_llllrrrrrrllrrllrlrlrrrrrrr

theorem pass_llllrrrrrrllrrllrlrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r pass_llllrrrrrrllrrllrlrlrrrrrl pass_llllrrrrrrllrrllrlrlrrrrrr

theorem pass_llllrrrrrrllrrllrlrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r pass_llllrrrrrrllrrllrlrlrrrrl pass_llllrrrrrrllrrllrlrlrrrrr

theorem pass_llllrrrrrrllrrllrlrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r pass_llllrrrrrrllrrllrlrlrrrl pass_llllrrrrrrllrrllrlrlrrrr

theorem pass_llllrrrrrrllrrllrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r pass_llllrrrrrrllrrllrlrlrrl pass_llllrrrrrrllrrllrlrlrrr

theorem pass_llllrrrrrrllrrllrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r pass_llllrrrrrrllrrllrlrlrl pass_llllrrrrrrllrrllrlrlrr

theorem pass_llllrrrrrrllrrllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l pass_llllrrrrrrllrrllrlrll pass_llllrrrrrrllrrllrlrlr

theorem pass_llllrrrrrrllrrllrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x7d4a952
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x6aab4
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrlrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x752ada5b4d17526a2d2da69ad3466ad931ad1ad34d9a68cd65b2635a1d646b4d3669a26d4b42f54a935359a6c99ab31ad1b33635a1acb591b34d359a31ab52d1ad36364d58d96635a1aad51acb5334d4d66926a2
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrlrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.l.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x7555a4
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrlrrlrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.l.r.r.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x6d2da4cd54b696a9693355aa4
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrlrrlrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.l.r.r.l.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1e7839b8da366c0e72d91cd8e6c360f8f06cd9b1b21cf0d96a39a69b03669b4d19ab531ad1b34d4cd598d6839b87361ad34d668736358d9b0d96a1b2d9335661cd8e68d58d99a68d599ac1b34d3669a0d699a6b1accd3586c6b2d64c3cd1ccd86cd35874d636686b36358d6686b3358d9a3669b0d669a86cd34d64cd9660d96c99a5ab53348
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrlrrlrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.l.r.r.l.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1cf878ec1bcf03b1cc0e6f3c0737c701b9a7343c7386ad43699b30e6cd366873639b0d5a872e4cd980e6e1cdc1cd358e669a1d8e63668ed1b31b343596b20d9be30ec7330dd1d3581e39d60f1ce0d9ab1cb346b3361b33635a078e70f1cd0d99a69b348e9b31ad1b34d61acb503666b531ad1b93356a635a1ab51ad34d69a31ab472d3356635a359a6b0d5a8d69a6b26350
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrlrrlrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.l.r.r.l.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.l.r.r.l.r.r.r.l.r pass_llllrrrrrrllrrllrlrrlrrlrrrlrl pass_llllrrrrrrllrrllrlrrlrrlrrrlrr

theorem pass_llllrrrrrrllrrllrlrrlrrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.l.r.r.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.l.r.r.l.r.r.r.l pass_llllrrrrrrllrrllrlrrlrrlrrrll pass_llllrrrrrrllrrllrlrrlrrlrrrlr

theorem pass_llllrrrrrrllrrllrlrrlrrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.l.r.r.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1cb93356a635a3669b3466ad4c6a3355ad24
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrlrrlrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.l.r.r.l.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x6ecf03b1ac379c1d8d83c9572ccd5a935a0e6751ab9b09ad2d1b65b239c7361ab50d726721d50e69b1b34d61c6ab59237c6e0763786c1e37363c6c0dcb91e370d81cb9a3356a635a39a6cd19ab531ad06f0d9a6d343c6c6e3686ad4396c99b30f873c1b4d369a1ce368e6c6b4356c86cb64cd9835a69ad341b334d636669ac363596b260f64a8
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrlrrlrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.l.r.r.l.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1e787c0f1e1d8d4d68e9da1cd80dc7334e66c1e363c734355ac83cdc39bc078df03b1cd6a1b39879b0de1ab50d99b301e3e0e69ac734d60dc734738e686b2d640d5a69cd93585d52729cda635a399ad31ad0d5a8d69a6b4d1365a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrlrrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.l.r.r.l.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.l.r.r.l.r.r.r.r.r pass_llllrrrrrrllrrllrlrrlrrlrrrrrl pass_llllrrrrrrllrrllrlrrlrrlrrrrrr

theorem pass_llllrrrrrrllrrllrlrrlrrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.l.r.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.l.r.r.l.r.r.r.r pass_llllrrrrrrllrrllrlrrlrrlrrrrl pass_llllrrrrrrllrrllrlrrlrrlrrrrr

theorem pass_llllrrrrrrllrrllrlrrlrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.l.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.l.r.r.l.r.r.r pass_llllrrrrrrllrrllrlrrlrrlrrrl pass_llllrrrrrrllrrllrlrrlrrlrrrr

theorem pass_llllrrrrrrllrrllrlrrlrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.l.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.l.r.r.l.r.r pass_llllrrrrrrllrrllrlrrlrrlrrl pass_llllrrrrrrllrrllrlrrlrrlrrr

theorem pass_llllrrrrrrllrrllrlrrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.l.r.r.l.r pass_llllrrrrrrllrrllrlrrlrrlrl pass_llllrrrrrrllrrllrlrrlrrlrr

theorem pass_llllrrrrrrllrrllrlrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.l.r.r.l pass_llllrrrrrrllrrllrlrrlrrll pass_llllrrrrrrllrrllrlrrlrrlr

theorem pass_llllrrrrrrllrrllrlrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x752af46b626b8b91e69cd83c787727283c78769a1b34d9b421c6ab669b8e7885f1527654a272ad9725d49a8a2d34
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.l.r.r pass_llllrrrrrrllrrllrlrrlrrl pass_llllrrrrrrllrrllrlrrlrrr

theorem pass_llllrrrrrrllrrllrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.l.r pass_llllrrrrrrllrrllrlrrlrl pass_llllrrrrrrllrrllrlrrlrr

theorem pass_llllrrrrrrllrrllrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.l pass_llllrrrrrrllrrllrlrrll pass_llllrrrrrrllrrllrlrrlr

theorem pass_llllrrrrrrllrrllrlrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x6d4b394e569ab5a2cda961726b568b0b93ca94d9b2c6e369367361721c6d49cad36b459ca2e46d6b439a736139b1cd86d46ad48d9b34d473639361cd34d3660d5cad0e569ab2d3584d9666a6ac6b34d61b1ab56886d46ae5689b5a2ce5359a6c9726cb0cd91ccd3598d668d66c6b0d66c6cd0d9a6b1acd86d4359b1b26ac6acc359b1b346ac6cb346b3360e569acd4356a59ab1acd35870d99a6b46b4d86d46ad36486d46b36a59a89acd668b4da94d9a6a66c9ab42da90baa4
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x72b4d5b2cd169b52c2
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrlrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1b568
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrlrlrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.l.r.l.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1ab95a2ce536ad16729b2ce539c5c9b2c3364d5ab45866d26ada966a2d0c
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrlrlrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.l.r.l.r.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1ab4da96728
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrlrlrrrllrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.l.r.l.r.r.r.l.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x6ce369367345a371b1b4d26b3350da3572b44d966a6b4d61723669ac6cd1acd3586ad3646b34d9a386b34d4d8d590da8
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrlrlrrrllrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.l.r.l.r.r.r.l.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x78f83cf06e1cd5ad0da73611f1c366ad4366ac72d340de707c78366d41cf8e0f347335606da2ce539a726726cb037c70798dc6ac1cec3b1b3073639a3635935968d666b1b341b35a6a39a69c39669a8e669b31acd0d5acd03e1bd076399a3666b0e9ac6cd073ac3a6cc3c71b360d99a6b46b4d81e3a39b0e6c6b43669b1acd0d669ac6b361b34d40d69b4b35169b52c6ad358d66c38da93565a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrlrlrrrllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.l.r.l.r.r.r.l.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.l.r.l.r.r.r.l.l.r.r.l.l pass_llllrrrrrrllrrllrlrrrlrlrrrllrrlll pass_llllrrrrrrllrrllrlrrrlrlrrrllrrllr

theorem pass_llllrrrrrrllrrllrlrrrlrlrrrllrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.l.r.l.r.r.r.l.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x78f0d9a9b4d60d9b1b3c6c870dc76391bb83cf06e381ab95a1cad365a6d2c23e1f076364d99b23ce1b8e1ccd8d641cf0ee1ce239d68796399a0d69b4b35073cd0ecd1ccd839d61d35835a59ab1acd35839c71b526b2d1b3358d9a1b503569b52ce50
  decide +kernel
