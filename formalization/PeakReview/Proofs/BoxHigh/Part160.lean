module

public import PeakReview.Proofs.BoxHigh.Part159

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7853 leaves, numbered 1239589 through 1247441 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1fe70798eac1ec3a701f61d387360f1e1d3663568d907e36390f29e3303fc3c07f181e3c3cb1ccd1b33587358d683e58758d986e8e6c1ab33635a35a6837473586e361ad34d46ccd8d68d69a3650f1e1b4d31b8da364d51b2b3503f307c1e38d94d9b1b268d9568d5a47c783736358d90db29cd8d343a6c6d0d69666aa6c6a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1fc780fe3c03734d639a6c1e398f1cd0d65ac8734e68cd96c986f0e69b1cd360f1cd1b8da1acb590e69b3466ad4c0fc3e07b1c7347638e681e669b343c6c78d86b2d641f87c0f638e68ec71b340ecd369a1e363c6c3596c81cd358d9a6b0d8d65ac98d9a36669ac6ccd3586c6b2d64c6b40
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrlrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x6e3e8e70f1cd07d0f839ac6b46cd3581e3c3696b239c6d1b361ab5079b1cd83c786b34d43c786cb1b34d4d03e6e1ce6079cc7360d9cd358d9b01f3639b03cd8e6873c36581d38e68e71b4359b1b34359a6b1acd86cb0d669b3466acc366c6cd1ab1b2cc6accd80f9b1cd81e5a37186f34d0eb1ccc1b2d9336635a36599ac6b06e365b239b1cd1ab0e5b266b0f1c6ac72cc6ccd835a69ad340
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrlrrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.r.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x7e3c0ec70fc7360772360d96c99b26b46cb64cd98d683b2d91e363c6c356a1cb933661b65b23c6c78d86ad4397266cc1aad69a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrlrrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.r.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1cfb0e70f61ce078f839b26b4735c98d681e3c3696d2371b4738da1ab507d87387b0e703ec1f6073972635a39cb4c6b40f1e1b4d3691ce368e71b4356a03fb07e5c807e1f03ce368e6c6b407be5a0e6e80ef0e6e06e6cc6b47358d6806f2e439b30e79721cd98355ad343c7871b2d926b478f0d8d96c98d684d69a6b4d16ad48ee1e5b21cd98798eac39b306cd363669b078f0d8d96a63668d9a6b1ad0d65ac86b4d35a68cd5a980
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrlrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.r.r.r.l.l.r pass_llllrrrrrrllrrllrrrlrrlrrllrlrrrrllrl pass_llllrrrrrrllrrllrrrlrrlrrllrlrrrrllrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrlrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.r.r.r.l.l pass_llllrrrrrrllrrllrrrlrrlrrllrlrrrrlll pass_llllrrrrrrllrrllrrrlrrlrrllrlrrrrllr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrlrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1ff8f01fc7800ffc703ec00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.r.r.r.l pass_llllrrrrrrllrrllrrrlrrlrrllrlrrrrll pass_llllrrrrrrllrrllrrrlrrlrrllrlrrrrlr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x7e6f363c6c0737c6c78d801de1cdc0de5c8f1e1b0d99a3cb91e3c361b33407e3c7c6c73603d8770f3639a00f8e70f7076381bc3cb91e3c31b334796a3c718d99a00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.r.r.r pass_llllrrrrrrllrrllrrrlrrlrrllrlrrrrl pass_llllrrrrrrllrrllrrrlrrlrrllrlrrrrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.r.r pass_llllrrrrrrllrrllrrrlrrlrrllrlrrrl pass_llllrrrrrrllrrllrrrlrrlrrllrlrrrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.r pass_llllrrrrrrllrrllrrrlrrlrrllrlrrl pass_llllrrrrrrllrrllrrrlrrlrrllrlrrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.r pass_llllrrrrrrllrrllrrrlrrlrrllrlrl pass_llllrrrrrrllrrllrrrlrrlrrllrlrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.l pass_llllrrrrrrllrrllrrrlrrlrrllrll pass_llllrrrrrrllrrllrrrlrrlrrllrlr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1acd8d934d598d668d669ac3569b23569ac6b344d66c6c9a6ac8d69b1b26a9b2cc6ad0b6a56a6ad344
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x6d4ad359a969ab0b936ad16359a6b1acd871ab526acb50b6a4e569acd45a36599a9b346cd3586d46ad36689acd35335642
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrlllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x72b4d5a6cd166a8
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrlllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1f8783ccd8d9b03b36366873639b0d960f8e1d961d58e59835a6c6cd1ab1b2cc6accd86accd8d683c731cd86b34d46d363668d586cd3534d598734d34d598d6686ad358d66c0e6c726c6cb31b3361accd8d686b4d8d91acd358d66c3560
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrlllrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x73760e73839a69b31acd1acd3583cb1ccd1b33587358d9a1ad358d6683a6cc6b34734d61acd8d91b34d6359a3560f1cc7361acd8d91cd358d9a3561b36364d35660d5a6c969aa6ccd35835666c6b46b4d86d46b34d926cd353351b34d4d366359a1b50
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrlllrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.l.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x7379a736039bcb40e785c9ab5a2c78e68e356a4d596a0eb6873c278f0ea35a6cd11e69c8f1c6c399a6acc1b50f3639a1e3c3561e38d58d9661d63668d99ac1cad35a6c1b34d4b64d5a359a6b0e0f1ce878e706b3358d68d9a6b074d98d668e6c6b4359a6cd07358d68da6c3669a8d66c6cd1b0356d4b350
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrlllrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.l.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1fe3c07f1c03f1e0ed683ad366c1e3c383e3c1d9a6a1d963669a03f1e0ecd8d9a0ecd351e363583cc7561d35981cde69a0e6e83c786ac6cd3526cb3351accd636680fd83e07cc7474d61d38e681e9c73473360f1ce1e3986b34d6359a03d46d39a273639b0b6b11b5a6a39b1cd1c39a69a6ac871ab5659a89ad352e4d58d669ac2da91b4d66359a359a6b0d5a6c8d5a6b1acd18d66c6c9b1ab20
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrlllrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.l.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.l.r.r.r.r.r pass_llllrrrrrrllrrllrrrlrrlrrllrrlllrrrrrl pass_llllrrrrrrllrrllrrrlrrlrrllrrlllrrrrrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrlllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.l.r.r.r.r pass_llllrrrrrrllrrllrrrlrrlrrllrrlllrrrrl pass_llllrrrrrrllrrllrrrlrrlrrllrrlllrrrrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrlllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.l.r.r.r pass_llllrrrrrrllrrllrrrlrrlrrllrrlllrrrl pass_llllrrrrrrllrrllrrrlrrlrrllrrlllrrrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.l.r.r pass_llllrrrrrrllrrllrrrlrrlrrllrrlllrrl pass_llllrrrrrrllrrllrrrlrrlrrllrrlllrrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.l.r pass_llllrrrrrrllrrllrrrlrrlrrllrrlllrl pass_llllrrrrrrllrrllrrrlrrlrrllrrlllrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.l pass_llllrrrrrrllrrllrrrlrrlrrllrrllll pass_llllrrrrrrllrrllrrrlrrlrrllrrlllr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x6d4ad3695a9b4e6c2e4d5cad4585c9aba568b0b93ca94e7351e39a1d472b4d6689ab4d6359a2da91b36366c356359a6a636599a871ab659a89ab2d358d9a6b0b6a46cb534d6359a359a6b0d5a6a35a6c6cd18d669a9a6ac871ab6a59a89ab4d4b4d5359a6b0b6a42ea4
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x6ab5752b459ca2
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1c
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrllrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.r.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x6ada568b394d69b361726ad4b1b36364e3564d9685b526ad35a6c2e42
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrllrrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.r.r.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x6e568
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrllrrrrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.r.r.r.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x6de731cd80e6f363903c78751ad366a26cd8da6c2da91e3c35a6a366c6c98d9a6a69a83cd8e73078f0dad078f0d69b34366c6cd87079b1cd0f1e1b34d43c71ab1b34d4d06ad5966a0f3639b078f0d9a6c878f0d96a3669b26879a68f19a399a6b06ad4b4d58d669ac1b363668d8d96a4d599a8d599ac6b436a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrllrrrrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.r.r.r.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x7db40fcd39b00d95ca73c2e4d5ad160f1c9cb91d6d0dc4dc751b4e68870f34e6c1b386cd5ad439a7368479cc78e60e786b4d9a83c786d358d9b0739a366c36a06aea5686b68b3a94e6c6cda16d5a26ad3668b908
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrllrrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.r.r.r.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.r.r.r.r.l.l.r.r pass_llllrrrrrrllrrllrrrlrrlrrllrrllrrrrllrrl pass_llllrrrrrrllrrllrrrlrrlrrllrrllrrrrllrrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrllrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.r.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.r.r.r.r.l.l.r pass_llllrrrrrrllrrllrrrlrrlrrllrrllrrrrllrl pass_llllrrrrrrllrrllrrrlrrlrrllrrllrrrrllrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrllrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.r.r.r.r.l.l pass_llllrrrrrrllrrllrrrlrrlrrllrrllrrrrlll pass_llllrrrrrrllrrllrrrlrrlrrllrrllrrrrllr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrllrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1f1e0eb4d9a0ecd8ec678dc41e3f0372b40fdc0fcf007c66e4770ced473881f3c1e1d5ad0e7847c783ad36683b36366c1e3c36a037b4e681cde6c73601b8b36a53c785b5a26b53668b900da95a6b94dc9ada2c2e4d5d4ad160f1e1c6d689ad4dc9b2c2e478dbb680d5b2b50d9b29e37139e17213b473c273c336b44769cd83c7870f1e1ab51b34d9a21d472b4d5ad167528870
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrllrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.r.r.r.r.l pass_llllrrrrrrllrrllrrrlrrlrrllrrllrrrrll pass_llllrrrrrrllrrllrrrlrrlrrllrrllrrrrlr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrllrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1d8cf1b88f3c1e1d5b343c7843a8e569b8b36a5139e1726ad9a2c78f0da8d69b351369ac768d39c6da216e56885b5688
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.r.r.r.r pass_llllrrrrrrllrrllrrrlrrlrrllrrllrrrrl pass_llllrrrrrrllrrllrrrlrrlrrllrrllrrrrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.r.r.r pass_llllrrrrrrllrrllrrrlrrlrrllrrllrrrl pass_llllrrrrrrllrrllrrrlrrlrrllrrllrrrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.r.r pass_llllrrrrrrllrrllrrrlrrlrrllrrllrrl pass_llllrrrrrrllrrllrrrlrrlrrllrrllrrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.r pass_llllrrrrrrllrrllrrrlrrlrrllrrllrl pass_llllrrrrrrllrrllrrrlrrlrrllrrllrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.l pass_llllrrrrrrllrrllrrrlrrlrrllrrlll pass_llllrrrrrrllrrllrrrlrrlrrllrrllr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1fe3c07e603f1e0f33636683b3636473639a3560f8c7561d35980fc70ecb50eac72cd0ec7473581f8e0f31d583d874e0e69c9a6acc6b346b34d603f43e07b1c7347363581b9c6b46d360f1cc7361acd8d9039cd358d9a1e368e6c3669a873639a3563669a9a1b8d58e69a68d666b06accd4d68d69b06cd8d934d598d668d66c6b0d5a6cc1ab3358d68d69b0d9a6a359b1b26c1b3358d68d9a6c359a6a35a6c6cd1ab0d9a6a69ac0
  decide +kernel
