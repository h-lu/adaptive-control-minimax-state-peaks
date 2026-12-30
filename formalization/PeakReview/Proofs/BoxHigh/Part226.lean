module

public import PeakReview.Proofs.BoxHigh.Part225

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7786 leaves, numbered 1749821 through 1757606 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrrlrrrrrrrrrlrrrr : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1fec0f66d07cfb00ec6d35a00ff603d9bc41ff3c00ec73d84f3178d9881fd81f1b3683cd8d9ad00d9bc474b9a4d5a83f83e6e01ee360f70e746c0ee35a366b41e71ad1b35a01be13b17348e665b326ad400
  decide +kernel

theorem pass_llrrlrrrrrrrrrlrrr : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.r.r.r.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.r.r.r pass_llrrlrrrrrrrrrlrrrl pass_llrrlrrrrrrrrrlrrrr

theorem pass_llrrlrrrrrrrrrlrr : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.r.r.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.r.r pass_llrrlrrrrrrrrrlrrl pass_llrrlrrrrrrrrrlrrr

theorem pass_llrrlrrrrrrrrrlr : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.r.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.r pass_llrrlrrrrrrrrrlrl pass_llrrlrrrrrrrrrlrr

theorem pass_llrrlrrrrrrrrrl : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.l pass_llrrlrrrrrrrrrll pass_llrrlrrrrrrrrrlr

theorem pass_llrrlrrrrrrrrrrll : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1ec2ed139b1ad395a85b3c5c8c8c
  decide +kernel

theorem pass_llrrlrrrrrrrrrrlrlll : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1f66c2ec6cd84d9af11ad355a85b3968d66ac2366c6cd16cd8d626b334b5990766c6cd85b36366c26cd68d9a2d9b1b311b3632d994d65aa07ec1f603ec1f60766c6cd83b36366c03a5cc9ab51b316ab5363626b32d646ab5360fd83ec07d0f83b36366875b1b301ab334b599355a8d6607e63cc0d53e7068f63661ec6c1d998ecc1d4e8d869e9a3cd0ea743a66c20
  decide +kernel

theorem pass_llrrlrrrrrrrrrrlrllrll : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x7ec6cc3d8d80d69b196b34a6ab5463f6361e9b01acad4d5a88f6366c1ec6cd81d9b1b30ecd8d6076668eccc3a741acc9ec6cd83d8d9b03b3634766683b31d61d383590
  decide +kernel

theorem pass_llrrlrrrrrrrrrrlrllrlr : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x79cf618766b90bb1ad35a84d9b46b53616b935a8d9883cf613b35c867635e272d908d9ad1acd5a16cd68d9b09cb53563662d5a9b1a40fe703f301f60fb03b39c366c1d9cc6cd80766d0bb1b4d684d9b46cc5b4d63588d66696ccc9aad41fb07d80fb07d81d9b1b360ecd8d9b00d9b46b53616e4e5a8d5a689ad3634b599a46ccb54d580
  decide +kernel

theorem pass_llrrlrrrrrrrrrrlrllrl : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.l.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.l pass_llrrlrrrrrrrrrrlrllrll pass_llrrlrrrrrrrrrrlrllrlr

theorem pass_llrrlrrrrrrrrrrlrllrr : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llrrlrrrrrrrrrrlrllr : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r pass_llrrlrrrrrrrrrrlrllrl pass_llrrlrrrrrrrrrrlrllrr

theorem pass_llrrlrrrrrrrrrrlrll : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.r.l.r.l.l.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.r.l.r.l.l pass_llrrlrrrrrrrrrrlrlll pass_llrrlrrrrrrrrrrlrllr

theorem pass_llrrlrrrrrrrrrrlrlr : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x7f607b3e179b083e3e179b09d9b0bb1b36101d9ae46a3ad3c65d8a30f8d68b9b19366b196cd8c8c766c56cd29b362b55103ecf85ec20f8d9e8b40f37b08ecd85d8d9b09b36366c2d9b1b361077b09d9b0bb1b3611b363668b66c64d9b1a96cd8c80ece5689d51d59aa4e80
  decide +kernel

theorem pass_llrrlrrrrrrrrrrlrl : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.r.l.r.l.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.r.l.r.l pass_llrrlrrrrrrrrrrlrll pass_llrrlrrrrrrrrrrlrlr

theorem pass_llrrlrrrrrrrrrrlrr : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x7ff003fe07ce7b0c0f8e7b0c766d0cec6d35a1007fc07ce7b0c0f8e7b0c766c33c6cd8680f39ec30ecdc86763789d2e6431b368e5a9ab0b7272d46ad4d1079f0c766e433b1bc4e973211b3788e5cc9aad42d9d2e646b4d584e97326ad46cc5aad4d8d8800
  decide +kernel

theorem pass_llrrlrrrrrrrrrrlr : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.r.l.r.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.r.l.r pass_llrrlrrrrrrrrrrlrl pass_llrrlrrrrrrrrrrlrr

theorem pass_llrrlrrrrrrrrrrl : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.r.l.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.r.l pass_llrrlrrrrrrrrrrll pass_llrrlrrrrrrrrrrlr

theorem pass_llrrlrrrrrrrrrrrl : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1be13cda178da72d08ec56a6ad2b50
  decide +kernel

theorem pass_llrrlrrrrrrrrrrrrlll : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1f66bd841ee1f0bcd84ecd85d8da6c207f07d81ee360f9e0e71b00d9be11e62ec6cc4e665b320ff3807d83ec0f38e7439c6c1d9ce1ccd8073d863b3617636688d9b1ac5b4d8d26b2d501fb1b360f6366c03b36173636626ccd2d99a46acd0fd8d9b07b1b3601b368d98b5a6c6936665b3230f6366c1ec6cd81d9b1b360ecd8d9a0766c6c3b36343a9d41aad4d8d1ec6cd83d8d9b03b363661d9b1b303b36347669a1d4ea0d5a9b180
  decide +kernel

theorem pass_llrrlrrrrrrrrrrrrllr : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1fd81ecda0ff07cd80763789d2e6407f1b360f6366c0366e46b535a0fd8d9b07b1b3601af3613a5cd2355a9ac0fc1f3607b360f36366c0766c6c3b36360ea7581ad4d8d987c6cd83d8d9b03b36366c1d9b1b3603b36361d9b1b0758eb0355aa6c6b00
  decide +kernel

theorem pass_llrrlrrrrrrrrrrrrll : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.r.r.r.l.l.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.r.r.r.l.l pass_llrrlrrrrrrrrrrrrlll pass_llrrlrrrrrrrrrrrrllr

theorem pass_llrrlrrrrrrrrrrrrlr : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1fe0f9b03d9ad07b1ad395d2803fd80f66b41ec6d3581d9f0bcd846b5356a0fc2f613c6cd685cd8d9a2355a00
  decide +kernel

theorem pass_llrrlrrrrrrrrrrrrl : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.r.r.r.l.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.r.r.r.l pass_llrrlrrrrrrrrrrrrll pass_llrrlrrrrrrrrrrrrlr

theorem pass_llrrlrrrrrrrrrrrrr : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x7ff800
  decide +kernel

theorem pass_llrrlrrrrrrrrrrrr : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.r.r.r.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.r.r.r pass_llrrlrrrrrrrrrrrrl pass_llrrlrrrrrrrrrrrrr

theorem pass_llrrlrrrrrrrrrrr : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.r.r.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.r.r pass_llrrlrrrrrrrrrrrl pass_llrrlrrrrrrrrrrrr

theorem pass_llrrlrrrrrrrrrr : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.r.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.r pass_llrrlrrrrrrrrrrl pass_llrrlrrrrrrrrrrr

theorem pass_llrrlrrrrrrrrr : high.l.l.r.r.l.r.r.r.r.r.r.r.r.r.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.r.r.r.r pass_llrrlrrrrrrrrrl pass_llrrlrrrrrrrrrr

theorem pass_llrrlrrrrrrrr : high.l.l.r.r.l.r.r.r.r.r.r.r.r.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.r.r.r pass_llrrlrrrrrrrrl pass_llrrlrrrrrrrrr

theorem pass_llrrlrrrrrrr : high.l.l.r.r.l.r.r.r.r.r.r.r.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.r.r pass_llrrlrrrrrrrl pass_llrrlrrrrrrrr

theorem pass_llrrlrrrrrr : high.l.l.r.r.l.r.r.r.r.r.r.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.r pass_llrrlrrrrrrl pass_llrrlrrrrrrr

theorem pass_llrrlrrrrr : high.l.l.r.r.l.r.r.r.r.r.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r pass_llrrlrrrrrl pass_llrrlrrrrrr

theorem pass_llrrlrrrr : high.l.l.r.r.l.r.r.r.r.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r pass_llrrlrrrrl pass_llrrlrrrrr

theorem pass_llrrlrrr : high.l.l.r.r.l.r.r.r.ok :=
  Task.join high.l.l.r.r.l.r.r.r pass_llrrlrrrl pass_llrrlrrrr

theorem pass_llrrlrr : high.l.l.r.r.l.r.r.ok :=
  Task.join high.l.l.r.r.l.r.r pass_llrrlrrl pass_llrrlrrr

theorem pass_llrrlr : high.l.l.r.r.l.r.ok :=
  Task.join high.l.l.r.r.l.r pass_llrrlrl pass_llrrlrr

theorem pass_llrrl : high.l.l.r.r.l.ok :=
  Task.join high.l.l.r.r.l pass_llrrll pass_llrrlr

theorem pass_llrrrlll : high.l.l.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1ec6cdc0f7c0f87c1e39cc3d86cd00edc1b8db07370db360e6d1b079c6e361dc39b7036e46dc36b00f1ce1ec3b873681b36358dc6d61b6386d8e3980f86c736c36686cd8b99b11b34d4d9b46d31356cc80ec7361ce363661e6e70371ae6683726dc686ae71a6a1b4e06d3635a6c3666399a6d8dc399a1ab99a686ad5386d538d03d8d987698735364766363b313996b21aa736365b235a689b4b535358b546d4d8ad693550
  decide +kernel

theorem pass_llrrrllr : high.l.l.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1cf37039b39878dc3671b3603e1b3273b0dc6c7307363536c731ccc0e7c873a86cd86d29ecc3e3660ed1d836a74d9986d68356a691b38d2d6c9b1b311b66536a0
  decide +kernel

theorem pass_llrrrll : high.l.l.r.r.r.l.l.ok :=
  Task.join high.l.l.r.r.r.l.l pass_llrrrlll pass_llrrrllr

theorem pass_llrrrlr : high.l.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1f3ec03b36366c1d9b1b35d8a079f80dc6f20f15d8e709b2ad994723f60fc07c3ec0f38d1d9b1b38076366c2ec6cd84d9b1b25b363648db34a6c078aee14e55b8da283fb07db00766c6cd60ecd8d983f60e1f438ecd8d68707635a2d36695aa8d591e6366c3583cc6cd873276371b4394764e3969ca3662d9ae46d3840
  decide +kernel

theorem pass_llrrrl : high.l.l.r.r.r.l.ok :=
  Task.join high.l.l.r.r.r.l pass_llrrrll pass_llrrrlr

theorem pass_llrrrrllll : high.l.l.r.r.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x7ec1f9c03e1f6079b1b30ecd8d903f60e1f433b36351c1d2ad531d8d9b09e66b1b350eb4c3cf306e361ab534d1e6366c23b1cc6a9d8c9cab550b674d4b1aa47a4cd68d92d69935560fd83e0738dad31e341acd5343ce374374706f8c7a61d94da1b341b394d9a6ca1ce5399a36a1b2b4d9a5332d5554a7b0d9ac6a3d86b30dc6c6a69ccda39239a6a5b33498d0
  decide +kernel

theorem pass_llrrrrlllrll : high.l.l.r.r.r.r.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1ff18e66c1e983d8ec1c73b0d9a9a8f1b441ec6cd603e63cc1ec760770e73a0f1ad31a6cd8d92d591e392d343f0e1ccea6c1b3340f31b35174d274cb3554d54b546aab0
  decide +kernel

theorem pass_llrrrrlllrlrlll : high.l.l.r.r.r.r.l.l.l.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x6b53669ac36393536c6c6b1cd8e70d51aad99a46ab999384dca8da92d9b1b316aa6aa9aa95aa64
  decide +kernel

theorem pass_llrrrrlllrlrllr : high.l.l.r.r.r.r.l.l.l.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1fe0f3b00f37079b1b341e39b0e663b1b361acc1cdb0d4ec6cd868d99a5b363483f3b07a74074cec6cd85d28e9ad166aa83cdc1f1cd81b66c36cd8d981e71a3b363660da6cd41b36398b66c6cc4d56a8d5a987b1b3703d8d9b03c6e363661e366c6a0ecd8d986d9a6a1ce358e6c68369a6a56a9839f07668ece341e63cd0dd06ccd2d99a4d8d61f0e3b36358750ecd1c6d390d551b6a38d35366a6c9ab546d490d55553d86a9a7a4cf1a7235a6cd2d0b5a646cd8d9a8b4e655944
  decide +kernel

theorem pass_llrrrrlllrlrll : high.l.l.r.r.r.r.l.l.l.r.l.r.l.l.ok :=
  Task.join high.l.l.r.r.r.r.l.l.l.r.l.r.l.l pass_llrrrrlllrlrlll pass_llrrrrlllrlrllr

theorem pass_llrrrrlllrlrlrll : high.l.l.r.r.r.r.l.l.l.r.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1f6366e07b1b3980fb81f41ec39c734734d6a0f61b394d503b1b361a74c9b368d4b551b35352b543e98c733d1a686a8ec6cd86cd8db1b41d8d9ce0e69ad472d3506cd8dc6e0d9b1b4d0e7873a1e3a3986aa1b370e71cec0da6a6a8d9e31ccd868dc6c6cd86a9d3363521aaaa7636730d53a64e99b1b345aa8d9a6a5a9aa236ce6367286d6986d8d9b0e5a9a9aa8db1b3611d8db0d54ec6d1366c6cd16ac869acda653549ce36366c2d9a6a4d99a5a8d99952d42
  decide +kernel

theorem pass_llrrrrlllrlrlrlrl : high.l.l.r.r.r.r.l.l.l.r.l.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x6cb664d34b55534c
  decide +kernel
