module

public import PeakReview.Proofs.BoxHigh.Part055

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7923 leaves, numbered 433490 through 441412 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrrrlrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1e8e79c7039e0d78d8e6e81cdc39e8359a9cd356073d0f0ec6c9acd1cd8e683b1a9b346e39a1ad359a07718f19cd39a366c0d6cd8e70736370d9a6c80dcdc37073c370d9ac7336078ce9a9cd1b8d83673478d86b4d66c07935b3639b03738f0738e3669a81b358e69ac36a36a4d69acd871c8d9cc7361ad36686b4d9a386cd35358d5980
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrrrlrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1e33771c1f1c399b3639b01bb0e9b9b86e00de61d8d73639b01e3771c078e35a6cd835a7361b0e6c7361ab5a1ab5a3835cd8e6c1cd8dc356b41cf0f0d9ac73360d9b1b361b500
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrrrlrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l pass_llllrrrrrrllrlrlrrrrlllrlrrrrrlrrllll pass_llllrrrrrrllrlrlrrrrlllrlrrrrrlrrlllr

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrrrlrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.r.l.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x73ce3703b8f078e399b1b3c72037c70798d9e370e6ec00e6c6f06b4d9a1ad366c386d358d9e390d6b435ad1878e366c6cf1c8366c6ce61ad68378763587376072cd3569b2c1cb3539a6cb0da0371e1ad366c1ad366c361b3636730d5ad0d5ad1c1ccd9b1cd839b1cd86ad6839b873741b358e69ab06ce58f1a6ac36a06cb358d5ad19c9b52c0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrrrlrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.r.l.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1cf4370f8e1ccd5b41ccd9a7360e6c7361b5074d73639c0f38dc1b8f0d69b3600f31ad9b41b9b1b839c6e1b581bb8f03b8e1e38d69b3601ab68e3936a58e71b86d46d626b4d9b0e3640
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrrrlrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.r.l.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.r.l.r.r.l.l.r pass_llllrrrrrrllrlrlrrrrlllrlrrrrrlrrllrl pass_llllrrrrrrllrlrlrrrrlllrlrrrrrlrrllrr

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrrrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.r.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.r.l.r.r.l.l pass_llllrrrrrrllrlrlrrrrlllrlrrrrrlrrlll pass_llllrrrrrrllrlrlrrrrlllrlrrrrrlrrllr

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrrrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x6ee3c0f8e1e38ddc707c70e66cd8e6c06ec3a6e6f06e00379874d737983700
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.r.l.r.r.l pass_llllrrrrrrllrlrlrrrrlllrlrrrrrlrrll pass_llllrrrrrrllrlrlrrrrlllrlrrrrrlrrlr

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1e3c3a6e6f306f01e7a1b8371e1e635cd8e6c0dcdd83781cf4370d9b2c74d3c7203771e07c70f19bc3b86c8dd874ec001be383cc6b79874dcdd0dc0737400
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.r.l.r.r pass_llllrrrrrrllrlrlrrrrlllrlrrrrrlrrl pass_llllrrrrrrllrlrlrrrrlllrlrrrrrlrrr

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.r.l.r pass_llllrrrrrrllrlrlrrrrlllrlrrrrrlrl pass_llllrrrrrrllrlrlrrrrlllrlrrrrrlrr

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.r.l pass_llllrrrrrrllrlrlrrrrlllrlrrrrrll pass_llllrrrrrrllrlrlrrrrlllrlrrrrrlr

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x7e30e9add1cf3c381cf00f1cf8c0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.r pass_llllrrrrrrllrlrlrrrrlllrlrrrrrl pass_llllrrrrrrllrlrlrrrrlllrlrrrrrr

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.r pass_llllrrrrrrllrlrlrrrrlllrlrrrrl pass_llllrrrrrrllrlrlrrrrlllrlrrrrr

theorem pass_llllrrrrrrllrlrlrrrrlllrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.r pass_llllrrrrrrllrlrlrrrrlllrlrrrl pass_llllrrrrrrllrlrlrrrrlllrlrrrr

theorem pass_llllrrrrrrllrlrlrrrrlllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r pass_llllrrrrrrllrlrlrrrrlllrlrrl pass_llllrrrrrrllrlrlrrrrlllrlrrr

theorem pass_llllrrrrrrllrlrlrrrrlllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r pass_llllrrrrrrllrlrlrrrrlllrlrl pass_llllrrrrrrllrlrlrrrrlllrlrr

theorem pass_llllrrrrrrllrlrlrrrrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l pass_llllrrrrrrllrlrlrrrrlllrll pass_llllrrrrrrllrlrlrrrrlllrlr

theorem pass_llllrrrrrrllrlrlrrrrlllrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x72cd35ad169b2c3636935a6b3471c8d99a6c6c9acd1acd8d9a1acd5a1ad359a386b363668da8da90d5ab435a72cd18
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x6cb35356ad19c9b4b0d8
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrlllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x72cd35ad166cb0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrlllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x6b9b1ce0e6c6e1acd9a0dc786cd6366c1b36366d0da83b8f078cd9b1b3681ad9cd1cd83c6c7386b4d9b00d5ad19c9b52c6cd8d9b0da36a4d69acd1c720d69b3471c9b58b1b3639b0dac35ad13569b361c6c86ad68367346e3706b4d66a1ad359ac386cd358d9b0dac35a98738e366c6cd0d9b1b346b43669a6b1acd072cd36966ac1cb3535699a6ac360
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrlllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x738dc36b0d6b463669b361b1b2399b34d9b06cd39b0d873639b0d5ad0d66cd1c0d69b2cd60d5a6d2ce5870d5ad19c9b52c6ce58e69b0da8da935a72cd471c86b5a1ab5a30
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrlllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.l.l.r.r.r pass_llllrrrrrrllrlrlrrrrlllrrlllrrrl pass_llllrrrrrrllrlrlrrrrlllrrlllrrrr

theorem pass_llllrrrrrrllrlrlrrrrlllrrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.l.l.r.r pass_llllrrrrrrllrlrlrrrrlllrrlllrrl pass_llllrrrrrrllrlrlrrrrlllrrlllrrr

theorem pass_llllrrrrrrllrlrlrrrrlllrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.l.l.r pass_llllrrrrrrllrlrlrrrrlllrrlllrl pass_llllrrrrrrllrlrlrrrrlllrrlllrr

theorem pass_llllrrrrrrllrlrlrrrrlllrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.l.l pass_llllrrrrrrllrlrlrrrrlllrrllll pass_llllrrrrrrllrlrlrrrrlllrrlllr

theorem pass_llllrrrrrrllrlrlrrrrlllrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1acd668e3936a58da59cb1ad39a38e4dac5a1b51b589ad3659ac38d90d6b4356b463966a6b5a334d961b1b48
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.l pass_llllrrrrrrllrlrlrrrrlllrrlll pass_llllrrrrrrllrlrlrrrrlllrrllr

theorem pass_llllrrrrrrllrlrlrrrrlllrrlrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x6cb396356b471c9b2c36a36a4d69acd471c8d59b1b26b346b363586b4d6686b4d668e1acd8d9a36a35a90
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrlrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x737439b837331cccd586b6366874da366c0ecc733561ad8d9873a39b06acd8d9359a359b1ac0dd1cd87363661acd8d63669b06b36358d66c359b1b340
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrlrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1d35cd8e780f3c3c1b8e39a6b1b36037c61d37363603c6c73706ad366b06cd366b0d8734d6399b0d5ad0d5ad1c1b8ce69b1b360e69b1b361acd6839b1cc6cd351b34d4d80e6c6e1b34d9ac1b34d9b0d8734d8d9b0d66b4359ad1c1ccd9b1cd8366c7361acd9839c71b34d46ccd4d81b2ce58d66b471c9b2c0d6e3639b06e3639c359b1b341ce38d9a6a3666a6b0798e66ac36c6cd06b34d9a368da935671a3566c6cc6b3606cd8d98da364d6668d59a6b1b360d69acd40
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrlrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.l.l.l.r pass_llllrrrrrrllrlrlrrrrlllrrlrlllrl pass_llllrrrrrrllrlrlrrrrlllrrlrlllrr

theorem pass_llllrrrrrrllrlrlrrrrlllrrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.l.l.l pass_llllrrrrrrllrlrlrrrrlllrrlrllll pass_llllrrrrrrllrlrlrrrrlllrrlrlllr

theorem pass_llllrrrrrrllrlrlrrrrlllrrlrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x6e8e79983673b0396cd8e686cd8e6365a1cccd6359a1b58d9a3666c0d6cd8e61cd8d8d961ccd63668763668d66c1b2d36364d668d66c6cd03b1b346ccd86d358d9a1acd8d9a3669b06b363668d9a6c359b1b340
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrlrllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x73c38e6c6cd1ccd839b1cd1b361acd3668366c7386cd8d986cd364d5835cd8d873638d96873358d668359a6cd86c6c9ab38e46ccd36366359a0d669b346d1b49ab38e46cb36366359a1ad359a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrlrllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x771e0f1c6cf1c8dd874d6035bb0e9b439b81ba39d0e7836669ab1cd36680e9b9b86e07718e6733639b00e9a78e46f0ec6b06b4e59a86b4e59a8e1b2d3658da69b3435ad0d6b461ba370e78359a6b1cd3583669ac734d86b5a0e69b1b361b34d986cd364d80d9d8d47a3706b4d59ac1ad359ac361acd35639a6cd0d5ad0d5ad1873c3c39a6b1cd360e69ac6cd86ad68366c7361b34d91b34d4d81cb35356b4669b2c0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrlrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.l.l.r.l.r pass_llllrrrrrrllrlrlrrrrlllrrlrllrlrl pass_llllrrrrrrllrlrlrrrrlllrrlrllrlrr

theorem pass_llllrrrrrrllrlrlrrrrlllrrlrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.l.l.r.l pass_llllrrrrrrllrlrlrrrrlllrrlrllrll pass_llllrrrrrrllrlrlrrrrlllrrlrllrlr

theorem pass_llllrrrrrrllrlrlrrrrlllrrlrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1e6e87837871e6399b8e9a39b80d737439c1cdc370f1c9ab1cd3980e79e1c1d35b3639c00e66ee30e9ad9b1ce03c6e81bcc39b9c7039ba0f19cd8e68d9b0738d8e6c359a6cd0736363669a8d9a6a6ac1e71c3666ac35b1b3403b86cf1bb073701b39b8737039b873707368d9b0e6c6cd00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.l.l.r pass_llllrrrrrrllrlrlrrrrlllrrlrllrl pass_llllrrrrrrllrlrlrrrrlllrrlrllrr

theorem pass_llllrrrrrrllrlrlrrrrlllrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.l.l pass_llllrrrrrrllrlrlrrrrlllrrlrlll pass_llllrrrrrrllrlrlrrrrlllrrlrllr

theorem pass_llllrrrrrrllrlrlrrrrlllrrlrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1f1c399ad39b0399b3639b073639b0d5ad03a6b9b1ce079c70dc66cd366c035a6cd1c726b5a33473639b0d6b4356b463669b361b1b4835a7361b1b26ad68cd1cd8dc356b4356b470d9a6cd86d1b521acd66839b1b86cd366c1b34d9b0d8733639b0d66a359a9c1ad9b1cc39b1c9ab0d66c6cd06cb39635671c9ab06d2ce58d59c726ac36a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrlrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x73359b4359b470e6c7386d46d48f36370738dc36a1b8f0d69b3435a6cd87039669b52ce5839669b58b36586c35a6cd1c726d62d1b3639b0d6b435ad18d9a6cd61b1b21acd5a1acd668e0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrlrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.l.r.l.l pass_llllrrrrrrllrlrlrrrrlllrrlrlrlll pass_llllrrrrrrllrlrlrrrrlllrrlrlrllr

theorem pass_llllrrrrrrllrlrlrrrrlllrrlrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1e7a1b83c78798d9cd39b035cd8e70736370d5ad03771e07c6396cd39a00f19cf38f03cc6b66c7340f46ec06ee30e9ae6c7303c6e8371c6cd366c1b34d9b0da1b36398d66a35a6a706e69a3999ab0d6c6cd00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrlrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x7e61d3cd8dc0737c700f46f38f01be606b59cd0d9cc70e71b86d46d48ee3c1b8e36b07335a7360d69cd86c039f306f0771e0dc786b4d9a0f1c6cd8d9cc1b3639b0d6b40f31ccd9b1cd81ae6c73c0e6c6e1b34d9b007c70f1c6b4e68399b3639b073639b0d6b40e9ae6c7381e71e0dc786cd366c035a6cd1c726b5a33473639b0d6b4356b463669b361b1b480
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrlrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.l.r.l.r pass_llllrrrrrrllrlrlrrrrlllrrlrlrlrl pass_llllrrrrrrllrlrlrrrrlllrrlrlrlrr

theorem pass_llllrrrrrrllrlrlrrrrlllrrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.l.r.l pass_llllrrrrrrllrlrlrrrrlllrrlrlrll pass_llllrrrrrrllrlrlrrrrlllrrlrlrlr
