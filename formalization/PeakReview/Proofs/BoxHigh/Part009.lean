module

public import PeakReview.Proofs.BoxHigh.Part008

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7944 leaves, numbered 69648 through 77591 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrlrlrrrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x738dc723b1b61b36c3660d669b2cd60d9a72cd61b0d9672c7363639366686ad686b58c3ce1b35b06cda73439c6c1d8d9b4d0d6b1b341ad68e34d963669a6c6c9b3341b8cd3658e66c6c9acd0d5ad06cd6366359a359b1ac359a6b34359a6b346c0d966b1ab5a334d960
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrrlrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1ce35ac35b18da6cd1b1b2371bc1b34d9ac1cd366b0d8734e58ec6c9acd0d5ad0d5ad18359a6cb358359a6cb3586c35ac669b2c6b34d66c36364d5a99a1ab5a1ab5a30fa1e1e393563a6b1cd078e4d58e6734356b41b8e68dc6c359a6b360d669b361b41f0e39b1ac6cd839c6c6cd86b34d98366c731b3346cb3606ad5a38e4da58d669b31b51b49accd06ad68e393696359a6c9b46c9b334356b41b34d935635670d9a6a3669ac6b0e59a6b34359a6b346c0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrrlrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.l.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x7e61d8de39a39b01ec3b1ae7180fb307d81ae6c739a0dc6e61ab5a0f1cc6e1acd36686cd3668d83678d8e706e38d9a6c8733658d66c03ec1f0739b1cc371c6cd350e66ac6b360db1b361ad3607636733435ac6cd0e9b46cd83669a6ac6acc6b346cd363580
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrrlrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.l.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x7d879c366cd81f383f0e1cce6c7339a00fb07dc07370d98dc6c72366cdb0738d86cdcc35ad0d6c603ecdc07dc60738db1ccd60d9b86d60dcc78e686b4d6686b4d668d835d339a3c730739a3c70d69acd81e38dc3666c6cd0d66c6cd1ad40770d9b4371b39a1cd8e0ecd86cda7341b366c730d9a6d03699a72c6b4d9a36364d6a6680
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrrlrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.l.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.l.r.l.l.r.r pass_llllrrrrrrllrlrlrlrrrlrllrrl pass_llllrrrrrrllrlrlrlrrrlrllrrr

theorem pass_llllrrrrrrllrlrlrlrrrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.l.r.l.l.r pass_llllrrrrrrllrlrlrlrrrlrllrl pass_llllrrrrrrllrlrlrlrrrlrllrr

theorem pass_llllrrrrrrllrlrlrlrrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.l.r.l.l pass_llllrrrrrrllrlrlrlrrrlrlll pass_llllrrrrrrllrlrlrlrrrlrllr

theorem pass_llllrrrrrrllrlrlrlrrrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1d9b9e039c6d366c0e7e0733963b1c9b3341b639cd0d5ad03e3b1b60f61dc3673601f0fb03c69cb1b70d98dc71c81f60fcc0e7361b38738da3691b371cd839b1b50dc6e1acd6686cd68e03c787363647639b0d9ada1b8e072cd369672c03669ace586d1b49ab5a3391b38e4da668dc6b686d8c6d39a36364359acd0d66b3470e59a6d4b4e586c6d20
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrrlrlrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.l.r.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1d3b8f1cc0fc398df01b8fc0d9a734e580e7786f01f86f03e1f074d4d9a39b1ac039cd1e3a6a1acd6686b359a3872cd39a72c368da91e8dc3c73a0d59ac6e393560d66b1e393561b50ec6a6cd1cd8d61ad359a1ad359a380e6c6cd9a1b368e1cd399ac36a3691f0f8366b1e39358366b1cd3586d43a69cd1cd8d61ad359a1ad359a381cb34da9672c0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrrlrlrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.l.r.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x7d83e0f3706e369cd0738d9ac734d836c7361b507e1c399b358e67340d9b3c723e1d341cf1c8f1cc35a72cd00ec77079b8371b41d3b3703b98f1c1cf0d69b34073638e4da9636c739a1ad61ad631ad359a38e40
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrrlrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.l.r.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.l.r.l.r.r.l.l pass_llllrrrrrrllrlrlrlrrrlrlrrlll pass_llllrrrrrrllrlrlrlrrrlrlrrllr

theorem pass_llllrrrrrrllrlrlrlrrrlrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.l.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x73ec0f1b8736364770d9b4371ada1cd8e03c78c73b0ee1ce072cd3659cb03c761e70d9b0770f360ee378c1ce35ad01b8cd3658d9b61b46d26ad68ce41ccd3658d9b46c9ada38e4356b40
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrrlrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.l.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.l.r.l.r.r.l pass_llllrrrrrrllrlrlrlrrrlrlrrll pass_llllrrrrrrllrlrlrlrrrlrlrrlr

theorem pass_llllrrrrrrllrlrlrlrrrlrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1f78ec1f0ec737003fb83ce1b366d80f9c1dc367398f1b000
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.l.r.l.r.r pass_llllrrrrrrllrlrlrlrrrlrlrrl pass_llllrrrrrrllrlrlrlrrrlrlrrr

theorem pass_llllrrrrrrllrlrlrlrrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.l.r.l.r pass_llllrrrrrrllrlrlrlrrrlrlrl pass_llllrrrrrrllrlrlrlrrrlrlrr

theorem pass_llllrrrrrrllrlrlrlrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.l.r.l pass_llllrrrrrrllrlrlrlrrrlrll pass_llllrrrrrrllrlrlrlrrrlrlr

theorem pass_llllrrrrrrllrlrlrlrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x7dc0fcde00d9cd86e361cdc36b0d6c61b8db1ce6839b86ad683731f0ec7306b4d966b06cd366b0d80ec6d86cdb0dc61dc366d8371b4e6c1cdc3606cb358d6d1c726cb03cdc1b8d9cd073e0e6c734d960dc6d86d60773c1e3b1b6039f06cd63c69b2c0fb07dc06d8d9371c72367361b8e1cdc36a3690733668ec6e1b368d90d69cb3406d3668d8d936b19a359cb1b38e4da6686b586b5a31ad3966a363641cd8d8d936a668db1cd86b586b58c6b4e59a3636435a6b340
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.l.r pass_llllrrrrrrllrlrlrlrrrlrl pass_llllrrrrrrllrlrlrlrrrlrr

theorem pass_llllrrrrrrllrlrlrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.l pass_llllrrrrrrllrlrlrlrrrll pass_llllrrrrrrllrlrlrlrrrlr

theorem pass_llllrrrrrrllrlrlrlrrrrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x72cd36a59cb0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrrrllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x7b0e768371ce8399c726d2c6d8d9359a0d71c9b2c76364d6686ad683b1ac6cd1b363661acd359b06b34d66c360dc7361b8e686cd8d9a3669b06cd8d9a3669b0d669b341b34d8d9a3669a8d9a6a6ac0d5ad19a6cb1acd3668d8d9356668356b4669b2c6b34d9a368da93566686b58359b1b346ad46ad31acd351ab34d636686ad359a1acd359b0e0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrrrllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x6ace58f1c9b2d0dac35ac635a72cd471b23a6b1d8d91bb0ec6cc1ab4d966b06b34d9672c361b8cd3658d6c6d26b3390d6b4356b460d69b2cd43569b2cd61c35ac669b2c6b34d59ac36364d5ac6686d46b588
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrrrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.l.l.l.r pass_llllrrrrrrllrlrlrlrrrrllllrl pass_llllrrrrrrllrlrlrlrrrrllllrr

theorem pass_llllrrrrrrllrlrlrlrrrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.l.l.l pass_llllrrrrrrllrlrlrlrrrrlllll pass_llllrrrrrrllrlrlrlrrrrllllr

theorem pass_llllrrrrrrllrlrlrlrrrrlllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1e635b436d361b38e0f1b6686d8d9a0da59cb1b34e393560db1672c6cce364d5a1b50e66c6c9acd1b33636686b4d6686b4d668e0ec6cd86cd3586d358d9a1b334d9a3669b06ccd8d9a3669b0d69b341b34d8d9a3669a8d9a6a6c0da59a9ad3668ce4d960da9672c6ad3668e3935961b4359b1b346d46d49ab3346acd358d9a1acd5a1ad359a30
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrrrlllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1cb34dc5a6cb0d8da4d66ad19c8d6c6d26b8cd1d70e71c399b46d21acd5a1ad39668e1b4b396369b1c726d4b0da36a4356ad0d69cb346369672c6b4d668e3936a586c6d48
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrrrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.l.l.r.l pass_llllrrrrrrllrlrlrlrrrrlllrll pass_llllrrrrrrllrlrlrlrrrrlllrlr

theorem pass_llllrrrrrrllrlrlrlrrrrlllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x7c783c786e39b0dc7340f1e1b8e68d9b06e398d9b0d9a6c6cd036e39b078f0e66c6cd078e3669a8d9a6a6ac0de1d361ce39a1b3363668d9a6c1b363668d9a6c3669b1b341b34d8d9a3669a8d9a6a6ac1cd363668d9a6a3669a9ab0d59a6b0367386e39a1b363668d9a6c1cd8d63669b0d66c6cd0734d8d9a3669a8d9a6a6ac1b363668d9a6a3669a9ab0d59a6b06b363668d6a356a635669a8d59a6b1b340
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrrrlllrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x7c7839e1bb0e9ada0dc73680e786e39b4371cd81cdd0dc7360dac6b31acd1b3636680de3781e3c3761d361cd8d9a078f0dc734734d8371cd1b361b34d8d9a0375c1e6396c1bb0ec7341ae334d96399b1b26b341b8cd3696366c6c9acd0d6b41b58d66359a399b1b343569acd0d669acd86c1cdb0da6b0e6c6cd0d99b1b346cd360d99b1b346cd361acd36683669b1b346cd351b34d4d580
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrrrlllrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x78e7c780f1cdb8e6c037370e6e06e39b0e9d6c1d9c399c1cdcc36c6cd01b8e6e0e761d8d9a1cdb0da6b037478da1bb0e9ac1b358d66359a3666c6cd01b39bc1cdc0e6e1cdc1cdb0da6b0e9b1b340e6e1cd87363668e69b07363668e69b0d9a6c6cd00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrrrlllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r pass_llllrrrrrrllrlrlrlrrrrlllrrlrl pass_llllrrrrrrllrlrlrlrrrrlllrrlrr

theorem pass_llllrrrrrrllrlrlrlrrrrlllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l pass_llllrrrrrrllrlrlrlrrrrlllrrll pass_llllrrrrrrllrlrlrlrrrrlllrrlr
