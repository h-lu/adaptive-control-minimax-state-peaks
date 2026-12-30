module

public import PeakReview.Proofs.BoxExtended.Part004

/-! Appendix B, extended tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7795 leaves, numbered 38240 through 46034 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.ExtendedProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllllrlrlrrllrrrrlrlrrrrrl : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x6cde0db0d9bb06d83791ba1e71ce136b4d68eb40e6d9c0379723cb90746f2e479720e872e93ce0e5c9a399cc6e3398738e639c7381b370db0d9b86d83569ab3686b4d6c03c747339c366c6ce0e9749ad8e3b103a5d272c72c9b8cd98d99b0e9c7386ce38366c6d86cd8ec1d3a3073397272c72cd00d69ad1cb9399c86d69ad35a0e375a1c36b4d69ad071bad0e0db1cb4e5c8d9cc6ce6071cd69ad1cb4e5a0e1b6a397272e46ce6366c0d8e6b4d4d968700
  decide +kernel

theorem pass_llllllrlrlrrllrrrrlrlrrrrrrl : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x72e4e5c8e6731cce60d9ad35a3a741c7359ac6b4d68386cd69ad1d3a0e39acd635c9ae41c1ab399d3a26c3569b3a743cc7984d80
  decide +kernel

theorem pass_llllllrlrlrrllrrrrlrlrrrrrrrl : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1da761b4ec0ce671cce1b366359b3074e8e9d0eb475a03cb919cb9399b1b3360eb63b0d6c7600ed3b0da76066cce36670d66cc6b3660e9d1d3a1d68eb407972339726ccd8d99b075b1d86b63b003b1da15d8eb0a6e370db1b60f83d1e84e6731b336c61e63cc1f3866c3ccd821da3ae542bac758536b1b61ad6998dcc1e27a29b336c63699b6383ce1d60ecd875b040
  decide +kernel

theorem pass_llllllrlrlrrllrrrrlrlrrrrrrrr : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1b972738d9b036cd69ad0379721b6d40ec672e4dc6e1ce3701b56a6b4d681bcb90db356b4037ad11bd68879c73c136b4d68f40f38f1c26d69ad1b5a00
  decide +kernel

theorem pass_llllllrlrlrrllrrrrlrlrrrrrrr : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.r.r.r pass_llllllrlrlrrllrrrrlrlrrrrrrrl pass_llllllrlrlrrllrrrrlrlrrrrrrrr

theorem pass_llllllrlrlrrllrrrrlrlrrrrrr : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.r.r pass_llllllrlrlrrllrrrrlrlrrrrrrl pass_llllllrlrlrrllrrrrlrlrrrrrrr

theorem pass_llllllrlrlrrllrrrrlrlrrrrr : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.r pass_llllllrlrlrrllrrrrlrlrrrrrl pass_llllllrlrlrrllrrrrlrlrrrrrr

theorem pass_llllllrlrlrrllrrrrlrlrrrr : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r pass_llllllrlrlrrllrrrrlrlrrrrl pass_llllllrlrlrrllrrrrlrlrrrrr

theorem pass_llllllrlrlrrllrrrrlrlrrr : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.l.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.l.r.r.r pass_llllllrlrlrrllrrrrlrlrrrl pass_llllllrlrlrrllrrrrlrlrrrr

theorem pass_llllllrlrlrrllrrrrlrlrr : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.l.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.l.r.r pass_llllllrlrlrrllrrrrlrlrrl pass_llllllrlrlrrllrrrrlrlrrr

theorem pass_llllllrlrlrrllrrrrlrlr : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.l.r pass_llllllrlrlrrllrrrrlrlrl pass_llllllrlrlrrllrrrrlrlrr

theorem pass_llllllrlrlrrllrrrrlrl : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.l pass_llllllrlrlrrllrrrrlrll pass_llllllrlrlrrllrrrrlrlr

theorem pass_llllllrlrlrrllrrrrlrrll : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1b70cf18db619b8c36ad68d69ad071b9ad35a0e1cd69ad1ad396838db535a6b41c0d69ad1cb4e5a1ace359c3666e31b337181b86b4d69ad0ecccd99c0d86b4d68e5a72e4359c6b31b33718d99b8c0dc35a6b4d6876671b3381b07339366730d9b31acd98359b31acd984da3969cb46cce63666cc1b633718db19b30d99b4e1acd9c06db50366731b33661acd98d66b06b366359b38273472e4e5a3666c6cce0da71b1b38e1ace390db5a6b400
  decide +kernel

theorem pass_llllllrlrlrrllrrrrlrrlrlll : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1eb16663a8ea4ada71b31b38d8738e7074e8e709b3a6b435a6b461b2ce58e59a36c6acd581ae38e4d3536a6c6b4c8d666cd6074d56ca3d41d4d6cb28f5423599ab9a3b0ec4ec58eb1660
  decide +kernel

theorem pass_llllllrlrlrrllrrrrlrrlrllr : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1bce172e923792e0db8f0db1d0e364796660f13d14e66c73398738d9b06b366c35a73360ec781b35a6b474e81b36399cc39c6cd835c71ae386cf0d69c0e6ad4d69ad01b4cd98da71b30d9ce1b360d69b361ad35b0788e6c6b4d68e90e66c6ce1b38e46b638e63961b8d69ad1ad3501b4e9cba50d5a9cb2b56a5a06ba745399ad35a3a760c35d3a29ad9a6cd19823b1d1d26c66ce4d8f2c373560e71b83669c736686b60ea6b661b686ad9a3a0e99ad3563a1ae61ad9a63a1d4e8c0
  decide +kernel

theorem pass_llllllrlrlrrllrrrrlrrlrll : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.r.l.r.l.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.r.l.r.l.l pass_llllllrlrlrrllrrrrlrrlrlll pass_llllllrlrlrrllrrrrlrrlrllr

theorem pass_llllllrlrlrrllrrrrlrrlrlr : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x7e5c8c5f2e46233a5d2799b1b3360f8bc437356a0eb466f03b3358d99ac1ec5d887366ad681e5c8cdd806d766c31d1aecd863a03b2bc651d5b2859d58eac35b1d1ad8e830fcb918be58c4674ba4eccd63666b07b17621cd9ad35a07972337607666c6cc3d8b90e6cd69a83b19ba03aecd863a35d98c7407a8cb3ab1d61ad8e8d6c7060
  decide +kernel

theorem pass_llllllrlrlrrllrrrrlrrlrl : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.r.l.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.r.l.r.l pass_llllllrlrlrrllrrrrlrrlrll pass_llllllrlrlrrllrrrrlrrlrlr

theorem pass_llllllrlrlrrllrrrrlrrlrrl : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1e71ce13738e70ed68c71ea4e0e71b8dc03ce39c26e71cc7938e70738dc6e00ef38f1c2376436b9668760f21ab668e36b4e5a365b341c6d59b0e1ad69a9b2c38dac7074e3a70e9b474da01e598da99b638e70d9c70e71c7880
  decide +kernel

theorem pass_llllllrlrlrrllrrrrlrrlrrr : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1ce366c2dbf380f0e6f38f1c0760356a75a1b338d99c3cea1c7c31b66b4d6838dd86039725f1e1374e88ed386da9b03978c9b3a7446d636cd0366f21b4db406cea399c9cce473398d99b300d9ce1b3a70738f1e079be38f1c0761b3b647b1c720ec06b4d68d69ad0d99c6cce1b69ad35a0e3756a1c36b4d69a871ba3806ce39c70e5c8d9c6c9b8d91ab6c1accd9a8e86d3a3a4366ad473398e6730d99b31b33600
  decide +kernel

theorem pass_llllllrlrlrrllrrrrlrrlrr : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.r.l.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.r.l.r.r pass_llllllrlrlrrllrrrrlrrlrrl pass_llllllrlrlrrllrrrrlrrlrrr

theorem pass_llllllrlrlrrllrrrrlrrlr : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.r.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.r.l.r pass_llllllrlrlrrllrrrrlrrlrl pass_llllllrlrlrrllrrrrlrrlrr

theorem pass_llllllrlrlrrllrrrrlrrl : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.r.l pass_llllllrlrlrrllrrrrlrrll pass_llllllrlrlrrllrrrrlrrlr

theorem pass_llllllrlrlrrllrrrrlrrrl : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x6d5a9ad35a0e37356a1c36b4d68d69ad071b66b4d6838359b5a6b474e8386b39ad35a3a741c0d726b98569cb4e5a399c9cce43666cc6ccd98758eb03686b98d6cc2b4e5a72e46cce63666cc1b33663666cc3ac7581b607b1d615a3d63ac2b40
  decide +kernel

theorem pass_llllllrlrlrrllrrrrlrrrrll : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1ef851ddc3b60a15ec79856a3d98ecc2b50a3faa3d428f50af663ac2b51eb1e15d3a2850
  decide +kernel

theorem pass_llllllrlrlrrllrrrrlrrrrlrl : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x6b4d68d69ad0af1e15a738e70eb1d60cd9ce21e3c2b4e71ce1d63ac19b39c414e9749ae9d1d3a1d68eb418d75e70c7ad186be263d8c0c35d3a3a743d1e831aeb98f30e9d0606759c6b38339d69ad035bb03ace359c19ceb4d681add80d66cc6b3661d63ac1e3c26ce9d11ace359c3666e31b337183a5d275b0eb6036c6b4d68e9d01acd98d66cc3ac7583d1e84d9d3a2359c6b386ccd9c3671b381d2e93ad1e81b635a6b474e803a7474e875a3ad00
  decide +kernel

theorem pass_llllllrlrlrrllrrrrlrrrrlrr : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1ad35a35a6b42bc78569ce39c3ac758335a1e3c2b4e71ce1d63ac19ae71053a5d26ba7474e8763b418d771e1b63b030d74e8e9d0ed1d6831aed8ec35f0c7b460606759c6b3833760d6ec0eb38d670673d35a06b760359b31acd98758eb078f09ad1ace359c3666cc6ccd98397275c3ad80e6ad4e9d01acd98d66cc3ac7583c784d7a2359c6b386ccd98d99b8c1d2e93ad875b01b356b474e803a7474e875a3ad00
  decide +kernel

theorem pass_llllllrlrlrrllrrrrlrrrrlr : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.r.r.r.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.r.r.r.l.r pass_llllllrlrlrrllrrrrlrrrrlrl pass_llllllrlrlrrllrrrrlrrrrlrr

theorem pass_llllllrlrlrrllrrrrlrrrrl : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.r.r.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.r.r.r.l pass_llllllrlrlrrllrrrrlrrrrll pass_llllllrlrlrrllrrrrlrrrrlr

theorem pass_llllllrlrlrrllrrrrlrrrrrl : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x6d4f38e709ae71d387d138ead689c1e3b00db36366c29df1e11bce3c7821b978f08e9cb71e1d38607c0d9b1b361e706e9d13636b4e6723b1d81b0e5d3b09b1cb99c9b398763c0d83b1da00
  decide +kernel

theorem pass_llllllrlrlrrllrrrrlrrrrrrll : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.r.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x738dc39e1b839c78f0375a3cb90746eb91e5c83a1e5c9e70396cd871b36370d9b1b60d9ce86ce7403f21b63397273a39c39d873c00e5c972e4e787381b36399cc39c6cd8366e1b61b370db06b4d9b60d5a72cdb201bcb0e6731cb66c1cba4dd1b6c1b361b36c35b000d69ad1ad39721b69ad35a0e376870dad35a6b41c6eb43839ad35a35a6b9071b5a6b46b4d68386ce5a72d1ae4d73038e6b4d68e5a72d0700
  decide +kernel
