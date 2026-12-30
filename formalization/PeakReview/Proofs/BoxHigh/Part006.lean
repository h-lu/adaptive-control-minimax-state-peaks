module

public import PeakReview.Proofs.BoxHigh.Part005

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7729 leaves, numbered 46635 through 54363 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrlrlrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x733663b1b1b3636435a6b3435a6b346c3966b1b6334d961b586d630ee1b361b8d6d0db1c1e6e60dc6cda0d9c6cd366c1b4e6c3681b2ce58d66cd1c726d4cc1b2cd636c71c9b2c35ac1b4e6b0da364d5ad1c72366c7346b351acd4e1ab363660d69cb35835a72cd1b03659ac6b5a334d960d966b1ad6334d961b50d69cb346c6c9ad68e346cccd6359a6b0d5ad0d6b46359a6a6c6c86b4d6686b4d668e0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.l.r pass_llllrrrrrrllrlrlrlrrllrl pass_llllrrrrrrllrlrlrlrrllrr

theorem pass_llllrrrrrrllrlrlrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.l pass_llllrrrrrrllrlrlrlrrlll pass_llllrrrrrrllrlrlrlrrllr

theorem pass_llllrrrrrrllrlrlrlrrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1b34d8d4d563659a359b0d669a359a6a3566a6c9b0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrlrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x6ad3659a8e364d6a5a3669b1a9b1ab26b34356b0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrlrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x6b4e59a33936a58d66c6a6c6c9acd0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrlrllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1b363668d9a6a3669a9ab0d59a6b0d59a6b1ac35669ac6cd1acd0d59a6b1b346b346cd36350d669a6ac6acd0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrlrllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1e37439b835cd391cd34d86cd8d987635a366c0dccc733361ad8d9874da366c1b2cd6359a6b039b46cd87363586b36358d66c1acd8d6359b0d5a6cc0e6e1b3987363668d9a6c1cd8d639a6c359b1b341cd363668d9a6a3669a9ab03659ac6b34d61b51b589ad3668e3646ccd8d9a35a6a35a6a70d59a6a0d969ac6b34d61ad61ad68c6ad366363646b363668d99a8d99a6c359a6b06b4d966a0d66c6cd1b34d46ccd4d61ab34d61ab34d636686b2d358d9a6c1accd358d9a6c36a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrlrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.l.l.r.r.r pass_llllrrrrrrllrlrlrlrrlrllrrrl pass_llllrrrrrrllrlrlrlrrlrllrrrr

theorem pass_llllrrrrrrllrlrlrlrrlrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.l.l.r.r pass_llllrrrrrrllrlrlrlrrlrllrrl pass_llllrrrrrrllrlrlrlrrlrllrrr

theorem pass_llllrrrrrrllrlrlrlrrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.l.l.r pass_llllrrrrrrllrlrlrlrrlrllrl pass_llllrrrrrrllrlrlrlrrlrllrr

theorem pass_llllrrrrrrllrlrlrlrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.l.l pass_llllrrrrrrllrlrlrlrrlrlll pass_llllrrrrrrllrlrlrlrrlrllr

theorem pass_llllrrrrrrllrlrlrlrrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x6b4d966b0e364d5ad19a356b19a6cb1acd3536686b586ad68c6b34d66363643a8d5ab44
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrlrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x72cd4dac5a6cb0d8
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrlrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x72cd36a59cb0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrlrlrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1b2ce58d66cc71c9b2c36a36b135a6b3586c6c8d669a9b346b363586b4d66c1ad359b0d86b363668d68d5a60d69cb350d69b2cd470
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrlrlrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x6d4b39635a72cd1c726d62d0da8
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrlrlrrrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1b4b39635a72cd1c726d4b0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrlrlrrrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1ada730da6c70dc71b586d623e387335b41b369cd8369cd86c0e59a6d6334d960e59a9ada334d961b435a7346c6c9ad68cd1cd8dc356b4356b463669b361b46d21ad359a1ad359a383a6b9a6e079c6e0dc786ad681be383a6b66c7301cd39c36364d5ad1c72371e1acd686b3668e1b3639a36a36a41cd370d8d9359ad1c723c66b36686b39a38736398da8da435a72cd078cd9a6cd83669cd86d0e6c71acd46b34e0f331b33561ad8d98369672c6ace34d5a0da9672c6b334d9a1b580
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrlrlrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r pass_llllrrrrrrllrlrlrlrrlrlrrrrlrrl pass_llllrrrrrrllrlrlrlrrlrlrrrrlrrr

theorem pass_llllrrrrrrllrlrlrlrrlrlrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r pass_llllrrrrrrllrlrlrlrrlrlrrrrlrl pass_llllrrrrrrllrlrlrlrrlrlrrrrlrr

theorem pass_llllrrrrrrllrlrlrlrrlrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l pass_llllrrrrrrllrlrlrlrrlrlrrrrll pass_llllrrrrrrllrlrlrlrrlrlrrrrlr

theorem pass_llllrrrrrrllrlrlrlrrlrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1ad3966b0d8d935ad19a3719a6cb1ce36369359b471c86ad686ad68c72cd36a59cb0da3690d69acd0d69cb3470d9672c6b359a38e4da961b51b588
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrlrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.l.r.r.r.r pass_llllrrrrrrllrlrlrlrrlrlrrrrl pass_llllrrrrrrllrlrlrlrrlrlrrrrr

theorem pass_llllrrrrrrllrlrlrlrrlrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.l.r.r.r pass_llllrrrrrrllrlrlrlrrlrlrrrl pass_llllrrrrrrllrlrlrlrrlrlrrrr

theorem pass_llllrrrrrrllrlrlrlrrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.l.r.r pass_llllrrrrrrllrlrlrlrrlrlrrl pass_llllrrrrrrllrlrlrlrrlrlrrr

theorem pass_llllrrrrrrllrlrlrlrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.l.r pass_llllrrrrrrllrlrlrlrrlrlrl pass_llllrrrrrrllrlrlrlrrlrlrr

theorem pass_llllrrrrrrllrlrlrlrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.l pass_llllrrrrrrllrlrlrlrrlrll pass_llllrrrrrrllrlrlrlrrlrlr

theorem pass_llllrrrrrrllrlrlrlrrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1f61d8d6873a3983c73a1b1b358d9b0d69b0d9b1b03719b3636364734d8d36660ecc6ce586b4d60f19b3346cb3586cd3586b4d6361acd358d9a359a1b34d6366359a3669b1a86b34d3658d59a1b2cd4d5a366836c6b46cd873361ad36358d986b3636364d99a6a1b2cd58d6686b34d68d61b34d8d4d963659a359b0d669a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrlrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x78ce9ad874d86e3983a6b47361e361ab358d9a6c0f1b1cd86cd36366c1b34d8d9a35a6a0e786e36366c1cd8e6c366c6c8736393658d59b036669ac6cd361ad686b5a31b34d9363646b36366365a3659b0d9a6b03566b1b34d86b5a1ad631ad35363646cd353563566c3669ac1acd3659ac0d9a6a6ac6acd86cd3586cd358d986ccd358d9a6c1b334d63669b0d5a8399b33472cd86b4d61ad36361acd358d9a359a1b34d6358d663669b1a86b34cd58d59a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrlrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x7d876378d8e6c07b0ec739a680f1f8e078e7606b9d1cd878d83c7361e386b358d66c0e71e1acd8d9a1b3636635a6a0dcd8e6878e3669a86ccd58d59b00f1cec1e39d06e6c7343c6c6cd350d99ab1acd835ac6cd86b4d81e6366cb4366c6cd0ec6d1b360d99a9ab1acd1acd86b4d8d603ec3a6d0f1c1e39c3636b1b361ad361cd8d81b3366c6c72399b1a6ccc0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrlrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.l.r.l pass_llllrrrrrrllrlrlrlrrlrrlrll pass_llllrrrrrrllrlrlrlrrlrrlrlr

theorem pass_llllrrrrrrllrlrlrlrrlrrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1f83e0f3c1b39b1cd06ce69a39a69ab07635a8da6c0e6f1c1b66366b07368e68736398d9a6a3666a6ac35669ac35a6b1ac0e9b47361ce1ab4d6358d91ad3636364d669a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrlrrlrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x73e3c0f8f078f0d9b1b3039bc6c1b66366b0371b61b8d8d9b06e36366c359b1b341b363668d9a6a36669ac1cd8e68d9a6a3666a6ac35669ac0e786cd8d9b073639b0d9b1b21b36364d963566c1ccd99a3659b0d69ac1acd8d98d99a3659b0d669ac359a6b1b340
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrlrrlrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x7c3e0f1b9ba1b606dc73703c6e1b8e6c39c6c07637370e6c0e73639b073639b0d9b1b3403f1e07c78371b8d8d9b01cf8f03e3c1e38d9b1b301cf0f0ecc73361ad358738e6c0ec6b61b4d61b8e6c1b334d63669ac0dc7361b8d86cd8d6359b06cd36359b0d669b20dc7361ce358d9b06e36366c359b1b306cd8d98d99a8d99a6b00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrlrrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.l.r.r.l.r pass_llllrrrrrrllrlrlrlrrlrrlrrlrl pass_llllrrrrrrllrlrlrlrrlrrlrrlrr

theorem pass_llllrrrrrrllrlrlrlrrlrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.l.r.r.l pass_llllrrrrrrllrlrlrlrrlrrlrrll pass_llllrrrrrrllrlrlrlrrlrrlrrlr

theorem pass_llllrrrrrrllrlrlrlrrlrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1ee1f61d8e734d07b0e9b403e63e38c0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrlrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.l.r.r pass_llllrrrrrrllrlrlrlrrlrrlrrl pass_llllrrrrrrllrlrlrlrrlrrlrrr

theorem pass_llllrrrrrrllrlrlrlrrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.l.r pass_llllrrrrrrllrlrlrlrrlrrlrl pass_llllrrrrrrllrlrlrlrrlrrlrr

theorem pass_llllrrrrrrllrlrlrlrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.l pass_llllrrrrrrllrlrlrlrrlrrll pass_llllrrrrrrllrlrlrlrrlrrlr

theorem pass_llllrrrrrrllrlrlrlrrlrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1ad3659ac36364d5ad19c8d6a669b2c6cd34d9a1ab5a1ab5a31acd364d8d90
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrlrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1f1c78371c6cd36366c0f1c6cd8d91b34d3560f8e1b36586cd8d9a0d9a6c6cd86b3636686cd8d98d686ccd358d9a1b334d58d668d69b0366c6cd1b34d46cd35361ab3636686b363668d66c1b334d58d669b340d66c6cd1acd86b36361acd8d9a3669a1acd8d98d668d669b20
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrlrrrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1ad363668d9b1ac359b1acd8359a6cd86d4366c6cd1ad351acd4d8366c6cd1b34d46cd353561ab36366836b19a6cb1ab4d8d9359a0da6672c6b3639359a1ab5a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrlrrrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x73e0e6e391e3c35b1b30371bc61ad3966b039d87635c1cec3a6c1b334d96366c6a6cd06b358d9a6cd0d66b40e5d8db0db1b343d1cd81e39b0f1ce0d99a6b1acd366078e70dc359b1b31b3360d9b1ac6cd86b3636680d9a6cb3961b46c9acd68e391ace393598d66c6cd0d69acd0d66cd1c359b1b361b586d4c0da6cd1b1b26b5a38e46cd639a6b0d66b435ad1c3669b346d46d306b4e59ac0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrlrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.l.l.r.r pass_llllrrrrrrllrlrlrlrrlrrrllrrl pass_llllrrrrrrllrlrlrlrrlrrrllrrr

theorem pass_llllrrrrrrllrlrlrlrrlrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.l.l.r pass_llllrrrrrrllrlrlrlrrlrrrllrl pass_llllrrrrrrllrlrlrlrrlrrrllrr

theorem pass_llllrrrrrrllrlrlrlrrlrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.r.r.r.l.l pass_llllrrrrrrllrlrlrlrrlrrrlll pass_llllrrrrrrllrlrlrlrrlrrrllr
