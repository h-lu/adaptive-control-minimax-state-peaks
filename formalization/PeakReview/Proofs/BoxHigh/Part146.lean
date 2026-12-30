module

public import PeakReview.Proofs.BoxHigh.Part145

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7594 leaves, numbered 1131382 through 1138975 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrrrlrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.r.r.r.r.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1f34e6e41e3c387e0fb0356cb350d9b1e336a11e736478e683e87c1cad35a6b03e1e1ab4d6359b0738e68e66c36a03f1e07c7c0eb4d9b01f8f03f0f0799b1b3601ad3668b372a5366d1ccda1c6ad5a26b34d9a2e40fe87c07e1e0f38e68e66c07e3c0f8f07669b2076339a8e9c73436a36569ad3584d5a6b1acd85b52399b1b361b2c6b34d4c6cb33507c66d1ccda0f874c78e61ab5683c73878d86b34d9a1cd358d9b0e0ecd8d9a1cd8e6c365a873639a3563669a9a0e569ab2cd40
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrrrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.r.r.r.r.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.r.r.r.r.l.r.l.l.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrrrlrllll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrrrlrlllr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrrrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.r.r.r.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x78f0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.r.r.r.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.r.r.r.r.l.r.l.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrrrlrlll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrrrlrllr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.r.r.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1f7cdb23e1d3640737c7361e36801e6fa39ac3c73407379b1cd803f61d63647a39ac0fb07c1ccb9356359a6b03e87c1b33535a35a6c1d38e68e71b43569b20f8e68e6c1f0f0d69b1b341e3c359a6a366c6cd1ab007cde6c7340e73ac03cde5a0f1ce81f34e478e3561e334d59874d98d99a00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.r.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.r.r.r.r.l.r.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrrrlrll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrrrlrlr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.r.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1fe37d00fd6d036f3639b5007c6e273c2ea4769cd0f1e13c7c1b51ad366c203e6ed39b01cde6d1cd801e6f8e68e6c07379b1c80f9b473683c7c1b5683e1e1acd359a1ccda366c383cd8e6878f0d9a6a1e38d58d9a6a6800
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.r.r.r.r.l.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrrrlrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrrrlrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.r.r.r.r.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrrrll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrrrlr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.r.r.r.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrrrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrrrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.r.r.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.r.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrlll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1ff943c0f8e1e6a6b1b20fc61d380fcc3a70f1b078f0eca73634c6ab46d340
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrlrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1f34d1b3651b33547353583f1e0798ea87a3987363934d56358d643d1b1cd1aca7354d6364d0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrlrrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.r.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1fc3c0f8f0799b1b340fc70798ea83c73478da1ad2d91acd358d66c3561acb53358734d33654d60f4e39a399b07c3c35a6c6b341e3c3596c8da6c6cd1ab0766c6c8f1b1aa36699aa86b34d4cd598d68d690
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrlrrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.r.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x7f8f03e3876583d876381bb34d473639a3561cd34d35661d3598d6681ceac72cc6b3361cd635a0f5874d9878e686b34d6359b01f473878e60d9cd358da6c0d9b4d8d91cda39b0d940ff307d01fa1f03d8e8e6b0e71b407f0f03e3c1e66c6cd01f34d0f2c73343d1d35836599ac6cd1acd3583c71ab1b2d4d1ab33586ccd635a1ad3636683666b1acd1acd3586b34d46b4d8d9a3560f1cd1cd86b34d91b34d6359a3561acd8d934d5980
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrlrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.r.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.r.r.l.l.l.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrlrrlllrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrlrrlllrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrlrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.r.r.l.l.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrlrrllll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrlrrlllr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrlrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x78f0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.r.r.l.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrlrrlll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrlrrllr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1ffcc3b1c3d1ce01fc6c73401fcd3907d03f1cc78d839cd358da6c0e6cb51cd8e68c3cd346cd51b335407f50f03e3879a9b1a80
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.r.r.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrlrrll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrlrrlr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrlrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x7fd1ce1e3980fcd8e6c00ff1b1cd80fa81f8e639b06ce69ac6cd06e366c6c8e6c7346ac1e6c7239e1aa3999ca80
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrlrrrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.r.r.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1ff43e03f0f079c734733603f1e07c783b34d901bd8e39b0e71b41ec3a70f1cc359a6b1acd81e39c3c6c35a6c6cd0e69ac6cd86cb0766c6cd0e6c7361b2d439b1cd1ab1b34d4d01bccd8d9b078e639b0d669a873639b0d963669a9a1d96a39b1c9a399a69ac0f9b1cd81e6c7343c786cb507cd343ac73341b4d8d9a35636598d599b0d599ac6b407f18798e87b0e9c0dd58e69a68d666b0e6b1b340e74d98d668e69ac1e8e6b0f1cd0d69b1acd00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrlrrrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.r.r.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x7ff0f03e3c1d9b1b340fc70798eac01fd874e1e39c00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrlrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.r.r.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.r.r.r.l.l.r.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrlrrrllrll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrlrrrllrlr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrlrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.r.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x7ffd07d601fac1f03da68ce9ac8e9c73407f0f80fc3c1e66c6cd800ff8f03e387669a83e61d8e800
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrlrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.r.r.r.l.l.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrlrrrllrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrlrrrllrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrlrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.r.r.r.l.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrlrrrlll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrlrrrllr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrlrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.r.r.r.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrlrrrll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrlrrrlr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.r.r.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrlrrrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrlrrrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.r.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrlrrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrlrrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrlrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrlrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrlr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x7acb592ea4d454
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x7cd39a0eb4738c379a7341d68e718356a5a6a6ad4cd3583c786cb647336399b0d1ab533478f0d96c8e66c733618d5a99a1d69a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x73c3e8cda3ad1c7341ee0ec70f9c1d8e0e956b4b4d41e363c6c355ac8e69ac734d611eb471cd1d68d8d9a0f9c1d8e1f383b1c1ad334d635a669ac0f1b1e361acb591cd358e69ac3603f5cd81d72387cd8e6c0f2e4701f1cc78e60f87c1cd358e69ac06fcd8e6c0f2e46c3e6c736079723980f8e63c7341f0f839a6b1ccd35807a8de1365a3b2d91e3c31b3342ea55b2d92e4d44d56b253b2d91e3c31b334765b23c786366686b4d35a46cb64cd98d68d96c99b31ad0ea1acb5933640
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.l.l.r.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrllrll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrllrlr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1b357a8e69cd84e69cd85d4839b711f34e6c0f34e6c1e3e0ea07a950e6dc47cd39a0eb4738c1ea546e2af1e1d46cd399b09ab52d08
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.l.l.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrllrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrllrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.l.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrlll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrllr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1f363e781e783d403cd8f9c1d8e06cd5ea39a7344d9680ff87c07c783b3636681fc3e03e3c1d9a6d3401f61d8e1ec39c0e78756a39a734636668ead4734e68c6ccd00d7a3784de175217a9527a9529e69e360f1f075a683c78751b34d9a23e368f1b41f0f83669b1ad36078f0d5a8d9a6cd183ab64b4d4366d1d8e3685cab65a6a26ad929d8e368e71b43596b236669ac6ccd35870d96a6684d5a969a9b334d6175920
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrlr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x7b3455dc336c8f38756a1cd983aa3715738cd96c935a1355ad345d485ea952754a79c3ab50e6cc3cc761cd9835a69ad3439c66cb531ad1b3358d6876435a69ad3466ad48e9c73473361acd3646cd358d668d586b34d9335660eb4d0d69a6b4d85d926a6cd353364d684d69a6b4d175217acd152754a2
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrllllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x78f0d56b239a6b1cd35870d5a99a3c786b2d64734d639a6b0d86ad4cd0ea8d56b25c9a9acb593364d684
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrllllrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.l.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x7ad3454
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrllllrrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.l.r.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1f9b1cd80fcd8e6c03c731e3986b2d64736358e6c6b0ea1b2d9336478e63c730d65ac8e6c6b1cd3586ad4365b266cc0fb0e70f61ce07d83ec0e6b4c6b473598d681e3c365b239c6c738d86ad41f473878e60f87c1cd8d68da6c0f1e1b2d91ce36366c356a06b4d35a68ba93535a69acd19ab531ad03cb91e3c31b33479723c786366686b4b5a46cb64cd98d68d96c99b31ad0ea0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrllllrrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.l.r.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x7f340fcd8e6c03cd157363c730ea8d5cd3584d5b25c83e6873c273c2ecd11e6c7b0e703ec1f606ae6b49ad03c786ad91ccd8e71b0ea07aa543e473c26cb479723c78636668754764ab65b266c9ad08
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrllllrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.l.r.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.l.r.r.l.r.l.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrllllrrlrlrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrllllrrlrlrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrllllrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.l.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.l.r.r.l.r.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrllllrrlrll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrllllrrlrlr
