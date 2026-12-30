module

public import PeakReview.Proofs.BoxHigh.Part001

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7857 leaves, numbered 15628 through 23484 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrlrrrl : high.l.l.l.l.r.r.r.r.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x79e383c66f81ce636371b31ac0dc6d1ae98da0f3b0f1ce0e761dc366c078e760f1cec0d9b1b361b33986cd68d9b0d9b1b301e39c3e1d8db03969a6cda3663a583c6cc6b1d8d9b0d99a1ab6590365acc6a6b2d6c4d1a9b38da6358e6c6b51ad361ad3390d5cb239725b3364d463a960
  decide +kernel

theorem pass_llllrrrrrlrrrr : high.l.l.l.l.r.r.r.r.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x7c3c7703f87d8079f700fc368ec7370736c371c00e6d1b9c3a1b63391f0fb603726c736c36e1d436c71d20f1ce1b391dc367339b0371ae686b63a81accd6cd19b526a0e6c770dc74371d1d21ae591acb6c6749a8c0
  decide +kernel

theorem pass_llllrrrrrlrrr : high.l.l.l.l.r.r.r.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.l.r.r.r pass_llllrrrrrlrrrl pass_llllrrrrrlrrrr

theorem pass_llllrrrrrlrr : high.l.l.l.l.r.r.r.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.l.r.r pass_llllrrrrrlrrl pass_llllrrrrrlrrr

theorem pass_llllrrrrrlr : high.l.l.l.l.r.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.l.r pass_llllrrrrrlrl pass_llllrrrrrlrr

theorem pass_llllrrrrrl : high.l.l.l.l.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.l pass_llllrrrrrll pass_llllrrrrrlr

theorem pass_llllrrrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x7c73478c3c73878c6cd3536690d99aa3ad1b4da5a1ab435a5ac9696ab48ec731ad1d366346ab546cb4b56926a734b9a4cd56a926353b1acd46b469aa9d2d334a93355aa55aaaa4
  decide +kernel

theorem pass_llllrrrrrrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x7ca956ae568ab5552a54
  decide +kernel

theorem pass_llllrrrrrrllrlrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrllrlrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x6ad358d4d4b5952
  decide +kernel

theorem pass_llllrrrrrrllrlrlllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x6aab4
  decide +kernel

theorem pass_llllrrrrrrllrlrlllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1b2ce58d669ac3a8da9355a53659a6b1ad0ea8
  decide +kernel

theorem pass_llllrrrrrrllrlrlllrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1d2ad599a6a2d2d9666a4
  decide +kernel

theorem pass_llllrrrrrrllrlrlllrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.l.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x6b3535a3668d668d669b1a8d669b1a9b2c3659a6b0
  decide +kernel

theorem pass_llllrrrrrrllrlrlllrrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.l.r.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1b34d8d4d963659ab0d68d66c6c35a5aa3599a96c98
  decide +kernel

theorem pass_llllrrrrrrllrlrlllrrrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.l.r.r.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x6acd8d98d668d66c6cc359a9acd8359a6b361b43666c6c9ad346b4cd8359a6a6cb1b2cd46b4d83696729ab334d60
  decide +kernel

theorem pass_llllrrrrrrllrlrlllrrrrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.l.r.r.r.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x6cd3535635670d9a6b0d9a6b1b360e59ac6cd3583966b1b34d86d0d9a6b1acd1ab51ab52366c6c6c9accc6cccd586b4d60
  decide +kernel

theorem pass_llllrrrrrrllrlrlllrrrrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.l.r.r.r.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x79b1e0e71c734d8d9b03c786cd8d986cd3536668378d873366686cd6366839b1ac6cd86b3636686cd8d9a3669a86cd35356359b06cd353563566c3669ac0d9b1b346cd8d91b34d4d586acd8d9a1ab358d9a359b06ccd358d98d9a6c3669b1b340d966b1b361ad361ad363586cd358d9b0d9a6c1acd8d9a36668d9a6c6cc0dac6cd1ad361cd361b34d6366359a1acd8d63663669b1a86cccd58d59a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlllrrrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.l.r.r.r.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.l.r.r.r.r.r.r.r.r pass_llllrrrrrrllrlrlllrrrrrrrrl pass_llllrrrrrrllrlrlllrrrrrrrrr

theorem pass_llllrrrrrrllrlrlllrrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.l.r.r.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.l.r.r.r.r.r.r.r pass_llllrrrrrrllrlrlllrrrrrrrl pass_llllrrrrrrllrlrlllrrrrrrrr

theorem pass_llllrrrrrrllrlrlllrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.l.r.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.l.r.r.r.r.r.r pass_llllrrrrrrllrlrlllrrrrrrl pass_llllrrrrrrllrlrlllrrrrrrr

theorem pass_llllrrrrrrllrlrlllrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.l.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.l.r.r.r.r.r pass_llllrrrrrrllrlrlllrrrrrl pass_llllrrrrrrllrlrlllrrrrrr

theorem pass_llllrrrrrrllrlrlllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.l.r.r.r.r pass_llllrrrrrrllrlrlllrrrrl pass_llllrrrrrrllrlrlllrrrrr

theorem pass_llllrrrrrrllrlrlllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.l.r.r.r pass_llllrrrrrrllrlrlllrrrl pass_llllrrrrrrllrlrlllrrrr

theorem pass_llllrrrrrrllrlrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.l.r.r pass_llllrrrrrrllrlrlllrrl pass_llllrrrrrrllrlrlllrrr

theorem pass_llllrrrrrrllrlrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.l.r pass_llllrrrrrrllrlrlllrl pass_llllrrrrrrllrlrlllrr

theorem pass_llllrrrrrrllrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.l pass_llllrrrrrrllrlrllll pass_llllrrrrrrllrlrlllr

theorem pass_llllrrrrrrllrlrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x6ad4cd35365ac99cc6a3355ad24d4d65ac99b316b2d4cd5499ad2d531336b4935359a5a99aa96ac99aaa4baa4a
  decide +kernel

theorem pass_llllrrrrrrllrlrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x763b8c3cc6cd439d18e71b1a6b34c6b34cd46aa9aa8d9b331cccd51ad351b349aab528d5a954
  decide +kernel

theorem pass_llllrrrrrrllrlrllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x763ad0d9a3a761b343599a5b2d2359b2d1ccb4c6a6b58d6351aa8d68f1b1c6b4b51b2d31a8d56a8d9699a5ab499aaa5ab33498
  decide +kernel

theorem pass_llllrrrrrrllrlrllrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1acd34d58d59a359a3669a359a5a8d669b1a9aa35568
  decide +kernel

theorem pass_llllrrrrrrllrlrllrrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1ad2d5334
  decide +kernel

theorem pass_llllrrrrrrllrlrllrrrrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x6b363668d69a8d69a9c35666c8d59b1b346b360d56acd43966a6ad3584d56b25a359b1ac6c9acd346b34cd586b2d0ea8
  decide +kernel

theorem pass_llllrrrrrrllrlrllrrrrllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x752ad5a669a8baa4d4d66c6a6b266b2d24
  decide +kernel

theorem pass_llllrrrrrrllrlrllrrrrllrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1b8d8d9b0d66c6cd0d66c6cc6ccd0d9a6a6ac6b343659ab1ab46b343669a9ab1acd1acd86b34d836669ac6cd1acd86b34d86b36358d90d66c6c6c9aac6cb30
  decide +kernel

theorem pass_llllrrrrrrllrlrllrrrrllrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l.l.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x6cd36359b0d5a8d65b263668d9a6a6ac6acc6ad0d65ad235a669a9acd898
  decide +kernel

theorem pass_llllrrrrrrllrlrllrrrrllrrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l.l.r.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x733358d9a3669b0d9a6c6cd0d99b1b346cd360d66c6cd1b34d86cd3636683669b1b361b2d91b34d9360d9a6c6cd86cd8d986cd8d93561b334d6366835a69b361d46ad49a9b2cd8d98d9a0
  decide +kernel

theorem pass_llllrrrrrrllrlrllrrrrllrrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l.l.r.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x7370e6e0f8c72d9a721b998d66c1d8db0d9b1ac0e9ae69a1d6366c1cdb0da6b06cd34d58d59b0d9a6b0d9a6b1b36039b61b63587636366c1b3358d68d66c6b06cd358d9b0d9b1ac3669a6b36039b86ce7076358d66c366c6b0736366c39b1ac366c6b1acd81cd8d6359b0d66c6cd0d66c6cd1b34d40d9b1cc6ad1ab361b3361acd358d9b06cd34d9a6c1b33635a3669ac355b21acb59335a986b36358d66c359b1b34359b1b31b2d0d99a99acc0
  decide +kernel

theorem pass_llllrrrrrrllrlrllrrrrllrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l.l.r.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l.l.r.r.r.r.r.r pass_llllrrrrrrllrlrllrrrrllrrrrrrl pass_llllrrrrrrllrlrllrrrrllrrrrrrr

theorem pass_llllrrrrrrllrlrllrrrrllrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l.l.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l.l.r.r.r.r.r pass_llllrrrrrrllrlrllrrrrllrrrrrl pass_llllrrrrrrllrlrllrrrrllrrrrrr

theorem pass_llllrrrrrrllrlrllrrrrllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l.l.r.r.r.r pass_llllrrrrrrllrlrllrrrrllrrrrl pass_llllrrrrrrllrlrllrrrrllrrrrr

theorem pass_llllrrrrrrllrlrllrrrrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l.l.r.r.r pass_llllrrrrrrllrlrllrrrrllrrrl pass_llllrrrrrrllrlrllrrrrllrrrr

theorem pass_llllrrrrrrllrlrllrrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l.l.r.r pass_llllrrrrrrllrlrllrrrrllrrl pass_llllrrrrrrllrlrllrrrrllrrr

theorem pass_llllrrrrrrllrlrllrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l.l.r pass_llllrrrrrrllrlrllrrrrllrl pass_llllrrrrrrllrlrllrrrrllrr

theorem pass_llllrrrrrrllrlrllrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l.l pass_llllrrrrrrllrlrllrrrrlll pass_llllrrrrrrllrlrllrrrrllr

theorem pass_llllrrrrrrllrlrllrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1ec3a6b60f1e0dc66d358d6364738d8d359a6872cd635a1ad358d60d738c6cd961b34d6874d8d86cccd58d59a359a359a0da6b1b31b346b34d351b334d4d960
  decide +kernel

theorem pass_llllrrrrrrllrlrllrrrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1f0f83b1cdb1cd06ce69a3999ab07635ac35a6b039f186d8d9b073a39b078d8d9a6a36669ab0d59a6b435a6b1ac0e9b46d361cd86b3358d4d6686b4d8d636635a5a836738d8d1b8cd9986cd635a0e6c7361b34d986cd8d9365a1b2ccd986b34d68d9a1ad4cd2d6691ab3636635a359a6c355a86aad1acd34d9635668d68399ac6b361ad3586b36361acd8d68d668d99a1b34d63663668d9b1b1b21acd34cd9661b2cd58d668d6686b34b64cd5698b59a90
  decide +kernel

theorem pass_llllrrrrrrllrlrllrrrrlrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x78da3669a8d99a6ac35669ad0d69ac6b0d59b1b346b361b34d8359a6b1b346b346b36363643669b1a9b2c6cb350
  decide +kernel

theorem pass_llllrrrrrrllrlrllrrrrlrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l.r.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x6cd8d9a3669a8d9a6a6ac3566c6cd0d59b1b346b360d59b1b31ad1acd8d60d66c6b1acd86cd8d86b34d3590
  decide +kernel

theorem pass_llllrrrrrrllrlrllrrrrlrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l.r.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1b8dd1cd8739c0dd1b873706b4d6366c39b1ac0e6e1b361cd8d6359b0734d8d9b0d66c6cd03c786e36366c1cd8d9b0d9b1b341b363668d9a6a36669ab0366c6b1acd86cd8d61acd8d63666c1b36358d66c359b1b341acd8d9a3669a8d9a6a6ac1b3363668d9a6a3669a9ab0d59b1b340d66c6cd1cd361b34d8d9b06cd36366c366c6cc1b3636636668d966c1b3636636668d966b0d66c6b06b36366359a3569c359b1ac3566c6b1acd80
  decide +kernel

theorem pass_llllrrrrrrllrlrllrrrrlrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l.r.r.r.l.l.r pass_llllrrrrrrllrlrllrrrrlrrrllrl pass_llllrrrrrrllrlrllrrrrlrrrllrr

theorem pass_llllrrrrrrllrlrllrrrrlrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l.r.r.r.l.l pass_llllrrrrrrllrlrllrrrrlrrrlll pass_llllrrrrrrllrlrllrrrrlrrrllr

theorem pass_llllrrrrrrllrlrllrrrrlrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x6ce7c61b98d9ac1cda39b03d874da1e38733658d66c35a6b0d69b1b03d1cc6c6b4d8d63661b3636364d669a0
  decide +kernel

theorem pass_llllrrrrrrllrlrllrrrrlrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x6cf61dc3673639b01f383e3c1ce39b1b300f1e378dc07c3b1b69a06cf46e1cd83c6e1b86cd8d98e66c0dc7361cd36366c1b363668d9a6a0d9cd8e6c1b639a3669a8734d3658d59b00f61e70d9cd341ec3b1ad06e39b1b360e6c7361b363660e6c6cc6cd346cb3583c66ccd1acd61b34d606db1cd0f1b1b34d43669ab1acd8366b1b361ad360d9a6a6cb1ab361b34d61b34d636680
  decide +kernel

theorem pass_llllrrrrrrllrlrllrrrrlrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l.r.r.r.l.r pass_llllrrrrrrllrlrllrrrrlrrrlrl pass_llllrrrrrrllrlrllrrrrlrrrlrr

theorem pass_llllrrrrrrllrlrllrrrrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l.r.r.r.l pass_llllrrrrrrllrlrllrrrrlrrrll pass_llllrrrrrrllrlrllrrrrlrrrlr

theorem pass_llllrrrrrrllrlrllrrrrlrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1f9c0de83e3c1ce39b1b36078e366c6c8e6c6a6ccd06e68e66cb0d9a6b03b1cdb1cd06ce69a39a69ab0798d9ac35a6b073639b0d9b1b23669a9b2c3659ac6cd0d59a6b46cc0f31b3586b4d61d36361b2cd635a359a359a1acd35a366359a359a6c6a0
  decide +kernel
