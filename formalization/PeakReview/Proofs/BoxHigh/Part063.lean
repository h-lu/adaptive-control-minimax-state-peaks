module

public import PeakReview.Proofs.BoxHigh.Part062

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7928 leaves, numbered 487936 through 495863 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrlrrrrlrlllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1e370d9b1b2366c6c9b34d0d999ab1ab4359a6b1ac3669a6ac6acd1acd1acd0d9a66ac6acd1acd1acd1acd36350
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1cde3c0de37078f0dc7346cd80ec6dc73606ce6c68f1a6cb03c6dc1ce8d9b0e6c6cd06e8e6c39c734359b1ac6b360738d9a39a6c3669b1b343669b1b346cd35073639b0e69b1b239a6c6c9b330d966a6b40e786e39b0dc7341cdc371b0d9b1ac6b3606e39a366c3669b1b34366c6cc6cd35078e366c6c8d9b1b26ccc3659a6b41b36358d66c359b1b30d66c6cc6cb0d9a6a6b1acd0d999a9ab46b340
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.l.l.l.l.r pass_llllrrrrrrllrlrlrrrrlrlllllrl pass_llllrrrrrrllrlrlrrrrlrlllllrr

theorem pass_llllrrrrrrllrlrlrrrrlrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.l.l.l.l pass_llllrrrrrrllrlrlrrrrlrllllll pass_llllrrrrrrllrlrlrrrrlrlllllr

theorem pass_llllrrrrrrllrlrlrrrrlrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x1f87c0d9ee0f3c1b39b1cd80e7c70798e66cb00e71cf8f0378c78cd960f1b61b4d607b0f31b3583d1d360e71cd8d91cd8e4d99872cd4d686cd358d603f0e1cce746d361cd81b39c6c68e719b2c0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.l.l.l pass_llllrrrrrrllrlrlrrrrlrlllll pass_llllrrrrrrllrlrlrrrrlrllllr

theorem pass_llllrrrrrrllrlrlrrrrlrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1ff07d00fcc0ee7703c73e3807e0fb03b1b39b873701b39b8739839b87361cd8d9a39a6c079e0d9cd8e6c0dc73636473634d9601f7037b03e3c1b8e7386cd81cf0dc6c6c8e6c726b34d06f18f19b2c3669ac0ec736c73606ce6c7236c726ccc1d8d9cb0d9a6b073639b0e69b1b30e69b1b31b34d436699ab1ab3439669ac6b01f1cdb078e683e86e1e6399ab0d9a6b0d9a6c0dce1c6d358d636474d63639359980
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.l.l pass_llllrrrrrrllrlrlrrrrlrllll pass_llllrrrrrrllrlrlrrrrlrlllr

theorem pass_llllrrrrrrllrlrlrrrrlrllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x7ee06e7c700fc1f6076367370e6e0367370e6c1b70e6c39b1ac6cd80f3c1b39b1cd06e39a68e69a6ac03ec1f41e70d9cd8e68371cd351cd34d960f31ccd51ad3581d8db8e6839cd34734d960ec7351acd839b1cd1b36351b363536586cb34d61ab4d63580
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrllrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x7c3f03c6f1bc0737873703c786ec3b1b3439d1b3601d8d9cdc39b80d9cdc39b06dc39b0e6c6b1b3600e79e06f1e0dc739d0dc73601cde3c0de37078f0dc6c6cd8078f0de1d8dac1bb0ec6cd0371cdb06e3c6d06e68e66b0d9a6b0e69ac6b360371e3686e8e6c1cd8d98d66c359b1ac1b6366359b0d9b1ac3669ac6b3603c6dc1ce8d9b0e6c6b06e8e6c39c6c359b1ac6b3606e36366c359b1b2359b1b26cb00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrllrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1f87d80f87c1cde3c0de3c1cf0dc7378e06f0ec6d600f1bc6dc0737873703c6e1bb0ec6cc39c6cd800
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.l.r.l.l.r pass_llllrrrrrrllrlrlrrrrlrllrllrl pass_llllrrrrrrllrlrlrrrrlrllrllrr

theorem pass_llllrrrrrrllrlrlrrrrlrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.l.r.l.l pass_llllrrrrrrllrlrlrrrrlrllrlll pass_llllrrrrrrllrlrlrrrrlrllrllr

theorem pass_llllrrrrrrllrlrlrrrrlrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1f703fc3e00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.l.r.l pass_llllrrrrrrllrlrlrrrrlrllrll pass_llllrrrrrrllrlrlrrrrlrllrlr

theorem pass_llllrrrrrrllrlrlrrrrlrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1f1cfd837b801e39dcf8e078e7400
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.l.r pass_llllrrrrrrllrlrlrrrrlrllrl pass_llllrrrrrrllrlrlrrrrlrllrr

theorem pass_llllrrrrrrllrlrlrrrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.l pass_llllrrrrrrllrlrlrrrrlrlll pass_llllrrrrrrllrlrlrrrrlrllr

theorem pass_llllrrrrrrllrlrlrrrrlrlrllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1cdb0db1b343c6d1b360d9b1b346b361acd8d60d9b1b31acd86b363586b36358d66c0d66c6cd1b34d86b3636686b363668d9a6a0e6c6cd1cd361b33636686b363668d9a6a1b34d4d58d59a0d66c6b1acd86b363661acd8d98d586cd35335986cd35358d668d66c0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x6e39cec1b8e6d80e6e1cdd07639ac366b1b343b1b346b36039bb06e39b06d8d9b0d9a6b0da6b1b341d8da3669b0e9b1b34359b1b346cd3603c786e39b0dc7341ce70dc734366c6cd1b34d81b8e68d9b0d9a6c6cd0d9a6c6cd1b34d40de386e399a1ccd58d6686d8d9a3666c1b334d8d9a359b0d66c6cd072d363668d66c359b1b34359b1ac6b3606ccd8d9a3669b0d9a69b34359b1b346cb50734d8d9a3669b0d9a6c6cd0d9a6c6cd1b34d43669a9ab1ab340
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.l.l pass_llllrrrrrrllrlrlrrrrlrlrllllll pass_llllrrrrrrllrlrlrrrrlrlrlllllr

theorem pass_llllrrrrrrllrlrlrrrrlrlrllllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1e6366b0d9b1b3436c6cd1acd835669ac6b361acd8d60d669ac6cd86b363586cd358d66c0d66c6b1acd86b363661acd8d98d960
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrllllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x7c635b8e68e6c0dcd8db0738f0d9b1b340ec736c7341b39a68d9a6ac0e6c7346e361b34d8d66c1b34d8d66c3669a86b363668d968d966c1cd8e68d99a8d99a9b0d59a6b0371b1ce1b34d8d9b06cd36366c3669a86cd8d98d963659b078e36668d99a6c35669ac1b34d4d58d598d99a8d9a6b1b340f1b1b34d46cd353586acd8d986b36366359b06b34d63668d9a6b06b34d63668d9a6b0d9a6c6cd80
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrllllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.l.r.l.l pass_llllrrrrrrllrlrlrrrrlrlrllllrlll pass_llllrrrrrrllrlrlrrrrlrlrllllrllr

theorem pass_llllrrrrrrllrlrlrrrrlrlrllllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1b39b873703c6dc1d378d8dc0db8f073366c73039b9c1b98e66ac036e1cdc1cde383731ccd583b1b61cd8d9a06ec3b1b35839b61b63668371cd351ccd3586b34d61b36366359b00d9cdd839ce81cdc39b83c6d87363661d8d9a359b01cdd0e7383b1b346b361b363660e6d1b361cd8d61acd8d6359b00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.l.r.l pass_llllrrrrrrllrlrlrrrrlrlrllllrll pass_llllrrrrrrllrlrlrrrrlrlrllllrlr

theorem pass_llllrrrrrrllrlrlrrrrlrlrllllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1e3c3761d8e6b06ec3b1b340dc736c1b8f1b41b9a399ab0d9b1b34366c6cd1acd80dc763686e8e9ac1b358d668d66c359b1b341b63668d66c366c6cd0d66c6b1acd80
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrllllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x73c371cdcf01b8f1bc78039bb0739dc079e1e0dc674d639a371b0371b8d8d9b06e3639b0d66c6cd0378f06e39b1b341cf0d9a6a39a6a6ac039cee06e39b981bc7839e1b3636683c786cd8d91cd8d93560db8e61e38d58734d636681d8e73639a0d9cd8e46d393560f386cd61ccd8d9a0e6c7346cd351b34d4d61ab363661ab36366359b00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrllllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.l.r.r.l pass_llllrrrrrrllrlrlrrrrlrlrllllrrll pass_llllrrrrrrllrlrlrrrrlrlrllllrrlr

theorem pass_llllrrrrrrllrlrlrrrrlrlrllllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x6ec3b86ce6f0737600e79e06f1e0e71e39d0dc73600
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.l.r.r pass_llllrrrrrrllrlrlrrrrlrlrllllrrl pass_llllrrrrrrllrlrlrrrrlrlrllllrrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.l.r pass_llllrrrrrrllrlrlrrrrlrlrllllrl pass_llllrrrrrrllrlrlrrrrlrlrllllrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.l pass_llllrrrrrrllrlrlrrrrlrlrlllll pass_llllrrrrrrllrlrlrrrrlrlrllllr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1b5a68b9353666c6b1b34d61ab646b4cd9a386d33438f52cd13ac94d66c6cd1b2d1b2d361ab3361ab34d6359b072d34d9a6b06ccd4d68d9a6b0ea1ad2d668cd5a90
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1bb8c3b1b39b1cd039d8798d9ac0e71c736358d9b073636366c359b1b341b3639a3669a8d9a6a6b0738d9a6a39a69ab0d66c6cd0399ccd8e6c1b3639b0d9b1b30738e3669a8d99a9ac1b369a39a6b0d66c6cc1acd8d98d963566c359a6b0d59a6b1b36036734d1b34d5872cd8d9a1b363668d66c1ab363663668d66c6b06acd8d6359b0d66c6b0d9a6b1acd80
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x6e8dc39e0d9a6c736358366cc6b474d639a1acb5a68365b346c6ad930e6738d8e6c1b8d8e70d669b341ce368d5a8d96a70356a6726b46b2d9336a635a0d9a6c6cd3586b51acb663873346b363668d968d969b0d666c1aad9a6c0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrllrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.l.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x6b34d9a3a36a4e5a3566c6cd1acd83aa355ab3584d5ac97523666c6cd1b34d86ccd8d9a1acd8d9a356a1b34d93635660
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrllrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.l.l.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1ba39d839e0e5ab1acd1b34d874d6366835ac6cd1b3361d3639a1acd8d9a3669b03a6b1cd1b8d86cd36359b06cd36366c3669b20
  decide +kernel
