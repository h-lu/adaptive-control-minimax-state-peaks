module

public import PeakReview.Proofs.BoxHigh.Part012

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7389 leaves, numbered 100738 through 108126 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrlrrllrlrrrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x6f1b83c786f0f1b9b80dd87639cd8e6c00f1e1bc3c6f1b80dd87639cd3406e39e780dc7378c0de37078f0d5ad078f0d9a6cd0d9a6cd1b0739b1cd0dc7346cd350d9c9ab1ab34037370e6e06e37839e781e7836734d41cde30db1b34078de0e798763668736c369ac0dd87636c1cec3a6b06cd639668d99b0d99ac6cd00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrlrrrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.l.r.r.r.r pass_llllrrrrrrllrlrlrrllrlrrrlrrrrl pass_llllrrrrrrllrlrlrrllrlrrrlrrrrr

theorem pass_llllrrrrrrllrlrlrrllrlrrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.l.r.r.r pass_llllrrrrrrllrlrlrrllrlrrrlrrrl pass_llllrrrrrrllrlrlrrllrlrrrlrrrr

theorem pass_llllrrrrrrllrlrlrrllrlrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.l.r.r pass_llllrrrrrrllrlrlrrllrlrrrlrrl pass_llllrrrrrrllrlrlrrllrlrrrlrrr

theorem pass_llllrrrrrrllrlrlrrllrlrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.l.r pass_llllrrrrrrllrlrlrrllrlrrrlrl pass_llllrrrrrrllrlrlrrllrlrrrlrr

theorem pass_llllrrrrrrllrlrlrrllrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.l pass_llllrrrrrrllrlrlrrllrlrrrll pass_llllrrrrrrllrlrlrrllrlrrrlr

theorem pass_llllrrrrrrllrlrlrrllrlrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x6f0e6e0f1b586d8d9876398d9b039e61d8d9a1cda366c1b34d6359a359a6b03747361cd8d61acd358d6686b36358d668d669a839b87361cd8d6364736358d9359a61b33353558359a6b1b346cd361acd8d91b34d8d9a3561b34d4d35586cb34d58d60d9ac6b31acd86b363586cd36359a1acd358d668d9a6a1acd8d4d58d59a1acd35354d563586ccd3353563590d669a9aa6cb346b346b31ab4d31acd34d4d50
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrlrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x79e0d9cd8d9b036736364736398d58378e1ce365873358d668366c6cd1b34d46cd35386acd351b2cd358d9a0e6c7361b34d46cd364d61b2cd358733534d98d6686cb353669b039a69b1b31acd86b363586cd36359a1acd358d66c356a0dac6cd1acd86cd8d61b34d6359a1acd8d6359b0d9a6a1acd8d93563659a0d5a6b346726d4b1b34d4d359359a0d5969ac6cd3586c6d49ad353391acd353563566359a1ad60
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrlrrrrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1cb34d5ab459cb0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrlrrrrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1dc366b6836734e6c1cd39b0e0de3c1b8d9a6cd81b8d9b46cd839b1e361ab5a036a59ca6b4d9a33936b160d9cd1726d4b1cd8e6c368da935a6cd19c86d439b1cd86b5a1ab6689b353668e3691cd8e6c3669a8d9a6c9b0d9669a86ae5686ad3659a8c36e37078f0d9b1b341e3c3669b2366c6c9ab0739b1c8dc7346cb0d9a6c6b30734d8d9a368d5a9356668d59a6b1b341b8d8d9b0d69a8d5a6c98d9669a8d969a6b1acd0d69acd06cb4d366359a359b1ac359b1b343669ac6b346d40
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrlrrrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.r.l.r.r.l pass_llllrrrrrrllrlrlrrllrlrrrrlrrll pass_llllrrrrrrllrlrlrrllrlrrrrlrrlr

theorem pass_llllrrrrrrllrlrlrrllrlrrrrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x6cd6b4369cd18e6c7361b1b5239e1b36366c1cd8d9cc36a1ce6371b0d66b3435a6cd860d672cd0e569ab5a2ce58635a6cd46726d4b1b3636636364d99a1b51b588f1e1ccd8d9b06e368d9b0d5a6c86cd8d9a3658d99a9a1b8e68d96a3669a9b0d59a6b06ad4b4d58d669ac1acd364e364d9635666a6cd0da86accd63668d9a6c35a6c8d669b3460
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrlrrrrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.r.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x78f0e79e079e0d9cd8d9a07378f03e31ccd580de1e36e3701bb0ec739681b39b1b360e6c7361b4d8d9a0e6c7361b34d46cd353560e786cd351cd364d5872cd3580de1e36cd06ec3b1cd06ce69a8e6c726ac39669ac399a6cc6b341b71cc3c71b2c399b1acc39ac6b346b360d59a6b1b346cd3580
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrlrrrrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.r.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x73c37878db8e6c06ec3b1ce6c73600f1cee06e39bc7806d9b83c786c3c786ad686b4d9a30e73639b06e378359b341b8dc366a6d360d9b1ccd86d403c73ce06e39bc7806dc73703c786cd366c0f1e1b36399b06ce68d9b0d5ac0e73639b06e39b0e69b1b341b8e6c3669a8d9a6a6ac0770d9cd8e7303673639b073639b0d69b340de3c1b8d9b1b36073c366c6c8e6c726ac0d9b1b361b1b526b4d9a2e46cd8d9a356a35a6a635669a80
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrlrrrrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.r.l.r.r.r.r pass_llllrrrrrrllrlrlrrllrlrrrrlrrrrl pass_llllrrrrrrllrlrlrrllrlrrrrlrrrrr

theorem pass_llllrrrrrrllrlrlrrllrlrrrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.r.l.r.r.r pass_llllrrrrrrllrlrlrrllrlrrrrlrrrl pass_llllrrrrrrllrlrlrrllrlrrrrlrrrr

theorem pass_llllrrrrrrllrlrlrrllrlrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.r.l.r.r pass_llllrrrrrrllrlrlrrllrlrrrrlrrl pass_llllrrrrrrllrlrlrrllrlrrrrlrrr

theorem pass_llllrrrrrrllrlrlrrllrlrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.r.l.r pass_llllrrrrrrllrlrlrrllrlrrrrlrl pass_llllrrrrrrllrlrlrrllrlrrrrlrr

theorem pass_llllrrrrrrllrlrlrrllrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.r.l pass_llllrrrrrrllrlrlrrllrlrrrrll pass_llllrrrrrrllrlrlrrllrlrrrrlr

theorem pass_llllrrrrrrllrlrlrrllrlrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1b39f1e07c7839e1b8e6c371cd01cef0e6c0ee391e38d9a680f70770e7370e6c07e3c0f8e1b3669a81cf0de1e3686e8e6c0dc73a1b8e6c1b58d9a359b0d9b1ac0f1ce1b8e686cd8d68d69a1d358d9a3669b0d66c6c83c78738da36686e39a3668d69a6a1b34d4d5355a03dc1dc39cd8d07cc3a6b073c371cd1b343c731b346cd36350e69a9ab1b2cd0e66a9aac6b0739b1cd0e6c7361cd3636439b1a6cb1b2cd0d9aa6ad1acd0e69b1a9b2c6cb346b346ad340
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrlrrrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1cf383ce1b39a6a0e6e61b636683c786cd8d91b363668d586cd353635986cd358d59a359b03673639a1cd8e68d99a8734d3563566873356359a359b06cb334d58d669ac0d9ac6b346b361b33636686b36358d66c1acd8d6359b0d669b20f1b46cd61d3636686b36358d66c1b33635a3669b0d66c6c86cd36364d9636669a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrlrrrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1bc6e0f1e1bc3c6d9a0dd876366c03c786ec3b1b60dd874d606e39b60dc7360dac6cd1b3361b34d636680dcdc39b81e37839d874d61cd8d9a078dc39c6cd1cd360dc73473361b34d8d980
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrlrrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.r.r.r.l.l pass_llllrrrrrrllrlrlrrllrlrrrrrrlll pass_llllrrrrrrllrlrlrrllrlrrrrrrllr

theorem pass_llllrrrrrrllrlrlrrllrlrrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1e39bc6e03d87637370e6c036737839bb01bc39b83c6f1b81b71cd0f1c6cb41d8e734d0e6b1acd01b70e6e0f1b6686d636687639a3666c0e7987636687368da6b07335635668d66c359b1ac06cf1ce86e39b039bc1cdc1d8d9a359b0d9b1ad039b87361cd63668d9a6c1d363668e69b0d66c6c80
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrlrrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.r.r.r.l pass_llllrrrrrrllrlrlrrllrlrrrrrrll pass_llllrrrrrrllrlrlrrllrlrrrrrrlr

theorem pass_llllrrrrrrllrlrlrrllrlrrrrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.r.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1b8f1cf381b8e6e6039bc1cdd81e70d9cd8d9b03673639a1cd8e68d960de38738d9a6a1ccd58d6680e6f07376079c36734d0d9ac6b3436c6cd1acd81e36cd0dac6cd0ec7347335839a69ac6acd1acd86b363580
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrlrrrrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.r.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x6ce6f073760378737078dcd8378dc1e3c36b03b1ce6c7360739b1cd83c6e1b34d9b00378737078de370378dc1e3c366c6cd80ec739b1cd81ce6c734371b1b2d01cee0ee1b39b1cd80e6f1e06f1c39c6cd3503c786b4d9a1b34d9b0e1b36366c36a356a478dc366c6c8d9b1b31ab0d99a9b1b300
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrlrrrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.r.r.r.r.l.l pass_llllrrrrrrllrlrlrrllrlrrrrrrrlll pass_llllrrrrrrllrlrlrrllrlrrrrrrrllr

theorem pass_llllrrrrrrllrlrlrrllrlrrrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1e39bc6e03d87637370e6e00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrlrrrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.r.r.r.r.l pass_llllrrrrrrllrlrlrrllrlrrrrrrrll pass_llllrrrrrrllrlrlrrllrlrrrrrrrlr

theorem pass_llllrrrrrrllrlrlrrllrlrrrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1b3d87636737839bb007cf03cf06cf1cf306e39b400
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrlrrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.r.r.r.r pass_llllrrrrrrllrlrlrrllrlrrrrrrrl pass_llllrrrrrrllrlrlrrllrlrrrrrrrr

theorem pass_llllrrrrrrllrlrlrrllrlrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.r.r.r pass_llllrrrrrrllrlrlrrllrlrrrrrrl pass_llllrrrrrrllrlrlrrllrlrrrrrrr

theorem pass_llllrrrrrrllrlrlrrllrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.r.r pass_llllrrrrrrllrlrlrrllrlrrrrrl pass_llllrrrrrrllrlrlrrllrlrrrrrr

theorem pass_llllrrrrrrllrlrlrrllrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.r pass_llllrrrrrrllrlrlrrllrlrrrrl pass_llllrrrrrrllrlrlrrllrlrrrrr

theorem pass_llllrrrrrrllrlrlrrllrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r pass_llllrrrrrrllrlrlrrllrlrrrl pass_llllrrrrrrllrlrlrrllrlrrrr

theorem pass_llllrrrrrrllrlrlrrllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r pass_llllrrrrrrllrlrlrrllrlrrl pass_llllrrrrrrllrlrlrrllrlrrr

theorem pass_llllrrrrrrllrlrlrrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r pass_llllrrrrrrllrlrlrrllrlrl pass_llllrrrrrrllrlrlrrllrlrr

theorem pass_llllrrrrrrllrlrlrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l pass_llllrrrrrrllrlrlrrllrll pass_llllrrrrrrllrlrlrrllrlr

theorem pass_llllrrrrrrllrlrlrrllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x7cc3b1b343c6c399aa6ab1ab1ac8d9cb1cb346b346ad346ad34c359a69a6a6ab0d669ac6b0d659a6a6b1a8d669a6a6a9aac6ac6b26b28d655a8
  decide +kernel
