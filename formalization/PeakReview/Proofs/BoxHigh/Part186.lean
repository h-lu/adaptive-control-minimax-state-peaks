module

public import PeakReview.Proofs.BoxHigh.Part185

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7600 leaves, numbered 1441088 through 1448687 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrrlrlllrllrrrlrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.r.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1f1e0d9bcf03cf0739b1b3c680df1e07c78366ec3b1cc3761d35800d9be3c0f8f073761d8dac1bb0e9b00df1e07c7c0d9b8e68e71b00739f1f00f1cef0e6c039f0ec68dd87636c073760e6ec0d6729ae4d6581cdd839ba0dc6d26cb46d3536683cc6c734d6476366359b06ad5a06cdd874d61b8e683c73a1e39c1ccd4d9a3669ac0f1ce1e3986b34d6359a1cd8d6369b0d9a6a00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrlllrllrrrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.r.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.r.l.r.r.l.l pass_llllrrrrrrllrrrlrlllrllrrrlrrlll pass_llllrrrrrrllrrrlrlllrllrrrlrrllr

theorem pass_llllrrrrrrllrrrlrlllrllrrrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1f0fc0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrlllrllrrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.r.l.r.r.l pass_llllrrrrrrllrrrlrlllrllrrrlrrll pass_llllrrrrrrllrrrlrlllrllrrrlrrlr

theorem pass_llllrrrrrrllrrrlrlllrllrrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1e6f8f01cdf87c00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrlllrllrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.r.l.r.r pass_llllrrrrrrllrrrlrlllrllrrrlrrl pass_llllrrrrrrllrrrlrlllrllrrrlrrr

theorem pass_llllrrrrrrllrrrlrlllrllrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.r.l.r pass_llllrrrrrrllrrrlrlllrllrrrlrl pass_llllrrrrrrllrrrlrlllrllrrrlrr

theorem pass_llllrrrrrrllrrrlrlllrllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.r.l pass_llllrrrrrrllrrrlrlllrllrrrll pass_llllrrrrrrllrrrlrlllrllrrrlr

theorem pass_llllrrrrrrllrrrlrlllrllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1f9e03fc3e00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrlllrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.r pass_llllrrrrrrllrrrlrlllrllrrrl pass_llllrrrrrrllrrrlrlllrllrrrr

theorem pass_llllrrrrrrllrrrlrlllrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.r pass_llllrrrrrrllrrrlrlllrllrrl pass_llllrrrrrrllrrrlrlllrllrrr

theorem pass_llllrrrrrrllrrrlrlllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r pass_llllrrrrrrllrrrlrlllrllrl pass_llllrrrrrrllrrrlrlllrllrr

theorem pass_llllrrrrrrllrrrlrlllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l pass_llllrrrrrrllrrrlrlllrlll pass_llllrrrrrrllrrrlrlllrllr

theorem pass_llllrrrrrrllrrrlrlllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x7f0f80fc3e079dee0737c7801dbcf01ce7603f07d81dc36739c3c6c0d9e398d9a1cd8e68da69a83e31b36586cd35601cf8e760f1cd03e39b0e707c38e9ac6b1b200fe1f01fa1c3e3b30da6b43c700
  decide +kernel

theorem pass_llllrrrrrrllrrrlrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l pass_llllrrrrrrllrrrlrlllrll pass_llllrrrrrrllrrrlrlllrlr

theorem pass_llllrrrrrrllrrrlrlllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1fc3c7d1cd1cc0f61d3680fb0e9b50c7d0cf34c738cd51ab51a0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrlllrrlrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.r.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x7c73cb078e683f306f079b1a3c66cb0d9a6b0d9a9ac0de1cd874d6358d6474d63568d935960
  decide +kernel

theorem pass_llllrrrrrrllrrrlrlllrrlrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.r.l.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1f60fcc0fe0de078f0e7474d61d3636681e3c3a6c6cd1cd343747361b361b34d8d41e6c723c71b4d30e66a9aac0ec6e6e8739c06e73878d83e1b61cd8d63641dc37363439cb1cb341bb0e9b0dc7343666b1ad1ad34369ac6cd1b34d61acd8d43669ac6b26cb1acb343669a9aa6ab1ab40
  decide +kernel

theorem pass_llllrrrrrrllrrrlrlllrrlrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.r.l.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1e6fc3e01e39de1cd803f07d81f87c0dc6f8f03e38738d96839e68758d9a039e1cf343ac6cd0e7473581f0ec6d60dd874d83c66ac6b346b361acd8d603f0de078f0e747361cd8d6078f0e6c6b46c8dc7346cd1acd300
  decide +kernel

theorem pass_llllrrrrrrllrrrlrlllrrlrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.r.l.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.r.l.r.l.l.l.r pass_llllrrrrrrllrrrlrlllrrlrlllrl pass_llllrrrrrrllrrrlrlllrrlrlllrr

theorem pass_llllrrrrrrllrrrlrlllrrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.r.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.r.l.r.l.l.l pass_llllrrrrrrllrrrlrlllrrlrllll pass_llllrrrrrrllrrrlrlllrrlrlllr

theorem pass_llllrrrrrrllrrrlrlllrrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x7f1f00ff0f00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrlllrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.r.l.r.l.l pass_llllrrrrrrllrrrlrlllrrlrlll pass_llllrrrrrrllrrrlrlllrrlrllr

theorem pass_llllrrrrrrllrrrlrlllrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x7c73e39de1cd80f1cf34c01e3b1f874d873600
  decide +kernel

theorem pass_llllrrrrrrllrrrlrlllrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.r.l.r.l pass_llllrrrrrrllrrrlrlllrrlrll pass_llllrrrrrrllrrrlrlllrrlrlr

theorem pass_llllrrrrrrllrrrlrlllrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x7e39e6f8f80739f86f4003c73e39db87340f1e3a800
  decide +kernel

theorem pass_llllrrrrrrllrrrlrlllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.r.l.r pass_llllrrrrrrllrrrlrlllrrlrl pass_llllrrrrrrllrrrlrlllrrlrr

theorem pass_llllrrrrrrllrrrlrlllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.r.l pass_llllrrrrrrllrrrlrlllrrll pass_llllrrrrrrllrrrlrlllrrlr

theorem pass_llllrrrrrrllrrrlrlllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrllrrrlrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.r pass_llllrrrrrrllrrrlrlllrrl pass_llllrrrrrrllrrrlrlllrrr

theorem pass_llllrrrrrrllrrrlrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r pass_llllrrrrrrllrrrlrlllrl pass_llllrrrrrrllrrrlrlllrr

theorem pass_llllrrrrrrllrrrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l pass_llllrrrrrrllrrrlrllll pass_llllrrrrrrllrrrlrlllr

theorem pass_llllrrrrrrllrrrlrllrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x7370de1e360d9b31ac733663583b1b8d86ccd1b5c8e66c3699a1ad2d690da69ad266cb5930dd8763661ba39b06ccd6358d669a8736366359a359b1ac35a5b21ad2d64cd54356a6696ad4b48e5c99b31ac6accd63586ad46b4b5a4c6b46b34d6359a356a365a98d46aa3555a39c6c6c9acb1acb346b346b34d1ad2d46acd34d4c6a355356a6696accd266ab5496cb33498
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1cab56b459ca2ad599a9ad1ac9c6ac9ad0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllllrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1b34d8d93658d9a668d5668d669a359a69a8d66a6c6a6a8
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllllrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x78e7983c78da0e736391b8e63561cd34d8d661b363598d66c0f8e1b8d99a1ccd58d6686d8d9a359b06cb34d6359a359a6b036c6cd1b33586cd636686b36358d66c1acd8d6359b0d66c6c83747361b8e686b36358d6686cd8d68d668d669a86cd36353563659a0d59a6b1b346cd361acd8d91ad363668d961b34d4d8d59a1b34d4d4d568d5a0e69a6c6cc6b361acd8d61b34d8d6686b34d6359b0d9a6a1acd8d93563659a1acd8d4d58d9668d6686ccd34d9359a3569a0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.r.l pass_llllrrrrrrllrrrlrllrllllrlrll pass_llllrrrrrrllrrrlrllrllllrlrlr

theorem pass_llllrrrrrrllrrrlrllrllllrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x6acd358d668d669ac3596cd0d66c6b3470d65b266c8d66c6c9ab1ab346ccd60ea8
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllllrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x7c36e0ec6c6cd873635a0dd1cd8738d9a1acd358d66c0e71b34734d61acd8d9a1b34d8d9a365a0e6c7361b4d8d9a1cd363668d99a86cd8d9356356683669ac6b361b3351b34d4d86cb33586cb34d98d668359b1ac6b361acd3646b36364d586cd35363661b34d4d8d66359b06accd635a3669ac0d9a6a6ac6acc6cd1b33636686b2d646b34d6359b0d839b1c9ab1ab346ccd61b3358d9a1acd358d66c1acd8d6359b0d669a86cd363668d963669a9b035a69b34d17526a6cd353356635a0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllllrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.r.r.l pass_llllrrrrrrllrrrlrllrllllrlrrll pass_llllrrrrrrllrrrlrllrllllrlrrlr

theorem pass_llllrrrrrrllrrrlrllrllllrlrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x6ae568b3a53566b1acd871b526acb90
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllllrlrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1e37839b1b34734d8371cd1ccd86b4d8d9a0e66c6cd86cd351acd364d5839b1cd86cd3646cd8d93561b335363660d66c6cd1ab1b2cd1accd61ab34d636683669b1b346ccd46cd35361ab34d61ab34d636686b34d635a6c0d969a6cc6b346b363586cd3636686cd358d668d9a6a0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllllrlrrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.r.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x6d8d9a3666b0da6b1b34359b1ac6b360d99b1ad1b34d86b34d90d9a6c6b346cd351b34d4d83669ac6b361b34d46cd353586cb34d60d69b25c9b2c6ccd3668359b1b346c6c9accd1ab34d636686b5a0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllllrlrrrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.r.r.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x733669b360e6c7361b0e6c6e1ab51ad364c3cd346e38d5873363660e569acb35836a59ca6accd3561c365a6c6c9acd1acd8d61ab5686b4d6688db1b346b361b3636686cd358d66c1acd358d66c356a1ad363668d963666a6c0d5a6d4b350
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllllrlrrrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.r.r.r.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1b36366c38da93569b3467239b1c6ac6b3531ab34d436b4359cb344d659ac6cd35871b523669ac6cd1acd3586b34d9a1ad36359a361acd8d935635660
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllllrlrrrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.r.r.r.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1e38f279b1cd81e6c783719b34d9a06ee383cc6cd580df1c1e4d6cd8e6c078e7981cd8dc356b435a6cd1366c6cd1b46d48e66cd351b34d361cb34d980f1cf306e3c6d81b3669a8d9b1c9ab0e669b1b30d9b1acc6b36079b1c371c6ac399ac6acd0db1b346ccd8356669ac6b34d603c7873b0ec6cd0e746cd81b8f1b437474d8366c6cc6b361acd8d606ec3a6c371cd0d99b1ad1b34d8366b1b346cd3586b3636680
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllllrlrrrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.r.r.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.r.r.r.l.r.r.r.r pass_llllrrrrrrllrrrlrllrllllrlrrrlrrrrl pass_llllrrrrrrllrrrlrllrllllrlrrrlrrrrr

theorem pass_llllrrrrrrllrrrlrllrllllrlrrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.r.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.r.r.r.l.r.r.r pass_llllrrrrrrllrrrlrllrllllrlrrrlrrrl pass_llllrrrrrrllrrrlrllrllllrlrrrlrrrr

theorem pass_llllrrrrrrllrrrlrllrllllrlrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.r.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.r.r.r.l.r.r pass_llllrrrrrrllrrrlrllrllllrlrrrlrrl pass_llllrrrrrrllrrrlrllrllllrlrrrlrrr

theorem pass_llllrrrrrrllrrrlrllrllllrlrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.r.r.r.l.r pass_llllrrrrrrllrrrlrllrllllrlrrrlrl pass_llllrrrrrrllrrrlrllrllllrlrrrlrr

theorem pass_llllrrrrrrllrrrlrllrllllrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.r.r.r.l pass_llllrrrrrrllrrrlrllrllllrlrrrll pass_llllrrrrrrllrrrlrllrllllrlrrrlr

theorem pass_llllrrrrrrllrrrlrllrllllrlrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1d8d8d9b0e6c6b0d9a6c6b34359a6b1acd86cd350d66c6cd1ab1b2cd0da6c6cd1ab1b2d346acd3583666a69b26b346b363583669a9ac6acd1acd86ccd8d686ad359a0d666b1b346cd361acd8d91ad363668d60
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllllrlrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.r.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x6acd358d9a3669ac359a6cd0d66c6cd1c359a6c9b1ab2359b1b26ac6acd1b33583956acd436a59a9acd3584
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllllrlrrrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.r.r.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1b52ce535a6a5c9ab0e36935a6b345c8d99a6b46cd361ab51ad36689b34d4d8d90da8
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllllrlrrrrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.r.r.r.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x6ae568b3696359ac6b361c6d49ab2d0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllllrlrrrrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.r.r.r.r.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1cf8e0f3473360f1b586d3660e69c9ab1ab346ccd86ccd63668371ab1cb4d1acd3586cd358d9a1acd358d66c0d9a6b1acd1acd3586b4d8d9a1b34d6359a3666a0
  decide +kernel
