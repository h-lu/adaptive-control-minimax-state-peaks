module

public import PeakReview.Proofs.BoxHigh.Part017

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7928 leaves, numbered 139542 through 147469 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrlrrlrlrrlrrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x7378f0378dc1e3c366c6cd03c6dc6d06e69a399ab03787361cd358d9b07336366c3669a86cd8d9a3563659a1cd8e68d9636669b0d59a6b039e1b36366c1cd8e6c359b1b21cd8d9a36668d99a9b078e3669a8d9a6a6c35669ac1b34d4d58d59a3666c3666c6cd03c786cd351b34d4d586cb34d986b36366359b06b34d63668d9a6b06acd358d9a3669ac3669b1b340ec73586cd8d9876366359b06b34d63668d9a6b06cd358d9a359a6b0d9a6c6cd06b36358d66c359a6a359b1b26ac0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrlrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.r.l.r.l.r pass_llllrrrrrrllrlrlrrlrlrrlrrlrlrl pass_llllrrrrrrllrlrlrrlrlrrlrrlrlrr

theorem pass_llllrrrrrrllrlrlrrlrlrrlrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.r.l.r.l pass_llllrrrrrrllrlrlrrlrlrrlrrlrll pass_llllrrrrrrllrlrlrrlrlrrlrrlrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrlrrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x6d2cd4d99a6b0e36935a6cd1723669b1acd1ab51ad3531ab34d436b43572b44d966b1b34d61c6d48d9669ac6b346b363586b34d9a1acd6359a386b36364d58d590
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrlrrlrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.r.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1cde3c0de37078f0d9a6c83c6dc721b668e66c0dc7361b3636686cd8d9a365a1b34d4d58d59a1cd3935635668d99b039e1b36366873639a3669a8736364d58d59a1e38d58d9668d99ac1b33536366359b0d66c6b03c71b2c6cb4d86acd3586cd358d9a1acd8d68d69b06ccd8d9a3669b0d66c6cc0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrlrrlrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.r.l.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x6ce6e1e39839b87361cd8d639a6c0e6c7361cd363668734d8d9a3669a839c6cd8d9b073639b0d9a6a1cd8d98d58d9668366c6b1acd86b363646b363663561b34d4d8d986cd3536359a359b039c6cd1cd361acd8d9a1acd8d9a3561b34d4d6356686cd3535635668d99b06acb4d58d669ac0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrlrrlrrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.r.l.r.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1b379874dac1e3703d1bac1cf073368da4d6668e9ac6cd039e1cdc1d366359b0e6c6b074d639b0e71ac359ac6b360367370f1cc1cdc39b0e6c6b1b36073639b0d9b1b3439a6c6cd1b33503671c726cb46b4d4d9a1b586ad5a26b34d66c38da46cd358d66c3669a8d9a6c9c3659a6cc0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrlrrlrrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.r.l.r.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x6f8c3b86cf1ba1cdc039e781f1e0dc78e6366c0371e1dc70e66d435ab1cb4e0e761d3581d3b4e43ccc73360dd874d8356969b2c6ccd4d9a06e8e70dc7360d669a9b346cd35835a6b1b346cd8d61ab4d9a078f0e71cd1cd8d60dc7361b8d86cd358d66c0dc6d1b361acd8d986b363668d580
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrlrrlrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.r.l.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.r.l.r.r.l.r.r.r pass_llllrrrrrrllrlrlrrlrlrrlrrlrrlrrrl pass_llllrrrrrrllrlrlrrlrlrrlrrlrrlrrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrlrrlrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.r.l.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.r.l.r.r.l.r.r pass_llllrrrrrrllrlrlrrlrlrrlrrlrrlrrl pass_llllrrrrrrllrlrlrrlrlrrlrrlrrlrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrlrrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.r.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.r.l.r.r.l.r pass_llllrrrrrrllrlrlrrlrlrrlrrlrrlrl pass_llllrrrrrrllrlrlrrlrlrrlrrlrrlrr

theorem pass_llllrrrrrrllrlrlrrlrlrrlrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.r.l.r.r.l pass_llllrrrrrrllrlrlrrlrlrrlrrlrrll pass_llllrrrrrrllrlrlrrlrlrrlrrlrrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrlrrlrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.r.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1be1b60f1e1b8d8d9b03c786cd8d9a1b363668d99a8373639a1e363669a86e393563566839a6b1b361b34d46b34d93561b2cd3661b334d8d98d66c0dc6c6cd86b363646cd8d98d586cd35363661b34d4d635668d66c1ab34d63668d9a6b03669b26ac6acd1b3361b33636686b34d6359b06b36358d66c359a6a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrlrrlrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.r.l.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x737439ce0da6b1acd1b363583b1b1b361cd8d61b34d8d66c0e6c6b4734d86b363661acd8d9a3560dc7346cd86b3636686cd8d9a36586cd35358d59a0d9a6c6cd1ab51ad3531ab34d46acd358d6683669ac6b361b34d46cd35361b2cd3661b33536366359b072b4d66c0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrlrrlrrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.r.l.r.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1e8e799839bb03c66b5a1acd9a2734d363646d6359a3666c0db4e68734dc386e3358d591d8d6c369ac1cad3566b03b1ad86d35874d8d9a1b334d63669b06ccd4d9a3669ac356b40e6e1ce706d358d9a3669ac1d363668e69ac3669b1b341cd8d6366c3669a8d66c6c9ab0359acd169b52c6b363668d8da4d599a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrlrrlrrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.r.l.r.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1f1e0d9bb8f03e31ad9a683d1cec0367a39d8371cd81cdd839b836b1cb346cd3586d358d9a03e3c1b8dc7361b8e681cf0dc7361b8d839ce1b8e686cd358d66c03cc6b669cd81e6c730e71c6ad41bccc3b1b341ad3668b93658e669b1b26b341cd8e70d8da935a6a672399ac6acc6b3435ad07335635668d99b0d99ac6cd0d669acd83566b1ad361b073b0e9ac39c6cd0d66c6b1ad360d99b1b346cd361acd3660d9a6b1acd86cd351b34d4d80
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrlrrlrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.r.l.r.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.r.l.r.r.r.l.r.r pass_llllrrrrrrllrlrlrrlrlrrlrrlrrrlrrl pass_llllrrrrrrllrlrlrrlrlrrlrrlrrrlrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrlrrlrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.r.l.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.r.l.r.r.r.l.r pass_llllrrrrrrllrlrlrrlrlrrlrrlrrrlrl pass_llllrrrrrrllrlrlrrlrlrrlrrlrrrlrr

theorem pass_llllrrrrrrllrlrlrrlrlrrlrrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.r.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.r.l.r.r.r.l pass_llllrrrrrrllrlrlrrlrlrrlrrlrrrll pass_llllrrrrrrllrlrlrrlrlrrlrrlrrrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrlrrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.r.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1b39bcf01e39f180e6e1cdd81dc39cd8e6c0d9cd8e6873639b0d9a6a0f8f06ce69a86e3658e59a039bb0737607c7836736364371b334734d360dcc73361b34d6078de36836d34733583b1cd61b34d60e6c731ab1b2cd1b33586b34d636680
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrlrrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.r.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1ce6f0737603c6f07373790f0378db81e3c39d61d3661ce39b00ec6db873701b9b87360f1b8736358da6c00de1cdc1d8db70e6e037370e6c1e370e6c6cd1cd3603b8739b1cd81b39b1cd839b1cd86cd364073cf03e3c1b8f1cc6cd80e6f1e06f1e0f1e1b3636603c78738e6c39b1ad06e39b0dc734359a6b1acd81b8e68d9b0d66c6cd0d9a6c6cd1b3341b8e6c39a6c6cd0d9b1b346cd350d9b1b26ac6acd00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrlrrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.r.l.r.r.r.r pass_llllrrrrrrllrlrlrrlrlrrlrrlrrrrl pass_llllrrrrrrllrlrlrrlrlrrlrrlrrrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrlrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.r.l.r.r.r pass_llllrrrrrrllrlrlrrlrlrrlrrlrrrl pass_llllrrrrrrllrlrlrrlrlrrlrrlrrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrlrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.r.l.r.r pass_llllrrrrrrllrlrlrrlrlrrlrrlrrl pass_llllrrrrrrllrlrlrrlrlrrlrrlrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.r.l.r pass_llllrrrrrrllrlrlrrlrlrrlrrlrl pass_llllrrrrrrllrlrlrrlrlrrlrrlrr

theorem pass_llllrrrrrrllrlrlrrlrlrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.r.l pass_llllrrrrrrllrlrlrrlrlrrlrrll pass_llllrrrrrrllrlrlrrlrlrrlrrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x6cf61d8e737439b807b83cf06ce6c7203c7378f01f0f1b71c81ce6e1cdc0f1bc1cdb0da6b0e6c6cd0378737078d8d9b0e6c6b06e8e6c39c6b0d9a6b1acd0367370e6c1cdc39b0e69ac6cc1cd8e4d9a63669a6a80f1d8db8e681ec3b1b3506ce6e1cd839b87361cd8d6366839b1cd1b34d4734d353658367331cccd51ab341bc6e0f1e1b8d8d9a0f1c6cd351b34d4d960e734c733546ad35839c6b1b346b36351acd8d4d961b2cd3586ab4d63580
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrlrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1b8e6f1c0dc78db0373639b078f0d9b1b306e368d9a6a3669a9b06ce69a369a6ac359a6b03cf06ce6c6cd0738d9a6a39a69ab06e6399ab0d9a6cc1b363668d963659b0d669ac35669ac6cd0378d1e33561ccd8d9a1b63668d66c1ab34d63668d669ac1acd358d66c359b1ac3669b1acd03761d8e686e8e6c1b34d6359b0d66c6b06d8d98d66c359b1ac3669ac6b3606b36358d66c359b1b2359b1b26ac0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrlrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1dc3673760e73b00dc739e60dc73681cde0e6e83b1b3586cd8d9a1d8d9a359b00de3c1b8dc73686e39b01cf0dc7361b8e6839ce1b8e686cd8d6359b00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrlrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.r.r.r.l.l pass_llllrrrrrrllrlrlrrlrlrrlrrrrlll pass_llllrrrrrrllrlrlrrlrlrrlrrrrllr

theorem pass_llllrrrrrrllrlrlrrlrlrrlrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1e39e780f1cde3c0378de078f0dd8770e73639a06ee0f31b358078f0e79e07c70dc72c1cdb0db1b340de1d8db341bb0ec6cd06ce69a39a726ac3966c6cc399b1b31acd806e6e1cdd03c6f073b0db1b343c6d1b360378737078da366c39b1ac1ba39b0e71b34359b1ac6b3600
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.r.r.r.r.l pass_llllrrrrrrllrlrlrrlrlrrlrrrrll pass_llllrrrrrrllrlrlrrlrlrrlrrrrlr
