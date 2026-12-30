module

public import PeakReview.Proofs.BoxHigh.Part004

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7996 leaves, numbered 38639 through 46634 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrlrlrlrrlrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x7ce0ec6cf1b1cc0f61d3683e1f0736366c39b1ac1cd8d9b0e6c6b0d9b1ac6b360738d8d9a359a6a359b1a9ab0733669a3669a6a8d5a6b0367a39b0e71b078e6c3c70d9b1ac6b36078e3359b1a8d9b1a9ab06b998e66ac35a6b06b36358d66c359a6a359a6c9ab0d59a6b0d59a6b1ac0d7331b3561ad358734d86acd358d63646acd358d6364d6660
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrlrrlrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1b9b873703e1f0736c369ac39b1b340f8787363668e69b0738e68e69b0d9a6c6cd0378e63c6c1b8f1c39a6c6b341b8e3669a8d9a6a6ac0ec6d86d3586d358d9a1b33535a3669b06cd353668d9a6c356b41b34d8d9a3669a8d9a6a6c1b34d8d668d9a6a3669a9ab0d59a6b039d874d61cd8d9a1b34d4d9a3669b06cd34d9a3669b0d69b341b34d8d9a3669a8d9a6a6c1cd363668d9a6a3669a9ab0d59a6b06b3668ce4d9635669a9b340
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrlrrlrrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1b9b8737603e1bc1cd8dc723b1cd87368d980f87c1cdb0db1b383b1cd86d3581cdb0db1b3839b61b4d60d9672c6ccd3580de39b60f1cd81bd83c73836c6cd61b34d61b4d636681bc3c738369ac6cd1b363583a6c6cd1cd8d61b34d8d6680ec6c9ce391b70d9c366d1b486b4e59a1ad3659a386cb3963599a6b0da8da91b98e66ac3669ac39a6b1b3435966b1b34d83599a6b1b34d86d43669b1acd1ad351ad35380
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrlrrlrrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1f0f1b9b8737803d876378e6c3c73600d9b8e6dc0dc73738073760f1cdb80db1b26cce46e70e71c39c6d1b52073760f1cdb036e1b361b358d6986e6399ac3669ac0ec73687368d986d8d9ac3669ac1b4b353599a6b01cf0dd87639ac1cdb0da6b03c736c1bb0e9b073668e69b0d9a6b0d9a6b1b340f1cd86e39b0734d63668d9a6b06d358d9a366c6b0d9a6c6cd00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrlrrlrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.l.r.r.r pass_llllrrrrrrllrlrlrlrlrrlrrlrrrl pass_llllrrrrrrllrlrlrlrlrrlrrlrrrr

theorem pass_llllrrrrrrllrlrlrlrlrrlrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.l.r.r pass_llllrrrrrrllrlrlrlrlrrlrrlrrl pass_llllrrrrrrllrlrlrlrlrrlrrlrrr

theorem pass_llllrrrrrrllrlrlrlrlrrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.l.r pass_llllrrrrrrllrlrlrlrlrrlrrlrl pass_llllrrrrrrllrlrlrlrlrrlrrlrr

theorem pass_llllrrrrrrllrlrlrlrlrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.l pass_llllrrrrrrllrlrlrlrlrrlrrll pass_llllrrrrrrllrlrlrlrlrrlrrlr

theorem pass_llllrrrrrrllrlrlrlrlrrlrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x770d9e39b0f1cd80d9e39c3c6c1cdc3c6c39b1ac6b340f8e1b371b1b21b3658d66a0dc7361b8e6c1b34d63668d9a6c1b4d63668d9a6b0d9a6c6cd06cd358d668d9a6a3669a9ab0738d8d935998d6699aa359a0e6e1e39c1b4d63668d9b1ac1d398d9b0d9b1ac3669b1acd0736358d9a359a6a359a6a6ac1e3634d669a359a69aa3566c1b34d8d9a3669a8d9a6a6b0d59a6b0d566b1b039b1c9b34d1b34d3546acd61acd361aad358d63646ab4d6358d935960
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrlrrlrrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x6d8d9b0d9a6b0e69ac6cd0d99a6b1b34d836669ac6cd361ab5a0d9a6c6cd1ad351b34d4e0d9a6c6b346cd351b34d4d586acd35836a59cb1ab334d60
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrlrrlrrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1e3c3761d8d9b0736c369ac0dc736c1bb0e9b06ce5a369b0d9a6b0d9a6b1b340dc7361b8e686cd358d9a3669b06d358d9a3669b0d9a6c6cd037873707363668e69ac1cd8d9a39b1ac3669b1acd0736358d9a359a6a359a6a6ac0dc72c72cd1b33586cd358d9a1ab353669b06cb4d63669b0da86cd363668d66a35a6a61b34d8d9a3669a8d9a6a6ac35669ac0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrlrrlrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.r.l.r.l pass_llllrrrrrrllrlrlrlrlrrlrrrlrll pass_llllrrrrrrllrlrlrlrlrrlrrrlrlr

theorem pass_llllrrrrrrllrlrlrlrlrrlrrrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1b8cd3658f1e1b46d49acd93390da8d6b13569b2cd471c8dc7346ad1ab4e1acd351acd358d9a1ab4d66872cd359b0e1b34d8d9a368d5a90
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrlrrlrrrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1e3c39d876366d07373c0dcf06cda6c80de1cdb81bb0ec7367301b38e4da58d9b51ada26d398e390371cde381bb0ec73581b35b439b18e69b1b23672d1ccd361acd3581b9c39e1c39c6c6b239b34734d86cd35839669b2cd60378737078de360dcd1ccd583b1cd61cd3581cdb836c6cd60e6d86d35839c6b351ccd4e1acd351b34d636681cdb0da6b0e6c6cd0d9a6b1b346cd360d9a6b1b346cd3586cd3636680
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrlrrlrrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.r.l.r.r.l pass_llllrrrrrrllrlrlrlrlrrlrrrlrrll pass_llllrrrrrrllrlrlrlrlrrlrrrlrrlr

theorem pass_llllrrrrrrllrlrlrlrlrrlrrrlrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.r.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x78dd8371cdb0378f06e366c6c86e3658e5a6c1b9a399ac3669ac0ec6ce6c7306ce668d9a6c1b98d9ac3669ac1cd8e6358d5936668d59a6b1b340ec6cd61b34d61b4d636686b34d63668d9a6c1acd358d9a3669b0d69b1b340
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrlrrlrrrlrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.r.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1cdc39bc0ec73686d9cd0e6c70770d9b4e683673639b06e39b0da80e6dc1b9e0dc6c1e37370378dc1e3c356a06d8b396399cd871b26b52c0e6e781b9e0dc6d3641e378d837347336078f0da8da935a6c99c8dc726ac6acc6ccd06e35ad0d6d139a7271b23c71b2c6cb4d1b335835a6b340
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrlrrlrrrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.r.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.r.l.r.r.r.l pass_llllrrrrrrllrlrlrlrlrrlrrrlrrrll pass_llllrrrrrrllrlrlrlrlrrlrrrlrrrlr

theorem pass_llllrrrrrrllrlrlrlrlrrlrrrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x78dcdc39b80dce39b81e3c3761d8d9cd390737383731b35803b1b9b8737601b9b873703787370736c369ac3a6c6cd00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrlrrlrrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.r.l.r.r.r pass_llllrrrrrrllrlrlrlrlrrlrrrlrrrl pass_llllrrrrrrllrlrlrlrlrrlrrrlrrrr

theorem pass_llllrrrrrrllrlrlrlrlrrlrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.r.l.r.r pass_llllrrrrrrllrlrlrlrlrrlrrrlrrl pass_llllrrrrrrllrlrlrlrlrrlrrrlrrr

theorem pass_llllrrrrrrllrlrlrlrlrrlrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.r.l.r pass_llllrrrrrrllrlrlrlrlrrlrrrlrl pass_llllrrrrrrllrlrlrlrlrrlrrrlrr

theorem pass_llllrrrrrrllrlrlrlrlrrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.r.l pass_llllrrrrrrllrlrlrlrlrrlrrrll pass_llllrrrrrrllrlrlrlrlrrlrrrlr

theorem pass_llllrrrrrrllrlrlrlrlrrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x79f03f8f03e3c1b371cdb81b8e6d8039f1f01f1f039e1bb0e9b0e6c736003f8f03e3c1b371cd86e39a039f1f01f1e0e71b8d8d9a01f0f1b9b873603d876378d8e60366e39b60dc736073760f1ce0db1b361b34d61b4d636681cdc3c730da6b1b346cd360e9b1b34734d86cd3636681cf0dc734738d83c7361b8d86cd36359a0f1b1b346b34d46b34d4d5803f0f81e7786f01f86e0f871cd8d636681e3e38c3b1ad4079f187635a873a3983d874da1e38733669a3669a6ac3569ac3669b00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrlrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.r pass_llllrrrrrrllrlrlrlrlrrlrrrl pass_llllrrrrrrllrlrlrlrlrrlrrrr

theorem pass_llllrrrrrrllrlrlrlrlrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r pass_llllrrrrrrllrlrlrlrlrrlrrl pass_llllrrrrrrllrlrlrlrlrrlrrr

theorem pass_llllrrrrrrllrlrlrlrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.r.l.r pass_llllrrrrrrllrlrlrlrlrrlrl pass_llllrrrrrrllrlrlrlrlrrlrr

theorem pass_llllrrrrrrllrlrlrlrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.r.l pass_llllrrrrrrllrlrlrlrlrrll pass_llllrrrrrrllrlrlrlrlrrlr

theorem pass_llllrrrrrrllrlrlrlrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1ffc7c03fc3c00ff1e03f301f83e83e3e06cde1cd8738e681b371cd1ccd83c7347361b34d8d9a07c70e6734d8d9a0d9b34d1b335600ff307c07e18e674d6a366c39c00ff983e80f8e74361ccec6b51b361cce03d874d6c07f1c60fa0fa1c7c70d9b363668366cd346ccd583b1ad46cd81e3b8c3b1b35839d1ce0e6c6c6cd351b34d4d586acd3586b4d63581ce8e68d8d69ac6b1b235a6b1b1b26b34c1ae718d99b2c35a6b00fd874db078e07c786399d3636340
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.r pass_llllrrrrrrllrlrlrlrlrrl pass_llllrrrrrrllrlrlrlrlrrr

theorem pass_llllrrrrrrllrlrlrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r pass_llllrrrrrrllrlrlrlrlrl pass_llllrrrrrrllrlrlrlrlrr

theorem pass_llllrrrrrrllrlrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.l pass_llllrrrrrrllrlrlrlrll pass_llllrrrrrrllrlrlrlrlr

theorem pass_llllrrrrrrllrlrlrlrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x6cb394d5ab45a6cb0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x7c71b8399b36366c0d9b36391cd34d583cc6ce6686b58d9a0d66b1acd86d61b531acd363646cd35356359a359b0369cc6d46d26ace391acd8d9a359b06b34d59ac0d66c6cd1acd86b36361acd358d99a1accd6359a356a0e9b46cd87386b4d8d63661acd8d8d936669a86cb3563568359a6cb3586c6c9ab53346cd34d4d58d598d66835a6b351b1b26b53346b34d3563598d6686b3568359a69b2c6acd1acd1b34d1ab353646acd8d9360
  decide +kernel
