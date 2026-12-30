module

public import PeakReview.Proofs.BoxHigh.Part049

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7668 leaves, numbered 387481 through 395148 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrlrrrlrllrrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.l.r.l.l.r.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x78db8e6e036f0e6e078f0dd874d61cd8d9a03b1b9b873701b9b87360de1cd8734d636680e6e1cde07636e390e6b1b4d83b1b361b34d6073730db1b360f1b61b4d60f1a6ac6acd1b3361acd358d9a0736c369ac39b1b343669ac6cd1b34d83669ac6cd1b34d86cd3636681cdc371cd0da6b1b346cd360e9ac6cd1b34d61b34d8d9a0e69ac6b346cd351b34d4d580
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrlrllrrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.l.r.l.l.r.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1f83ec0f3c1b39bb06e39d806ce6ec1b8e7039b873707639b0e69ac3a6b1b3407c7839e1b8e6c371cd039e1b8e68d9b07370dc6c3669b1acd00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrlrllrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.l.r.l.l.r.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.l.r.l.l.r.r.l.l.r.l pass_llllrrrrrrllrlrlrrrlrllrrllrll pass_llllrrrrrrllrlrlrrrlrllrrllrlr

theorem pass_llllrrrrrrllrlrlrrrlrllrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.l.r.l.l.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x77cf01e3f1e00fc1f6079e0d9cdd8371cee00d9cdd8371cee01cdc39bc0ec6d9cd81b71cd83c786ad41dc36736390d9cb1ad3600f8f073c371cde381bc3c6d8073c371cdb06f0e6c0e6ec1b8e6c1b98d9b0d9a6b0da6b1b3400
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrlrllrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.l.r.l.l.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.l.r.l.l.r.r.l.l.r pass_llllrrrrrrllrlrlrrrlrllrrllrl pass_llllrrrrrrllrlrlrrrlrllrrllrr

theorem pass_llllrrrrrrllrlrlrrrlrllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.l.r.l.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.l.r.l.l.r.r.l.l pass_llllrrrrrrllrlrlrrrlrllrrlll pass_llllrrrrrrllrlrlrrrlrllrrllr

theorem pass_llllrrrrrrllrlrlrrrlrllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.l.r.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x7e7c03fc380
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrlrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.l.r.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.l.r.l.l.r.r.l pass_llllrrrrrrllrlrlrrrlrllrrll pass_llllrrrrrrllrlrlrrrlrllrrlr

theorem pass_llllrrrrrrllrlrlrrrlrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.l.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1fbe780df8f001fc73e341e39b400
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrlrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.l.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.l.r.l.l.r.r pass_llllrrrrrrllrlrlrrrlrllrrl pass_llllrrrrrrllrlrlrrrlrllrrr

theorem pass_llllrrrrrrllrlrlrrrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.l.r.l.l.r pass_llllrrrrrrllrlrlrrrlrllrl pass_llllrrrrrrllrlrlrrrlrllrr

theorem pass_llllrrrrrrllrlrlrrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.l.r.l.l pass_llllrrrrrrllrlrlrrrlrlll pass_llllrrrrrrllrlrlrrrlrllr

theorem pass_llllrrrrrrllrlrlrrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.l.r.l pass_llllrrrrrrllrlrlrrrlrll pass_llllrrrrrrllrlrlrrrlrlr

theorem pass_llllrrrrrrllrlrlrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1ff73e3078e7403f8e3007fa180
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.l.r pass_llllrrrrrrllrlrlrrrlrl pass_llllrrrrrrllrlrlrrrlrr

theorem pass_llllrrrrrrllrlrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.l pass_llllrrrrrrllrlrlrrrll pass_llllrrrrrrllrlrlrrrlr

theorem pass_llllrrrrrrllrlrlrrrrllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x6cd8d9b0d9b1b23669a9ab0d59b1ad0d59a6b1ac3566c6cd1acd1acd343566c6b1acd1b34d1b3636364359a69a9b2c6cb3435999aa6ab46b34359a6c6c9ab1aacc6b346b34d0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1cd8d6366c359b1b30d66c6cc6cb0d9a6a6b1acd0d966a6ad1b343659b1b346b346b34d0d966c6cd1acd1acd346b34d8d90d669b1a9b2c6cb34359a66a9aad1acd0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1f0ec6dc73603d87639ac0d9cdc39b06dc39b0e6c6b1b36073639b0d9b1b30d9b1b26ccd06e39b1a8e6c69b2c359a6b0378dc1e3c366c6cd81e36366c6c8d9b1b26cb06e69a39a6cb0d669ac1b8d8d9b0d66c6c8d66c6c9b2c36669b1b343659a6b46cc0e736346cd36586b34d61ad358d61b333563568d668d6686cb3535a366359a359a6c6a0f47361b1ad358d63646d3636364d66986cb3535a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.l.r pass_llllrrrrrrllrlrlrrrrlllllrl pass_llllrrrrrrllrlrlrrrrlllllrr

theorem pass_llllrrrrrrllrlrlrrrrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.l pass_llllrrrrrrllrlrlrrrrllllll pass_llllrrrrrrllrlrlrrrrlllllr

theorem pass_llllrrrrrrllrlrlrrrrllllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x734d6359b0d9a6a3669a9ab0d9669ac3659a6b1ac35669ac6cd1acd0d59a6b1b346b346b34d43669a6a6ac6acd0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrllllrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x6cd363668d9a6a3669a9b0d59a6b0d59a6b1acd0d966a6cd360d966b1b34d86d0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrllllrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x74de363703e31ccd9a6839d876366c0d9b1ce1ad36686b4d9a386cd35363591ccd58d59a3666c0e71e1ad36686cd366361b34d358d661b358d668d99b072cd4d5a6b039ac6b346ccd86cd358d9a1acd3668d9a6c1acd3668d9a6c359ad039b61b4d61cd8d9a1b34d63668d9a6c1b34d8d9a3669b0d9a6c6cd06cd363668d9a6a3669a9ab039669ab35871b26ad68b46cd363668d5a8d5a98d59a6a0d966b1acd3586d1b526b4d9a38e46cd363668d69a8d69a9c35669a86ad5a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrllllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.l.l.r pass_llllrrrrrrllrlrlrrrrllllrllrl pass_llllrrrrrrllrlrlrrrrllllrllrr

theorem pass_llllrrrrrrllrlrlrrrrllllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.l.l pass_llllrrrrrrllrlrlrrrrllllrlll pass_llllrrrrrrllrlrlrrrrllllrllr

theorem pass_llllrrrrrrllrlrlrrrrllllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x78f1b6c7340f61d36a0d9cdc39b073639b0e69b1b36073639a366c6c8d9b1b26ac1b3669a8e69a6cb0d5a6b036e39b078f0d9b1b341e38d9a6a3669a9ab06e69a399ab0d69ac1ccd8d9a3669a8d9a6a6ac35669ac35669ac6b03734d1ccd586b4d61b36361b2cd358d635986acd358d63593669a6a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrllllrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x7c78371cdc371cd039e1b8e68d9b0736366c39a6c6cd0378dc1e3c366c6cd078e366c6c8d9a6a6ac0dc7361b8e686d358d9a3669b06cd8d9a3669b0d9a6c6cd06cd36366c3669a8d9a6a6ac1b36366c366c6c8d9a6a6ac3659b1ad039b87361cd8d9a39a6c1cd8d98e69b0d99b1b341cd363668d9a6a3669a9ab06cd8d9a3669a8d9a6a6ac35669ac1b34d8d9a3669a8d9a6a6c35669ac35669ac6b340
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrllllrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x770d9ba375839b80dc7370e7381cdc39b83a6b46cd873636680f8f073c371ce1b8e681cf0dc7346cd839b1b361b34d8d9a037987373306e39b41b8cd9a6cc3669cc6c399a6b1b30dac6b346b3606b66c730d9b1c9b0e59b1b30ec6cd1acd83659ac6b34d60763668d66c366c6cd0d669ac6cd360d669ac6cd361ad36681b8e6c371cd0e66c6cd1b34d8366c6cd1b34d86cd3636683669b1b346cd351b34d4d580
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrllllrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1b9e780f1cf8f00de3c1cf0e79c61d35b3341b8f1b4078f0dc736c1bb0e9b0371ce86e39b06d63668d99b0da6c6cd01cdb1cdc0f1b86ec3a6c39c6cd0371cd8738e68e69ac1b8e68d9b0d9a6c6cd00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrllllrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.l.r.r.r pass_llllrrrrrrllrlrlrrrrllllrlrrrl pass_llllrrrrrrllrlrlrrrrllllrlrrrr

theorem pass_llllrrrrrrllrlrlrrrrllllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.l.r.r pass_llllrrrrrrllrlrlrrrrllllrlrrl pass_llllrrrrrrllrlrlrrrrllllrlrrr

theorem pass_llllrrrrrrllrlrlrrrrllllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.l.r pass_llllrrrrrrllrlrlrrrrllllrlrl pass_llllrrrrrrllrlrlrrrrllllrlrr

theorem pass_llllrrrrrrllrlrlrrrrllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.l pass_llllrrrrrrllrlrlrrrrllllrll pass_llllrrrrrrllrlrlrrrrllllrlr

theorem pass_llllrrrrrrllrlrlrrrrllllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x7378f0378dc1e3c371b1b3603b1b71cd06e69a39a6ac0dc7370736366c39b1ac1b8e6c39c6c3669ac6b360738d8d9b0d66c6c8d66c6c9ab073639a3669a8d9a6a6cb0d59a6b03c786e39b0dc6c1ce70dc6c3669ac6b3606e363668d66c6c8d9b1b26cb078d8d9a6a3669a9b2c35669ac1b34d6359b0d9a6a3669a9ab0d9669ac3659a6b1ac0f1c6cd8d46cd8d4d961ab34d61ab4d63586cb34d6358d661b2cd358d63598d9a69a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrllllrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1cec369ac39b1b360d9a6b1b346cd3583669ac6cd1b34d86cd3636683669ac6b361b34d91b34d93560e6c6b1b361acd8d91acd8d93561b2cd8d9a0d9a6c6cd1b34d46cd35361ab34d61ab34d6359a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrllllrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x6ce6ec1ce7039b8737078db0da6b0e9b1b36039b8737076398d66c366c6b0736366c39b1ac3669ac6b36039e1b8e6c371b07370dc6c366c6b1acd81b8d8d9b0d66c6c8d9b1b26cb03b1b3586cd3586d358d9b06b34d63668d9a6b06b34d63668d9a6b0d9a6c6cd06cd358d66c3669b23669b26ac1b36358d66c359b1b2359b1b26ac3659b1b340
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrllllrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.l pass_llllrrrrrrllrlrlrrrrllllrrlrll pass_llllrrrrrrllrlrlrrrrllllrrlrlr

theorem pass_llllrrrrrrllrlrlrrrrllllrrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x79e1c3c6734d8d9b035b3639a1cd8d8d9a6a0ec739a686cd6359b039a6b1ccd86d61ab5a26cd3538d91cd34d58d59a3666c0e66c7361ab5a1acd9a31b34d4d8d91ccd35635668d99b06ad3566a0d9a6ac6acd1b3361b34d636686b34d63669b06b34d63669b0d6b40db1b361b34d61b4d636686ccd8d9a3669b06cd358d9a3669b0d9a6c6cd06cd36359a3669a8d9a6a6ac0
  decide +kernel
