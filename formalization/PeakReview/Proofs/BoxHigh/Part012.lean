module

public import PeakReview.Proofs.BoxHigh.Part011

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7888 leaves, numbered 92850 through 100737 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrlrlrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x7fd83f3600fdc6f00ff60f007d83f303ce1b35b41ce369b358366d86c1dc7e039c734d9cb03e19cd3658e9a9e39073639e390d5ad003fbc3e807e7007f307dc03e1f07c70e6734da3c763640d7c3b1a8f46f01f0e9a8e6f039669acd39603b86cf473878e6d01b3c73a1e39b039b878e7076364d668d9b1b34000
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.l pass_llllrrrrrrllrlrlrlrrrrrll pass_llllrrrrrrllrlrlrlrrrrrlr

theorem pass_llllrrrrrrllrlrlrlrrrrrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1f60fce03b86cda1b8d9b439b1c1e6e60e71b4e68367d81b358e69b2c1b6399ac36a039d8770d9c1d8ee0f3706e3681b2ce58e6c71c9b52d03b879b81ce36c733c720e6e61acd681f863b98f1d8d9035ec3b86e30f61d8d6d01e3b1b0f473b03659ac6ce39365806d39b0da369359acd1c723c66ccd1d8d70ed1b21ad396686b4e59a386cb358dc71c9b4b0da8dac606e368da4d9b471c8d9b986b4d6686d39a386cd639a6cb0da8da9835a72cd40
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrrrrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1cf839cd1e36366c6c8371e3b1a1ad359a0e786dc3661d8ee0d9cdc1b8d81b2cd636c6726cb06cd636669b2c36a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.r.l.l.l pass_llllrrrrrrllrlrlrlrrrrrrllll pass_llllrrrrrrllrlrlrlrrrrrrlllr

theorem pass_llllrrrrrrllrlrlrlrrrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x7dce1e3b1b600fec3b86cdb03dc1d9bd80e71b4e66b000
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.r.l.l pass_llllrrrrrrllrlrlrlrrrrrrlll pass_llllrrrrrrllrlrlrlrrrrrrllr

theorem pass_llllrrrrrrllrlrlrlrrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1ff07dc01f8770f3701ee0f31de31f0ec73800fb07dc0770e70dc6d86d8c3cdc1b8d6d073783669b3960da7361b007f9b80fb9c37b000fa3f61d3b41bd9c00ff43c01f9f403ec0ef18f874f01cdf03669b39606f60fcc0dc726d2c76c3718e71b1b20f19cb1d8e63671c86b359a077ae07d03ee07d076364dc668ec6ce1ada36903e1c798e66c35ad86b630dd9c1e70e71b4074d6c3ad86b8c3d70798e66d03659ac6b8e393696000
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.r.l pass_llllrrrrrrllrlrlrlrrrrrrll pass_llllrrrrrrllrlrlrlrrrrrrlr

theorem pass_llllrrrrrrllrlrlrlrrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1fb83cf81b8dc73603e7e01fb07dc039f81ccdc723b1ce1b368d9800
  decide +kernel

theorem pass_llllrrrrrrllrlrlrlrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.r pass_llllrrrrrrllrlrlrlrrrrrrl pass_llllrrrrrrllrlrlrlrrrrrrr

theorem pass_llllrrrrrrllrlrlrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.r pass_llllrrrrrrllrlrlrlrrrrrl pass_llllrrrrrrllrlrlrlrrrrrr

theorem pass_llllrrrrrrllrlrlrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.r pass_llllrrrrrrllrlrlrlrrrrl pass_llllrrrrrrllrlrlrlrrrrr

theorem pass_llllrrrrrrllrlrlrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.r pass_llllrrrrrrllrlrlrlrrrl pass_llllrrrrrrllrlrlrlrrrr

theorem pass_llllrrrrrrllrlrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.r pass_llllrrrrrrllrlrlrlrrl pass_llllrrrrrrllrlrlrlrrr

theorem pass_llllrrrrrrllrlrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.r pass_llllrrrrrrllrlrlrlrl pass_llllrrrrrrllrlrlrlrr

theorem pass_llllrrrrrrllrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l pass_llllrrrrrrllrlrlrll pass_llllrrrrrrllrlrlrlr

theorem pass_llllrrrrrrllrlrlrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x6ce7c61d8d9a1ce8d683d87636687a39a1b3658e59a359a359a683d1cd1b1acd34d46b34d8d4d58367331b33546b350f19b2c6cb346b346b4d1acd34d46b34d353546acd3586b34d0e72c6cd1acd1acd346b34d8d46b34d8d4d961b2cd3586ab353586acd358d6350d59a6b1ac6c9aca6b2cd0e69a69aa6aa4d5669a6a6a9aa94d9669ac6b1ac9acb1acccd1ab46aa6aa8
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x6ae59a2d369635659ac6b271b26ad0e36a4d5a6a5a356999a6aa4
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x733c6e586d358736360f9874d61e386b34d56358d643c719acb1acccd0d6b1ad1acd0e59a6b1ac6c9acb1acb346b346ad34366a9ab46b1b26b34c6b34d34d51aacd1acd346b34d350d669a6a6a9b2cd0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1b34d8d9a3666a3669a9b0d59a6b0d569ac6c365a6b1b23599a9ac6b26c359669ab0d9669ac6b0d966a6c8
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrlrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x6b36364d58d59a359a359a68d5a6a3566a6c9c3659a6a3559a9b0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrlrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x6cd639668d668d668d669a6a359a69a9aa355a6b0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrlrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1bc6f03c786ec3a6c39c7340f1e1b8e68e66c1b8e68d9b0d9a6c6cd0373639b078dc39a6c6c86e393658d966839d86d35873636686b36358d69b06ccd63668d9a6c359b1b21b34d8d98d99a3669a9a1cd36364d963659a359a0dc7361b8e686d358d9a3669b06d358d9a3669b0d9a6c6cd06cd36359a3669a8d9a6a6ac1b36364d998d9a66a8d59a1ad363668d963659a3599ac3559a6c0dc6c6cc6b34d1acd353546ab4d61acd361aad358d6351ab34d6358d935960
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrlrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.l.r.r pass_llllrrrrrrllrlrlrrllrlrrlrrl pass_llllrrrrrrllrlrlrrllrlrrlrrr

theorem pass_llllrrrrrrllrlrlrrllrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.l.r pass_llllrrrrrrllrlrlrrllrlrrlrl pass_llllrrrrrrllrlrlrrllrlrrlrr

theorem pass_llllrrrrrrllrlrlrrllrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.l pass_llllrrrrrrllrlrlrrllrlrrll pass_llllrrrrrrllrlrlrrllrlrrlr

theorem pass_llllrrrrrrllrlrlrrllrlrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1b58b394e59a6b361c726b52c38da9356ad168d669a9b1ab26b346ad346ad1ad3526ab350
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrlrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1ce6ec1cdc0e6e1cdc1d8db0da6b0e9ac6cd039b87361d363668e69b07363668e69b0d9a6c6c8366e39a366873639a3669b1a873634d963659a0ec6cd1b3361b358d9a1acd8d6359b06b36358d69b0d66c6c86b4d8d93658d96686cd36353658d9668d66839b61b4d61cd8d9a1b3358d9a3669b06cd358d9a3669b0d69b1b306cd36364d998d9a6a68734d8d93658d9668d6686b36364d58d598d668d669a0e69b1b26cb1b33351acd1acd346b34d351aacd4d8d4d960
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrlrrrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x734e4d58d598d668d99b1b343569acd0d669acd870d66c6cd1b1ab48d9a6c6cd1b2d1b335361ab34d60e569ab350
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrlrrrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1b8e6e60dc736c0db8da1e38d9a6a1ccd58d59a1b358d668d99b03cf06ce69a86cd6396686d8d9b0d9a6b06cd353563566359a359b1ac0db1b361b34d61b4d636686b3635a3669b06ccd8d9a3669b0d66c6cc0dd874d8738e686ccd63668d9a6c1b4d63668d9a6c35a6c6cd06cd363663669a8d9a6a6a0d9a6a6c6c9acd1acd8d61ab5686b4d668c6b34d9363646b36364d58d9668d66c0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrlrrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.l.r.r.l pass_llllrrrrrrllrlrlrrllrlrrrlrrll pass_llllrrrrrrllrlrlrrllrlrrrlrrlr

theorem pass_llllrrrrrrllrlrlrrllrlrrrlrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1ad3659a8ce4da96359a969ab1acd3586d46d49ab4d93390
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrlrrrlrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.l.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1bb0ec6dc720e77076366c0d9cd8d9a1cd8e68d69a8734e4d58d59a1ccd58e59a3666c0e6e39b078dc3669b21e34d58d96686ce58e669b0d669ac1b34d4e364d58d669ac0dac6d361b34d61b34d636686b36358d69b06ccd8d9a3669b0d669b20
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrlrrrlrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.l.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x6e39b9e0371cde3c036d8738c78f0da36a46ce6c7360dc7361b50dc7361acd9a1ad3668e0373c1b386cd6b0d6d11bc7839e1ab5a0e786cd3668734d9a36072cd35ac59cb03cf06cda6cd06ce6c6cd0e6c7346d41bc7839e1b34d4399ab1cb341ad3668ce4da963669a9b1b26b341cd39b0e364d5a968e69b26ac6ac9acd0d6b40
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrlrrrlrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.l.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.l.r.r.r.l.r pass_llllrrrrrrllrlrlrrllrlrrrlrrrlrl pass_llllrrrrrrllrlrlrrllrlrrrlrrrlrr

theorem pass_llllrrrrrrllrlrlrrllrlrrrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.l.r.r.r.l pass_llllrrrrrrllrlrlrrllrlrrrlrrrll pass_llllrrrrrrllrlrlrrllrlrrrlrrrlr

theorem pass_llllrrrrrrllrlrlrrllrlrrrlrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.l.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1e36e39b036e39a1e38d9a6a0ec6ce69a1cd6359a0e6c7361b34d91b36366361b33534d98734d4d8d598d66c0f1e1b3636686cd8d9a35686cd35358d5986ce4d58d59a359b06cb35359a6b0399ab1ab346b361acd8d61acd358d66c1acd358d66c356a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrlrrrlrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.l.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x73b83b86cda7340e6f1e06f1e0e71b36366c039e1c6d26ad68b478dc356b4359b3463669b361c6d48366d1ada26d39b0e391cf0d69b3439a6cd870e6c7361b51ab5a21ab95a0d9cd8e6c1cd8e6c36a1cd8e6c359b235a6cd1c1cf0d9b1b3439b1cd1ab439a6a6ac6acd06cb353565a6b06d62ce58d9a6a71b26ac360
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrlrrrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.l.r.r.r.r.l pass_llllrrrrrrllrlrlrrllrlrrrlrrrrll pass_llllrrrrrrllrlrlrrllrlrrrlrrrrlr
