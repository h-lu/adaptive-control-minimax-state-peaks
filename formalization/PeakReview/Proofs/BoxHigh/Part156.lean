module

public import PeakReview.Proofs.BoxHigh.Part155

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7400 leaves, numbered 1209168 through 1216567 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrrlllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x78ff0f80fc3c1e66d1b3603f1e07c70ecd3500fe3c0f8f07669b20fc61e63681fc780fb03ccd8d9a1cd8e6c3669a873639a356365a9a1b5639a69a3599ac03b87e61d8da1e8e6c07d874d878e683e87c1b358d9a3669b00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l.l.r.l pass_llllrrrrrrllrrllrrrlrllrrrrrrlllrll pass_llllrrrrrrllrrllrrrlrllrrrrrrlllrlr

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrrlllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1e79a68796399a1e3a39ac0e6f2c1cdc1e38d58d96635666c3666b1ad039ba1cdc1b3358d9a3669ac1d8d98d66c39b1ad0d69b1b340
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrrlllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x77c731e8e701f1ce1e3983c7873535a369b01be398e6c0f3639b078f0d9a6a03fc3c06f6c73601e3c366a9cd358367351b8e68750dc7346cd86ad3646b4d6359a23c786d3636686cd8d9b0d586cd8d9a356365980fe3701b79a681e3c39a6b1b34371b46cd86cd350d9b1b346ac6cd35343c71ab1b34d4d1ab33581f1b83734d6366839b3636473639a3560f36391b3561b34d660d66c6c9b1ab26b346ccd8d680
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrrlllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l.l.r.r.l pass_llllrrrrrrllrrllrrrlrllrrrrrrlllrrll pass_llllrrrrrrllrrllrrrlrllrrrrrrlllrrlr

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrrlllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1f60fb80
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l.l.r.r pass_llllrrrrrrllrrllrrrlrllrrrrrrlllrrl pass_llllrrrrrrllrrllrrrlrllrrrrrrlllrrr

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l.l.r pass_llllrrrrrrllrrllrrrlrllrrrrrrlllrl pass_llllrrrrrrllrrllrrrlrllrrrrrrlllrr

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l.l pass_llllrrrrrrllrrllrrrlrllrrrrrrllll pass_llllrrrrrrllrrllrrrlrllrrrrrrlllr

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrrllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x6e568b394d5ab459ca6cb2d4d685d26ad668b0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrrllrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1f703f8f00ef0e9a8e71cd06f439b83659a9b34d607370e6c359a6b1acd839ac6b46d361ad350799b1b360e6c7361acd350e6c7361b2c6cd35340ec7d1d3878e681f1cd1cd83e1e1cd358d6681e783cd8d9b03cd8d9a1e38d96074e4d68e6c6b43a8d66b344d66c6cc5b2369b1b346ac6cb31ab3340ee1f1b4736079b1b343c786cd3507c70ecd350eac734d0734d63668d58d9a6a68d599ac36599ac6cd078f0d66c6c8e66c6cd1ab0d9b1b26c6acc3c69b1ab31b3360d969ac6b4d80
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrrllrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1cf3b18f70798f00fce0f8e1d83d876381f83ec0db2734b91d359359a03b1f61d3878e701f473878e683e1e1cd358d69b00d9b1d8cdc6d21c6e5689b4ad4d65a6b0b91d8d8d9a8e6c6cd0d5ab43659a9ad3613669b1acd1c6ad483e1f606b4dc9b2c1b368f19e3643878f0ec7323b1d1cd60d6ad0d96729b2d35847d0f839a9ab4734d60ec71cd4738e686ad6683a71cd1ccd86b34d91ad363668d81ab95a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrrllrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x7c3f03b4e6878f09e3c36a35a6cd11d9b46cf1b20f1f81b95a0fb06f41b2ce5365a6b078d35c8ec69b34380e769cd079b1ce60f1f81b5a073cd8e78c0fc3b18f61d381f60fa0d9ca6d4d6806d4ae53669b4d61726ad5a2c0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrrllrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l.r.l.l.r.r pass_llllrrrrrrllrrllrrrlrllrrrrrrllrllrrl pass_llllrrrrrrllrrllrrrlrllrrrrrrllrllrrr

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrrllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l.r.l.l.r pass_llllrrrrrrllrrllrrrlrllrrrrrrllrllrl pass_llllrrrrrrllrrllrrrlrllrrrrrrllrllrr

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l.r.l.l pass_llllrrrrrrllrrllrrrlrllrrrrrrllrlll pass_llllrrrrrrllrrllrrrlrllrrrrrrllrllr

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrrllrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x7ec1f03e63c3a6c8e9c7340dd8e39b0e71b41e8e9c3c730d669ac6b3603f0f06e66c6cd81b69b1b3439b1cd86cb0366c9b2d1ccd35a1c6ad5a26b34d9a2e46b4d8d9a356365a935666a0f61d8e87a39c1b2cd4d69ac1e364d968e69ad0e1cd635a39a6b0d5a8d669b34478e639b0d669a8da6c6cd1ab0d9a6a69ab306ad5683c731e361acd8d9a1cd358d9b0d961b36364d8d59873639a35636598d599b06acb3535a6c1b34d4cd64d5a359a6b0e0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrrllrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x73783c73ae40d5a6e2ce50dc9b8b1e37139c5b5213b6873c278f0e356a479a68f19b0e669a86d472b4d5966a23e1e3b07b0e9c1cd2d93568d669ac1d63998d99a8e9ac6cd0dab41d366359a39a6b0d669b23669ac6b3470372b436a5729b2cd4d69b0b9356a584
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrrllrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1f1e0ead683b34f19b9073639cc36a0fe0fce01d9b1d8cdb481ee19e8db11e63b0e9acc0f1ced07c3b1d072b4d6969ab00e569ad366d28b4da960e69cd85b526b4d9ca2c7398f1e3c0da8d69b936584db2738b476364d99a871b568870
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrrllrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r pass_llllrrrrrrllrrllrrrlrllrrrrrrllrlrlrl pass_llllrrrrrrllrrllrrrlrllrrrrrrllrlrlrr

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrrllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l.r.l.r.l pass_llllrrrrrrllrrllrrrlrllrrrrrrllrlrll pass_llllrrrrrrllrrllrrrlrllrrrrrrllrlrlr

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrrllrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1cfe3e03f0f81e71cd1ce3603f8781f1e0ecd8d9a00ff0f03e3c1e66c6cd03f1e07c63ab01f9e03f8c0f38da366c1cd8e6c359b1b21cd8e6c3669a8d9b1b26c1d9a6a39b1cd1ab0e69a69b300
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrrllrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1cfb83bc1e6c737203f1e07c783b8ed1b88dd61d366003f3c0f8f0775b41e69cd0d9c1bcd343ac6cd00fc7c07c7c0ee8e6b0e71cd007c3ec0f3c723768769c8dc41f83f303569b2cda507f1c0fb0365c9ad2c6cd359359a0ee19d8da691d8da369ac1b5681dd61d8d986e39b03ec1b70733364d5a359a6b037873706ccd8d68d69b074d8d9a39a6b0d669b200
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrrllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l.r.l.r.r pass_llllrrrrrrllrrllrrrlrllrrrrrrllrlrrl pass_llllrrrrrrllrrllrrrlrllrrrrrrllrlrrr

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l.r.l.r pass_llllrrrrrrllrrllrrrlrllrrrrrrllrlrl pass_llllrrrrrrllrrllrrrlrllrrrrrrllrlrr

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l.r.l pass_llllrrrrrrllrrllrrrlrllrrrrrrllrll pass_llllrrrrrrllrrllrrrlrllrrrrrrllrlr

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrrllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1b363c66da42da9395a6d39a2d36a585c8f3c1e1dad0da73611f1e0ead6836cd366d07363e1d30e81b95a1b68b394e69cd85d49ab66a2c273639e30e356b44d9ca6d93561723d874e1e39c1ab59a1b4d58e69ac2734d6366c36a3569b2438d5b52b510
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrrllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1bcf18f61dc380fb0ec7683e781f1e0ed366c01f0f836c9ce2c76a39e13c7871b5a2039f9e07c783ab5a07e3c0fc3e0766c7336801fc781f1f03b3723673501fc3e03f0f079c734733600fb07e7807669b360f1b870dc73706ad95a86cd4e6c9ab423cce6a39c6d07370e6c3569acd07370e6c35a6c6cd0e69ac6cd86c00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l.r.r.l pass_llllrrrrrrllrrllrrrlrllrrrrrrllrrll pass_llllrrrrrrllrrllrrrlrllrrrrrrllrrlr

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrrllrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x7da7341e6c7360d9b506f3639cc0f363c7381bc36729b9365803f8f01fc7d0072da4da7345c8dc6d68734e6c27368e74d90e356cad103fdc0fb007f87806cd69b3650e6c73c6870e76347b0ec6c1b95a1ab535c9ab08e7878d9365a39a9b341f0e9c8dc7360d5ab41e8e6b0dc734359a6b34359a6b1ad361c07c7e03ad366c0f33723b19cd41f0ec63d876383572b40fd0f81bc66d4738e681ba71cd1ccd60f473878d86b4d8d9a036ad16729cb353569ac2e4d5b2580
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrrllrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1e78d1f0ed8683f07dc06b4d67283f3c07f1e01ae4d6d16371ae689cd8e6c2da90770cf1ada23e3c1da875a6cd0e6c7361836a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrrllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l.r.r.r.l pass_llllrrrrrrllrrllrrrlrllrrrrrrllrrrll pass_llllrrrrrrllrrllrrrlrllrrrrrrllrrrlr

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrrllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x7c3e0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l.r.r.r pass_llllrrrrrrllrrllrrrlrllrrrrrrllrrrl pass_llllrrrrrrllrrllrrrlrllrrrrrrllrrrr

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l.r.r pass_llllrrrrrrllrrllrrrlrllrrrrrrllrrl pass_llllrrrrrrllrrllrrrlrllrrrrrrllrrr

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l.r pass_llllrrrrrrllrrllrrrlrllrrrrrrllrl pass_llllrrrrrrllrrllrrrlrllrrrrrrllrr

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.l.l pass_llllrrrrrrllrrllrrrlrllrrrrrrlll pass_llllrrrrrrllrrllrrrlrllrrrrrrllr

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x6de6f379bb078e700f1cf8e70f1b001ce7c73cd8e681ec3b1d6000e6f8e7d874e1e39c03e1e3e3639b000
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.l pass_llllrrrrrrllrrllrrrlrllrrrrrrll pass_llllrrrrrrllrrllrrrlrllrrrrrrlr
