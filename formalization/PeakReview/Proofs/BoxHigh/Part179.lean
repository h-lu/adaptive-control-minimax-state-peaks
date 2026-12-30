module

public import PeakReview.Proofs.BoxHigh.Part178

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7505 leaves, numbered 1386638 through 1394142 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrllrrrrrlrlllllrlrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.l.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x7c7836f3c0f3c1cd6b40df1e07f07dc0371b363c66b90036f3c0f3c1cdb340dfb81cdf1c01f87376039e1d8d8e6c8ec73561ccd9801cdf1f600e73bf1c0e6ec00e6d9a1cd39e309cd3e1e30bba4e511cf0ee19b8db4479e0dc36ad4734d20f61e783c1f3c0f8e1b56072b4d6d167283e781d8dc1bcc3b1cd06b9a2cce599a9ad06da8da7344e5c97236ac6b31b3360ea00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrlllllrlrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.l.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.l.r.r.r.l.l pass_llllrrrrrrllrrllrrrrrlrlllllrlrrrlll pass_llllrrrrrrllrrllrrrrrlrlllllrlrrrllr

theorem pass_llllrrrrrrllrrllrrrrrlrlllllrlrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x78f0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrlllllrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.l.r.r.r.l pass_llllrrrrrrllrrllrrrrrlrlllllrlrrrll pass_llllrrrrrrllrrllrrrrrlrlllllrlrrrlr

theorem pass_llllrrrrrrllrrllrrrrrlrlllllrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1df8f01cdf87d800
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrlllllrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.l.r.r.r pass_llllrrrrrrllrrllrrrrrlrlllllrlrrrl pass_llllrrrrrrllrrllrrrrrlrlllllrlrrrr

theorem pass_llllrrrrrrllrrllrrrrrlrlllllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.l.r.r pass_llllrrrrrrllrrllrrrrrlrlllllrlrrl pass_llllrrrrrrllrrllrrrrrlrlllllrlrrr

theorem pass_llllrrrrrrllrrllrrrrrlrlllllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.l.r pass_llllrrrrrrllrrllrrrrrlrlllllrlrl pass_llllrrrrrrllrrllrrrrrlrlllllrlrr

theorem pass_llllrrrrrrllrrllrrrrrlrlllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.l pass_llllrrrrrrllrrllrrrrrlrlllllrll pass_llllrrrrrrllrrllrrrrrlrlllllrlr

theorem pass_llllrrrrrrllrrllrrrrrlrlllllrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1cf0f8f06d96c86cd698798db0e66b03f1e079c36ac1ec3b1b073639a3636598d9a3599ac6cd03d87361ba39b06b4d35a686cd6635a399b1ad0d5a83c7874d6359a39a6b06e8e6c371b43669b1acd06e39a366c359a6a35a6c6cd1ab036669b1acd3619acb5931ad1acd8d93356635a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrlllllrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1bf60dbb00f8e6c1bc39c6c7398d6039e6e1cdc079b1e360f1e1cd358d9b00f61ce1bb0e7306cd34d9a6873972635a399acc6b43596b21b4b5a4cd5a986e8e6b0dc7343669a6b343666c6b46b4d86cb50d696b266ad4c0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrlllllrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.r.l.l.l pass_llllrrrrrrllrrllrrrrrlrlllllrrllll pass_llllrrrrrrllrrllrrrrrlrlllllrrlllr

theorem pass_llllrrrrrrllrrllrrrrrlrlllllrrllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.r.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1f8e0f31b560dd874e60e6c726b1ab31b3361b33635a0db34d4734d361cb34d61b4d6359a1acd358d66c0da6b31acd1acd3586b4d8d9a1acd358d668d960
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrlllllrrllrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.r.l.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x771b46cd836c7361acd366839b1cd86ad46cd364c36cd351cd8e68d58734d34d660d65a99b1ac6b3635839a6b1b346cb1b34d4d1ab3346cb34d636686b4b590
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrlllllrrllrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.r.l.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1ee0f3c1f1cd86e3680fc781f1e0ecd8d9a03e873706d358d668d669ac1d8d8d9b0e6c6b435a6c6b341cd8d9a39a6b0d65b235a6c6cd1ab073639b0d66c6c8e69b1b346ac3669b26c6acc0fb0e9c3c7341f43e0e6b1b346cd3581f0db0d9a6b1acd839c6b4734d86cd350766c6cd836c7361acd36439b1cd86cb1b34d4d06b34d6359b0d66a359a6a70d9666a3669a9a6cc6b340
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrlllllrrllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.r.l.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.r.l.l.r.l.l.r pass_llllrrrrrrllrrllrrrrrlrlllllrrllrllrl pass_llllrrrrrrllrrllrrrrrlrlllllrrllrllrr

theorem pass_llllrrrrrrllrrllrrrrrlrlllllrrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.r.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.r.l.l.r.l.l pass_llllrrrrrrllrrllrrrrrlrlllllrrllrlll pass_llllrrrrrrllrrllrrrrrlrlllllrrllrllr

theorem pass_llllrrrrrrllrrllrrrrrlrlllllrrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1bf703f8f003fc780fe301b8f3c1f1b1cd81d9b1b3436c7361b34d41f1c36cd350dab1ccd34037f306dd01dbb073703c7876368e66b0e6c6cd00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrlllllrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.r.l.l.r.l pass_llllrrrrrrllrrllrrrrrlrlllllrrllrll pass_llllrrrrrrllrrllrrrrrlrlllllrrllrlr

theorem pass_llllrrrrrrllrrllrrrrrlrlllllrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x78f0ff1e03f8f006cf8f07761d3986e39b01dc7346e39a0e6e1cd86b34d6359b01f1e0db8da366c0dccd8d9a1cd8e6c3669a806e3cf07669b341d8d7261f1e0db34d90e6c72d303f1e079e0ecb641f8f03e386d96073639b0d5a8da69b346356a668e6c7346ac6cb531ab334076f8c1cdd80e787c70db34d436ac734d343b1cd1b33580f1e1e6366c3669ac3a6cc6b341bb0ec7343747360d666b1b346cd3600
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrlllllrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.r.l.l.r pass_llllrrrrrrllrrllrrrrrlrlllllrrllrl pass_llllrrrrrrllrrllrrrrrlrlllllrrllrr

theorem pass_llllrrrrrrllrrllrrrrrlrlllllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.r.l.l pass_llllrrrrrrllrrllrrrrrlrlllllrrlll pass_llllrrrrrrllrrllrrrrrlrlllllrrllr

theorem pass_llllrrrrrrllrrllrrrrrlrlllllrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x7bc0ee1f1b1e36037c7e01f1e0e6e3639c6c0371cf07546d3539c9ad09b2da4ba91cdc3e1ce0d69a6b4d0e6cc6b4736635a1ab590da5b499ab520fc398dd873981bd839bb03749a9cce5c935a078e6c3696b48e66c7398d68750739e5c873661e3cb90e6cc0f1ceb907b83b1e5c81e3c36365b2635a3c6e1b1b2d931ad03c6e1f0e706b4d35a68736635a39b4c6b4356a0754ab669a7334d866ab5926a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrlllllrrlrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.r.l.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x79b1cd83c786d34da6839e1b51b2d930f8d8f1b41f0f8369a6cd341e3c356a365b4d183a956cb64cd350dc6d1ce368751ad34d9a689ab52d1ce368e71ad0d65ac8d9a6c6b4d870d5a99a1d50
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrlllllrrlrrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.r.l.r.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x79b1e39d73403c7c1b9394eda1cf09cf0b5ad103c7c1b9353ad1b26cb41bd0f1b239e69cd0763660ed4a83f0ec79a683d8763a07e0fb03cd39a1e3c361e38d58d598758d9a3666b01f60fa0eb1ccc6ccd1d358d9a0ec758763661d8e39b06ccd358d69b00ee2e4d455e3c3a8d5a9365968d9a69b31acd0ea356b351355ac97520
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrlllllrrlrrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.r.l.r.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1e39e6c78e700f61d8fb0f1c3d874e00f1f07727286cd39e87a37109b34e71cd0bb2d3511f703f303b64739b09b4b46d9639a69a3599b03b879a7341d6a39b187c63ab0ec6b30764ab599a6b40ec71cd1d8d8d9a1aad646d334d636669ac380
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrlllllrrlrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.r.l.r.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.r.l.r.r.l.l.l.r pass_llllrrrrrrllrrllrrrrrlrlllllrrlrrlllrl pass_llllrrrrrrllrrllrrrrrlrlllllrrlrrlllrr

theorem pass_llllrrrrrrllrrllrrrrrlrlllllrrlrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.r.l.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.r.l.r.r.l.l.l pass_llllrrrrrrllrrllrrrrrlrlllllrrlrrllll pass_llllrrrrrrllrrllrrrrrlrlllllrrlrrlllr

theorem pass_llllrrrrrrllrrllrrrrrlrlllllrrlrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.r.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x73639bae03b8ba4e94372729d6c3718d99ae6884dc9ca770e4e5ae485d734548
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrlllllrrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.r.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.r.l.r.r.l.l pass_llllrrrrrrllrrllrrrrrlrlllllrrlrrlll pass_llllrrrrrrllrrllrrrrrlrlllllrrlrrllr

theorem pass_llllrrrrrrllrrllrrrrrlrlllllrrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x7cf03cf06f878d1bcdc0f3c1cec8037e1f807e1f80e73cdc3c7380f363c6c1e3e0da5b4d03b1f61ce1e3981f1b1e3683e1e1b4d366800
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrlllllrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.r.l.r.r.l pass_llllrrrrrrllrrllrrrrrlrlllllrrlrrll pass_llllrrrrrrllrrllrrrrrlrlllllrrlrrlr

theorem pass_llllrrrrrrllrrllrrrrrlrlllllrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1bc3e3c1d9a6f43d1b881d9a6f439b20e71cdd81d96907e1f80e73cd3c7303cd3c6c1e3e0ed340ec7dc1d8e1f8e0ec6c07c6c78e683e1f0734d63669ac00dbcb9a0f1b30f1e69cd076366078dd720f878f2e40f1e1d46cd36689b2d1e3c356a3669b4d18d99a00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrlllllrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.r.l.r.r pass_llllrrrrrrllrrllrrrrrlrlllllrrlrrl pass_llllrrrrrrllrrllrrrrrlrlllllrrlrrr

theorem pass_llllrrrrrrllrrllrrrrrlrlllllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.r.l.r pass_llllrrrrrrllrrllrrrrrlrlllllrrlrl pass_llllrrrrrrllrrllrrrrrlrlllllrrlrr

theorem pass_llllrrrrrrllrrllrrrrrlrlllllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.r.l pass_llllrrrrrrllrrllrrrrrlrlllllrrll pass_llllrrrrrrllrrllrrrrrlrlllllrrlr

theorem pass_llllrrrrrrllrrllrrrrrlrlllllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1cddef01cdf87c003c73cddb873700f1cf3639b000
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrlllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.r pass_llllrrrrrrllrrllrrrrrlrlllllrrl pass_llllrrrrrrllrrllrrrrrlrlllllrrr

theorem pass_llllrrrrrrllrrllrrrrrlrlllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.r pass_llllrrrrrrllrrllrrrrrlrlllllrl pass_llllrrrrrrllrrllrrrrrlrlllllrr

theorem pass_llllrrrrrrllrrllrrrrrlrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.l pass_llllrrrrrrllrrllrrrrrlrllllll pass_llllrrrrrrllrrllrrrrrlrlllllr

theorem pass_llllrrrrrrllrrllrrrrrlrllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x7678399ad9a0e66ad9a1cd3e1cc23f60f81b3b87a1e8d6474f34e6c0eb4738c0739c6d1ce3683d1ce1f0e706ab6669b00d56e93a53ab91b389b2d0bd92a4ea9439a7c3c617749d289dd26a29f8e0f31d7340f61e3cd39a035b165e3c3b23669ccd84d5a9683ab9a1cd3709b3c2ecd11f1cc78e60f873c1b4b669ac0f1b86ad46cd369a307aa543c6c9ad1d8d98d6875472ada99a6b084
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrllllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1e69b83c71ab69a839c6d9a1b34f878c23f780fe3806e3bc1ea1ea35cd11f1c3b34de878d40ecd3e1e30738dee03aba4e9401b3bc1ea1ea35cc4798f34f878c0f34f87306e3e0ee4d403f1e07c70eae681f383b86f878c7cf03b1b801ae68b935371f701dd274a1b4d3b86c735cd109b34ec66d0bae4a900d56e93a53ab668734e6c2734dc2db93510bb72728a93d9a2a50
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrllllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1bd9b80e6fde03f3003c71d1ab9a26b9a2d1ad9a7783d43d46b9a20f878c7e3c0f8f0756cd01d7345a6a0f878c7e383e31d5cd01d734546e93a53ab9a1cd3709b370bb34420
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.r.r pass_llllrrrrrrllrrllrrrrrlrllllrrl pass_llllrrrrrrllrrllrrrrrlrllllrrr

theorem pass_llllrrrrrrllrrllrrrrrlrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.r pass_llllrrrrrrllrrllrrrrrlrllllrl pass_llllrrrrrrllrrllrrrrrlrllllrr

theorem pass_llllrrrrrrllrrllrrrrrlrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l pass_llllrrrrrrllrrllrrrrrlrlllll pass_llllrrrrrrllrrllrrrrrlrllllr
