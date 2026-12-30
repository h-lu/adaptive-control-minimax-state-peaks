module

public import PeakReview.Proofs.BoxHigh.Part180

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7496 leaves, numbered 1401932 through 1409427 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrllrrrrrlrlrlllllllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.l.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x7e1f80dccf1b88f1e1d73439e10373ada0f34e6c1e3c383b1e6c736079e31f0ec683f07d81ad36728078e79a73603c78f3c63e1d8c039e1726ad68b1e3c36a35a6cd1366c78cdc866d480
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrlrlllllllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.l.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.l.l.l.r.r.l pass_llllrrrrrrllrrllrrrrrlrlrlllllllrrll pass_llllrrrrrrllrrllrrrrrlrlrlllllllrrlr

theorem pass_llllrrrrrrllrrllrrrrrlrlrlllllllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1cf0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrlrlllllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.l.l.l.r.r pass_llllrrrrrrllrrllrrrrrlrlrlllllllrrl pass_llllrrrrrrllrrllrrrrrlrlrlllllllrrr

theorem pass_llllrrrrrrllrrllrrrrrlrlrlllllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.l.l.l.r pass_llllrrrrrrllrrllrrrrrlrlrlllllllrl pass_llllrrrrrrllrrllrrrrrlrlrlllllllrr

theorem pass_llllrrrrrrllrrllrrrrrlrlrlllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.l.l.l pass_llllrrrrrrllrrllrrrrrlrlrllllllll pass_llllrrrrrrllrrllrrrrrlrlrlllllllr

theorem pass_llllrrrrrrllrrllrrrrrlrlrllllllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1cab5a6d68b3945a6d4b0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrlrllllllrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.l.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x6dd879b0dc61bb4e6c0f3639b078f0dad00e6f381cddc73601b2cda58e7871b5a26d366c2e40e6f8e6e01e39e6ec1cdd60073c36a369cd139b1b39c871b5a23c786ce53726e2c1b3723678dc4386f0eda1b88dd68758d9a0d5b2b43659ca732e4d5841f1b8371b50de1ad366a1cd8e6d0e0f3639bc078f0d6a6e4d96078f0f1c9b2e476364d99a837876391bb0ec6cc1ab95a0395a6ae568b3940
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrlrllllllrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.l.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x766e46cf1b20e6c73781ab95a0e6ee07379e01b8b394d9726b9a2c1e364d9723b8726cda8d6d10e0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrlrllllllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.l.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.l.l.r.l.l.r pass_llllrrrrrrllrrllrrrrrlrlrllllllrllrl pass_llllrrrrrrllrrllrrrrrlrlrllllllrllrr

theorem pass_llllrrrrrrllrrllrrrrrlrlrllllllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.l.l.r.l.l pass_llllrrrrrrllrrllrrrrrlrlrllllllrlll pass_llllrrrrrrllrrllrrrrrlrlrllllllrllr

theorem pass_llllrrrrrrllrrllrrrrrlrlrllllllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1cd8e6f03cad0d9ca6e4dc584dc9ca75b439c4e7866b9a217a5688e6ed39a078e79b1ce601ce2cda963c7871b5a26cd366c2e41da39c4e7866d48ed39b078f0e1e3c35ad0d69b3610da879b1cd83c786d60f1e1ad3726e2c1b363678d90e0f8e63c78ed01e3e0d9ca6e4dc581f0fc0f1b89cf0b91da7239c4e66c6ac839e1d6d0e78473b343cb1ccd06ada95a80e55ab95a2ce9435a6cd1726d5a2c6cdc8e67a3710e3572b44dc59ca738b64d65a1721c0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrlrllllllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x7e3c0f8f07787a3646eb83cdc1b36a00fc7c07c7c0dbb8e6c0f3639bc078f0d69b4d96039e6c7378079bada078e7580f1f078dc4e785c8eb47327334d9000
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrlrllllllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.l.l.r.l.r pass_llllrrrrrrllrrllrrrrrlrlrllllllrlrl pass_llllrrrrrrllrrllrrrrrlrlrllllllrlrr

theorem pass_llllrrrrrrllrrllrrrrrlrlrllllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.l.l.r.l pass_llllrrrrrrllrrllrrrrrlrlrllllllrll pass_llllrrrrrrllrrllrrrrrlrlrllllllrlr

theorem pass_llllrrrrrrllrrllrrrrrlrlrllllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1b3e3c1dad075a6cd839b1cd8707c783b34d9b40db36c8e7876d0e7841cd8e6eda0356cb39403f1e07c783ad366c07e3c0f8f06d9b91b8ed1b8806d39b0b936b458e6c7361c6ad6a26cd94f1b2738b90b6a40
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrlrllllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.l.l.r pass_llllrrrrrrllrrllrrrrrlrlrllllllrl pass_llllrrrrrrllrrllrrrrrlrlrllllllrr

theorem pass_llllrrrrrrllrrllrrrrrlrlrllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.l.l pass_llllrrrrrrllrrllrrrrrlrlrlllllll pass_llllrrrrrrllrrllrrrrrlrlrllllllr

theorem pass_llllrrrrrrllrrllrrrrrlrlrlllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x737f8f01bf1f000e73cdf87d8039bf703ec000
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrlrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.l pass_llllrrrrrrllrrllrrrrrlrlrllllll pass_llllrrrrrrllrrllrrrrrlrlrlllllr

theorem pass_llllrrrrrrllrrllrrrrrlrlrllllrllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.r.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x7f8f01fc780367c783b8e6c371b40ee39a366c1cd8e6c35a6c6cd03e3c1b66c6cd06d9a6a39b1cd1ab00dc7c7836cd8d9b036cd8d9a1cd8e68d960f8e1b6586d58e59a07e3c0f8f0766c6c83f1c1e636c0e6c7361acd351b363668d586cd3534d98734d34d598d6680
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrlrllllrlllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.r.l.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x6cee1fc781f1c3ad3507cc3b1b407e61e63686ec3a7303ec1bd06d58e5a68d666b0d9ac6cd01f1e0ee8e6c371cd03b8e68d9b07370e6c3669ac6b3403d8763ec3b1d0f473807b83cf07c7346cd807e703ec0ed46ce689cd3938d91b63598d99a0ee1da1d639a61e63b0e9ac1cad3566a0f31d5874d661d3636686ad358d69b06b34d4d9a359a6b0da837873706cd8d68d69b074d8d9a39a6b0d66c6cc1cd8d68da6c3669a8d66c6c9b00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrlrllllrlllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.r.l.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1fb07e78039d8f363c76303ec3ce1c3e781f1c3b01f60fe30366d29e36c4da697203b87dc1e63c1ec3b1b01f61d8da1ba39b03ec1bc1b4d64d668d9b1ac00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrlrllllrlllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.r.l.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.r.l.l.l.l.l.r pass_llllrrrrrrllrrllrrrrrlrlrllllrlllllrl pass_llllrrrrrrllrrllrrrrrlrlrllllrlllllrr

theorem pass_llllrrrrrrllrrllrrrrrlrlrllllrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.r.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.r.l.l.l.l.l pass_llllrrrrrrllrrllrrrrrlrlrllllrllllll pass_llllrrrrrrllrrllrrrrrlrlrllllrlllllr

theorem pass_llllrrrrrrllrrllrrrrrlrlrllllrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x78f0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrlrllllrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.r.l.l.l.l pass_llllrrrrrrllrrllrrrrrlrlrllllrlllll pass_llllrrrrrrllrrllrrrrrlrlrllllrllllr

theorem pass_llllrrrrrrllrrllrrrrrlrlrllllrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1e6fe780fe3c00737f8f01b79800
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrlrllllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.r.l.l.l pass_llllrrrrrrllrrllrrrrrlrlrllllrllll pass_llllrrrrrrllrrllrrrrrlrlrllllrlllr

theorem pass_llllrrrrrrllrrllrrrrrlrlrllllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x6eff07d8039bfc780fe3c000
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrlrllllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.r.l.l pass_llllrrrrrrllrrllrrrrrlrlrllllrlll pass_llllrrrrrrllrrllrrrrrlrlrllllrllr

theorem pass_llllrrrrrrllrrllrrrrrlrlrllllrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x7c783b34d9e37103b34de87a37841cd8e6eb9a03bc2ea4ea503f0f81b9da1da7343c787073b4e6c0f3639e3078fc0d5ad006e79a73981e69f0e60f1f07727281e3f0ec63dc1e783b500fb83bc1d6b40fc781f1e0ecd3501f60fce03c6e27370b91d69b34371cd8639b1cd1b1ab200f1cf3639cf0078f1f1ceb681ec3b1e66801e3e0eb435a6cd84d9a733c6e21795a23f07d81b394dc9b62c1ccdc8ec6768dc43878f0eb6873c23b8769cd079a6a3c69b0356d4ad43716729e38cda93565a100
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrlrllllrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1b8
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrlrllllrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.r.l.r.l.l pass_llllrrrrrrllrrllrrrrrlrlrllllrlrlll pass_llllrrrrrrllrrllrrrrrlrlrllllrlrllr

theorem pass_llllrrrrrrllrrllrrrrrlrlrllllrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x7f8f01bf87d800
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrlrllllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.r.l.r.l pass_llllrrrrrrllrrllrrrrrlrlrllllrlrll pass_llllrrrrrrllrrllrrrrrlrlrllllrlrlr

theorem pass_llllrrrrrrllrrllrrrrrlrlrllllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x7fc7c03f8f800
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrlrllllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.r.l.r pass_llllrrrrrrllrrllrrrrrlrlrllllrlrl pass_llllrrrrrrllrrllrrrrrlrlrllllrlrr

theorem pass_llllrrrrrrllrrllrrrrrlrlrllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.r.l pass_llllrrrrrrllrrllrrrrrlrlrllllrll pass_llllrrrrrrllrrllrrrrrlrlrllllrlr

theorem pass_llllrrrrrrllrrllrrrrrlrlrllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrlrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.r pass_llllrrrrrrllrrllrrrrrlrlrllllrl pass_llllrrrrrrllrrllrrrrrlrlrllllrr

theorem pass_llllrrrrrrllrrllrrrrrlrlrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l pass_llllrrrrrrllrrllrrrrrlrlrlllll pass_llllrrrrrrllrrllrrrrrlrlrllllr

theorem pass_llllrrrrrrllrrllrrrrrlrlrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1e783f3c37b803be703f8f006cec6a78db11e783c3ab5a1cd39b080dfcf01bf1f001ff0f806dfb07e780039e1f1e0dad366836cd8e66e41cd8f1cc36a0fe0fb01b66c7633c6e2073c6768e711dc3b683b4e6c1e3c380f1ced07b0ec769cd806cad4e785c9b5a2c000
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l pass_llllrrrrrrllrrllrrrrrlrlrllll pass_llllrrrrrrllrrllrrrrrlrlrlllr

theorem pass_llllrrrrrrllrrllrrrrrlrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x798eeb9a0eb9b078f0ea0f9b1cd81e6c6fa03c71b394dc9b2c00fae6c0eb9c1e38ea0f9c6f7801dc7de00d9b9353bc1ea1ea35cd1007379b1ce039bbde03f8f000f1e1d46ad9a26ad9a2e4733789ca75c353d46b9a20f878e647b83e3c1da81da56a0f878c7e3c0f8f0756cd01d7345c9ca1aba4e94ead9a1cd8e6c31cd39b0b6ce51080
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l pass_llllrrrrrrllrrllrrrrrlrlrlll pass_llllrrrrrrllrrllrrrrrlrlrllr

theorem pass_llllrrrrrrllrrllrrrrrlrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x6
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l pass_llllrrrrrrllrrllrrrrrlrlrll pass_llllrrrrrrllrrllrrrrrlrlrlr

theorem pass_llllrrrrrrllrrllrrrrrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x7f307f1e00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r pass_llllrrrrrrllrrllrrrrrlrlrl pass_llllrrrrrrllrrllrrrrrlrlrr

theorem pass_llllrrrrrrllrrllrrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l pass_llllrrrrrrllrrllrrrrrlrll pass_llllrrrrrrllrrllrrrrrlrlr

theorem pass_llllrrrrrrllrrllrrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x7f07f1e00de337988f8f07669ccdc81d9a6cdc839b1cde81e540378cde688f8e1d6737207573720e6c737a079501f3c0f3c1ccea0fe1e07c783ccdc8dd7341d73439e1c00ed1573639bd03ca8d5e8de13785d484d5e8de13785d485ea5480
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r pass_llllrrrrrrllrrllrrrrrlrl pass_llllrrrrrrllrrllrrrrrlrr

theorem pass_llllrrrrrrllrrllrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l pass_llllrrrrrrllrrllrrrrrll pass_llllrrrrrrllrrllrrrrrlr

theorem pass_llllrrrrrrllrrllrrrrrrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1aad9a7c337217b152754a763ab50e6cc3b1d5a873660d56b4d0e719ab526b4739a3356a635a13596b25ab521755ad34549d528
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrrllllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1f9c0dece40d9b2d91cd8e6c386b4cd1e3c365b2366c6cd868d55a0f8f07399b1cd3607356a39a73461dc7360e78734d639a6b039e1ab51cd364c1aad64b9353596b266c90
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrrllllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x7f1cc737a01f1cc7360e66d3539a6b01f375a0f878eb00f363c73078f0e6c6b1cd8d600ff0f806f9e1cdc01ce372729f3439e1365d4837878dc47cd39b03cd386ba81ecd150f1cd1ec39a1d51b2ad9b26b423c7c1e69cd0f1e1ab643666ad4c3cd39a1e3c365b21b3356a606f363c6c0f34e686f0d5a839f1b1e36079a7343c786ad40d9a733466ab5926b47334e668cd65ac98d681bb0e68dd873435a69ad23666cc6b46ccd98d61b500
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrrllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.l.l.r.l pass_llllrrrrrrllrrllrrrrrrllllrll pass_llllrrrrrrllrrllrrrrrrllllrlr

theorem pass_llllrrrrrrllrrllrrrrrrllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1e6e47ae683ae6873c20fd07d9b8072ae785d9a26d9a283f41f99c072af1e16ad9a26ad287a371371748ecdc1b3b4d41aec8e69cd108
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.l.l.r pass_llllrrrrrrllrrllrrrrrrllllrl pass_llllrrrrrrllrrllrrrrrrllllrr

theorem pass_llllrrrrrrllrrllrrrrrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.l.l pass_llllrrrrrrllrrllrrrrrrlllll pass_llllrrrrrrllrrllrrrrrrllllr
