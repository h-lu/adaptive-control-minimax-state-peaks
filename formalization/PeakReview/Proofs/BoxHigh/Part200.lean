module

public import PeakReview.Proofs.BoxHigh.Part199

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7568 leaves, numbered 1549270 through 1556837 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrrlrllrllrrrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1bbc3c0ef0f078e399b1be0f873880fc707c6366f8e0f31ad69cd80f473cdc3c0039b1cde07586af1b26ae426af1a9b90bca91bd0f0f86e26cba47c70d6ae6c0d6b9b073639c3a80ec75cd075cd0d9e1c1bb8dc0ee3c1e38d9a6f0f1b201d2ae6c7361d46adc9a89ab69a2e40e75b075b0e78741be3c0f8c6b669e3601d2ae6c6e1d46ad9a26ad9a2e41b3c38ecd13b3458e66cd37873506e39a3d1bc0ecb4d41e398e6e0eb4d0d9a734d6843ca80
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.r.l pass_llllrrrrrrllrrrlrllrllrrrllrll pass_llllrrrrrrllrrrlrllrllrrrllrlr

theorem pass_llllrrrrrrllrrrlrllrllrrrllrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1f18d6ae6836b9a1cd39c383a79b1cf601e6c6f40dc786e4d4ec7a1e8dc403a957363c6c3ca8d5b93944d5b93945c839a7361c7726a2769a2c6f43c372729dc3670d746d883b1b1cec46ed0ece1ce381d966a0e9c73c46ecf03ce1cceb01db169a878ace71d61ab9a26b9b0ba9087950
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrrllrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x737c7037a0ee68734dc26cf0ba91e71b83c786cb66c0f1c6ad9b906cd8f8730f2a03b8f078e356cd81ccd5b360e69cd8750798d6cda39b03e3639bb01cde0de836729ce4d9601d4ab66c6ce68746d689aad9ca2e40
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrrllrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.r.r.l.l.l pass_llllrrrrrrllrrrlrllrllrrrllrrllll pass_llllrrrrrrllrrrlrllrllrrrllrrlllr

theorem pass_llllrrrrrrllrrrlrllrllrrrllrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x7c39a3d1bd03b2d343659a7cd0e5b84d785d484d5e371365c85ea548
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrrllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.r.r.l.l pass_llllrrrrrrllrrrlrllrllrrrllrrlll pass_llllrrrrrrllrrrlrllrllrrrllrrllr

theorem pass_llllrrrrrrllrrrlrllrllrrrllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x74f37a0e6f8e00f37837a06f43c3c6e26cb4798d6b9a0f9a1cd37080dde8781f1e0e66f363703b8f078e356cdc80df1c1f1c366ee0ec6ba0f474f36370000
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.r.r.l pass_llllrrrrrrllrrrlrllrllrrrllrrll pass_llllrrrrrrllrrrlrllrllrrrllrrlr

theorem pass_llllrrrrrrllrrrlrllrllrrrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x78e3e38733669bc3c6a06b669f0e60e6c73781d66074fb0e9f3039bb8f003cde0e6f8e01be60dc3d1af09b8ba91f1e0e66ad9b40d9ab9b073639b0ea800
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.r.r pass_llllrrrrrrllrrrlrllrllrrrllrrl pass_llllrrrrrrllrrrlrllrllrrrllrrr

theorem pass_llllrrrrrrllrrrlrllrllrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.r pass_llllrrrrrrllrrrlrllrllrrrllrl pass_llllrrrrrrllrrrlrllrllrrrllrr

theorem pass_llllrrrrrrllrrrlrllrllrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l pass_llllrrrrrrllrrrlrllrllrrrlll pass_llllrrrrrrllrrrlrllrllrrrllr

theorem pass_llllrrrrrrllrrrlrllrllrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x7b0ec6f9c1e635ec3a7cc0e6ee3c007a39e6f306f000f61d8de39f1e03c7378f000
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l pass_llllrrrrrrllrrrlrllrllrrrll pass_llllrrrrrrllrrrlrllrllrrrlr

theorem pass_llllrrrrrrllrrrlrllrllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x7fe381f407f30783c71e635cd39b03cd39b073637c0eb40e79be073e601e6f81bd0371e1f0d9365d23cc75cd81d730e71e1d4001f8f80f8f81e3c3778781f18d9bce3c0f8c6b65c83d1bcce0073e3c0de3781e3c37878e6ce6c073e3c0f3c1bc366c6e360000
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r pass_llllrrrrrrllrrrlrllrllrrrl pass_llllrrrrrrllrrrlrllrllrrrr

theorem pass_llllrrrrrrllrrrlrllrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r pass_llllrrrrrrllrrrlrllrllrrl pass_llllrrrrrrllrrrlrllrllrrr

theorem pass_llllrrrrrrllrrrlrllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r pass_llllrrrrrrllrrrlrllrllrl pass_llllrrrrrrllrrrlrllrllrr

theorem pass_llllrrrrrrllrrrlrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l pass_llllrrrrrrllrrrlrllrlll pass_llllrrrrrrllrrrlrllrllr

theorem pass_llllrrrrrrllrrrlrllrlrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1ab5334b556933554b55aa5a4
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x737780f87378e680de39b078f0d96d21cccd5a98739b1b8d0e6c78d86d2d690e5c99aa83cf06f0f1cd1bb0e681b8e69b239b1e3686cb641b7873703c7c1cdb0d9a3b1b1b340f1b86cb691b8da39c6a3541b8d8e71b0d5a8d696b498d68e731ac7358d46a9ad2d6931a83b1b31ad1b3698d46aa72d334b556930f61dc3672d07cc3a6cd078f0d96c8f1b46cd1ad2d435a968e669aac6b06e6e1cd0f86d8736358d439b1c9b2c6cb30d9a9acd1acd0d9a69a99b2cc5ab21b3354b5693355a90
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.l.l.l pass_llllrrrrrrllrrrlrllrlrlllll pass_llllrrrrrrllrrrlrllrlrllllr

theorem pass_llllrrrrrrllrrrlrllrlrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1de0e78e6da0ddc1d8e6a039e34dc687363c7343696b483f0fc078f0e7c781d3661cdac366b01e3c365b48dd1b4738d1aa83761ce61ced0e686ccd2d691cd68e5c98d68e71aa72d931a8d546b478da8d68ec6cc6a35537266ad4972ccd26350
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.l.l pass_llllrrrrrrllrrrlrllrlrllll pass_llllrrrrrrllrrrlrllrlrlllr

theorem pass_llllrrrrrrllrrrlrllrlrllrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x7c36e83b1b3561b3361d366359a0e761d63661e368d9b06b3358d68d9a6b03c6c6b47363586b2d51acd34d64c39b87361cd36351cd8d6364d961b2ccd60d69a6b499ab5316ab348e669b31acd1acd3586b4d3646cd358d668d961acb53346b2cd358d61ad2d50
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlrllrlllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.l.r.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1b8d8d9b0d9a6a359b1b26ac3666a69b30d9a6a69b31acd0d99b1ad1ad360d59a6b1b346cd3586b34d90d669ac6b361ab51acb530d669ac6b346cd31acd35346ab350
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlrllrlllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.l.r.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x78f83b1b9b1cd81b9b1cd0f1b61b34d41dc3734d0e6b1cb340de781f1e0d9cd8d906f8e0f31b36078f0d9b1b34366c6cd1b2c3669a9ab1ab34371c9ab1ab346b36037c70798e66ac1cec3a6cc1b639a3563659a35666b0d666b1b341b3669a8e69a6c359a6b0d9a6b1b34359b1ac6b3603e1bc1d8d9a3666b0e6b1b341cec3a6b0e71b34359b1ac6b341ce3668e69b0d9a6c6a3669ac6c9b2c0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlrllrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.l.r.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.l.r.l.l.l.r.l pass_llllrrrrrrllrrrlrllrlrllrlllrll pass_llllrrrrrrllrrrlrllrlrllrlllrlr

theorem pass_llllrrrrrrllrrrlrllrlrllrlllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.l.r.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1e39e6c73603e1d8dcd340dc6e39a399b078e639b0d66c6cd073639b0d96a3669a9ac1e3c3669a8e6c6c9ab0d9669ac0fc36c1e3c399b1b36078f0d9b1b30d9b1b346cb079b1cc3c71b2c399ac6acd0734d8d9a3658d9a6a68d599ac35669ac6cd0373639a1e3c3669a878d8d8d9661b58d9a3599ac1ab336358d669ac1b34d4d8d598d668d66c6b0d696c83761d8da1ba39b06cd358d668d669ac1b58d9a359b0d9b1ac3669b1b21ccd635a35a68d6698d669a9aa0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlrllrlllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.l.r.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x73b760e6f300dcdf1c0e6ec07c3e0ef06e6c721b399a8e69a6c1e6366c3669ac03b1b9bb0739c06e73878e60de87361d358d9a39a680
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlrllrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.l.r.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.l.r.l.l.l.r.r pass_llllrrrrrrllrrrlrllrlrllrlllrrl pass_llllrrrrrrllrrrlrllrlrllrlllrrr

theorem pass_llllrrrrrrllrrrlrllrlrllrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.l.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.l.r.l.l.l.r pass_llllrrrrrrllrrrlrllrlrllrlllrl pass_llllrrrrrrllrrrlrllrlrllrlllrr

theorem pass_llllrrrrrrllrrrlrllrlrllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.l.r.l.l.l pass_llllrrrrrrllrrrlrllrlrllrllll pass_llllrrrrrrllrrrlrllrlrllrlllr

theorem pass_llllrrrrrrllrrrlrllrlrllrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.l.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1d8e6b50e66c3b9878f0d5a86cce60d69a6b4d0e5c99ab531ad1b33668cd5a98d686ad43596b266cc39cd39a1ce39b0d5a86b933661b8d9a6a39b1c9ab0e5a99b306b4d35a686d34d9a3356a635a35666b1ad0d96c86b2d64cd90d56b48
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlrllrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.l.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1b3c7386ec39b039b878e70736635a399ad31ad039b1e361b2d64734d39a6c360f1f073b439b0ec6d686cd81bb83b1cd839f1e076371b039c66b531ad1b39a3356a635a06e368dc6d0d65ac8d9a6c6ccd346835a69ad3466ad49ad1ad34d69a3356a6350
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlrllrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.l.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.l.r.l.l.r.l pass_llllrrrrrrllrrrlrllrlrllrllrll pass_llllrrrrrrllrrrlrllrlrllrllrlr

theorem pass_llllrrrrrrllrrrlrllrlrllrllrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x7379c0e73b0372e478e3561b933661b58d668d99b03cf06e69a1cd6399a6876366c3669ac1b2d4cd98d68d66c6b03b1b31ccd1d366359a1acb5a46b336358d9a6b0d5a83c73878e706ccd63668d9a6c1d358d9a39a6b0d66c6cd0736358d66c365a8d669b26ac0d69a6cd3466b2d931ad1acd364e356635a0db1c9ab1ab346ccd86ccd8d9a1b34d359a1acd8d6359b0d96a1ad2d93356a61b34d8d9a3658d9a6a68d599ac1aad669a0d96c99b1ac6cb4cd8d61ab51ad2d6930
  decide +kernel
