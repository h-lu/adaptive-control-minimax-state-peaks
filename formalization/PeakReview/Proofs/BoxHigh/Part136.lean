module

public import PeakReview.Proofs.BoxHigh.Part135

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7626 leaves, numbered 1054286 through 1061911 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrllrlrrrrrlrrllllrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x7370e6eda03569b8b394366cb1e37139e17218ec6e26f0e3691e69cd83c7870f1e1ab5a1b34d9b086d46ad35ad167288f1cf34e6c07c3c79b1cd8073c2da9359b3458f1e1b5a1ad36689b36366c38da9075b439e13c786d46ad688f3639b078f0da878f0d69b30d9b1b3470372b41e6c78e60f1e1acd9a0f8786d3636686cd8d9b0da83cd8e6878f0d9a6a1e38d58d96a6836a59ca6acb4d60d9a733616d49acd4b1b36364d8d59359a1c0
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlrrllllrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x6f8f80f8f81cdd879b0de1c1ced39b03cd8e6c1e3c35ad0037e1f807f07d80d9cf3639b03cd8e6c1e3c3669b340ec79b1cd079a68f1c6ac00
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlrrllllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.l.r.l.r.r pass_llllrrrrrrllrrllrlrrrrrlrrllllrlrrl pass_llllrrrrrrllrrllrlrrrrrlrrllllrlrrr

theorem pass_llllrrrrrrllrrllrlrrrrrlrrllllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.l.r.l.r pass_llllrrrrrrllrrllrlrrrrrlrrllllrlrl pass_llllrrrrrrllrrllrlrrrrrlrrllllrlrr

theorem pass_llllrrrrrrllrrllrlrrrrrlrrllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.l.r.l pass_llllrrrrrrllrrllrlrrrrrlrrllllrll pass_llllrrrrrrllrrllrlrrrrrlrrllllrlr

theorem pass_llllrrrrrrllrrllrlrrrrrlrrllllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1b66c73c6839b1cdc1b56836ec1cde701ab4d726da2c1b4d63b1a738da43836f0ee1c8ddc1e78371b501cddc0e6f3700e59ca6cb935cd160737c780e73b70e6e00d9c6b689cd39b0b91cf0d69b350e69cda18e7346e39a1b51ab4d66a20f3c1b386e356b4369cd847c6d839e1ab66a0f1e1b3539a6b41cda371cd0da81ab6a59a80e569ab6966a2cda960d69b351726d5a2c78e4e5c8ee1b26e38d6d10e3572b44db459ca734e6c2e4d5acd4585c870
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlrrllllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x7e3c0f8e1d69b340f9e07c7836cda3678d900da7345c9b5a2c738e6c38d5ad1366a6e4d961720ed46d39a273639c38da91b669b360e6c7361c39b1cde06ae5686cd4dc9b2c21b50
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlrrllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.l.r.r pass_llllrrrrrrllrrllrlrrrrrlrrllllrrl pass_llllrrrrrrllrrllrlrrrrrlrrllllrrr

theorem pass_llllrrrrrrllrrllrlrrrrrlrrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.l.r pass_llllrrrrrrllrrllrlrrrrrlrrllllrl pass_llllrrrrrrllrrllrlrrrrrlrrllllrr

theorem pass_llllrrrrrrllrrllrlrrrrrlrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.l pass_llllrrrrrrllrrllrlrrrrrlrrlllll pass_llllrrrrrrllrrllrlrrrrrlrrllllr

theorem pass_llllrrrrrrllrrllrlrrrrrlrrlllrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1b568b394d966a6b4d85c9ab52c2
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlrrlllrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x6ae568
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlrrlllrlllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.r.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1f1cc7360f1e1b4d8d9a0f1e1b34d46cd8d98d583cd391e363561b34d35660d669b271ac9ab46ccd35a0e66c6cd86ac6cd3531ab3351b2cd358d9a1ab5683669a9a6cc6b346b34d61acd3661b34d6359a360
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlrrlllrlllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.r.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1e6c7360f1e1ab5a0f1e1b394db26cb41b3723674d4383ce70f1ce078f8369ab1cd3581f0f839a6b46d360e71cd1ccd86ad3660395a72b4d66a2d36a583669b361726ae568b1b39a8e71cd0da8d69acd135a6b1acd1c6d4870de1d3646e39a1ab59a1b2cd4d9a6b09acd358d66c36a35a6a4738d8d9b0d9a6a359b1b26c3666a69ac1ad5a1b52b53565a6b08
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlrrlllrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.r.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.r.l.l.l.r.r pass_llllrrrrrrllrrllrlrrrrrlrrlllrlllrrl pass_llllrrrrrrllrrllrlrrrrrlrrlllrlllrrr

theorem pass_llllrrrrrrllrrllrlrrrrrlrrlllrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.r.l.l.l.r pass_llllrrrrrrllrrllrlrrrrrlrrlllrlllrl pass_llllrrrrrrllrrllrlrrrrrlrrlllrlllrr

theorem pass_llllrrrrrrllrrllrlrrrrrlrrlllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.r.l.l.l pass_llllrrrrrrllrrllrlrrrrrlrrlllrllll pass_llllrrrrrrllrrllrlrrrrrlrrlllrlllr

theorem pass_llllrrrrrrllrrllrlrrrrrlrrlllrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x6e4dc58f1b89cf0b90e36a4e569ab5a2cda945c8ed39a1e3c31e3c36a35a6cd11e6c73983c7c1b5a0f8786b536686cd8d9b0e06ae5686d4ad4d69b361726d4b09b36399b438da93569b345c8d9b1b346ac6cb526accd438d5ab4438
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlrrlllrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1b52ce536a59ca6cd366c2e4d5ad161726ae568b0
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlrrlllrllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.r.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x739da7341e6c7360f1e1b50763cd8e7303e398f1b07c3c366a6cd803c73cd8e6c07c3b1f1cc73601e3c336a4d69b345c8f1f06b5a1ad366c273368e66c38d5ad103c78f8e70f1b01ec3b879b1cd01f0f835a6d358366c7339a1c399cd1ccd86d46ad359a23c786cd8d9a1ccd8d9a3561b36364d8d5981e731e3983e1f06b4d9a83e1e1b4d6366c1cce68e66c36a0f8d8e6c1e3c366c6c878f0d99a8d9a6a6836b459ca6cd352e4d580
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlrrlllrllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.r.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x6d9e3711cf0eb6873c20e6f0739d6d01cad371672839bb4e6c078e79b1e398073c2e4d5ad163c786d46ad9a26cd8e66d0cda9076d0e784e7871ad688f34e6c1e3c36a1e3e0d66cd43669b368436b40
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlrrlllrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.r.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.r.l.l.r.r.r pass_llllrrrrrrllrrllrlrrrrrlrrlllrllrrrl pass_llllrrrrrrllrrllrlrrrrrlrrlllrllrrrr

theorem pass_llllrrrrrrllrrllrlrrrrrlrrlllrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.r.l.l.r.r pass_llllrrrrrrllrrllrlrrrrrlrrlllrllrrl pass_llllrrrrrrllrrllrlrrrrrlrrlllrllrrr

theorem pass_llllrrrrrrllrrllrlrrrrrlrrlllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.r.l.l.r pass_llllrrrrrrllrrllrlrrrrrlrrlllrllrl pass_llllrrrrrrllrrllrlrrrrrlrrlllrllrr

theorem pass_llllrrrrrrllrrllrlrrrrrlrrlllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.r.l.l pass_llllrrrrrrllrrllrlrrrrrlrrlllrlll pass_llllrrrrrrllrrllrlrrrrrlrrlllrllr

theorem pass_llllrrrrrrllrrllrlrrrrrlrrlllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1dad0da736139b1cd871b5a23b34d9b073639b0e1cd8e6ec0d5b2ce50d9ca7364d968436a395a6ad68b36a5136729b93561726ae568b1d8e4d99b48f36c1b8e1cf0dad0da73610da8d66d2ce51369cd169b52c7363678e438dcad1359ca6cb4d585c871b521c6d688
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlrrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.r.l pass_llllrrrrrrllrrllrlrrrrrlrrlllrll pass_llllrrrrrrllrrllrlrrrrrlrrlllrlr

theorem pass_llllrrrrrrllrrllrlrrrrrlrrlllrrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.r.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1f0ec79b1cd03dc1e63ac0f1e1b3636473363668d586cd364d8d59878d35635663666c0f3639b078f0d9a6a1e3c3658d9a6a6879a68e69b0d9a6b06cd353364d5a359a6b03cd3478cd58734d3661b4d66359a1acd8d635a6c1ab34d63668d9a6b0d669b20
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlrrlllrrllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.r.r.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1e6e1cdc0f1e1ce4d5a39a6b03c78736358da6c1b8e68d9b0d669b20f8d8e6c1e3c366c6cd078f0d9a6a366c6c9b03966a6b4d85c9ab52c6b34d4d3564d668371cd1b8e686ad5a1acd4d66c26b4d8d9a38d5a46cd8d9a3563669a9a35666b06d5a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlrrlllrrllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.r.r.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x739e6c73700f1cf363c6c03c786ad686d366c26cda367350e356ad11e3e0d9aa734d60d9b46e3686d4371cd1ccd86ad3646b363668c0ee39b073c36b41e3c35a9b4d60d9b1b39a1c1e6c7360f1e1b35369ac0f1e1cd358d9b06e368d9b0d5a81cad356b3459b2c0
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlrrlllrrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.r.r.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.r.r.l.l.l.l.r pass_llllrrrrrrllrrllrlrrrrrlrrlllrrllllrl pass_llllrrrrrrllrrllrlrrrrrlrrlllrrllllrr

theorem pass_llllrrrrrrllrrllrlrrrrrlrrlllrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.r.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.r.r.l.l.l.l pass_llllrrrrrrllrrllrlrrrrrlrrlllrrlllll pass_llllrrrrrrllrrllrlrrrrrlrrlllrrllllr

theorem pass_llllrrrrrrllrrllrlrrrrrlrrlllrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1bf0f80fc3ec06ce79b8736079b87360f1e1cd358d9b01e3cd8e6c0f3639a1e3c365a00dfb07e601fb06f6039e1d8f34d0eb1b343b1b46cd600
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlrrlllrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.r.r.l.l.l pass_llllrrrrrrllrrllrlrrrrrlrrlllrrllll pass_llllrrrrrrllrrllrlrrrrrlrrlllrrlllr

theorem pass_llllrrrrrrllrrllrlrrrrrlrrlllrrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.r.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x7ec1f980d9e3e3639b03cd8e6878f0d9a6a0ee1e69a1d639a680dc770f36390f2d1cd343cc761b4d607b0ee1e583d8763683c71ab1b2d346accd61accd636680
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlrrlllrrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.r.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x7e1f039ced8e6c0f3639b81e3c36729b9356039e6e1e39c079ce1e3983c78734d6366c00e73cdd0e7380f370f1cc1e3e0e6b1ad1cd3603c7c731cd81e6c7360f1e1b34d4078e79b873980f8763cd8e680f1e1e364d5a39a6b41b8e6a371cd0d5ab41b8e68e66c359a6cd0d9a6b1acd1b07c3c369b1b34399b1b361b2d4366c6cd1ab1b2cd00
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlrrlllrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.r.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.r.r.l.l.r.l pass_llllrrrrrrllrrllrlrrrrrlrrlllrrllrll pass_llllrrrrrrllrrllrlrrrrrlrrlllrrllrlr

theorem pass_llllrrrrrrllrrllrlrrrrrlrrlllrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x78f0
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlrrlllrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.r.r.l.l.r pass_llllrrrrrrllrrllrlrrrrrlrrlllrrllrl pass_llllrrrrrrllrrllrlrrrrrlrrlllrrllrr

theorem pass_llllrrrrrrllrrllrlrrrrrlrrlllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.r.r.l.l pass_llllrrrrrrllrrllrlrrrrrlrrlllrrlll pass_llllrrrrrrllrrllrlrrrrrlrrlllrrllr

theorem pass_llllrrrrrrllrrllrlrrrrrlrrlllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1dbe3e01cdfc1f6003c787c7c0db3c6c8de1d6d0e7840dbb60ece6c1cf0e0e79a736079b1cd83c786ad9a807379b603c73cd8e6c0371726da2c78f0e356b44d9a6cd85c80fc3f01ce75cd079b1cd83c786d41e3cd8e7303ce639b07c3c35a6cd006ce79b1e3981f1cc78d83e1e1b4d636681d8f3639b03cd8e6878e36580f1e3ce639b01ec3b1e6c72078f835a6cd0d9b1ccd86399b46cd86d46ad3648f1e1b34d46cd8d9a3586cd3534d9800
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlrrlllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.r.r.l pass_llllrrrrrrllrrllrlrrrrrlrrlllrrll pass_llllrrrrrrllrrllrlrrrrrlrrlllrrlr
