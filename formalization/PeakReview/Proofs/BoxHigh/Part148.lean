module

public import PeakReview.Proofs.BoxHigh.Part147

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7582 leaves, numbered 1146754 through 1154335 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrlllrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.l.l.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1f8f03e387669a83e61d8e839b1cd1ab1b2d4c6accd61accd635a0ecd8d91e38d5878cd35661d8d98d99b06ad358d66c0eac73346ccd61cd636686b4d36686b34d635a6c356a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrlllrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.l.l.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x7e3ec03e3e07669ce3680fe1e07e1e0f336366c039a739b217656a275a68a78e6c3c6d0d5b343569ac6b36135a69b3466ac83b34f19b41e3c3a878f83acd0d9a733684799cd1ccd83e1e1ab4d9a0f1e1acd351b363668d581da95a83b34d9a1e3c3a86ccd5a91d9a6cd0f1e1ab0d99ab53075a686cd3668bb24d4d9a6c99ab31ad08
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrlllrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.l.l.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.l.l.r.l.l.l.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrlllrlllll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrlllrllllr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrlllrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.l.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x7fc6c78d81e69cd0ead41f3639a0f34e475600feb0ec70f1ce00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrlllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.l.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.l.l.r.l.l.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrlllrllll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrlllrlllr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrlllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x7f9a78d80fe363c6c01f34f87307b93507b4d0e69e36847d1ce1e3983cd4d68e69ac0ed34d9a1e368e6c356a01f2e47873479723b0e6c0fc781d8ec1f8f03b1d81cb92ea4d4e5c99ab531ad01fcd8e681f580f9b1cd83b34d43b2c734e4d0f34d1d1d3580f968ec39b0e9b1b341f8c3b1d0f61d3839699ac6b46b34d600
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrlllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.l.l.r.l.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrlllrlll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrlllrllr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrlllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x7fa0fb4e6c01d9b476d0cf1ada207b4e6867a8da73611e6c73c60ead683b394da6b41cdb23c734380f9e07c783ab6681f8f03f0f81d9b1ccda01b68ae539a73685d49cad359a8b01fcd8f1cc07f1b1cd803e69cd83d43ab66a1cd8e6d08f398e6c1d69b341d9b1b239b1cd1b00fc73878d83b4d6366c0ed36366873639b0d583cd8e687669a875639a69a07f0f03e3c1d9b1b340fc781f1c3ab039cd1cd86d46ad359a26b34d933647363934d598d99a00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrlllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x7fe69cd80ff0ec63d1ce001ff8e639b01f9b1c800
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrlllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.l.l.r.l.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrlllrlrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrlllrlrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.l.l.r.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrlllrll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrlllrlr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x7f81fc7e800fc3379a23e3c1d5b341d5e3374839b1ec3bc1e07500fc3379a23e3f40757a337481d5e8cda0e6c7bc0ec781e9501fcd03f363d736075cd0f5003cd157363de07783d40f4a8d5ea3784de17521357a8de1365d485ea5480
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.l.l.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrlllrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrlllrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.l.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrllll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrlllr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrllrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1f9e03f8f00e785d49d4a78f0d5b2399b1ccd84d96c9683cf07a87a8e7847c783ccd8e71b03b2d91e3c360755ac950ec71cd1d8e39a1d51b2d353666c6b08fe3c07e6078f0d96c8e66c6cd86c365b266c3c786cb1b34d4d1b2ccd81f1e0f336366c0ecb6478e6c360f8e1d961d58e5a60d65b266ac9ad1ab33635a07638e68ec71cd0d65ac8dc99b1ac6b3363586ad40eab5a68a8
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrllrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x7f43d1b88f9b1cd81d68e7180f8e68f1cd07c3e0d969a9b334d6037e6c736075a39c61f3639a0eb4738c07c73478e683e1f06ccd358d99a6b00dd274a75a39a7344d69685d5b2549d529d68e69cd18d699a3ad1cd39a31ad334355ac8d96c99a6b1b2d4cd8d613596b25b20
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrllrllll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrllrlllr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrllrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1ba4e94ed68734e6c273639f0c2d5b39442f2a4eadb89b28a94ecd3c66e41cf18f879c30ea1ee0f3c1ea0f98763a0e569acb350db2738b1d8d93666847ac67351d38e683d8763a1e8e706cad4d69b03d1d3878e61ad358d6687358d68e69ac356a06ada95ca1ad3726ca2e4dab4539b26ad1cd35a1c6ad5a26b34d9a2e427563993666a39ac6cd0ea3656a6b4d84d696b25d48e69ac6cd86ac6cd3531ab3350b956cb3510
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrllrllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x6fcd8e78c0fc3b463d61d381f983e836729b535680fd874e1e3981f1cc78d83e1e1cd358d9b003fcb0eb1c3d1ce03e398f1cc1f0f839b1ac6d3603f1b1cd81e6c7360f1e1b34d407f8780fe3c03ec1f073593568e69ac1d8e8e9ac3a71cd0d5acd074e39a399b4359a6c8d669ac6b361c1f0f0da6c6cd0e66c6cd86cb0d9b1b346ac6cb300
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrllrllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1fc3d1cf08f69cd079b1cd83c7e06d403f43d1cf08f9b1ed0eb9181e6c78e60f87c1ab6c9a807e780ff83e8039e17527529f83f380d5b93694366e4770cf1cc84f19b4763b0e6c85cab65a9a880
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrllrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r.l.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrllrllrlrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrllrllrlrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrllrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrllrllrll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrllrllrlr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrllrllrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1fc3e03e3c1e66c733603f8781f1e0f33636680f1d1e3a1d1b2d3536669ac272e4b478e8e70e5c8d9a6b1acd1b0e5c99a0f5a38e68ec71cd07e383b1c3d874e0d69726a6b34d6078e63c730d65ac8e69ac734d61c1e71b46cd83c731cd86b363643c6c7361b2d46cd8d9a360754ab65a96a6a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrllrllrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x7cee23e87c7841f703f3c0395a73c2e4dad1607dc0fcc0f499e6724e83bc1e1ea3711f1c3ab50eac733079507d9c87c6687b0ecc0fcc1f41e38e356a4d596a3666a6cd03ec1f07663a3a70763a39ac39c734359a9acd00fc7db401fae681f580f68cdb48f34d1e1d35901fd60f80fc3e07a71cd1ccd806cdc8ee19e39c438d5cad137167529e32d9365a1723e38761d8d987638e6b06ad5a1ccb9356359a6b09b334d68d69b0ea3569b240
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrllrllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r.r.l.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrllrllrrlll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrllrllrrllr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrllrllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1dc9ca7cc3c784f1e16ad9a20f878c7e3c0f8f0756cd01d5b34543e1e31f8f03e3c1d5b34075cc546e93a53ab6687363f078c27363c730b56d35108
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrllrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r.r.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrllrllrrll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrllrllrrlr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrllrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x6f0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrllrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrllrllrrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrllrllrrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrllrllrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrllrllrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrllrlll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrllrllr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x6d5b5cd135cd1439b91eb9a0eb9a1e3c2139b91eb9a0eb9a1e3c2172af1e16ad9b426ad9a2ea908
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrllrll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrllrlr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1ff81fc7c003ff87c03fc3e000
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.l.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrllrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrllrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrlll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrllr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x6cdd26d39a2c76a369cd84e6c73c61c6d68839db439e11eb683cd39b9078f0ea06e5683da736079b91cf473883c7dc06ad95a07cdb88f875b439e103eda0ed39b078f0e0f9a736079b1e3983f07c1ab66a01fc780fe3e00e785c9ab5a2c78f0e35a6cd1366c74cda16d5a201b52b94d9d29b69369cd85c85c9ab6b459ca2c1e3c38d5b344d9a78cdc85d48fc1f9e01cad371675286cd8ec678dc42770ced473c23e3c1dad07669b360f1e1c0da8d95ca73c2e4d5b351610e0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1ad5ae50e6c736c84e6e47d0eb9a1e3c2172ae785c9b5a288
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.r.l.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrlrlll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrlrllr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x7fc1f9e003ff1e03fd6d03f3639b0000
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.r.r.l.l.l.r.r.r.l.r.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrlrll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrrrlllrrrlrlr
