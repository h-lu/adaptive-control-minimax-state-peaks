module

public import PeakReview.Proofs.BoxSmall.Part071

/-! Appendix B, small tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7706 leaves, numbered 557533 through 565238 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.SmallProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrllrllrlrlllll : small.l.l.r.l.l.r.l.l.r.l.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x6d66b4d438db18db467239cb4e5a399c9ad071b566b4d4386d59ad350e36d18359b3346e51b6873361d3363586b363663ac75839c5e235b0d66b3346e586e8357266c753360369aae5a6a0e5a72d1b68ce4e5c86b334e99b1ac6b306e0
  decide +kernel

theorem pass_llrllrllrlrllllrl : small.l.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x768ce4f17236ad4d69ad071db0c6d6ad433c60da9c6e1b387338d61b334d99b1acc3967638e90dad5836b1d1b0d6b346e586e1cce036b56a0
  decide +kernel

theorem pass_llrllrllrlrllllrr : small.l.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x6d69ad1e4d720e36ad3969ac1c36b4d4d69ad071b5ab0c39e4f30ec7981c6e5a72d1cce4e6720e1b35c9cb91e635cc0e36b4d4e5a72d0703b1cd8758eb078f0f81b3a747a072d359c6cc39674e390e6ab56a0738e6366b1b383678e70366ce9835cb46d1b60763ac3d833663671ac6ce361b38e670d9c6ce0763b0e9c369ad86d8ec06b635a6a6b4d680eb1acd61d63b307a3d0fa06ce9d1e81accd98d9c6b1b3360e9c72763b0e9c0e6acd69a80355ab51cb4e5a366726cce40
  decide +kernel

theorem pass_llrllrllrlrllllr : small.l.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r pass_llrllrllrlrllllrl pass_llrllrllrlrllllrr

theorem pass_llrllrllrlrllll : small.l.l.r.l.l.r.l.l.r.l.r.l.l.l.l.ok :=
  Task.join small.l.l.r.l.l.r.l.l.r.l.r.l.l.l.l pass_llrllrllrlrlllll pass_llrllrllrlrllllr

theorem pass_llrllrllrlrlllr : small.l.l.r.l.l.r.l.l.r.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x6d6b438f18f19c8dacd35a6b071d6b0c6d66ad0e3c60f2c5cc6b472d2738e4e71ce0de30d9ae9836a71b835cb4746da1b360366ace5a6a0e59a9cb4e5a1ad9c71ac86e0e5a72c6da33939721cae66c6b1ace06da1acd668f28e0
  decide +kernel

theorem pass_llrllrllrlrlll : small.l.l.r.l.l.r.l.l.r.l.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.r.l.l.r.l.r.l.l.l pass_llrllrllrlrllll pass_llrllrllrlrlllr

theorem pass_llrllrllrlrllr : small.l.l.r.l.l.r.l.l.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1d8b93b17236cd69ad0676c26d6ad433b10
  decide +kernel

theorem pass_llrllrllrlrll : small.l.l.r.l.l.r.l.l.r.l.r.l.l.ok :=
  Task.join small.l.l.r.l.l.r.l.l.r.l.r.l.l pass_llrllrllrlrlll pass_llrllrllrlrllr

theorem pass_llrllrllrlrlrl : small.l.l.r.l.l.r.l.l.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1ccec71e386dc3b0ec781cb3a6748366b972360e672cec71c8da1b36983671cdc6f1ce03736b036d372e41b70366e39c39b1cd83c787a3d806cd9cce478e393b1e1d8f006ce5c9b38d9c1ce39c3d874ec0366e5a3967638e7003b1d1d8e86d98eba5d230d6cc7a601b633b1c763873a6b9720db8373a1b6074b3cc7474e806ccdce8761d8e1b396738e7072e4e9e1ce035d372c0ee537286d81d333b1d1d3a03699cb4db1d87638374b00
  decide +kernel

theorem pass_llrllrllrlrlrr : small.l.l.r.l.l.r.l.l.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x6cd9cb39c720e76836735cb906cdc0e6c6cdc6e1b8f073b0e7839d873c01bb0dcb9365b8c06cd8d9b8e3c70d9d86e1cf0dc039c7359b8e39c00
  decide +kernel

theorem pass_llrllrllrlrlr : small.l.l.r.l.l.r.l.l.r.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.r.l.l.r.l.r.l.r pass_llrllrllrlrlrl pass_llrllrllrlrlrr

theorem pass_llrllrllrlrl : small.l.l.r.l.l.r.l.l.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.r.l.l.r.l.r.l pass_llrllrllrlrll pass_llrllrllrlrlr

theorem pass_llrllrllrlrrlll : small.l.l.r.l.l.r.l.l.r.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x6cece1de8f41c1d63b381d8fc2cd83d681d3a3a743a791eb00d69b38dd35a3a741c369c6d59ad30e0f3a744e1dd29c0f8dc3b1e0d368757266c1d68eb40d69a9d3a1e4e8e9d00
  decide +kernel

theorem pass_llrllrllrlrrllr : small.l.l.r.l.l.r.l.l.r.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x6cd8d9c6d69ac74da0e1b9c7838dad366870774e89c359ba6c74e8381b378f066cc356c6d8b660fc2cd86cf1e1f06c6d806b4d4e9a8d7272e47935c80ece1b373c1c1ece075a3672d8274d68f43a6b911b669cd838db518dad61c730de271b5a6cd0e1b9a73838db460d99b1cb472d361acda39678d1b1b60d999b1b4cd80daa72d353969a80
  decide +kernel

theorem pass_llrllrllrlrrll : small.l.l.r.l.l.r.l.l.r.l.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.r.l.l.r.l.r.r.l.l pass_llrllrllrlrrlll pass_llrllrllrlrrllr

theorem pass_llrllrllrlrrlr : small.l.l.r.l.l.r.l.l.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1b4e36cda86374d68f41c766ad430d9c6d69ad1d35a0e1bd138e6b4d68d726b41c0
  decide +kernel

theorem pass_llrllrllrlrrl : small.l.l.r.l.l.r.l.l.r.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.r.l.l.r.l.r.r.l pass_llrllrllrlrrll pass_llrllrllrlrrlr

theorem pass_llrllrllrlrrr : small.l.l.r.l.l.r.l.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x767c23738e71e387370f1e00f2cf873c1e3e01b35b478e398f1e1e3803b1ae71cdc3c6e0ee1cdb801df07c2366d39723c7878f0763b60ec76c003b1bb1b61d8ec1db0e9b6073a3a743d1ce807d873b07d81e8e742359d8ec3b1c3b1e70763b03a5c9d3a3a4073ec3d9b03d1fc2c0f1ec1f403a7b1d9b0758f381f8f0f1e0f1e10f5e2681e8f43d1e800
  decide +kernel

theorem pass_llrllrllrlrr : small.l.l.r.l.l.r.l.l.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.r.l.l.r.l.r.r pass_llrllrllrlrrl pass_llrllrllrlrrr

theorem pass_llrllrllrlr : small.l.l.r.l.l.r.l.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.r.l.l.r.l.r pass_llrllrllrlrl pass_llrllrllrlrr

theorem pass_llrllrllrl : small.l.l.r.l.l.r.l.l.r.l.ok :=
  Task.join small.l.l.r.l.l.r.l.l.r.l pass_llrllrllrll pass_llrllrllrlr

theorem pass_llrllrllrrl : small.l.l.r.l.l.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1cdd0e70e6c6c36ce59e38c1cdb41d8db0359a675d8e26367523a6b40f1726a75ab0cf139686b656e38d98d6687946cea8754b474b483669ad1cd8e70d9b06b535a3669b346b506b9726c3aa0
  decide +kernel

theorem pass_llrllrllrrrl : small.l.l.r.l.l.r.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1b8e371c36d86e1cdc39c0dad1adcb918d7236749b340e5a6a78b939721cad7334d4751baa1d2c754b340
  decide +kernel

theorem pass_llrllrllrrrr : small.l.l.r.l.l.r.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1e6e4f1ce036da0ee572e41b703b3c73878f01ce72ce71c81d9ce3c70e7878f00e735cb900f2746e4d1f47a1f6070d9d2e93b1d8763a0e0dd3a3a4e761d8ec0f06cd7638e4700f3871d89d6ac33c46e7a0e3b618ead4d69a871d8c1bb1cd833a5d35a1c3cb174c3cb16d531c3ac75c1ece06f6074e8f43d1e81b38d8d66c371c6ec386e38dc70395ad368d69c0d56ac6cad69ad01acd70d66c366e386ce371c0dda369c0d5a9ad351aae9ad03656e38d8d66879473aa00
  decide +kernel

theorem pass_llrllrllrrr : small.l.l.r.l.l.r.l.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.r.l.l.r.r.r pass_llrllrllrrrl pass_llrllrllrrrr

theorem pass_llrllrllrr : small.l.l.r.l.l.r.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.r.l.l.r.r pass_llrllrllrrl pass_llrllrllrrr

theorem pass_llrllrllr : small.l.l.r.l.l.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.r.l.l.r pass_llrllrllrl pass_llrllrllrr

theorem pass_llrllrll : small.l.l.r.l.l.r.l.l.ok :=
  Task.join small.l.l.r.l.l.r.l.l pass_llrllrlll pass_llrllrllr

theorem pass_llrllrlrll : small.l.l.r.l.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1b4d770f3a08f1ce1b872739b0d9b9360ec760d9e71ce06ae6d86c6d39d1ce806cf339c0d999b98f30d8de46c73ac37401b8de71ce1e3c0371b3ce370f1e000de3c26bce1e9c11cec39b5a0f1e0e5d3a1c366d9361ada9c1d8ec1b4ece60d7386c69e98e8d36a5b340dac71ab4ce439c6cecd390738d9c00
  decide +kernel

theorem pass_llrllrlrlrlll : small.l.l.r.l.l.r.l.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1cf236366b1cb5706d8dcc0d74cc367386b938e66c6cdd1ce01b39c396ce81ad35e2365cc9adb10db46b99c1b3cc35b8cda01ba3a7435a9a9adb4635a03a7469cb5c635a8f31d06c6b663366c6c6ba0d9635ad386b0d695a96b4cd68d0d690dce26c6d8ec39c366da1b36d06e3c0d99e4e8e606d4ce9c6c6cd4d3a61ad680db61726d8ba46b56a4aea51ce39c3c783c3669c3a74753a1ce8e741c6b6c535399b8c6b50e835b1a78c6d1c9b2d9320
  decide +kernel

theorem pass_llrllrlrlrllr : small.l.l.r.l.l.r.l.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x6b7386e1b9360d6e3b1d0d73839839c6736c35ba0e70e7478eb06e39c06aed1d1d63a1ce8f1d074ac0dae46b719b06cd6e235e34d8d80e9d1dc4e874e8ecc740
  decide +kernel

theorem pass_llrllrlrlrll : small.l.l.r.l.l.r.l.r.l.r.l.l.ok :=
  Task.join small.l.l.r.l.l.r.l.r.l.r.l.l pass_llrllrlrlrlll pass_llrllrlrlrllr

theorem pass_llrllrlrlrlr : small.l.l.r.l.l.r.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1b3672de18399ad365e3c303b1d83a9d91ad94f3621cea3c796035ad931ada61d8e86ab73a14d5b4a399ada31b35b180
  decide +kernel

theorem pass_llrllrlrlrl : small.l.l.r.l.l.r.l.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.r.l.r.l.r.l pass_llrllrlrlrll pass_llrllrlrlrlr

theorem pass_llrllrlrlrr : small.l.l.r.l.l.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x79b83e0dd3a1b9d036b986ec1ad8d5b8b90d9b1ccd7180e71db0ecc1ce3b1d607386cdc70de3c1c6e3c373878e780e7a36b900d9b4d86f1363c78739e0e781b3a791ce00f2791e2d9396d88738b670d96dc3b1b37038397386f071d3a36386e9362d6b1abc5a1ccd78399b3c07800
  decide +kernel

theorem pass_llrllrlrlr : small.l.l.r.l.l.r.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.r.l.r.l.r pass_llrllrlrlrl pass_llrllrlrlrr

theorem pass_llrllrlrl : small.l.l.r.l.l.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.r.l.r.l pass_llrllrlrll pass_llrllrlrlr

theorem pass_llrllrlrrl : small.l.l.r.l.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1b3668fc1f0736d837a06e7839bb03c739b073c03669e3361b3743673683b8737039b586cd9ad06da36b40f1b361cd9c1d36c3b1ad81d366c39b3439b61cda00
  decide +kernel
