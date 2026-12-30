module

public import PeakReview.Proofs.BoxHigh.Part108

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7918 leaves, numbered 844007 through 851924 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrrrrrlllrllrlllllrllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x798d9b0d6d3986cd8e0dd9c1e6399ac0da59cb1b4d8d8e4d671c83659cb1b338e4d99a1ad6839c71b46cc6b36351b63668d66c1acd3566b06b34d66b0da0dd1ba1cf06b6366359a3a6c6cd06b6366359a39b1b34359a6b36073639a366c3669b1acd83666c6cd86b4d980d6b471c9b4b1acd3666b0da8da935a6cd1b1b20
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllrlllllrllllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1d9e0d9c6d0f19ad366c1ad39a360f31ada73606e6c70e71c6ad40da966cb1ad39b0d8d9359a9c720da59b2c6d398d8d935a71c86b5a0e6c7386ad686b58e1b3353636473356359b0d9a6b072cd8d99a6b072cd3659ac36a0de61d35b078dc1b33568d59c366c6b0db1b31acd81ccd58d670d9a6a3a6b1b360e59ac6cd3581d8d6366c39b1cc3669ac6ccd83669ac6b361ad36680
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllrlllllrllllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1ae6f3073c0e6e86e1e70e66d0e66b4e686d39a383a6b69b079c63666b00dc674d7363703b8c733568374736c073738e0f31cb560dd1ba0e6c71ad46b5386acd8d91ad8d9a3669b00f31ade4736c1cdc06e787839e1c74d6366c371b00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllrlllllrllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.l.l.l.r.r pass_llllrrrrrrllrlrrrrrlllrllrlllllrllllrrl pass_llllrrrrrrllrlrrrrrlllrllrlllllrllllrrr

theorem pass_llllrrrrrrllrlrrrrrlllrllrlllllrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.l.l.l.r pass_llllrrrrrrllrlrrrrrlllrllrlllllrllllrl pass_llllrrrrrrllrlrrrrrlllrllrlllllrllllrr

theorem pass_llllrrrrrrllrlrrrrrlllrllrlllllrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.l.l.l pass_llllrrrrrrllrlrrrrrlllrllrlllllrlllll pass_llllrrrrrrllrlrrrrrlllrllrlllllrllllr

theorem pass_llllrrrrrrllrlrrrrrlllrllrlllllrlllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1b5a2d394d669b2cd61b46d26b4d668e3643a8
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllrlllllrlllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1aae59a6d2cd961d1d2759a2d0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllrlllllrlllrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.l.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x7718f19b36366c0d6cd8e70736370d9a6cd039b9c70798d6ac0d9b1b361ad686b5a386b34d9a368da47363c3669b30d9a6a6c3569b1b340d9b1cd86d686d68c6cd366368d91ce33666a365a6c359b1b306b34d966ac0dc66cd351b3353586acd8d986d8d9a3666c1ab38e4d68d99b1b341b38d359a359b1b34356b340
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllrlllllrlllrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.l.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1e38d734359cd870e69cd87475a235cd8e70736370d66b41cf0f0d9a9b39a0d9b1b361b5a0356ad9a38e4eb160e59a9acd68e3936b19a1d43b345a6a6cda39b0d5b3435a6cd874356c9c7487546e59a88
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllrlllllrlllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.l.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.l.l.r.l.r.r pass_llllrrrrrrllrlrrrrrlllrllrlllllrlllrlrrl pass_llllrrrrrrllrlrrrrrlllrllrlllllrlllrlrrr

theorem pass_llllrrrrrrllrlrrrrrlllrllrlllllrlllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.l.l.r.l.r pass_llllrrrrrrllrlrrrrrlllrllrlllllrlllrlrl pass_llllrrrrrrllrlrrrrrlllrllrlllllrlllrlrr

theorem pass_llllrrrrrrllrlrrrrrlllrllrlllllrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.l.l.r.l pass_llllrrrrrrllrlrrrrrlllrllrlllllrlllrll pass_llllrrrrrrllrlrrrrrlllrllrlllllrlllrlr

theorem pass_llllrrrrrrllrlrrrrrlllrllrlllllrlllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x6b4d9672c368d935a6b3471c8d9c726d8cd1dc3718e71b1b21ad359a1ad359a386cb396366d1c726d4cd0d6b435ad1c0d5cb3960
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllrlllllrlllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x6b34d9672c3a3a4eb345a3671c726da3346b5b435b1c39a6e1b46d21ad396686b4d668d86d2ce58d69b346c6c9ad68e390d6b435ad1c0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllrlllllrlllrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.l.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x78e379c1e6399b681e8e76780379874d6d81cde701cce3936d19a36d86d8c6cf0da3640f46ee3c073741ae69cd8369b86d0e71b86b4d9a1ad3668e0ee3c1e38d69b341ccd9b1cd8366c7361ad680769b836786c371e1acd9a1acd68e0f8c7335a7341ae6c73839b1ce1b580d9672c6b4e68e3935ad1c680
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllrlllllrlllrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.l.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x73798370ee1b8c733636474d6c3b386ce380ec6c9ad8d91bb0ece1b8e06cd3659cb03a6b66c1d9e0dc71b581bcc3cc6cda73601b3638e4ea58f1c6d686d8c6b4e6c363641ad8e3936b198e66d86d8c6d39c36364356b340
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllrlllllrlllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.l.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.l.l.r.r.r.r pass_llllrrrrrrllrlrrrrrlllrllrlllllrlllrrrrl pass_llllrrrrrrllrlrrrrrlllrllrlllllrlllrrrrr

theorem pass_llllrrrrrrllrlrrrrrlllrllrlllllrlllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.l.l.r.r.r pass_llllrrrrrrllrlrrrrrlllrllrlllllrlllrrrl pass_llllrrrrrrllrlrrrrrlllrllrlllllrlllrrrr

theorem pass_llllrrrrrrllrlrrrrrlllrllrlllllrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.l.l.r.r pass_llllrrrrrrllrlrrrrrlllrllrlllllrlllrrl pass_llllrrrrrrllrlrrrrrlllrllrlllllrlllrrr

theorem pass_llllrrrrrrllrlrrrrrlllrllrlllllrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.l.l.r pass_llllrrrrrrllrlrrrrrlllrllrlllllrlllrl pass_llllrrrrrrllrlrrrrrlllrllrlllllrlllrr

theorem pass_llllrrrrrrllrlrrrrrlllrllrlllllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.l.l pass_llllrrrrrrllrlrrrrrlllrllrlllllrllll pass_llllrrrrrrllrlrrrrrlllrllrlllllrlllr

theorem pass_llllrrrrrrllrlrrrrrlllrllrlllllrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x6bc6f8c1cf039ba1b879e878371c74d6c3b361b38e0de61d35b00e66ecc3a6b60f1ba06f30e9b60e6e0e66c6cc6cd351b4d6366c03a6bc6e1b81dc63c6736398d9b003719d35e3743703b8c78ce6c7346cd80dd1cdce3807373c383cc6b71b1cd80f46f3039b87876358d9b0e6c7341d358d9b0e71b0d9a6b1acd81b8e639b0d99b1b360d66c6cd1b34d41ad9b1ce0e6c6e1b363660dc66ccd46cb4d600
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllrlllllrllrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1ada730da6c6c39c6e1ad686b5a383b8f078e35ad078cd9b1cd83669cd86d40d9672c6ad68e3936b19a0e59cb1ada38e4da586d683669b361b51b49ad3668e364736370d69b30d69a9b0d5a6c6cc1aad9672c1ad3659ac3a0e9ae6c7381e71c3666ad06f30e6d81cd8e70dac36b18d66a6c6c8e66ac6acd86cd3581cd3636a3693566c6c8d6b1b346cd360d669b2cd606b58d9b0d9a6b0e9ac6cd836669b346cd8d60d669b346cd3586b4d6680
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllrlllllrllrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1ccf46ee3c0737980e6f8e073741b66c366c70dc786d686d68c3e387336d06b9a7360e69ce1b4039ba1e1dc70f19b34d9b035b3639c1cd8e70d69b340e9b9c70798e66ac07c6399ad39b035cd8dc1cd8e359a839d9874d6c0d69cd86d1b26b4d98d8e4738e359a8d5a6c359b1b300ee31e33a6e69c1e6399ac1ba39d01add1bb073c0f1ba1ce1ad8d9a359b0e6c6cd00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllrlllllrllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.l.r.r.l.l pass_llllrrrrrrllrlrrrrrlllrllrlllllrllrrlll pass_llllrrrrrrllrlrrrrrlllrllrlllllrllrrllr

theorem pass_llllrrrrrrllrlrrrrrlllrllrlllllrllrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.l.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x6e7a1e0e7871f18e5b3639b037363c1ce38d69a837661d35b00e66f8c3a6b583c6e81bc8e6d839b8399ab46acd86cd8d61d8d9a359b00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllrlllllrllrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.l.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x733798798d9cd8e6c07a3771c03761d35cd8dc0737c607335a7360da7361b0e6c7386ad686b5a383ce3706e3c359ad06e3366c6cd8366c6cd86d600f1be3073c1ae6c73c0e6c6e1ab9a6c0dc66ad9a1b4d371b0ea0f31ad9b1cd81b9b1e0e71c6ccd98079c78371e1b36366c0f19b3639b06cd8e6c356cd80e9ae6c7381e718dc66ccd40d9a6cd8751b589b668b91b3639c35a6cd0d69b346c3669a9ab1ace00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllrlllllrllrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.l.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.l.r.r.l.r.l pass_llllrrrrrrllrlrrrrrlllrllrlllllrllrrlrll pass_llllrrrrrrllrlrrrrrlllrllrlllllrllrrlrlr

theorem pass_llllrrrrrrllrlrrrrrlllrllrlllllrllrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x6f30e9ae6f21b80f1ba0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllrlllllrllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.l.r.r.l.r pass_llllrrrrrrllrlrrrrrlllrllrlllllrllrrlrl pass_llllrrrrrrllrlrrrrrlllrllrlllllrllrrlrr

theorem pass_llllrrrrrrllrlrrrrrlllrllrlllllrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.l.r.r.l pass_llllrrrrrrllrlrrrrrlllrllrlllllrllrrll pass_llllrrrrrrllrlrrrrrlllrllrlllllrllrrlr

theorem pass_llllrrrrrrllrlrrrrrlllrllrlllllrllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1bb8e0f8e1ccdd8798d6c1cdd9c00dd1d373760dc0371e1d8d4d6c723761d8d9c074d4f1c8de1d8d60d69cb39606ee0f31ccda0f46ece035c71c9b4b1ada369369b86c6c83719a6cb1ada3693671b1c86b35a0733d1ced81cde603d1bb0737606b8e4d963b86cc73363640e6f306f0767839c6c3c71acda1acda383cc6cd9b41b9b1b0e71c6d4079c399b0e66b686b68e0e9ad6c1e71c3666c0d9672c6cd8e393699a00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllrlllllrllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x78e3a79e86e0771c371c6eb83ce1ccda0de61d35b4dc006f30f31ae6f8e0737400
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllrlllllrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.l.r.r.r pass_llllrrrrrrllrlrrrrrlllrllrlllllrllrrrl pass_llllrrrrrrllrlrrrrrlllrllrlllllrllrrrr

theorem pass_llllrrrrrrllrlrrrrrlllrllrlllllrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.l.r.r pass_llllrrrrrrllrlrrrrrlllrllrlllllrllrrl pass_llllrrrrrrllrlrrrrrlllrllrlllllrllrrr

theorem pass_llllrrrrrrllrlrrrrrlllrllrlllllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.l.r pass_llllrrrrrrllrlrrrrrlllrllrlllllrllrl pass_llllrrrrrrllrlrrrrrlllrllrlllllrllrr

theorem pass_llllrrrrrrllrlrrrrrlllrllrlllllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.l pass_llllrrrrrrllrlrrrrrlllrllrlllllrlll pass_llllrrrrrrllrlrrrrrlllrllrlllllrllr

theorem pass_llllrrrrrrllrlrrrrrlllrllrlllllrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x73c3c3e31e339e71c1e4d6ac1e37601af1b873839ba1b86d8d98d9b0e9b1cd01cf38e0e9adc6c73803c9add1cdb073c06e787839e1c74d6366c371cc06f8c3a6e6c6e01be30e9ad60e6e83719b34d46ccd3586b3636686d8d9a359b0399ab1ab361b34d61d8d6359b06cd353668d66c6cc0ec6cd1acd8738e686b3635a3669b06cd8d63666c359a6cd80dc673639a371b073639a39b0d9a6c6cd81cd8e70d9b1b34366c6cc6ccd00
  decide +kernel
