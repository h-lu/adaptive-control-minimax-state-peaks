module

public import PeakReview.Proofs.BoxHigh.Part182

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7837 leaves, numbered 1417417 through 1425253 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrllrrrrrrllrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x7ee07fc1f9e000f70f43d1b39b08fe0fcf007c66e91e783d9a0f668734f873081f19ba479e0f6683d9a1cd39b0839bd06f9a7c3c601d2ae69cd85dc9ca2772728a00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrrllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.r.l.l pass_llllrrrrrrllrrllrrrrrrllrrlll pass_llllrrrrrrllrrllrrrrrrllrrllr

theorem pass_llllrrrrrrllrrllrrrrrrllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1f0ed83b61b3d1d308
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.r.l pass_llllrrrrrrllrrllrrrrrrllrrll pass_llllrrrrrrllrrllrrrrrrllrrlr

theorem pass_llllrrrrrrllrrllrrrrrrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.r pass_llllrrrrrrllrrllrrrrrrllrrl pass_llllrrrrrrllrrllrrrrrrllrrr

theorem pass_llllrrrrrrllrrllrrrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.r pass_llllrrrrrrllrrllrrrrrrllrl pass_llllrrrrrrllrrllrrrrrrllrr

theorem pass_llllrrrrrrllrrllrrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.l pass_llllrrrrrrllrrllrrrrrrlll pass_llllrrrrrrllrrllrrrrrrllr

theorem pass_llllrrrrrrllrrllrrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1dbc8367e0f87a07950d9f83e1e81e54733d1b3709b370ba908
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l pass_llllrrrrrrllrrllrrrrrrll pass_llllrrrrrrllrrllrrrrrrlr

theorem pass_llllrrrrrrllrrllrrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x7fc1fc7003fe60fcf000
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.r pass_llllrrrrrrllrrllrrrrrrl pass_llllrrrrrrllrrllrrrrrrr

theorem pass_llllrrrrrrllrrllrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r pass_llllrrrrrrllrrllrrrrrl pass_llllrrrrrrllrrllrrrrrr

theorem pass_llllrrrrrrllrrllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r pass_llllrrrrrrllrrllrrrrl pass_llllrrrrrrllrrllrrrrr

theorem pass_llllrrrrrrllrrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r pass_llllrrrrrrllrrllrrrl pass_llllrrrrrrllrrllrrrr

theorem pass_llllrrrrrrllrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r pass_llllrrrrrrllrrllrrl pass_llllrrrrrrllrrllrrr

theorem pass_llllrrrrrrllrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r pass_llllrrrrrrllrrllrl pass_llllrrrrrrllrrllrr

theorem pass_llllrrrrrrllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l pass_llllrrrrrrllrrlll pass_llllrrrrrrllrrllr

theorem pass_llllrrrrrrllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1b9394df81bc9cb06e3c6b6c1ec39e37210ea1bc8f87b06cdce50d9f0f46e210ea395739bc42f2cd13b8b394510b56ae7c3c7216e5d26a279668a2ea4d44dcab6c78da16d96926a2cd14
  decide +kernel

theorem pass_llllrrrrrrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l pass_llllrrrrrrllrrll pass_llllrrrrrrllrrlr

theorem pass_llllrrrrrrllrrrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1f0ce9ad46639d1b4d19ab528d534b5a6b1a9a5aca952
  decide +kernel

theorem pass_llllrrrrrrllrrrllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x6ab54b4
  decide +kernel

theorem pass_llllrrrrrrllrrrllllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.l.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x6ab54
  decide +kernel

theorem pass_llllrrrrrrllrrrllllrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.l.l.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1f0f839b61b36476372c399a0de781d8d9ac1cec369ac1cf0d5a8e5b26353666b1a839b1a73499ab4b5930f8674d6358d91cd8d634d6586cb3350d9696b499a5aaad236736391cd8e4d961cb33551b34d63586b2d334b591b34cd58d598d4d668d546b46b2cd356351aa8d5568
  decide +kernel

theorem pass_llllrrrrrrllrrrllllrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.l.l.l.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1ad2d5334
  decide +kernel

theorem pass_llllrrrrrrllrrrllllrrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.l.l.l.r.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1bb0e6b0e6e706d8d983599a6a6cce6350e66ad1b2e68c73346f0e5b239a6cd1c36a6686ab5a435a5ad2668ee1b8e6c73606cd68e5c9873c7360f1b706cd39b1a839c99b2d93072d9336a62d96d266aa47363c6c365ac8e69b1b34d86d4356a5a371cd1ce3586b2d646cd36359a3546b435a5aa1aad52d0d56b48
  decide +kernel

theorem pass_llllrrrrrrllrrrllllrrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.l.l.l.r.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x6f873703c737074d8e68e6d86cd03c6e1b2da46e34e6c4c371e370de1ce6073760f878e6e40db1b8d6a1b2d1cd7239cd1aa35a07363c68d5aa39a5b349839ac6a736351aa6b4b5a49a9b364b99a4cd696a988
  decide +kernel

theorem pass_llllrrrrrrllrrrllllrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.l.l.l.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.l.l.l.r.r.l.r.r.r pass_llllrrrrrrllrrrllllrrlrrrl pass_llllrrrrrrllrrrllllrrlrrrr

theorem pass_llllrrrrrrllrrrllllrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.l.l.l.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.l.l.l.r.r.l.r.r pass_llllrrrrrrllrrrllllrrlrrl pass_llllrrrrrrllrrrllllrrlrrr

theorem pass_llllrrrrrrllrrrllllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.l.l.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.l.l.l.r.r.l.r pass_llllrrrrrrllrrrllllrrlrl pass_llllrrrrrrllrrrllllrrlrr

theorem pass_llllrrrrrrllrrrllllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.l.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.l.l.l.r.r.l pass_llllrrrrrrllrrrllllrrll pass_llllrrrrrrllrrrllllrrlr

theorem pass_llllrrrrrrllrrrllllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1cf61e3987e3c0ec6cc0f87373907bc0ee1b8e5b2073c69cd0e71cd86b4b690da668e786cb6478d8dc6d0d56a86b52d03c6d1e8da1ad2d51b3698b666a930e7c1cdcd39a0d9b4c3b1ce5c86cd41fc3e03cc78e365a839ee1b06d6399aa0f1cd86d2da47363539b31a8c6b478da398d54d9a96c98d41e339b18d54d99a5ad260f1c6a9b2e4c6a6d3356a499aab4b5a49a9cb9334b5569335548
  decide +kernel

theorem pass_llllrrrrrrllrrrllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.l.l.l.r.r pass_llllrrrrrrllrrrllllrrl pass_llllrrrrrrllrrrllllrrr

theorem pass_llllrrrrrrllrrrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.l.l.l.r pass_llllrrrrrrllrrrllllrl pass_llllrrrrrrllrrrllllrr

theorem pass_llllrrrrrrllrrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.l.l.l pass_llllrrrrrrllrrrlllll pass_llllrrrrrrllrrrllllr

theorem pass_llllrrrrrrllrrrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x7d3a863ec19f1ce18e66d358d6390d6ca72a3435a9d35a328
  decide +kernel

theorem pass_llllrrrrrrllrrrlllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x7d0f83ad1ad35a1ad1d8d66350f387c3e0e9b31ad1cd6306ccd661d8e6736334359a8734b6693355aa4ba5a6690
  decide +kernel

theorem pass_llllrrrrrrllrrrlllrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.l.l.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1f7079f0367b0e68e71b01f30ec6b580fb9c3607d073e1d8e73307b0e9ac0f1cec1e39b06f1a3c66cd30d9a9ab439a6b1ac0f874d61e386cd358d4d646d358d63668d5a5a83678d8c6ccd6586cd35a03d8735b078e706cd68f1698d4d66b1a87c718e66cb43666a8e9b1b30d65a99a5ad20
  decide +kernel

theorem pass_llllrrrrrrllrrrlllrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.l.l.r.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x6f60f1e36c0ed1e3c356a1b2d1ce5c8e678c6a8d683cf81be0f1b473635a06cd4e5b4987c78e683e1f078d98d4e6b1a83699b4b9306cb9a4cd56a98b9a5ad266aa90
  decide +kernel

theorem pass_llllrrrrrrllrrrlllrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.l.l.r.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1f1cf8f807c3c739b878e6803f3e01fec1f6007c7c0f1f06ec39b5a0e6de06de0de1cb6403c7c1b8e68e6d86b41b8e6c39b706d8d98366cc6a6ccd6a620de3760f1e378dc01f60dcf3c03b86ce6e1e3701b39c73439c7361b2d906f1e0e786e39b0dc6c0f1e1b8d3646e39a3668d65a806f83c736c0f1cd46b47368da6350ec6cd9cd07335a61bc70e66cb43666ac86b93354b56a66900
  decide +kernel

theorem pass_llllrrrrrrllrrrlllrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.l.l.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.l.l.r.r.r.l.l.r pass_llllrrrrrrllrrrlllrrrllrl pass_llllrrrrrrllrrrlllrrrllrr

theorem pass_llllrrrrrrllrrrlllrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.l.l.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.l.l.r.r.r.l.l pass_llllrrrrrrllrrrlllrrrlll pass_llllrrrrrrllrrrlllrrrllr

theorem pass_llllrrrrrrllrrrlllrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.l.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x7fb81f600ff4380
  decide +kernel

theorem pass_llllrrrrrrllrrrlllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.l.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.l.l.r.r.r.l pass_llllrrrrrrllrrrlllrrrll pass_llllrrrrrrllrrrlllrrrlr

theorem pass_llllrrrrrrllrrrlllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1f8f8e6c3e1cd807b87d87347a3a00
  decide +kernel

theorem pass_llllrrrrrrllrrrlllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.l.l.r.r.r pass_llllrrrrrrllrrrlllrrrl pass_llllrrrrrrllrrrlllrrrr

theorem pass_llllrrrrrrllrrrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.l.l.r.r pass_llllrrrrrrllrrrlllrrl pass_llllrrrrrrllrrrlllrrr

theorem pass_llllrrrrrrllrrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.l.l.r pass_llllrrrrrrllrrrlllrl pass_llllrrrrrrllrrrlllrr

theorem pass_llllrrrrrrllrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.l.l pass_llllrrrrrrllrrrllll pass_llllrrrrrrllrrrlllr

theorem pass_llllrrrrrrllrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x7f87361e8e80fa0fe3c0ec6cc39f19e3074d981ee0ec6cf1720fe1f01d8e674b40f1f074d63539c91f2c39a39b686b4355696a86cb4cd1f0f0e696b48ec731ad1d366351aa8d5681e3a3c6355aa3666c96cd261f464f91d466aba9528d50
  decide +kernel

theorem pass_llllrrrrrrllrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.l pass_llllrrrrrrllrrrlll pass_llllrrrrrrllrrrllr

theorem pass_llllrrrrrrllrrrlrllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1ec3b1b960f61d35839c6cd8d478d8d365872cd3586b35360dcd8e478cd961ccd3558734d63586cb34d6358d6439a6ac6b1ac9acb1acd33439b1a6a9b2cd1ab43559a9ac6a6a9acb346ad1aa36699a9aac6b1ac9acb1ab34cd1aacd1acd26ad28d55a5535554
  decide +kernel

theorem pass_llllrrrrrrllrrrlrlllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x79e73cc1e39c06f1cd878d83e86e1d35a3568d66078de3630dac6cd03f87c07e1c399cda3668d9a07b0e9ad07d83e0f8e1b8d9a6873354d5a1d358d60f1b69a1b58d9a1d36358734d354d59a359a35983a7346b346cd1ab4d346b34d35354399acb1b2cd1acd03f1876366b07a3987398d8d69a68e69a69aa35669a8d6691cce69a68e666ac359a6b0d9a6c35669ac6a6a0f368d8c78e3366946ad50
  decide +kernel

theorem pass_llllrrrrrrllrrrlrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.l.l pass_llllrrrrrrllrrrlrllllll pass_llllrrrrrrllrrrlrlllllr

theorem pass_llllrrrrrrllrrrlrllllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x6b53a6952
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x7e1c3e1c74d8d63643c66ca6ca8e9a939a9a95aca94dc6c6c9aca6b34cd1aaa6aa4
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1ff0780fcc0f8f1e6c683d874d81f9836e83cd8e6878f0e69ac6a1e33658d96686d4d635681cdd0e730dcb1b346b346b48f31b3546b351cd346b34d21bc6c68e6c69aca3956aa0fc3e06e37c70798f19ab073a39a81cf0e761b4d61cd360f61d35878d86cd358d63641f18e6734d34366a9cb341dc378d8e439cd31cd34d50ec6cd1acd0dc6c6c9acb1acb346b346ad3436c7346d34c734d353546ab351acd346b34d350d59a9ac6a6a9acb2369a669aa90
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.l.r.l.r pass_llllrrrrrrllrrrlrllllrlrl pass_llllrrrrrrllrrrlrllllrlrr

theorem pass_llllrrrrrrllrrrlrllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.l.r.l pass_llllrrrrrrllrrrlrllllrll pass_llllrrrrrrllrrrlrllllrlr

theorem pass_llllrrrrrrllrrrlrllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x7f83e80fe60e1f0e3b1bc6c6c1b39a63666a874da3a03e475a0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.l.r pass_llllrrrrrrllrrrlrllllrl pass_llllrrrrrrllrrrlrllllrr

theorem pass_llllrrrrrrllrrrlrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.l pass_llllrrrrrrllrrrlrlllll pass_llllrrrrrrllrrrlrllllr

theorem pass_llllrrrrrrllrrrlrlllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x7f8703e83ec3b1b43d1b41bd0e6c372c734d1acd1ad341b8e63669a6a3a6b1ac6a6a86e58d99a35683f0f81b8e6e6986d4d61d363581b39b1ac6c8f4734731acb07636728d69ac1f18d9b28d9a6b0e6a68d5669a6a39669ac6b1a9aa359669a8d5669a0f31ccd961ad35873631b2cd3529cccd3558d63593550
  decide +kernel

theorem pass_llllrrrrrrllrrrlrlllrllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x6ce69a8e6c726ac39669ac3669ac6b343666c6b46b4d835669ac6cd1b34d86b36364359a6b1acd1b3346cd3534359a6b1ac9b2c6cd3346ab34359a6a6c6ac9acd1ab4d0d69b1b346ac6cb31ab3351aacd346ad435669a9ac6a6a9acb343569a669aac6b0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrlllrllrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1ec3b1b50f4734399b2c733346b346ad343734d1b34d51ab351acd346ab34d350d9a9b1a9aa6b2cd0
  decide +kernel
