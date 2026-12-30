module

public import PeakReview.Proofs.BoxSmall.Part030

/-! Appendix B, small tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7498 leaves, numbered 239404 through 246901 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.SmallProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlllrrrlrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.l.r.r.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1b6397272e473398e67303c39ad35399a73341c36c6b935a399cc6cd81e1cd59b2d43835a6b472d39686ccd9c3666cc359b386b36701b5ad35a06cd69a8d99cc73361b8e39c3671b036d81ad35a35a6b4359b31ace61acd9c366b80db5a740d9ab1b38e4dc71c86db00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlllrrrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.l.r.r.r.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.l.r.r.r.l.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlllrrrlrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlllrrrlrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlllrrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.l.r.r.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.l.r.r.r.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlllrrrlrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlllrrrlrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlllrrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.l.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1acdb1d3a26c359b3a744d83d3a3a743361e9d1d3a19b03d684d69ad1e63cc1eb08
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlllrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.l.r.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.l.r.r.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlllrrrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlllrrrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlllrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.l.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.l.r.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlllrrrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlllrrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlllrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x6ccdc63666cc359b748e1acdb1c0ead1d6875a3ad036b4e874e8e9d03c6731e33986d9ab50e36c70dad1c6ce06acd58d8d8da6d1b835a66c6cdc0d9c6738f067361ad8d68e6cd81ad3398d99cd806d8d69ad1b339399c80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlllrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x6ccdc63666e30d66e974e8386b36e9d0703e8ad1e9d15a1d68eb40dad35a1d3a3b1d03719cc78ce61b66b4d6838db56a1c36cd69ad071b6c381ad35a39726b90eb1d8758ec0dc356a72d351b36364d99b1b21b835a6b46b4d68763c3c46c6cd58d9cb0dc0d9cc6ce61acd9c359b30758f0f4781b374e81ccd8d9b0d9c6c733835b1c6b4e1ad3b0e9c0e9ab535a6b406ce6366c366b1b360f16366e90d966cb91cb93961cd5a9ad35006d8d69ad1b3398d99c80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlllrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.l.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.l.r.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlllrrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlllrrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.l.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlllrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlllrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlllrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlllrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlllrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrlllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x73398e6730db619b8c6db0cdc60e6cd69ad071cdab50e1cd9ad35a0e39b56a1c1ab535a6b435c9ad1b366366cc0d8d9ad35a1ad35a399c9cb906c356a6b4d686b4d68d6cc6b6606c6cd69ad0d69ad1cb939720d80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x6b5b1ad0ec3b313cb39635a1d1d988ecc59d2c39b61c6cc73638d986cd58d59b2c36366c6c369b46c6ce06b635b0dc366c366c6e1ad839672c72ce58763566ac1b339b06b4d8e6b435b00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrlllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1b563a746b4d683639b35a6b41c36c74e8d69d06c7366ac3835a6b46b935c874e8eb1d606c6ad4d69ad0e5a72d1b33663666c0dc1ad35a35c9ae43a74758ec0d8d5a9ad351ab5359b1b21b80e9569ad35359a6cd0ec5e2361ab4d59b2c6c6c1ad359b1b361b358e706c6d8d835a72ce718cdb180
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrlllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1ad698ec3b1d0d6cc798748d63666cc6ccd987338e71c3671b381acd9b0d66b435a6b61cd680d69b1ccd8d93666c6ce0d71c726b638e40e9674b19b3363666c3671b386b3839c73873a3c06b9672c72ce580ea74749d3a319b336369b1b0d9b1b360d99b1ad8d39a1ad8d99cc0eb61e87a3d01ad3366c71ad8e1b363b0ec707638ec4ec747481b34cd6c6b61ad386b635b0d69d81e8b0d72e4e58d9a035e2a6ba5c9d2c61d3acc1d3acc3a740
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrlllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.l.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrlllrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrlllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrllll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrlllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrllrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x735ad350e36d8639b56a1c6da30d9ad35a1ad35a366726cce41b1b56a3566ad4361b35a6b435a6a6ccd36683636c6b61b035a6b472d39686ccd8d99a3666cc6ccd81b86cd58d9cb0dc1ab356a365c9b38e4370da6d1b06e33663666c39b471b31b38d98366c6ce1ad8e1ad8d6c35b1d80db1ab535a6b40d966cb91cb939721cd9ad3503666c6c9b38d8d9c1ad38e4d69c721b6356a6b4d681ad8d68e6b600
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrllrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x762ce9635a3969ad1b3363666c1b38d8d9c366c71ad8e03666ce58d9cb03599ab365c8e59cb90766c0e9674b1ac6ce3670d9c70d9b1b86b61b363c0e66e1d876386ad9b0ec3b1d01ae59cb91cb3606ccdc71c9ad8e391d8b93b160eb4d80d99ad8e393b1c7623b1674b075a687966c6b0e86bce1d1d27668ba474b360eb30eb4d8740
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.l.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.l.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrllrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrllrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x6d5a8d69ad1ad35a0d8db1ab535a6b41c36ad474e8d69ad06c76366b4d683835a6b46b935c8798f30eb1d606c6b4d68e5a6b4397272e46ccd98d99b303706b4d68d726b90f2791d63ac0d8d69ad1ad35a1cb939723666cc6ccd981b80e9d15a6b4d68d99b31b33983b31d61d63ac0dc1d3a2b4d69ad1b3398d6721d63b0eb1d81b81ad359b31acd986b399c359cce0758eb0eb47681ba6374e80d69acd98d66cc359b386b36703b1e1e3c0db1ba7400
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrllrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x6aeb475a14e9674b19b3363669b835b1ad8356c6d336986b635cc0f47a1e8835e8f0a6b335b1d874e1ad3b0e9d06835a6b335a6ccd9b186b4ecc1ad35b3630e9d981a1ad35d3b0e9d0e9d18c0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrllrrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.l.l.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1aeb47a1e8f0635cb93b17235835e33c4c75a60d7a3c3d131ae9674b18753ad303d163a7474e866c6ad4d69a8d699b3630d874e8e9d0cd8d9ab1ad1b074e8eb1d83363969ad1b336359b07363c39c781cdd303a5d899b1ab365c8d68e6c07666c3ad83ad1d680eb31749d98b1b346b4d68d8d9c39c6c6ce0d9cb1b3961b6c1ce3706d3636d0d6c0d699cc6b61b3398ec1ad3366c635b360d6cc7600
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrllrrrrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.l.l.r.r.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x6cd69ad0d69a9ccd35a0d8db1ad86c366ac6acd5a86c6cd8e0e5a72d1b3398d99b06ccd8d99b0e671b386ce3606db06acd58d9672e43706ad4d99a6c8d9c726b8e390db60d69ad1b80d99b1b26b36359c1ce33c781d8dd3a06cd8d9a39b606cb3972358e6c3669cd81ad35c35a70d69d874e0f1635a6b46b4d6874e8ec76039672c6b46cd5a8d59b2d9039c7272c66ad4d69a8d86b335a6b600
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrllrrrrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.l.l.r.r.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x6ccd71c726b638e70762e4ec5c83ad8d835cb39635a1d43666b638ec4f38747623b1674b075a687966c6b0e83b34c747527598e8e90
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrllrrrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.l.l.r.r.r.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.l.l.r.r.r.r.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrllrrrrlrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrllrrrrlrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrllrrrrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.l.l.r.r.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1d3a3a74336356a6b4d686b935a359b31acd981b0e9d1d3a19b1ab535a6b435a6b46b366366c0d83a74758eb066c6cce4e6723666cc6ccd98359b31acd98766c366cd80e6e9d01d3a3ac758336399c9cb91b33663666cc1acd98d9ac359ad1cd607374e803d63b0eb1d83361ec5e266c1ec7856a3e2ad40
  decide +kernel
