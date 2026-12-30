module

public import PeakReview.Proofs.BoxSmall.Part050

/-! Appendix B, small tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7931 leaves, numbered 395459 through 403389 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.SmallProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllllrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x6d9ab0e36c70db471b3835b1b2e4d9c721b6c1cda3c1b35b0dc367039c72738e469b35a6a3a5d21ad3369ad81b34cd9ab1b0d736072cd335a6b46cd8d9b06c3666cd58d9cb0356cd8c769b40356a6b4d686ccd98d99b30dc71b6c31b38db46039c71b386ce38f1c1d8e3b13cd8747486cd69ad0e67273346e33663666c0371c6e1b38e1b6370d70d9b1e06b3698ec3b1d0d6cc761d8e81ab535a6b43666cc6cce61b33718d99b301cb3963668d9ab51ad353666c6c80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllllrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.l.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllllrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllllrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllllrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllllrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x6aed35a1d1e627669b0e8ea4752ce960eb4d0ecd8d87435d69a2e93b31748d9a1d9875a68e83a9749d2d0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllllrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1d98ba4ecc58d9a366c6ce586e1ce361b36370d9b06cb397239672c39b356a0d9b1cd835b1ac735b06b606cd8d6366ac6cd5835cd83666d368760d69b1ab365b2365c9cb906b66d06b5b1ad83b00d99ad8e3935b1c7623b172762c0d69a6cd8ec35b1c3667361d876383b1d1d89d9b0e8e9079672c6b40
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrlllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1d9b0e8e93b4d1748e966c3719b31b3361b4d68e3670e71c6ce06cd8d8d9b0d9b1d835a6b4736c1ad86ccdb0ec03599b2e4d9c72397278b903669b1b336364d9c6c6b8e0d6c71ce1ad8e3b106b66c6b40
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrllll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrlllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1cb670e5b8e0e67361d876386ad9b43b0ee1d036ad472d3968d99b31b33980e6c72cd876356a6b4d40d9726e38e4762e4ec586d58e5a6a6ccd8e66c06d3639ad80f16e3878bc706b5b1b360ec3b361d0d72ce58d687661d9886b4d68e5a72d0db61c6e31b638d986d58d59ab50d8d9b1c369ad1b1b380738d68d9b51b336364d9c71b8e01e38e4f1c723a59d2c35a6a72d39686cce63666c39b1b1b386ce380d699b3639672d00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrlll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x766b0e8ecc4ecd871d48e9674b0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x75e8b30f50f47a0cf4e8ec760cd87a5d899b07b1e15a3ab418f2ce9631d1d989d9a63a3a91b31ad35359b1b239c678f039b0d6c6b61b83566cb1ad1b61b36370359b1ace1ad35c35a7078f0c6cd69ad0e9d1d3a06ce58d9a36c6acd581cb939c7234dab51b0da69b4da035ac6b4cd6c61ad8d6cc1ad356cd8c3a76600
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlllrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1d8f0b358d69c7386b4e3a7078b1ab535a6b43a74763a03c599b31cb39633566ad46c0d69d3b0e4e9d18cd726b46b366366b0763c3c41ad36666b4d4d9b1e0d80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlllrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1cb939723666cc6ccd98359b31acd986b3670d66ce039b60d69a9b334e6686ccd8d9c3671b1b38e06db0397272d1b33663666c1b358d9b0d9ac73581cd86acd96a3659cb90db603666d8e1b336986ccd8dab1b1b0d9b1b4cd81d9b0eb60eb475a06cd69ad0e9d1d3a06ccd98d99b0d9b1c6ce1b38d8366c6b61ad8e1b3363b0d6c7036c6b4d68e5a72d01b33663666cc366c73361ad8d9b03ad1e87a3c0d9ad35a1d3a3a740d9c6c9b38e391e38e4ec71c86d8d69a9ad3500
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlllrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.l.l.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.l.l.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlllrlll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlllrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlllrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x74b363366c6731cce706cce63b06b336698d6cd835b31d81d3b0e9d0e9d1e80d7638e4ec5d23a59b03666b63b0ec4ec74748d61d69b03599ae97898d6b635835b31d9835b31d9cb1874ecc0f4586bb16752c6b41ae9d1d274e8c63acc0e9d661d3a1d3a30
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.l.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.l.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlllrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlllrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x7d16675a3ad0eb475a0c3aeb47a1e8f4183aeb47a1475e8a833d3a3ac7583361e9d1d63ac19b07ac75856a3d63ac2b418
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlllrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrllll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x6b4d666cd8d9c366c738360d69ab966c60d69ae6b47387a3c1874d78cf1303d14d6736386b399c1ad3a7474e869b0d69d33a74336075a3ad08d6ce58d9b0798769b0e86b9672c6b0ecc3ad311d2e93a587366ac38dc639b471b30d9ab51ab3561b1b368d86b635a36366c0d99b1b363706cd8d9b06ccd8da67360d6c6b600
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrllrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x7366b4d6838db561c39b35a6a1c6da38356a6b4d686b4d68d99b31b3981b1ad69a8d5a9cb4d4361b35a6b435a6b46cd8d9a0d8dab1b3561b035a6b474d6869b1ab356a3659cb0dc1d33a633635b1ad1b81d63b0ec760cd8d9b1b26b38d91ce33c61cd9ad303b17899b1b396358e6d00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrllrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x762e93cc5d2366c36669b3346e33663666c1b38dc35c70d6c6b61ad380d99ab3658e59cb035a6c6cb64d99c6c8d9c7274e3906d69ad03ac59d2c6b1b36363670d9c6e0d69a6c6cd8733635b035b1ad86b4ec1ad3b0e9d806ae5c9e38e472ce9606b33671c7386b638ec7074e393a583b363580d73a3c3d1e0c766c6c1ad663b306bc598eb4c3a740
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.l.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrllrrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrllrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1ad35a6ad986d3cc1d35b30e9d81a6b3663666cc359b31acd983ac75875a3c035a74ec3a4e9d18cd66cc6b3661acd98d66cc1d8f0f1e00d69d35a8e9d0f47a0cd66ccd86b366c1d66c3b36061ad3d1666b366c366b43ad875a0c0eb47a1359b374e8361ace6e9d0706b4e9d1d3a19b0d69d3a3a74336075a3ad08
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrllrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrllrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrllrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x7672c36d5839e0db1b686e0ecd1b566cb5073b41b4dad83b03599b2d939c71c8e71c9d8e390769ac1ad9cb1b343cc1b3371c7386b638f11d8ba4ec583b34d83cb39635a1d40e5a72d1cce6399cc1d356a6b4d438e6b470e6cd5871cd8e0d5a9ad35a1ccd3968d99cc6ccd81b86cd8d9b2c361ab356a356a6ce390dc366d1b00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x7339399c8dc678c6e33c60dd3a19b1b56a35a6b46b935c8361ba7433636c6b4d68d69ad06c1d3a3a7433635a6b472e4e5c86cd98d9b30d66cc6b36606e0e9d1d3a19b1ad35a397272d0d6b1ad86cd6366b03700
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1d6c3a6b43b47a0cecc6cd987670ece063b4747627663a3a46cd1b3398d99cc3671b386ce39c0d6c6cd86b4d6c1ad35b0da7600f47a1e899b366366b0ece1d60c6cd34e66c6ce1b38d8dc706b4e39c3a761c80f47a1e899d63ac3ad1d6831d98ba4e9634d99b1b8e1b38d9c1b33636c6d8366c6b6074d6c3a760e9ad1d3a01abac75875a3c18d699b38f0d71c35b1d8763839d19e880
  decide +kernel
