module

public import PeakReview.Proofs.BoxSmall.Part052

/-! Appendix B, small tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7874 leaves, numbered 411180 through 419053 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.SmallProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrrrrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.r.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1ad36763b0ec781b60d69ccf1e1e236c0d69b3c784dd3a21ad3678a6e940eb475a135c9ae46ce636730758eb08dcce364d9c6ce06dab50766c3b60739672e436d5a836c6e06d9c73873c39c0e6b4d68d726b40ecd86d59ab503672ce58735a6a6b4d41b636b601ce33d18cd69ad1ad35a1b0d69a6cd58d9672c0d666ce98c6b69ad0359d63b0eb1d831accd9726ce391cb3606bb17898d6cd8d601cb4e5a399cc733983666e31b33718733639b35a61c399b1cd68e00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrrrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.r.r.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.r.r.r.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrrrrrlll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrrrrrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrrrrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.r.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x6ce36b470d9c6d8e0e671b6358e1b38d9a703b361d6c1d68eb40d5a9ad35a1d3a3ac7580dc71cc6ce361b638d9c3671b81b33635b0d6c783599b31d86b98ec06cd69ad0e5a6b46cce4d99c80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrrrrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.r.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x6ce36b4cd69ad070d9c6d9ad30e0d9b1b35a6b4763b0361b363674e8ec760703d2ec4cd87666c1d68ead035a6b46b4d6874e8eb1d6036cd5871d8e1b5a38e706d5a9b2d90e3b470db3961c6e381ab365c8d68e70da6d1ba0d6c69b86cd83671c9ce39c1a6cd69a8d86b4d8db1ad81cb36336c6359b3601b35a6b43969cb46cce63667300
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrrrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.r.r.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.r.r.r.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrrrrrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrrrrrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.r.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.r.r.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrrrrrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrrrrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1b56b46cb99a0e3cd870dad35a399a72e41c6da9b50e0dcce399b0d9c738d81b6c1d9b90f06ce6731cce61ce39c39c7380db60db2d9365b381b80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.r.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrrrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrrrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x6ba759874e874e8f418f4b39635835acc7660d7a2cc7669874ea0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1ce366379c1e874f2e4dc837606ec3c39d9c1ec06bb87a1e3c18d78e393c5c8d60d7a2cc75a60d78b31ae59cb1874eb300d9bc4dc8eb31749d98b035a69cd738e4e71c83d60db3668760e6e59a1ec1d9a383a74749d3a39079672c6b40
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x6cd363ac6ce71e1e386e3c3c701bcb3606cd9cb93c583b6076366e3c3c4f1c720dd683738e9674b07606ba74749d2c63acc3b34c7435b331d987520d78b93c58d9a0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x6e4d8e966b0e7726e41ec1d8de38dc70f16e3c0376701cee4d83d83b1f178e1cbc701bce01cb9396339b1d3738e70e71ce01ad639b3966c06d8e6bc7878836c736681ea3d0f47a03666ecd83d0ed870dd9a1e1da383ad31749d62e903599ad98d6cd60d6c79835b31d6c61d3b303d161aec59d2c6b40d666d39b4369b58366e1cdb03c51abd61c789ec38f11d2ce9606ba7661d3a1d3a3d063d2cd8d600d99cbd139788ecd361d1d6275a68ba40
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x74b3a58d68d9b46e1b386e363706b4d9a36cd8366e0e69b61d81accda6b43b0d738760d99b3563672c1e70766d0e80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1b336366c366c6b60d99b1b361ad8ec0e9d873a1d3a3d035a6b46b4d686b935a366cc6cd6039727638e472ce961b35a6a35a6a6ccd3640d6c71ce1ad8e3a46cd1ad35a35a6b435a6b46cd8ec06cd36366ac6cd96035b1ad986b63b06b635b4c3a7607a2c6cce6366723666cc6ccd983ac758758eb01d8b93b163668e5a6b46ccd8d99b06ccd8d9c3671b1ae38074e8e93a74748d366726b346b366359cc1d63b0f1e035a69ab365c8e59cb900
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1ad35a3969cb43719b31b339874d6c38d9c39b1c6ce036d583566ac6cb64e671c86e0d5a9cb4d46ccd8d9c3671b1ae381b6c1ad3672c370399cc733986db0e36636c67306cd8d9b0dc39c6c366c6e1b360d966cb91b34735a1b3636d06b4d39b0d6c074d69ad1cb9397206ad4e66c6c8d6c71c9ad8e3b10e6ad4d69ad01ccd8d9a3666c7338366c761ad8e1b3398ec35b1c0e6b4d68e5c9cb40d9cb1cb3961cd59ab500
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrlrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrlrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1ad34d9c786e386cdc3c3b1c1d9b0e8ec4ed361d1d20f2ce58d6835cb93c58d9a1d983666b6c3b0ec70d6cd68761da23acc5d27662c1d9a6c1e59d2c6b43a83d2ce9631d1d989d9a63a3a90
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1ad9c72cd83ac3ad361d0dce35a1d875988eb31749d98b0d9b1ccd353666c6c86e1b35b0d86b635672c370db1c1b5396c8d9c6c6b8e1b363c35b1c0db35a6b40d9b3961b6ac0d59b2c72e4e5c86d9ad3506cd8db406ce38e4d6c71ce0ec71c9d8b90d9ad35a1ad353969cb40d6c6c6d8d6c0e59cb1ad1b563566ac1b3366c0d6c71d89dc3a3b11d8b3a586b4d68d99c9b3343666c6ccd8738e3663671b01ad363566ac6cb396072cd8d6356a7334d91b2d93671c720d6d35a00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x763c3c78336639672e46b1b5636683666cc6b4cda6c0f16674b31cb3a58cd69a9ad351d8bc41ad98d666cd58d80eb61e87a3d03666cc6ccd986ccd98d99b307663b30eb1d603667361d86b63b06ccd69ad83b0f361d07663a3b13acc7474872e4e5c8dc66cc6ccd983666cc6ccd986ccd8d9c3666c6ce00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrlllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x6cb93671c8e5c9cb0db1ab535a6a0da6c7368366c6b46d8d9b06b9c0ec71c9d8e391d2ce961ad353969ad0e5a6a6ccd8d99c06b4d35b1b3606cd8d8d59ab1ab365c835b36036699ab5366c6c8d7886b69ad06ad9cb1b0f306ccd9c738738e7068ecd8d6835cb3631d980e67272e46e33663719b306e38dc6371c6e30dd31b1b1b6366ac386d8d36366c700
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrlllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x7663ac3ac758337498d9c6cc6ccd86ccd8d9c366c6b81ad35b0e70e9ad873a06d5a8d69ad1ad35a03ac758758ec19b31b338d935b1c6b3839c678c36ad46b4d68d69d00eb475a15d3a29b36366c35b1ad835b1b33986b63b03d1e87a235a6b46b935c8758eb0eb1d601e8f0b3a7458d6c7874e1ad3b0e9c1e8b1ad35a35c9ad0d6b1d8763b003aba5d261d6cc1d68eb40d99b31b33661acd98d99b307663b30eb47580
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrlllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrlllrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrlllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrllll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrlllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllrrrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1ab535a6363635a6b46c36699b1ce360d69d1d8ec1a6c6cd8d9b0db606b4cd8d9b1b6035a6cce61ad35b06cd6c3a6b6035a6b46b4d686b935c8d9b31acd980d9c6c6ce3873370ec35b1c1ad8ec3b1c35cc761d886acd69ad0e5a72d1b3398d99b00
  decide +kernel
