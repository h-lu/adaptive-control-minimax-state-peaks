module

public import PeakReview.Proofs.BoxSmall.Part049

/-! Appendix B, small tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7908 leaves, numbered 387551 through 395458 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.SmallProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrllllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x75a68ba4ecc5d23a59b0d9ab1cb39721b6c1cd8dc1b4d6c36d8366c1b2cd9723972762e439ad353969a8366c6d6c0d6c6b47366ac1b36c072ce58d3566ad46cf18356d3683599ad8d8760e96699acd364d9b1b383c5e21ad6c6b606b35672c68ecd00d99ad8e3c70d6c787623b1749d8b035a6c6d8dc3b0d6c70d99cda1d86b70f035b31d87627698e8f3106b9672c6b40
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.l.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.l.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrlllll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrllllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrlllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x6cdc8d6da1e1dc386e6b60ec3b61c0db51cce6399cc36d871b31b638d980d9b346cd5a9ccd8d90397272e4762ce961b56a399b1ccd1b336399b01b34d9b3960366c6d9ad0ec3b313b35871d9886ad4d96c8e6acd5871b6386d68e36706e365c9b8e390db60dad1e0da6ce586db06e3c01b35a371ce38d9c3671c6e38072e4e5c8e966c35a6a72d39686e38e70d9c70db1b86b86cd8f00d99ad8e59cb00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrllll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrlllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x76b0e3b313b61c748e9674b0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrlll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrlrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1ad3a6ba59a61d3ac1d3a8e9d066b4d9c6ce1acdc1ad8d9b0d69ad81e8f43d11ad35a35a6b43ac758758eb00d69ace39c39e1ce0d35a6b46b4d68763b0ec78035a6b4d6c3a760e9ad874e834d731ae61b366366cc1d63b086b4e7467a319ae635b0d9ac6cd83c7840eb47a1e3d00d69d3a334cd5a9cb363356a6b4d478b06b4d666cd341ad3599ad339b1e0d0d69ad6607a2c0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrlrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1e8f42bad1d68535ac7661d274e8e91a74ce934d8d6c6cd86db03666c6cd8db03c599cc72ce58d36c6ce906b363699d3603ad875b075a3d00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrlrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x7d0af5a14d5d6c3ad0eb61e831acdb1c789d8e3c474b341ae71e1e263cb36341af4787a2635d8e3a4e9748d0d6a75a607a3d0c74e8f31d0cd8d69ad1cb4e5a1acd98d66c359b386cdc06dd3a035a6b474e866c6ad4d5a8d9c72738e7036d80ec761d63b06731cce6399b0d9c6ce1b339c0d69ad873a1d6c39d036c6b4d68e9ad01d8ec3b1e0ce6366c6c9b38d9c1ce33d11b635a6b46b4e803e3c3c4ce9d1d3a18756cc1d5d2a3ad600
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrlrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.l.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.l.r.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrlrllrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrlrllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.l.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.l.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrlrlll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrlrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrlrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1cd8f31b9c0d9b1d636b40da736c1b4e6e9603af1661d6cc1d68f40e6731cce61b36636730799c3b383ad1d680ec761b873b0f073ce0f839d68781b3365c9b38e46b0ed360eb631d0d738e4e718c75a61d663a072e4e5a399cc7339836c74e8ec76071cd9cb0e1b63638db1c1ad3535a6b43c78788dc35b1cb39721b6ad40d9b1a6e1b35a36d800
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrlrlrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.l.r.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1cb4e5c8f19cc7339836c6b4d68f31e606c73969cb473398e66c0e1b635a6b4763b03639ab5399b1b21c1ad35a35a6b43ac758758eb036c356a6ad46ccd98d99cc3671b386ce39c06d6ad40d69ad1ad35a1d8ec3b1e06d86acd5a8e66c6ce1ae38d9c0db56a00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrlrlrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.l.r.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x78e378783e1c6ec3c0dc9b1a6ce366c3671b360d69ad8735b075b0f406cd8d9b91ad8e3c4ec71d881cb363366c6ce1b370d9c1ce8f0f4435b3963966c06cce71b370738e781e8f43d10d9b93723b1d1d274ba40d666cdc3670e6e1ce0d1ae59cb1ad00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrlrlrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.l.r.l.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.l.r.l.r.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrlrlrlrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrlrlrlrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrlrlrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.l.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x6e39c39b1d3b0366e1b39d80eb3b1d85875763b0f83075a3ad0399cc733986ce636730766c3ccd83ad1d680
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrlrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.l.r.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.l.r.l.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrlrlrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrlrlrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrlrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.l.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.l.r.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrlrlrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrlrlrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrlrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1b638ee1c36c71d68e0da6c7670f06cd8db361b80d69e33c63374c6c1ad3599b30759d3a3a4c3ad980d69ad1ad35a1acd98d66cc3b3876700e71ce1ce361d8f0dc3c786e06b4d8db1b2ce5c835b60d6cd68760d666cd58e719b0766b06b69ac3b01b35a6b43719e31b8ce61b66b4c38dad1c36b471b8e00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrlrlrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.l.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x6e38e71c371c738f037272e46b63c3a4e9d1d21ad5a8e6731b361b3366359cc06cd68d9ab53671b2072ce5c8e59b0dab51b36364d9b1b380d99b366c06e4dc8e9d19a356b46cb6686b3670d66ce0d66cd86cd700d9ac73639c71c9ae38f1c039672c69ad35399a6a366e1ce1ce39c06ccd6c72ce580366b4d686d8cf18dc678c374e8d69ad071b66b4d68386d9ad35a0e36cd58700
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrlrlrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.l.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x738e70e71d8e0e71d3a1cd8ec780d69ce366c3c7360f4784dd3a1d8ec21ad366c73873639c1a6e9d0ec7441f1e1f0674e8e9d0c3e3c3c4ce9d1d3a180d69ad1ad35a1acd98d66cc3b3876700
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrlrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.l.r.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.l.r.l.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrlrlrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrlrlrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrlrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.l.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.l.r.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrlrlrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrlrlrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.l.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrlrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrlrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrlrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrlrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x6cd3978e1cb9c1d35b30e9d60ed1e80e738ecd1c749d8ba40d666e3d8371e0dc786e3c0e9d19e886b966c6b40d66e70d8f47a1e21ce6762ce581ace78738738e7068ecd8d603a79669874ea1d3a8f40
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x6cd8d8d9cb1ad1b63566cb906b9b06ccd9ad0ec1b34d8d59ab51b38e4d71c720d6cd68356b63672c1d81ab9672e472ce583b30eb4d87435cb93b1636687661d69a20
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllllrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x74eb30e9d43a751e83359cce1acd9c1ad3666c35a6cd81d68f43e03a59d2c6b46ce3663671b0d9b1b1b361b363835b1d86b6386b63b0e9d00e719a66b3670d66ce0d69b361ad35b03c7861b33671c9ad8e391d2e4e97203d1e87899d99b0eb60ead875b031b34d369a6e1ad873363b06cd336c635ce0d66cc76074ec3a743a747806aeb61d6875a3d06359ad8e3b13b1d1d88e96680
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllllrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x6cd8dad0d6c35b8783666d35a1dc1adb0ec0d6b1d98749d3a3a4399c9cb91cce6399cc1b336366c70d9b1b383666c6d36361b36399b00e59cb1ad1ad35399a6c8d9c71b8e1b3638d6c700
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllllrlrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.l.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x6b63c3b1c35b61d87623b345d27662e90e5a72d1cce6399a1cda38d9c371c6ce0d6c6b61b86cd86cd8dc35b00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllllrlrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.l.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1ab365b239c72738e436b4d4d69ad0366b46d6c0d69cb361b566ac1b36c0d9c726e38e472cd86d8d69ad1b398d9b01ad3639ab36581b396358db1ab39c60d6735a0356cd8e6c3b1e0c6ae59cb91cb341af19e263ad8d06bc787898d72e4e5c8d0d6a75a60399c9cce46e3398dc67306ccd8db1ab535a61b0d99b1b63668e0e9d1d3a19b1ad3535a6a35b19d8f037074ba4cd8d59ab1ad1b00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllllrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.l.r.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.l.r.l.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllllrlrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllllrlrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllllrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.l.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.l.r.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllllrlrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrlllllrlrlr
