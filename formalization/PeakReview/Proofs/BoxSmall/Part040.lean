module

public import PeakReview.Proofs.BoxSmall.Part039

/-! Appendix B, small tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7949 leaves, numbered 309255 through 317203 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.SmallProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllllrlrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.l.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x74b3a58d63c5c9e2e46cd1cce6399b0ec71cc738d8366c6b61ad8ec1ad8d6c35b1d806ccd966cb91e2e4ec5c81ad34d9b1b2738e3646b638e4e9c74835ad8d681e2ce58d3a71ce1ce370738e7839b1b81ad8d6cc3a760e9d9874e80d99b38e4f1c723b1674b03599b38e3c70d6c7878e0e9d19b0766c6b01af47a1e898ecd343a9d43a9d69874e80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllllrlrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.l.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1d3a8f43d1e8335a6cdc39e0e6e1ce0d36731b3986ce70d9b381d68eb421ad3a7467a266ce6366c366ce1b3583c7841f1e1e267670ece0f3875b030eb3ae1d61d6c3ad0607d08
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllllrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.l.r.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.l.r.l.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllllrlrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllllrlrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllllrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.l.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.l.r.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllllrlrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllllrlrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllllrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1d3a393d18cf17899b31cb397234d6ad47633b1e01ab635a66d8d81ad396699ad3535a6a3c7878835a6b366c681e8f43d10d666ccd9ad83b83b61d0d5ad8e59cb0768766c3a0ecd31d1d49d4ba40
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllllrlrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.l.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x7662cea58d68d9726ce391d8b93b161b6399a73346cce6399b01b4d8e6cd9606cd8d68db1b2d4d9c720d73681e38e4f1c723a59d2c35a6a72d39686ce39c3671b0d9c6ce1b38f00d69a6cd8e5c9ce3903669b1ab356a371c726b8e3906b66b406cd335b1ae1ad3c1ad8d6c3a7607a2c35cb93c58d9a0d5d38e4e718c75a60d5d3b0e9d0e9d1e831e59d2c6b41ad9a63b300
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllllrlrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.l.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x6bc598d72e4e58c3a75a60e9e59a61d3a834ec761d8ec19ba7431ce398e66c39c7386e3703a6b61ce87a3d0366b4d686ce635cc3b31d980763b0ec7833663671b386b38e7078cf446cd69ad0d6c6b61d63b006b4dc7386e3706e39c371e07a3d0f446b4d68e6731cce60ece1d61d63ac035a6b4f0e70e9e1ce0d35a6b46b935a1d63b0ec7801d7c28ebc543ad1e80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllllrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.l.r.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.l.r.l.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllllrlrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllllrlrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllllrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.l.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.l.r.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllllrlrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllllrlrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllllrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.l.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllllrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllllrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllllrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllllrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x7598e8e93a5d234
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllllrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x6b33666ba5c9cb18ecc3acc4eb31d4748d61d69b07a59d2c63a1ae9d1d274e8c63ad30ecd31d074e8cd0f4b3635835d98b3a96347660
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrlllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x6b4d35a69ad34d5a9b38d91b2e4e71c83b4da0d6cd8d9b07983599b38e3935b1c78e0e9c7274ba41d6c6b06b9672c6b43b303acc751d274e8e907a59d2c6b41aecd874749d662e91d2cd83acc1accd99ad8f0ec4f31d1d88e966875a6c1e59d2c68e86bb31d1d2753a3a468eb4c3b34c741d3a3360f4b3635835d98b3a963587660753a8e93a7474835d4b3a58d6835d69b0e8e93acc5d23a59a1d660
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrlllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1ad363b1cdc71e386e3c3c41bb341b672ce583b41d367b0e3c4f61c720f5a0db366c1d81aec5d27662c6cd0ecc3ad313d2ce9635a1d476620d78b39635a0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1b339789cbc475a6c3a3a4eb4c5d20
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllrlrrllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.l.l.r.l.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x6ccd72e4e5c8e966c1d987669b0e86b97272c6cd0ecc3ad311d662e93b3160ecd360
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllrlrrlllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.l.l.r.l.r.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x6bd871e27b0e391d2ce960
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllrlrrlllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.l.l.r.l.r.r.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x766c36763cb9c3978e0379839b97278b907ac0e9e5e26f106ec1cde2e4f160f600e6f17272e40db1b93636cd9a1d87989d9ad0e3b3106d9ad03ad1b39dc9b907b06dcb3960f41cecd83d83766c1e01cf2ce581cd9c766c38ea4ecd1c7483ad603599b335b361d8762769ad0e8f311d4b3a583ad360f4b363587435d9a6c3a3a93ad31c748e966875987669a3a0e9d1d274b07a59b1b06bb31674b1ad0ecc1b335d662e93a96347661d6989e9674b18ea3b311b343ad360f4b3634740
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllrlrrlllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.l.l.r.l.r.r.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x72ce58d68
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllrlrrlllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.l.l.r.l.r.r.l.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.l.l.r.l.r.r.l.l.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllrlrrlllrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllrlrrlllrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllrlrrlllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.l.l.r.l.r.r.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.l.l.r.l.r.r.l.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllrlrrlllrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllrlrrlllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllrlrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.l.l.r.l.r.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.l.l.r.l.r.r.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllrlrrllll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllrlrrlllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllrlrrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.l.l.r.l.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x6b4cd99b36397278b9079b06b69ad0ec1b339672e478b3a583b360eb6358741d66c6c3a3ac4eb4d1d1d20f4b3a58d60
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllrlrrllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.l.l.r.l.r.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1b3375a1e1da27ac38f11d98b3a960
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllrlrrllrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.l.l.r.l.r.r.l.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x6cd363672c6b46d58d9ab06b9c1b3369b43b06cd363566ad46cb365c835b4da0d5ad8d6c1d81ad9cb1b343b30ed347435cb9396347661d698835d8b93b16366835763a3b13b361d1d23a59d2c1d69a0d69a6b4d399c6c9b38e36707638e4ec71c83ad8d6835cb396366c1d983666cd8e3b1c35b8761d8e0ec71d2798ba41e59b1b06b9672c6b43b303d2ce9631d476627598e8e907a59d2c6b41aeb4d1d1d27598ba474b360ecc0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllrlrrllrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.l.l.r.l.r.r.l.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1f17272c367638e70ec71ce0ee1f0738768f0dc03b1b671c9e38e40d9ad1ce39c71b8e1b363c35b1c06e72ce580f2cd86e3b1d9b073b07636b60dc1d8db64e5c83760ec6d9672c1bb0074de38f13c5e206d6366e46cdb0f0ec70db5a1d8770e036ce59b00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllrlrrllrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.l.l.r.l.r.r.l.l.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.l.l.r.l.r.r.l.l.r.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllrlrrllrrrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllrlrrllrrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllrlrrllrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.l.l.r.l.r.r.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1e2ce58d68
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllrlrrllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.l.l.r.l.r.r.l.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.l.l.r.l.r.r.l.l.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllrlrrllrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllrlrrllrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllrlrrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.l.l.r.l.r.r.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.l.l.r.l.r.r.l.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllrlrrllrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllrlrrllrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllrlrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.l.l.r.l.r.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.l.l.r.l.r.r.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllrlrrllrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllrlrrllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllrlrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.l.l.r.l.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.l.l.r.l.r.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllrlrrlll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllrlrrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllrlrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.l.l.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x73b93720f60ec6e5b8e1e2f1c06f380e766c1ec1d8f8be1c3978837980
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.l.l.r.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.l.l.r.l.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllrlrrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllrlrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.l.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1b363a59b0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.l.l.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.l.l.r.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllrlrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllrlrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.l.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.l.l.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.l.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.l.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1cb36358eb46d59ab5073b06cdad83b075a36ce364e71c720dd6c0d9b3672c1db01b3371c727638e4762ce960eb4d83cb363587435d8e393b1c748e9674b075987669b0e80d78e393c5c8e966c0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x6cd3c5e3872f8706d9cb1ad0ea3b313cb363587476620
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllrrrrllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.l.l.r.r.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x6b4d8d9b1b5b06b61adb0ec1b34da72ce583b60d735a1d81ad9cb1b343cc3b344f2ce58d68751d98835e2ce9635a0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllrrrrlllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.l.l.r.r.r.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x6b339e1e1e386ec3c3c70766c3a3a4eb4c5d20
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllrrrrlllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.l.l.r.r.r.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1ec38e4f1723a59b0de38e4f1c7886d69ad1cb4e5a075a36cd81b39672c36acd5a839b681bc5e278b90e7336399b0f19cc733980ec6d59b2e40d9b346ce66c6c9ccd8d9c0736b601d8b3a58d68d99b1b3361b8e3663671b06ce3635c70e66e1d86b6380d99ab39639672c0d699b2d93671c7239727638e41d69ac0e9674b1ad1b36363670d9b1ae0d69ad1b686cd873370ec0d99cd8761ad8ec1b335b1ad83b0ecd87406b9727638e472ce9606ccd6c71ce1ad8e3b11d8b93b160ecd3600
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllrrrrlllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.l.l.r.r.r.r.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.l.l.r.r.r.r.l.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllrrrrlllrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllrrrrlllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllrrrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.l.l.r.r.r.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.l.l.r.r.r.r.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllrrrrllll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllrrrrlllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllrrrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.l.l.r.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1bac3c3c4f61c788ea59d2c36cd5871d8e1b5a38e706d9726ce390db60ed1e0db3961b6c1b8f01b2ce5c8e59cb0db1ab535a6a0da69cda0d6c6b1b635b06b60ec71c9d8b91d2cd86b4d4e5a6b436669b26ccd8d9c06b335b1ad81ad363566ac6cb3960d6cd8035a69ce38dc70e71c6e383b1c762763a3b103a59b1ac6e38e70d9c70e6d1ba1ae1b363c0d99b361d876386b5a6b43b0f387406b97272e472cd80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllrrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.l.l.r.r.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.r.l.l.r.r.r.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllrrrrlll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllrllrrrrllr
