module

public import PeakReview.Proofs.BoxSmall.Part021

/-! Appendix B, small tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7263 leaves, numbered 169774 through 177036 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.SmallProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrrlrlrrlrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.r.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1d9b0ecd83b476833a7474e863b1c78f076363b1c1cec3a760ec6d8763b8078ec2ce9d163671b8dc1b3c371e0735b0e9d0f47a06b4d68d726b90d9b31acd987670ece00ec7859d3a2c6e370d9c371e1b3c0f467a235a6b46b4d686cd98d9ac3ae1d600d69cf0d9e0e71cf03d1e87a236731cce61b398d9cc1d68eb43ad1d6806b4dc7873c1cf0e7069cce636730d9cc6ce60eb475a1d68f4006b4d68e67272e43666dd3a0e1b336e9d0706b39d3a3a741c359ce9d1d3a0e00
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrrlrlrrlrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.r.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x770f383b1d833a74763a18e71e1ce39c1ce3c39c6f01ab53726c76c3cd83b876c06ad4d5ad0ecc7661d9c3b3803c78574e8a72e70e5ce0f361d6c1db0ed80d69ad1ad35a1d98ecc3b387670035a733b1d878f0396cd8738e7075a3ad0ed1d6806b4dc9b1da3d0f1e06cd8d9cc366c6ce60eb475a1d68eb4006b4d68e67273390d66dd3a0e1acdba741c1acd9d3a3a741c359ce9d1d3a0e00
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrrlrlrrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.r.r.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.r.r.l.r.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrrlrlrrlrrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrrlrlrrlrrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrrlrlrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.r.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.r.r.l.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrrlrlrrlrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrrlrlrrlrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrrlrlrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.r.r.l.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrrlrlrrlrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrrlrlrrlrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrrlrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.r.r.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrrlrlrrll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrrlrlrrlr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrrlrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x6b4
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrrlrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrrlrlrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrrlrlrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrrlrlrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrrlrlrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrrlrll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrrlrlr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x738e70bcd8766c135a6b45d98ecc23974de8f80e9e6c0f31ba6b4763b01d8db5396c809b2d99e31b33c610d9c6cdc1766c3b3609ad35a2ecc76611cb92d78e70f1e06cd69ad1d8ec07726c36ad68d9733601b39b86cdc1e3b80d9ad35a3cc7980de2f1c3c5e381b969cb47336399cc01365b3398d99cc20
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x72d9396ce0d9b4d86b4da6c1d9b0ecd80db1ad35a3cc7980dc766c3b0ec78372d939721b8770f03cc6d9c1d8ec1b7386f036e8e9ad03ce1e6c01cd69ad1cce4e6720366c6cd86ce366c1ad37a26c35a6ce9d1360ecd8766c06d8d69ad1e63cc06cdc8db2d9b0d9c6cd81b8766c3c1cd9b1cce61b398d9cc0dc36d4e5b21e06e71b361ce39c0dd335a6b40ee4dc86d9ab50366ce70d9ce0d9b86ce701b66b4d681b96ce1cb71c0db35a6b400e6b4d68e672733900
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r.l.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrrlrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrrlrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r.l.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrrlrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrrlrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrrll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrrlr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1f61f066c3d8ec3b1d83360eb475a0cf31e61d63ac18
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1ce371c39722d69ad1ab5a13996ce239c787638dc1ce371c16b4d68d69ad09cb9362d59b510
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1ccd8e66c39c6c738e70356a6ad46ce36cdad070d9c6d6b4d68383671ba744e1b38dad35a2701b56a6b4d681b8ed871e31b6d438f18764e3a70dab5271d380db35a6b406ad68e5a72d0d9c6dad35a0e1b38dba61c1b38dad35a270d9c6d69d1380dab35a6b40d9b1b6c38f18db61c730dad35271d4e1b64e369c06d9ad35a0136c73393972237272e46e66c73361ce3639c7380db60db93721b8367336399b0e71ce1ce381b6c1b672c370273969ad10
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x6cb670e71ce38371ce39c39c74e0e71ce1ce39c06d69a9ad35a06e71c738d8738e39c6e036cd69ad01b36a3671d8e1b38dce1c1b38da70d9c6e4e036ad4d69ad03678e398ec71cc3a71ce1e4e39c06d9ad35a0136c7339399c88e6c77272e436d83b1e0db2d9c39c6e381b6c1e6c3c09ce5a72d10
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x763b0ec760cd98e6731cce61ce39c39c7381ad3666c35a74e8ec760cd826cd69ad0d731ae610ec761d8ec19b31ccf18d99e30d9c76386ce3b1c0d69ad35a3b1d83361ad35a6b4763cc19b04d9ad35a1ae635cc20ecdc371ce0f82d69ad1d3a11e71d38738e9c1e3b05ad35a3a7420eb475a13666cc6ccd98758eb075a3ad08
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l pass_llrlllllrrrlrllrllllrrlrrrllrrrlll pass_llrlllllrrrlrllrllllrrlrrrllrrrllr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x75d35e8cb0e9d42c3f4542
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x75738d9c330f9c75250
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrlrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1cb36353672c9f0e3761e0f16ec3839c6cd1b8e39c78371e1ce3c0d6cc6b69ac1ad8f306b58d6cb0e9d601b3726e4762e93b1606b4ce71e1b8e1ce3c371c1d3a3a4e9d1835cb39635a046cd9c766c38ea486cd34e7707873b43c1cecd83d83766c1e06b97278b1ad0ecc3ad31235cb93963506ae5ec386e44dcc8d5bcc3c375a1c3972276641ab5e8b31d9a61d3a168f4b2d435d2cb1d608
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrlrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x6d36b0e9d983c4cf866763b43b1d831cb937239d1e84e6d873b81cdb0ec766e406d8de60e6c73b93601ad378666cdc367383b877030d69e33c4cd9ce1b35b076c3b6060878f0f1e0ced1d68768ed063c71ce1ce391a6d37a3e03ce1b65b272d9c0366e97621d68db2d4d9c6c80e6c763738d9c39c73806cd8e9cd9c738738e70035a6b9ad1ce1d68f061d35e2f13041e56e374371cf20c8f2cadb1cee70c1b639ae71981e3c1075a3d08
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrlrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.r.r.r.l pass_llrlllllrrrlrllrllllrrlrrrllrrrlrrrll pass_llrlllllrrrlrllrllllrrlrrrllrrrlrrrlr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrlrrrrllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.r.r.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrlrrrrlllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.r.r.r.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1d2cb3d166759d8ed0ec76830ebad1e87a3c183ad1d6831b34ce59b19cd8e760e6c7839b1bb06d8f603a751e87a3d01af1c7278b91d2cd81b335b1e1d89d8e8e91ac3ad3606acdc6ec1b63c17a28d78b92d435d3a3a4b1d581d3ab0e9d0e9d181aebc5987a1e8f418d5e59b18e8ecc4eac74748d605e8f42359aeb31749d62c6cd0ecc3ad312ecc590
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrlrrrrlllrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.r.r.r.r.l.l.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1b335b34c7661d49d4ea3a468eb4d83d2cd8c742
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrlrrrrlllrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.r.r.r.r.l.l.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x738d68de707874f2f1378837606f23c39dc91e81b34d8ec6cde70786eb43c1bcc3c3d61c06ecd81ce71d8ba4ec583b607637b0e3d1c3c71e20dd9a0db39672c1da06bacc74749d3a3a468eb30ecd31d0d74b3631d987598835e2e4f16366835766c6b43a8ecc4ecd8d8747523a59d2c1d69a0d5a74de38f139720f5836cd9b0782eb31d47491ae596a1aeb347474972c8eac0366e4dc8ecc59d4b035a6737a38e4f1720f60db35a1e0e6f1647a1d6a383b36361d1d49d5a3a3a41e59cb1ad02
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrlrrrrlllrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.r.r.r.r.l.l.l.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.r.r.r.r.l.l.l.r.r.l.l pass_llrlllllrrrlrllrllllrrlrrrllrrrlrrrrlllrrlll pass_llrlllllrrrlrllrllllrrlrrrllrrrlrrrrlllrrllr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrlrrrrlllrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.r.r.r.r.l.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1cb2d4
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrlrrrrlllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.r.r.r.r.l.l.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.r.r.r.r.l.l.l.r.r.l pass_llrlllllrrrlrllrllllrrlrrrllrrrlrrrrlllrrll pass_llrlllllrrrlrllrllllrrlrrrllrrrlrrrrlllrrlr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrlrrrrlllrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.r.r.r.r.l.l.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1d7a3d0cc3ad42
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrlrrrrlllrrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.r.r.r.r.l.l.l.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel
