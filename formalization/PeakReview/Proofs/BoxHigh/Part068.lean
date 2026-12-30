module

public import PeakReview.Proofs.BoxHigh.Part067

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7377 leaves, numbered 527204 through 534580 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x7379c0e7a0ec6c9b38e391e70e670d6d1b483b1b27338e47635c3ad1acc1ad3966a0f31ad6c1b998e666c1bac3a6b41b62cd96359b1a9acd06b6334d963669a9b3435ad03c674db0ec6cc3747381bac3a6b0f1b835969ac6b34d6078dc370d66c6cc734d839b1ac734d86b34d9a035a72cd1c726d68b1b2cd58d669ac36b0dad1359a6cd1b1b20
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x798d7a3767039bcc037379837073d0f0ee3878cdac1ad69a369a6c1d36b0ec6b403771874d6e8e70e700de61d8d6b681cdd9c0738e3936d168d6da1ad89cce3636906b8d935b19c8eb61b38c78cda3690d66ad079a6e0dc786d0f19ad351ad34e0f26b561b636683659cb1ab38e4d5836a59cb1ace39359a1b581cf43c3b31ccd86b63661cda39b03cc6b61b63661ba39b06cb358d669ad03747361cd86b34d9a3669b06b363668e69b0d5a6cd00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.r.l.l.l.l pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrrlllll pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrrllllr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1cdf1c0e7a0f3c3706e3c366b1b39a078e3a71d8d91bb0f31b380de1d8d91bb0e9d81acd3659cb01f1c399b8ec6a3d1bc035e8e9db039bb01cddc0e7a0dc726b8cd1d636635b1b200f8e1ccd9b1b3981ccde1d351cdd80f1b8737606b3539a6cb01d8d7370e7a03cde60dc1bc3c3b1b26b8e474f0ec6cc01b363678e436b435ad18e59a6acd961b1b48f1cc7376072cd366cb06cd4da6cb0d876364e671c8f31ae1b6364359acd0d69cb34700
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.r.l.l.l pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrrllll pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrrlllr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x734d58e99e390d6b4356b463966a6e334da586d1b48de1d8d987a39da072cd365a6cb072cd63669b2c3686b6369366c71c8ece1ce3878cdad0d6d1835a72cd0d69cb351c0d5a6cb3960
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1ae6ec1cdd039bb06e1b3658ec6a6b8e40de87876399c35b46d88e9da1d9e0d9e1b01d370ed86e2377079c399b039669b8b36580ee3c1e38de1dc3711bb0f31ad8073379c1e6399ab681ba3a79b1b80379874db4d81cdf1c07336364d9b471c8d6cd86cd8e1b8f0da8dac403672c78e4d99a1b586d689acd369672c3636476358ed1b48dd879c39c703569b4b3960e59a6cb36586c3671c726b68cd1ccd6d0d6d18e69ce1b46d21acd5a1ad359a380
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.r.l.l.r.l pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrrllrll pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrrllrlr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1be383cc6b9b1cd80f46f3d0dc03c71b34d9b06cd366c361b39a3c6c359ab435a6cd1c1b39cc7360e6c7361ad366839bc1bc1b3963c726b341b3658e99ce436b00e66cd39b073639b0da873639e0d69b350d69b3587079b1b8371b86b4d9b0371e1b4d8d9e3906cd8d9e350d6b406d2ce58d69b3471c9ad68b40
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.r.l.l.r pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrrllrl pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrrllrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.r.l.l pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrrlll pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrrllr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x798d9e8e9e6c6e039be38035cddc780e6f301cde60de83bc3c1b8f0e69b1b3c6c81e38de1dc37186ec3b1ada03761d8d707a376c06cb358d99c9b4b01e6399bb0e9e0e6ec035e3767039bcc07379839e83b46c9ce38d91e70e670d6b686b63000e79e86e0771c3c674f3760dc0ee3878ce9d68766366c1ba39c03791cdcf0f000
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.r.l pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrrll pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrrlr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x798d78ddc780e6f300dcdf1837073743c3e3878cdd9c1f1c399b606f30e9b9a6e006b79874dcd8dc073740f46f38e073c1ad69cd839a7361b0e71e1acd46b4d4e0ee31e33561ad63668074dcde43703b8c78ce7474d61b8d800
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x7337c70798d9e8e9da6e039be3801e8e79e86e00f61d3cde60dc0737c701ccdd8798d707a37700f473c1cddc06cb3963c726e2c0e6f381cdd81b68db136786c6c8ecf0738d873356d0d9b4701dc3718e71b1b48f31b3686b69cd0da6c7035a6cb396037379837a073d0dc3b86c9ccd8d91d36c3b361b38e01b8f0f31ad9b41b9b1ce0e71b86d606ee3c0ee3c1e335a6cd8039d9b0771e0f1c6d681be383cc6b9a73601b4d8e3936b163c71b586d689b34e6c3636400
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1dc783c71bb8f03e3878e366d1b3a680de61d8d737839bb000
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.r.r.l.r pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrrrlrl pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrrrlrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.r.r.l pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrrrll pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrrrlr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x73798370
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.r.r pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrrrl pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrrrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.r pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrrl pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.r pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrl pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.r pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrl pass_llllrrrrrrllrlrlrrrrlrlrlllrrlrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.l pass_llllrrrrrrllrlrlrrrrlrlrlllrrll pass_llllrrrrrrllrlrlrrrrlrlrlllrrlr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1add1bb8c1cf03c6e86e1b9b1ce0e6c786cd350f19b2d1ab360e9ad874d603719d35ac3b1b30dd1cd81ceb0ec6b0f1b8359a6b1b361acd8d603cc6b71cd87360739b1cd839c786cd8d9a039733639b06cd8e70d9a6a1ce38d968d969b0766399b0d69ac1b34d4d58d59a3666b0d9a6b1b341b34d4d58d59a3669ac3669ac6cd0d669ac6cd3606b34d6366c359b1ac3669a6b360d9a6b1acd86ad90738e6c3c6c366c6b1acd83669ac6b361acd8d98359b1b346cd351b34d4d80
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1ba39e787039bb03c674dcdc3c0f8c72d9b1cd03746eb01be30e9b9b1b03c6e839c71cd36366c1cd36366c3669b21b36398d99a365a6c1b9a68e666c366c6cc07374370dcb4733361b3361d35a39b03b31ccd586b63661ce8e6c1ab3358d68d66c6b01e78783719d358e6c371cc0dc6e39a366c1e3639b0d66c6cd00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.l.l pass_llllrrrrrrllrlrlrrrrlrlrlllrrrllll pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlllr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x78ce9bc6c6e07718e66cd3906e8e7603771874d734d078dd0738e366c6cd0d9b1b346ccd43669a6ac6acd0d6ac6b361b34d603c6e86e1ae5a3966c3669ac3a6b1cd81e58d9b0d69ac39c7360d9a6b1b346cd3580
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrllrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1e635bb0e9b439b80dcdc3c1cf0e39b1b347336037c61d37363980e7587635a1e8dc1acd358d66c359b1ac1acd358d66c366c6b0d66b1acd81b363668e69b0d66c6cd0d66c6cd1acd41ce38e69b1b360e69b1b346cd350d9b1cc6ac6acd80f46e1cf06b4d6366c39b1ac1b4d6366c39b1b0d66b1acd81cd8d8d9b0d66c6cd0d66c6cd1b335073399b1cd0d9b1cd1b34d439b1c6ac6acd81acd6359b0da8da9359a9c6c8d9a6a6b1acc6ccd80
  decide +kernel
