module

public import PeakReview.Proofs.BoxSmall.Part048

/-! Appendix B, small tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7509 leaves, numbered 380042 through 387550 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.SmallProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x6f1e1f0371b39c367383b879c03b386e71c738d86e38e71b8036738e6e0f1d81b36367386cd9c1e70ece01e5e8e1cbc436738e70ec71cc39c7387638e70036c6cec761e3b01e70d9b8f0e71e0dc786e3c01af1e1f0366c763ce0ec7603cbc4dc86ce71ce1d3c3b1e0738dd839b1d3b000
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x733371c73a3d81e38dc7a074ecd30e9d43a751e80d6e4d8e9674b03666da3d0ecc70dc7876383668766c6c0d99ce371e0e5cf03d1e87a21b671b341ab71e1d2738e468eb4d03a75a61d3a1d3a8f40
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x766c36763b939720dd839b9672e41ec0ec79789cbc41bb07372e4f160f600
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllrllrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.r.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1bc71b8f0738dc780d9b91d8db0f38766c0de3c3e06de81dc9b90db356a039b47636d4dc81b4de88ee4e1b56b46ce366c003b361b39d878763b0dc1cec3c3b1e6c1bc00d9b8f0ec70dc7874872d9397383678f0f11b74e81b97272e436cd69a81b34db0dad1b66ac06d374e88dcb3961b5a6b46cd8d9b00d99b346cd639ab365801d9a371d8ed0dc39b8783b1b672c1bc1b6c3c00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllrllrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.r.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1add1e1cf30f6078e39d1ec039c798e3b1c36d4dd071dc3836c6e1dc3c1bc761e3c0dc3b361e00ee4dc8739c6c78e39c1ce3c3b1c7380367372cd0f60dcd1e0e747a1d98e06cdb236b4cd69d071d6c386d68e36c70735b1d8763c0dc36cb3961b8366bc46e1b68f006e59cb0d9ce39c39c70ec71b8738e00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllrllrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.r.l.l.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.r.l.l.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllrllrlll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllrllrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllrllrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1cb939788
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.r.l.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.r.l.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllrllrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllrllrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x6cde70787ad0e1bb0f0f61c0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.r.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllrllrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllrllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllrlll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1f17b0e1cbd10e71d9c39ce38e71b8371e1ce3700e9e5c9b903cbc70e5e21b39c7387638f1c1ce39c3b1e1d8f00798dce39c70f1c6e3803ce1b371e1b8f06e3c371e8073b9372079726e436738dd839b61d8ee036c6ec1cd8e79c00ec6f1c6e3c1e2f61c003cc6b761c73b360f607b0e379c1e00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1e59cb0d9e63ce0e783b1da1b83b1d9b906ec1d8db3960de00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1b39dc9b07b06dcb360f073b383d0dd68780dc9cb91b39c6e1d8e39c1cec3c3b1dc1b80dad35a3969cb40f2e4e5e21b56a6ad680d9d8e39c39c783ad1da1b87370f01b5a6b472d39681b97278b90dab35a6a03673b0f0ec79b06ec0de61e1d3b93720dd806ce6731cce61dc38f18db61c78c079789b90dad3968e66c733601ce3b1b66cb06f06db43c1d372ce5c83da0db5a1e036c73398e6730db61c78c6db0e3660378b3961ce5a6b47336399b000
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllrrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x6f16ec3c1e2f61c0d9b1dc9b90dab5a3572d03b1e6c0de38dc70f1c6e3c06d69ad1cb4e5c81d9c36cda80ee4d86e66c73361ce38e71b01d8ecdc81bc5ec3878bd87039cce6399cc39c731d8e3980f386d96a6cb67000f386cde1e1d8ec3706ec3c39dc1e00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x6ec38dd68783d871ec383b3631d1d989d698e8e90
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x7b33b877078ec187576c3b43b1e83075e3c28ebc785067b361d9b30768eb419d9c3b383ac75830f667a330f8f0f833a7474e860eb475a0cece1d9c1d63ac183da3b42bad1d6851eb475a15d68eb42830f5e8f43d130eb50eb51e833f1e1e3c19d3a3a7430f8b33a5d260eb475a0cece1d9c1d63ac187ad9875b075a8f419d9c3b30eb1d60c1eb475a1675a3ad0b0fa3d0b3ad1d6858183d68ed0f47a0ceb475a1d68eb4187d1e87a2675a3ad0eb475a0c0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x7c333b879c1d8ec18d9b1b4e6f860da735e2c0d9ba1b4db01ce3c39c6e0dc78738de0357a29b38ee1db0770ee0356a6cb66c1d9c3b383b361d9b007c2ba745397386e476c3ad83b61da06b4d68d9b1b3983b387670766c3b36006b4d9e3b0f1e0738d9c39c7383b475a1da3b4035a6ce3b1e878f0366c6ce61b36366e075a3ad0eb475a000
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1acf1dc1e3c18d9b370d9ce839e1b3701e38dc783c5e3835a6f8639c770f383b1d806b53678ee0f1e06cdc8f38767079c3cd801b4da733b1d878f00d69be18d9c763b0ec76000
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrrlrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrrlrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrrlrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.r.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x738d8e71ce0e71e1ce39c0dd87c19cc6cd8d9b1d8f06cd8f38781cd8e760e6c7636c039ad35a399cc72e407635b0ec760ce636c9cb646cd8db346c366c6d8e0d9b1bc58dba41b36399b601cd69ad1cb935c807c3337a18dc9b1b39b4369cdb0366d86d39b406d4d5a8d9cc6ce61b3670d66ce00f1d878f066e9d0c72e70e5ce0da6cdd2c1ad359cc1b4e6d0da6b60366b4d686ce636730d66ce1acd9800
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrrlrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.r.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x6e4dc8e6b1d8dcf0dc7839c73c01b3998ec6cdc7874e1cf0e70073639bc7386f00e6b1cd9ce33c600
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrrlrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.r.l.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.r.l.r.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrrlrrlll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrrlrrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrrlrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x738e783c7383b47684d9ce1b39c1e70d9ce075a3ad08
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.r.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.r.l.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrrlrrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrrlrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x7c33b1d84d9b1b39c1d8ee0763ad08e66d8de60e6c74ee4d80dc6e86d8e7980738e71c3c71b8e0d6731b36786e37073c36780e6b4d68d9cc6ce601b3398d9b8e70e71ce0d9ce1b8e701cd69ad1b398e673006cd8d738e783c7381b36731b3986ce70d9ce00d66cc6cd9b86cdc1cdc366e039b1b398d9cc367386cd9c000
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.r.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrrlrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrrlrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x7368e7726c0e6bc78474dce3939c72036c73cc1b639b6680ebd1661ea1e8f40
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrlllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x7662ce9635a371c7278e391d8b3a586acd69a8d99b1ccd86cce63666c06b4d36c6ce581cb36358d9ab1b2e4d9c720d6cda07638e4ec5c8e9668e5a72d1cce6399b06cd8d9c35a70d6c6b61ad3b00d666cd96397272e40d69b1ab53671b2359c7274e3906b69ad01ab66c73873a39c1a35b39635a0d6cd31d9835e8f0f44c7966c686b53b300d676c3a3b13b361d1d88ea59d2c0d666ccda6b60ec3cd87435b363966c1d8766c3a0eb1d1d274ba41d9a6c0
  decide +kernel
