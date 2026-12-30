module

public import PeakReview.Proofs.BoxSmall.Part015

/-! Appendix B, small tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7764 leaves, numbered 123471 through 131234 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.SmallProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrrlrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.r.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x6b4dc7873c1cf0e7066cd8de3c3e0735a6b4763b00d9b1b358e74e8ec7600da6d8d9d8ec3c7601ad359b3b1e1e203ad1d6875a3d00d69d2cd3359b1b8ce6c1ad8d99cc1ad3999ce360d69ab6607a3d0f440d69ce3c3c4cda7378f086d366cf141e6c3ad6061ad356b4d5ce30e9ad983ad9875a8303d1e84
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrrlrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.r.l.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.r.l.r.l.r.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrrlrlrll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrrlrlrlr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrrlrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x6b4
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.r.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.r.l.r.l.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrrlrlrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrrlrlrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.r.l.r.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrrlrll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrrlrlr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x6b4f4599d63ac3ac760c74b3a58cd99b1ccd86ce39c3671c1d3a39c39d1e01aec761d8f063666cb93671c8d9a06bac7614d9a66cd8d70d6c7835b1ad86b63c0f47a1e8835e3c29ab9c7274e391a07a3d0f446ccd8dab51ad35a35a6b41b0e66c6d58d699d3a0d83a74569ad35a35c9ae43ac758758eb037074e8ad35a6b46b4d68763b0ec781b80eb361d9b075a3ad00
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrrlrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.r.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1ba7433636ad46b4d68d726b906c3666c6d5a8d69ad1ad35a0d83a74569ad35a399c9cce43b31d987663b3037074e8ad35a6b4733939721d98ecc3b31d981b80f4e8ad1e9d15a1d68eb40
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrrlrrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.r.l.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1d75a3d0a3af150eb47a0
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrrlrrrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.r.l.r.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x763d0aeb1d614db1bcc1b63d06e37436c781e8b1b4d8dab5396ce078369b1b5672c3c0d9b1b9c738738e7036b5a6b406cd8e72cf186dd300f8bc4cdd261d5b307574ba4c3ad9803d1e85758eb0a753a3a4e9d1d233666c7368f06cd8d9c1b336366c6d8366c6cd81d6c3ad0eb47a00
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrrlrrrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.r.l.r.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x79b0ed83b476833b31d98758eb0639be1f01cf360736c3b60736c3766c0db1eb01d3acc3a743a747a06e33c63719b8c36c71b66d4386d8e36b61c0d69b363361ad3666c1ad3678c66c35a6ccd803ad87a1e8f419d98ecc3ac75831ad98ec3b1d0d6cc761d2358d99cc6cce61b38db1c3671b381ad366c35a6b60d69ad874d6c00
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrrlrrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.r.l.r.r.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.r.l.r.r.r.l.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrrlrrrlrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrrlrrrlrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrrlrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.r.l.r.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.r.l.r.r.r.l.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrrlrrrlrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrrlrrrlrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrrlrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.r.l.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.r.l.r.r.r.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrrlrrrll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrrlrrrlr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrrlrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x6b4
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.r.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.r.l.r.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrrlrrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrrlrrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.r.l.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrrlrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrrlrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.r.l.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrrlrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrrlrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.r.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrrll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrrlr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1ad356bc598f2ce58c3a7660e9d9a61d3a0d0d69ae966c60d69ae9d47a1e8f41874eb3034
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x738ecd1749d8ba43671ce386e38e71c1b3723b1c789dc38ec439cb4e5a399cc73360366b473566ac0d9cb1cb361cd5a9ccd8d906cce6b40dc9b91db0e8e93b317486ad4d5a8db1c6cc6cce61cd68e3670db1c73806cd6371b2e4dc71c81cb39635a356a6b4d473363670d9c71b8e03666d3672c00
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrrrlrllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.r.r.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x6cd8ec70d9b1b360da736c1ad366c0eb47a1e8f40d69ad1ae635cc1d63ac3ac7580f1e1b86e3874ec3c371e06b698ec3cc4eb31d1d21ad35a397272d0d9c6d8e1b38d9c1cce39b470d9c6ce00
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrrrlrlllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.r.r.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x738e70e6c763c0d9ce1b39d80eae951d6a1d68eb40d69ad1b398d9cc1d63ac3ac7580dc71cf0dc1b8f0e761e072ce58cd5a9ad351d8f0f1e03666b639672c0d666cd58d8766b03599b36366c366c7383c586b672c72ce581ae59e318ed3601ad35a397272e436e9d071b66ad4386d8e36b4706ce9d1d3a0d8e6b4d4d9b1b21c39b1c7366cb0e00
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrrrlrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.r.r.l.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.r.r.l.r.l.l.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrrrlrllll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrrrlrlllr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrrrlrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.r.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1cce6399d8c39c7386ce3b1c0d69d33b1e0cd86b4d99b07c787899b30eb3980d9ad35a1ae635cc3b31d980e671ccd8738e39c6c1b3639668dab35a60e69b683669b5a1adc0e59cb91a6d5a8d6c67363c06cce6b606b4cdb1ad0d6d806d8e67273391b33c63667300d99d8c6cce61b38ec70d9c6ce06b4d6c35a6b60eb61d6c06cd69ad0d731ae61d98ecc073363670e71b1ce38366d8761d8e1ad9a3b0ec7036c7339399c8d99cc6cce600
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrrrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.r.r.l.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.r.r.l.r.l.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrrrlrlll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrrrlrllr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrrrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x7638e70f361c78e0f361e1e3c1d9b90dc3b1c0
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.r.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.r.r.l.r.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrrrlrll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrrrlrlr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1e2f61c3c5ec3836678e371e0e71b8f03a751e87a3d01ad9b1d4b3a581accdc7b076386e3c3a707a2c3cb363606b397386e707a2c3738e966c0d73c3939c631d69b00
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.r.r.l.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrrrlrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrrrlrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.r.r.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrrrll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrrrlr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrrrrllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.r.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1b379c1e1d8ee4e5c837606f30f0e7726e41ec0371db0e3b18db56a1c78c36d4db21c76386d5a9ab96838f361c03bc4dc86e66c73361ce363c71ce00e71d372e4e71c8376836d9b0760e6f1c7278b907ac1b66b43c06cd8db56a1c7a31b6c38dc61b5a6a72d396838db361c39ab356a1c6d8e01bc59cb0d9ccd8e66c3c71ce1ce3600
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrrrrlllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.r.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x6ce761e1d8ee0dc1cec3c3b1d9b06ec039cb93968e6731cce603cbc4e5e21b56b47334e5a0371d68ed8370e6d8783b1b66cb06ec1b6d0f01ce5a72d1cce6399cc06f17278b90dad353969ad00
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrrrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.r.r.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.r.r.r.l.l.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrrrrllll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrrrrlllr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrrrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x72e4e5ce0
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.r.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.r.r.r.l.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrrrrlll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrrrrllr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x6ce766c1ec1bb343c1bce0f0dd68780
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.r.r.r.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrrrrll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrrrrlr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrrrrrllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.r.r.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x6e370dc73836786cdc0eb51d5a875a3ad035a6b46ce636730758eb0eb1d603978e1cbc706cf1e1e2366c79c3ce0f387700f2ce586ce71ce1ce361ce39c39c6e00d9c69ab5356a3ac761d63b01ad6371ce38e4dc71e38036c6cd8ec761d8ec07966c36738e70e71e0e71bb06d8f006cce5b38738e70768f0f4780db1cd8d6c78789d8e3a401ad35a3969cb436e9d071b66b4d68386dd3a0e36cd69ad0706d8e9d1d8ec0d8e72d3968e6731cce6070d9d3a3b1d81b1cd69ad1cce6366c0e00
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrrrrrlllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.r.r.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x738d9e0e71cf03b475a1da3b40d69ad1b398d9cc1d63ac3ac7580dc9b1d8d9d8ec3c7603b1b96ce1cbc700de3c31b3b1e70763b807670dce38e71b0e71c738dc00e6bc787c0763cbc70e5ce01b636763b0f1d80f386cdc78738f06e3c371e001ab5356b4374e8e9d071b66b4d68386e9d1d3a0e36cd69ad0706ce9d1d8ec0d8dad3968d9b1cce60783674e8ec7606c73969cb473398e67303c00
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrrrrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.r.r.r.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.r.r.r.r.l.l.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrrrrrllll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrrrrrlllr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrrrrrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.r.r.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1ce39c399cc371b8738e7035a6ccd86b4e7c19b0759b30eccd980d9ad35a1b398d9cc3b31d980e5b272e706cdc7386cdc1b8e70d9e036b4d68d69ad03738e4f1c721b566b4d40e71b38e70e78721b5a6b46b4d681cd9a36cd580d9b370e7839b87381b8d731ae61b398d9cc06f17278b90dcb4e5a399b1ccd806cdc8e719e88db51ae635b0d9ac6cd80d9ad1b356a6ce36401b56399c9cce46e33c63719e300
  decide +kernel
