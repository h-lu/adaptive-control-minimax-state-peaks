module

public import PeakReview.Proofs.BoxExtended.Part011

/-! Appendix B, extended tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7921 leaves, numbered 92671 through 100591 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.ExtendedProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllllrlrrrrrlllrlrlrrlll : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x79c2ed476ca139c6c738e61ce39c1e568ecad08e5d372cd0e7436b470e71c86e4d8d6cd8d9361b6c1d9a3b41b3668db4369b06d3a760d5a9b00dc71ce3741c756ca3d09ce39c39c74e0e6c73703b2b4756846e4e3a9668d96c9b91b34d8e393a580
  decide +kernel

theorem pass_llllllrlrrrrrlllrlrlrrllr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1b8e39c70f1c6f0dc0f33661d9b8c1ad359ce30d69b3366c603969cb473363c67307670ecc35a6d8cd86b4db19b00d9b1cde5837835ce86d836d1b365a6cb9078eb41b8d9ad0db01b36c8db619e31b8cd987356a6cd36438dad870d9ad871b8e00e71b8738e7073c370f1f073c075d30ed835a6b4cd9b186b4d6cc06b4d68f19cc78ce60ecc7661ad36c66c35a6ccd8072d9396e235b166b6638d0d5a9b2e51b336364e71c6b1ac80
  decide +kernel

theorem pass_llllllrlrrrrrlllrlrlrrll : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.l.r.r.l.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.l.r.r.l.l pass_llllllrlrrrrrlllrlrlrrlll pass_llllllrlrrrrrlllrlrlrrllr

theorem pass_llllllrlrrrrrlllrlrlrrlr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1d3b0e70ec761ce0f471bb0dc0
  decide +kernel

theorem pass_llllllrlrrrrrlllrlrlrrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.l.r.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.l.r.r.l pass_llllllrlrrrrrlllrlrlrrll pass_llllllrlrrrrrlllrlrlrrlr

theorem pass_llllllrlrrrrrlllrlrlrrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1ce3d1e0bb92f1c73c39e01d6b3c7878e01ae71ce1ce3c706ce9d874c0ecdc8dcb01fc23f243f191eb00
  decide +kernel

theorem pass_llllllrlrrrrrlllrlrlrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.l.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.l.r.r pass_llllllrlrrrrrlllrlrlrrl pass_llllllrlrrrrrlllrlrlrrr

theorem pass_llllllrlrrrrrlllrlrlr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.l.r pass_llllllrlrrrrrlllrlrlrl pass_llllllrlrrrrrlllrlrlrr

theorem pass_llllllrlrrrrrlllrlrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.l pass_llllllrlrrrrrlllrlrll pass_llllllrlrrrrrlllrlrlr

theorem pass_llllllrlrrrrrlllrlrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1b8ce70dc71cf0dc0e71c9ec70f30f31d80e66c73361ce363b1c7381d336b59a0d9bb0366ec1b37039726cb9c70738e4ed87b01b56a35a6b4798f301cd8d7638e9c0f1ad358e5c9cb901cb371b1b8e0d7a3c0db1ad358f279036d1e587359cac00d9b51b3b1d874e81b36366e1b86e361b3cb0e6b3560dc760e71cd86cd8039c69bc370dc6e06b6c7474e073398e668ec71ce1e38f1c0d9b86d86d8e1b9c723b0e9acd83a71cd83a71cd86b406cd9a6ce0dccc36a6ad91cb366c580
  decide +kernel

theorem pass_llllllrlrrrrrlllrlr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r pass_llllllrlrrrrrlllrlrl pass_llllllrlrrrrrlllrlrr

theorem pass_llllllrlrrrrrlllrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.l.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.l.r.l pass_llllllrlrrrrrlllrll pass_llllllrlrrrrrlllrlr

theorem pass_llllllrlrrrrrlllrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x763b0f31e60e78758eb40d9d3a1cdc0
  decide +kernel

theorem pass_llllllrlrrrrrlllr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.l.r pass_llllllrlrrrrrlllrl pass_llllllrlrrrrrlllrr

theorem pass_llllllrlrrrrrlll : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.l pass_llllllrlrrrrrllll pass_llllllrlrrrrrlllr

theorem pass_llllllrlrrrrrllrlllll : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x74ce9d0dc8d9c366c6d1cb3658d686ccd986ccd98d686ccd39669ac356a356a46b6636393a5836c6c6ce1ad34cd58d9a0
  decide +kernel

theorem pass_llllllrlrrrrrllrllllr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x1b38e63678e393c71cc1cd8f1d9b073b0736b4370763b360e760e6d686e01b66c39cb365a06cd8d9cb0da6e46b633935b31c748366d1b35a0799c9b0e674ece0dd0e6d61c37471c83b31b966c0e5b31b4e36a59b06b4d9ac06ce58e366b4e1d1b627335b1b0e8d6cc474b3a583699b36360da66b358d686cd9836669ad668e3a4e9636686ad6686ad668da03671b1d8ed0e70d9b1b0e9d8731b4d0d6c69b26d2c0
  decide +kernel

theorem pass_llllllrlrrrrrllrllll : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l pass_llllllrlrrrrrllrlllll pass_llllllrlrrrrrllrllllr

theorem pass_llllllrlrrrrrllrlllr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x6cd8f0d9cec1b61ae70db06cec3678e39c39f06e1b70e0371b59cb03c71b363969b62d073366c074e8e98d6bcc74748e1ae986bac635b00e71c6e33939d86c6cc8d9b4b40d6b9871b63b0db1399ad8d686cd86ce630d66b98cd06d8e366b1b40
  decide +kernel

theorem pass_llllllrlrrrrrllrlll : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l pass_llllllrlrrrrrllrllll pass_llllllrlrrrrrllrlllr

theorem pass_llllllrlrrrrrllrllr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x6da6e436e4d6c836cd86dc0d9acf1c78e06cd96e34738d3c71b01b366ce7036cd80f9c26b65ce361cb641e4db381f1c7c3c1e703673c363b1d8738371b1d3b0d80f38f1c3ce06b56cd1b5a00
  decide +kernel

theorem pass_llllllrlrrrrrllrll : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.l.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.l.l pass_llllllrlrrrrrllrlll pass_llllllrlrrrrrllrllr

theorem pass_llllllrlrrrrrllrlr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1ce39e0f3839b878dc0
  decide +kernel

theorem pass_llllllrlrrrrrllrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.l pass_llllllrlrrrrrllrll pass_llllllrlrrrrrllrlr

theorem pass_llllllrlrrrrrllrrlllllll : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x74b3a5a3a3b19e8cf18c6cd69c1ccd9b18e86b4d6b4d835a741ce8e4f460da674b3a58d683699d98b3a58d686b660d99a7aa32c6ad9a686ad963a0
  decide +kernel

theorem pass_llllllrlrrrrrllrrllllllrll : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1b668e8e9363663966c6b1ab363659ac1acd9a1ab359b0e86ad99a8e8ea46ad9a63a3a4d8359a74b34d60
  decide +kernel

theorem pass_llllllrlrrrrrllrrllllllrlr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1bcb9383760e9ad986e839c72356cd31d47526c3674f30dd0e9d9a1ba0d9c6ce0733b19d31b68ce986ce70d9ce01e5c9b0d6ccd98e5c81b336d1c749cb0d9b1b63398d99b0d9b1b20d6b1b3966c0764d78f08e9d9b03a9b3991b6b01ad3a8e936335a6b4d4da86b4d66c1d5a3d0636669ad8e393a58e9668359a66b4e3a4d8c6ad6683ad6687a0371c726c6cd1d8ecc37436d1c37471c8d6b3467272c0
  decide +kernel

theorem pass_llllllrlrrrrrllrrllllllrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.l.l.l.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.l.l.l.r.l pass_llllllrlrrrrrllrrllllllrll pass_llllllrlrrrrrllrrllllllrlr

theorem pass_llllllrlrrrrrllrrllllllrrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1ba6368da4e66b6361ad86b98c3a59d2c35b1ad1b6873361ccd8d61b3968d9b0ec6cd960d99cd8369c74d86b606ccd69ad0ec35b13666ce58d686b61ad988366b1b46cb35b1635a0
  decide +kernel

theorem pass_llllllrlrrrrrllrrllllllrrrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.l.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x6e38e4e786c6cc3a59d2c3b1e1ce1ce38763b60e70d9b86c1b366c3a3a4d99ad361d1d20
  decide +kernel

theorem pass_llllllrlrrrrrllrrllllllrrrrll : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.l.l.l.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x738e4d6c6d86d8e8366c397272d1b33663666c1ad35c359c3b361f00d6b1d1ab3658e59cb03674b1b46ad4d99b1b23599c9b073369b035a6b986b4e86b4d6cc35a741b361acdc70d66ce0d69b4da3706b4d9c0eb47a1d68f406b39635a36671c9b38e391d2ce96074b3a58d68d66c6c9ad358d69c1b360d99ad8d80
  decide +kernel

theorem pass_llllllrlrrrrrllrrllllllrrrrlr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.l.l.l.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x6cf1c738738dc39c6e036d69a836ce5c86db0371cb9371c721b6ac1cd68dd0371d8ec370f1d86e0ec761b87636d0dc06e3969ad1cce6399cc06e5c9cb90dab5356a06cd8db1c727370e3b10db1ad35399c9ccd0366b4735ab00
  decide +kernel

theorem pass_llllllrlrrrrrllrrllllllrrrrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.l.l.l.r.r.r.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.l.l.l.r.r.r.r.l pass_llllllrlrrrrrllrrllllllrrrrll pass_llllllrlrrrrrllrrllllllrrrrlr

theorem pass_llllllrlrrrrrllrrllllllrrrrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.l.l.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x7375837835ce1b60f61b397272f1078ecd81b8d9b35839b603731d8763a1cce9674b1ad0d6cc35b4c740
  decide +kernel

theorem pass_llllllrlrrrrrllrrllllllrrrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.l.l.l.r.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.l.l.l.r.r.r.r pass_llllllrlrrrrrllrrllllllrrrrl pass_llllllrlrrrrrllrrllllllrrrrr

theorem pass_llllllrlrrrrrllrrllllllrrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.l.l.l.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.l.l.l.r.r.r pass_llllllrlrrrrrllrrllllllrrrl pass_llllllrlrrrrrllrrllllllrrrr

theorem pass_llllllrlrrrrrllrrllllllrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.l.l.l.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.l.l.l.r.r pass_llllllrlrrrrrllrrllllllrrl pass_llllllrlrrrrrllrrllllllrrr

theorem pass_llllllrlrrrrrllrrllllllr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.l.l.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.l.l.l.r pass_llllllrlrrrrrllrrllllllrl pass_llllllrlrrrrrllrrllllllrr

theorem pass_llllllrlrrrrrllrrllllll : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.l.l.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.l.l.l pass_llllllrlrrrrrllrrlllllll pass_llllllrlrrrrrllrrllllllr

theorem pass_llllllrlrrrrrllrrlllllr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x1d98e8ee38798399d68ea0d74e1b0
  decide +kernel

theorem pass_llllllrlrrrrrllrrlllll : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.l.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.l.l pass_llllllrlrrrrrllrrllllll pass_llllllrlrrrrrllrrlllllr

theorem pass_llllllrlrrrrrllrrllllrll : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x6e35a68d9b0e71b1b8d836d1b4c6b1e39a3706cd635939b0da69b80
  decide +kernel

theorem pass_llllllrlrrrrrllrrllllrlrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x6b8e59a6b0d9be3b086d3c9cbc641e3c19ad37271da3b509ab5363ac758435a6e3371c363ab51d5aa135a6b46e8758eb083b9476ca0c36d86ac6d3a72e4e36435a6b59a0f18e35a738dc39c70f18f464d69ad1d3a1d63b086b4dc59b1a9ad35363641d95e328eab65060
  decide +kernel

theorem pass_llllllrlrrrrrllrrllllrlrrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1b35a6c35a6bcb1c1ad374c1f18cf63b0636c71e2e4dc672366c0ec67d18c7335b1b01ec3d0eb47a06b4d69cb4d478cf186dd3035a6cd58d6c36d80f63ac19e9d0c7336399b0e71ce1ce360f619db0c36ad474e8f31d807ac75833d3a18d966e38e46cd86d5a8d9b00ecb3a658759ab075a3ad00
  decide +kernel

theorem pass_llllllrlrrrrrllrrllllrlrrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x6b4d8d966cce472ce960d69b39c6f1e01ad366b723b01cf18ed8738ee1dc1dc3ce00d9f1d831aec3726e47b0e3b61e801db0ed83ad1d681ad366c770ee0ec7581b674e80d69b5365b23c78758eb036ce9d00f63b067a7431b939723cd8766c1e6c3b36036ad4793c8ecc76601ec760cf4e86365cce1b8e39c6c1e66c3b360eccd987666cc06d69ad0f2791d98f3003e3c2cec76161f1e1674e8b075a3ad00
  decide +kernel

theorem pass_llllllrlrrrrrllrrllllrlrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.l.r.l.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.l.r.l.r.r pass_llllllrlrrrrrllrrllllrlrrl pass_llllllrlrrrrrllrrllllrlrrr

theorem pass_llllllrlrrrrrllrrllllrlr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.l.r.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.l.r.l.r pass_llllllrlrrrrrllrrllllrlrl pass_llllllrlrrrrrllrrllllrlrr

theorem pass_llllllrlrrrrrllrrllllrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.l.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.l.r.l pass_llllllrlrrrrrllrrllllrll pass_llllllrlrrrrrllrrllllrlr

theorem pass_llllllrlrrrrrllrrllllrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x763ce360ee1d9ba4780f47876cc3b2d03cc74798e86ea740
  decide +kernel

theorem pass_llllllrlrrrrrllrrllllr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.l.r pass_llllllrlrrrrrllrrllllrl pass_llllllrlrrrrrllrrllllrr

theorem pass_llllllrlrrrrrllrrllll : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.l pass_llllllrlrrrrrllrrlllll pass_llllllrlrrrrrllrrllllr
