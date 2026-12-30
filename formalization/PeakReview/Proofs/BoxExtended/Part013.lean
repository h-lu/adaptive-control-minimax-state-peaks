module

public import PeakReview.Proofs.BoxExtended.Part012

/-! Appendix B, extended tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7894 leaves, numbered 100592 through 108485 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.ExtendedProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllllrlrrrrrllrrlllrlllll : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1ea32e3b2bab651ea14755b2858d9a69aba59a6b0ea3a93a963a59a0
  decide +kernel

theorem pass_llllllrlrrrrrllrrlllrllllrlll : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1aae653ab0ea98d8
  decide +kernel

theorem pass_llllllrlrrrrrllrrlllrllllrllrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1aaf5194d6b3435b29d0
  decide +kernel

theorem pass_llllllrlrrrrrllrrlllrllllrllrrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.l.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x6cd34d666b638e93a58d66875986b59a38754ba4754b360d5b34d0
  decide +kernel

theorem pass_llllllrlrrrrrllrrlllrllllrllrrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.l.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x6b669a3a3a93a96359a39b5a1e1b663878e391d2e4d86cf19e30dc763b0ec76036b46d966cb90366c6cd86cd8ec676381b3366b60359b31d372cd81cccd9c636b580d69b339672c6b41ad35ad307b28f501acd34e6da1e1b6386e8e3a47662e9396074b36358d9b1b1b356366c1ae6c1b3366d0ec1accd9a63b0ecc706b4e8e9360d5d2cd8d606caee1e853572cd358356ca7541b2bd878535b34d0d5b29d43d1836669ad669a3a3a93a963a59a0
  decide +kernel

theorem pass_llllllrlrrrrrllrrlllrllllrllrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.l.r.l.l.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.l.r.l.l.r.r pass_llllllrlrrrrrllrrlllrllllrllrrl pass_llllllrlrrrrrllrrlllrllllrllrrr

theorem pass_llllllrlrrrrrllrrlllrllllrllr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.l.r.l.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.l.r.l.l.r pass_llllllrlrrrrrllrrlllrllllrllrl pass_llllllrlrrrrrllrrlllrllllrllrr

theorem pass_llllllrlrrrrrllrrlllrllllrll : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.l.r.l.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.l.r.l.l pass_llllllrlrrrrrllrrlllrllllrlll pass_llllllrlrrrrrllrrlllrllllrllr

theorem pass_llllllrlrrrrrllrrlllrllllrlr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x7668e8ea4d8d98
  decide +kernel

theorem pass_llllllrlrrrrrllrrlllrllllrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.l.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.l.r.l pass_llllllrlrrrrrllrrlllrllllrll pass_llllllrlrrrrrllrrlllrllllrlr

theorem pass_llllllrlrrrrrllrrlllrllllrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x7b28f650b3d95e3c28ead942bd68eb42bad1d6851eb47a15d68eb42851f547a15f46575a3ad0a3b2bd1942858
  decide +kernel

theorem pass_llllllrlrrrrrllrrlllrllllr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.l.r pass_llllllrlrrrrrllrrlllrllllrl pass_llllllrlrrrrrllrrlllrllllrr

theorem pass_llllllrlrrrrrllrrlllrllll : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.l pass_llllllrlrrrrrllrrlllrlllll pass_llllllrlrrrrrllrrlllrllllr

theorem pass_llllllrlrrrrrllrrlllrlllrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1d3a3a63a7a61d3a0ec3678f0675a3ad0ec760c6e9748cd6d9a386ba61aec63b06b633a676386399ad8d683a66cd8c6d981d2cd69e61d301bc633ad1da1d8ec18e99e63a3a4d6d31d1d235d2c06b4ec5c9d2e46cd86cd8d99ace58d68366c7660d69b33966c6a1ad3b303d619e8c0d69ad3635b1d1d26b4e8e91b3601b3d30e743ad1d680d9d2c71d33b169d8b1b60d6cc35ad31d0d699d62cec58d686b661ad698e83a6749b6633a40
  decide +kernel

theorem pass_llllllrlrrrrrllrrlllrlllrrlll : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x6f4b18f30f4c743a67b18e8f3135a74748d6c1ad69c1b3966b1d0ec0
  decide +kernel

theorem pass_llllllrlrrrrrllrrlllrlllrrllrll : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.r.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x74b3a58d68d69a6cb4d99c8e59cb06b6986b5a6c3a1ad335b1c726b638e472cd60d6b4c35ad361d06b5a63a3a4d6b4c71d20d99d2ce9635a0
  decide +kernel

theorem pass_llllllrlrrrrrllrrlllrlllrrllrlrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.r.r.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1b3636366b6361d1d989b366c6c3a3b311d2ce960
  decide +kernel

theorem pass_llllllrlrrrrrllrrlllrlllrrllrlrrll : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1b63366b4c761ae63a1acd963cc35ac741d33a4d835b36358399d8b3a58d687660d9b1b1ad3b30da74367661ce0d9b06b66c6c1b33a59cb1ad0ecc0
  decide +kernel

theorem pass_llllllrlrrrrrllrrlllrlllrrllrlrrlrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1cdad0f0db31c39b5a1e1b66383b31749d98ba439b339371c721b6ad41b5a36d06cd9cb0db560db1b81b3671c9e30e6b4d68e9d036b46d9ab039b1cb361cd59b07336d01cb3635356a74c6c8d99b4da0d699b36351ae60d9b19d8cec7831b3366c6b41ad3366c635b300d9b1b1ce38dc70e78786d8e0ec5d2798ba40e9674b1ad1b3636c35b0d9b1c35a6c735b06b61cce6c3b035b34747626b5a63a3cc41b339672c6b40
  decide +kernel

theorem pass_llllllrlrrrrrllrrlllrlllrrllrlrrlrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1cdad0f0dcd870e6d68786d9b0e0f31749d98ba436cd871e386d8e36706d59b2d0e3b1c366b61c6ce06cd8d6c36d8399b0d9c6d86b60e59cb1ad1b56366c1b3366c1ad36369b435b00d9b1ac7338d939c71b30e972762e40e9674b1ad1b38d8d9c70e6c71ae1b38e0d6c71d89ae63a3b106ccd672c6b40
  decide +kernel

theorem pass_llllllrlrrrrrllrrlllrlllrrllrlrrlr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.r pass_llllllrlrrrrrllrrlllrlllrrllrlrrlrl pass_llllllrlrrrrrllrrlllrlllrrllrlrrlrr

theorem pass_llllllrlrrrrrllrrlllrlllrrllrlrrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.r.r.l.l.r.l.r.r.l pass_llllllrlrrrrrllrrlllrlllrrllrlrrll pass_llllllrlrrrrrllrrlllrlllrrllrlrrlr

theorem pass_llllllrlrrrrrllrrlllrlllrrllrlrrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.r.r.l.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x6b66c70ec36cc635b36361d86d98e0e9674b0
  decide +kernel

theorem pass_llllllrlrrrrrllrrlllrlllrrllrlrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.r.r.l.l.r.l.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.r.r.l.l.r.l.r.r pass_llllllrlrrrrrllrrlllrlllrrllrlrrl pass_llllllrlrrrrrllrrlllrlllrrllrlrrr

theorem pass_llllllrlrrrrrllrrlllrlllrrllrlr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.r.r.l.l.r.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.r.r.l.l.r.l.r pass_llllllrlrrrrrllrrlllrlllrrllrlrl pass_llllllrlrrrrrllrrlllrlllrrllrlrr

theorem pass_llllllrlrrrrrllrrlllrlllrrllrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.r.r.l.l.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.r.r.l.l.r.l pass_llllllrlrrrrrllrrlllrlllrrllrll pass_llllllrlrrrrrllrrlllrlllrrllrlr

theorem pass_llllllrlrrrrrllrrlllrlllrrllrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x6ba7474e0cd9b359b0ec1aeb1c1adad1c35d3072d36c7876383b0e67272d1b8ce63719cc1b8e39c399b1b361b3635a036c66acd96c8e59cb9035d8b471ad353666c7330e71c9ad8e3907335b1ad01d3a3a4d6bb1d1d38386eb186b74b463cc03b19b98e8ec4d9b4d87476235d2c0f4b19aec63b0dcc743a66acd963672c1ad9a1ada6c3a0d67a63a3a41cce59d2c740
  decide +kernel

theorem pass_llllllrlrrrrrllrrlllrlllrrllr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.r.r.l.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.r.r.l.l.r pass_llllllrlrrrrrllrrlllrlllrrllrl pass_llllllrlrrrrrllrrlllrlllrrllrr

theorem pass_llllllrlrrrrrllrrlllrlllrrll : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.r.r.l.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.r.r.l.l pass_llllllrlrrrrrllrrlllrlllrrlll pass_llllllrlrrrrrllrrlllrlllrrllr

theorem pass_llllllrlrrrrrllrrlllrlllrrlr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x74e8e93b8c798798e83b0
  decide +kernel

theorem pass_llllllrlrrrrrllrrlllrlllrrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.r.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.r.r.l pass_llllllrlrrrrrllrrlllrlllrrll pass_llllllrlrrrrrllrrlllrlllrrlr

theorem pass_llllllrlrrrrrllrrlllrlllrrrll : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x6cd6bd1e830d9aec60eb475a0
  decide +kernel

theorem pass_llllllrlrrrrrllrrlllrlllrrrlrll : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.r.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1ad366c6b5a61ad8e86b4d6b4c35a741e8cf186cd8d6cc74749ad3a3a472cd86ce3670d9c6c35a6ce1acd70366b61b3875b0f40366c6cd8d8d9c71b26b38e472d36035a6ce8e4f46364d9ccda1b35b0759b0eb60768f421ad366c69b38e4f618d903b3d1961d6cb075a3ad00
  decide +kernel

theorem pass_llllllrlrrrrrllrrlllrlllrrrlrlrlll : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1d96763ad0b0eaceb47a160eb475a0
  decide +kernel

theorem pass_llllllrlrrrrrllrrlllrlllrrrlrlrllrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x6b4d9d4d9e321b3666cd8d9079ac3acd96075a3b426ce6c763b09b64366cd8ec784db20ecb3587659b03ad1d68435a6cd6cd8d0d9d983ad961eb03d19366cd8d936c86cd69a9b41d966c3b2cd81d68eb420
  decide +kernel

theorem pass_llllllrlrrrrrllrrlllrlllrrrlrlrllrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x6cd8d66cb1b8d9ce393671c81b3658e66e39672c06b4dad1b3c678c0d69b3366c6cd806cd6d8c367a60ecd875b01b38e6b4d4d69ad070d9c6d59ab50e0d69b3c9d1d8ec0dc1ad36c74cec61b80d9d33b1e0ce61b366c6730766c3b3600d9b1d8cd9e318d6b4d60e66cd8c79835a6b66c6c1ad3b303674727a30e671b5b0e1cce36c706b4db1b361e0d69b368e06cd6c6730d9b3360ecd8766c00
  decide +kernel

theorem pass_llllllrlrrrrrllrrlllrlllrrrlrlrllr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r pass_llllllrlrrrrrllrrlllrlllrrrlrlrllrl pass_llllllrlrrrrrllrrlllrlllrrrlrlrllrr

theorem pass_llllllrlrrrrrllrrlllrlllrrrlrlrll : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l pass_llllllrlrrrrrllrrlllrlllrrrlrlrlll pass_llllllrlrrrrrllrrlllrlllrrrlrlrllr

theorem pass_llllllrlrrrrrllrrlllrlllrrrlrlrlr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.r.r.r.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1b36399ce3a70d9e1b4e0db0366c6b9674b1d035a6cd8cd9e1b387c3c1b21ad36672cd8d40f47a1d68f40
  decide +kernel

theorem pass_llllllrlrrrrrllrrlllrlllrrrlrlrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.r.r.r.l.r.l.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.r.r.r.l.r.l.r.l pass_llllllrlrrrrrllrrlllrlllrrrlrlrll pass_llllllrlrrrrrllrrlllrlllrrrlrlrlr

theorem pass_llllllrlrrrrrllrrlllrlllrrrlrlrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.r.r.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x6b4
  decide +kernel

theorem pass_llllllrlrrrrrllrrlllrlllrrrlrlr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.r.r.r.l.r.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.r.r.r.l.r.l.r pass_llllllrlrrrrrllrrlllrlllrrrlrlrl pass_llllllrlrrrrrllrrlllrlllrrrlrlrr

theorem pass_llllllrlrrrrrllrrlllrlllrrrlrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.r.r.r.l.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.r.r.r.l.r.l pass_llllllrlrrrrrllrrlllrlllrrrlrll pass_llllllrlrrrrrllrrlllrlllrrrlrlr

theorem pass_llllllrlrrrrrllrrlllrlllrrrlrrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.r.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x7a33b1e0ceb475a1d8ec18d798e8e9d071d33669b34d686f1835ad66c3b0366cd66b0ec1adac703c78768ed06798f30eb1d60c72cec747623a399a6cd1b8cd98d99b0738e70d69ad86b4e01b3d1e833cc761d63ac18db19ab53999b239672e403b1d1d3a1ad35bc630d69ec600
  decide +kernel

theorem pass_llllllrlrrrrrllrrlllrlllrrrlrrrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.r.r.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x74b935d8c7a61ec63b03b0de3c19ad35a3cc7983c6763c07633669cb4d686b9c73807963359b1b34d9a1b3c780e66b35a6b0dcb901da3d0ec75a0ceb1d61d8eb063b1d1d386cdc635ce835d8c6e606e9d1d3a078ce63c6730db271b6c31b538db618366c6b86b635c1ad3b19b835a7633600f61e875a3ad067663b30eb1d60c74e39374c6d86d8ec0f4b0e6731cce61b4cdc636d866cc1ae3c35c70d69ccd86b4d9b001b63cc3b1d0d9af47275a3d8186b4d72cf61e8300
  decide +kernel

theorem pass_llllllrlrrrrrllrrlllrlllrrrlrrrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.r.r.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x7a3d0ec760ceb475a1d8ec18
  decide +kernel

theorem pass_llllllrlrrrrrllrrlllrlllrrrlrrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.r.r.r.l.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.r.r.r.l.r.r.r pass_llllllrlrrrrrllrrlllrlllrrrlrrrl pass_llllllrlrrrrrllrrlllrlllrrrlrrrr

theorem pass_llllllrlrrrrrllrrlllrlllrrrlrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.r.r.r.l.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.r.r.r.l.r.r pass_llllllrlrrrrrllrrlllrlllrrrlrrl pass_llllllrlrrrrrllrrlllrlllrrrlrrr

theorem pass_llllllrlrrrrrllrrlllrlllrrrlr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.r.r.r.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.r.r.r.l.r pass_llllllrlrrrrrllrrlllrlllrrrlrl pass_llllllrlrrrrrllrrlllrlllrrrlrr

theorem pass_llllllrlrrrrrllrrlllrlllrrrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.r.r.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.r.r.r.l pass_llllllrlrrrrrllrrlllrlllrrrll pass_llllllrlrrrrrllrrlllrlllrrrlr

theorem pass_llllllrlrrrrrllrrlllrlllrrrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x798e8e9d0e9d66ba47074eba58c0de8e0
  decide +kernel

theorem pass_llllllrlrrrrrllrrlllrlllrrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.r.r.r pass_llllllrlrrrrrllrrlllrlllrrrl pass_llllllrlrrrrrllrrlllrlllrrrr

theorem pass_llllllrlrrrrrllrrlllrlllrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.r.r pass_llllllrlrrrrrllrrlllrlllrrl pass_llllllrlrrrrrllrrlllrlllrrr

theorem pass_llllllrlrrrrrllrrlllrlllr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.r pass_llllllrlrrrrrllrrlllrlllrl pass_llllllrlrrrrrllrrlllrlllrr

theorem pass_llllllrlrrrrrllrrlllrlll : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l pass_llllllrlrrrrrllrrlllrllll pass_llllllrlrrrrrllrrlllrlllr

theorem pass_llllllrlrrrrrllrrlllrllrlll : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x6e4bad1d1d49cb0dd1c74ec37072dd1c1b9363668dc71d38e1cb711ab59ac3a3a4ea583666ce358359a6e33939636686b598359b938d987586b598c0
  decide +kernel

theorem pass_llllllrlrrrrrllrrlllrllrllrlll : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x7725b26ce366e0de0f4643acd369c749b1b20
  decide +kernel

theorem pass_llllllrlrrrrrllrrlllrllrllrllrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.l.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1ad369ccd90d69ab669a83b47a8335a6ce3b1e136c86b4d5a9b1b26d907568ecad0636d1c75272c72cd1b3966c36b60da6d0d9ac6d86b60da6d46e1ab6383599b2cd8c7661ad6631cc0
  decide +kernel
