module

public import PeakReview.Proofs.BoxSmall.Part033

/-! Appendix B, small tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7429 leaves, numbered 262831 through 270259 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.SmallProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrllrrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.l.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x6cb365c8e59cb0e6cd5a8366c736835b1ad1cd6c1ad83c71c9d8e391d2cd1ab535a6b435a6a6b3636701ad335b1ad81b34d3566ac6ace5835b360356b4c6b69b06b663b06bc598eb63435a7660397272e46ccd98d99b306ccdc63666cc399b1b636386cd8e6700d6c71d89d8e8ec4762ce961ad35a366726ccd0d99b1b3361b8e3663671b00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrllrrrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.l.r.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x6b4d68db4366c399b8760d9ac6b1b56366ac1ae706ccd9b43b03666b4d6c1d879b0e86b672c6cd83cc3b4d8740d69ad1b339366721b8cd98dc66cc39b3561c6d8e1cda38d980
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrllrrrlrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.l.r.r.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x72e4e5c8dc66cc6e33660d99b8c6ccdc61ccd8db1b35a6b41c399b1b63674c380
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrllrrrlrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.l.r.r.r.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x74d6c39d0e9d1e8335a6b46b58d6b074a39674b1ac6b4d4e5a6a366c6c9b38e40f19a66b4e8d6c760d1accd9ab1b3603d1e87a26758eb0eb1d60c74b3633666c6ce1b38d8d9c70738e70e71e01abb1d8763c18d99b2cd97236680
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrllrrrlrrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.l.r.r.r.l.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x6d8d9ab0d8e71c366d1b1b383566cb51b361b686cda3706b4d8db0d9b035b1b33986b63b06b6356d30d6c7980d69ad1cb4d6872e4d723666cc6ccd980d9c71ce1ad8e3b1c1d8e393b17486cd69ad0d69ad1b334d99a0366c6b86cd8e1b33635b0d6c781ad8ec3a70e9d87486b4d68d69ad0d726b46b366359b301cb39635a366ad46acd96c80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrllrrrlrrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.l.r.r.r.l.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1b3366366730db471b31b8e3660d99c6ce1b38d706ccd8d9b0d6c6b6036c6ad4d69ad0356a7338d91b2e4ec71c87366b4d40d99b1b386ce363671c1ae38e70d6c71d381d8d59ad35a06ce58d9b0e6d580
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrllrrrlrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.l.r.r.r.l.r.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.l.r.r.r.l.r.r.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrllrrrlrrrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrllrrrlrrrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrllrrrlrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.l.r.r.r.l.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.l.r.r.r.l.r.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrllrrrlrrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrllrrrlrrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrllrrrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.l.r.r.r.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.l.r.r.r.l.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrllrrrlrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrllrrrlrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrllrrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.l.r.r.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.l.r.r.r.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrllrrrlrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrllrrrlrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrllrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.l.r.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.l.r.r.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrllrrrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrllrrrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrllrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.l.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.l.r.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrllrrrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrllrrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrllrrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.l.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x6cb99b0d9c738e0e6c6e38e4dc71ce06d9ad35a0735a36d81ad39672c36cd58369b606cdc8d6c71e2770e3b10e72d3968e6731ccd80d9ad1cd59ab03672c72cd87356a73363641b336b4036c72e4e5c8e6731cce6039b1b363c3b1c35b61e1d8e0735a6b47339399c80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrllrrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.l.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1b9397239ce363c71ce0f1c6e1d8e39c06d9ad35a06e5c9cb90db56a06cf1c738738d87638e70e71e036cd69ad0372ce5c86dab01b39d878763b837073b0f0ec766c1bb00e72d3968e6731cce603cbc4e5e21b56b472d39680dc75a3b60dc39b61e0ec6d9b2c1bb0736d0f01ce5a72d1cce6399cc06f17278b90dad353969ad0036c72e4e5c8f19cc733980d9dc3e0e70ed1e1b83b1d9b073b07636b60dc0735a6b47339399c80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrllrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.l.r.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.l.r.r.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrllrrrrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrllrrrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrllrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x6cd8dab5356b41c79b0e1b566b4d438db4706e5a72d1ccd8e66c0f0ecdb21c39cb4d68e66c73360786d9b2c380dab35a6b40d9e3398e6730ec71ce1e38e701b6ad40da9ab51b66ac38dc70db471b38366acd9721e1b68e1cd6c3c36701b66b4d681b8e66c6ce1ce38dc7036d5a80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrllrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.l.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.l.r.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrllrrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrllrrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.l.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrllrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrllrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrllrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrllrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrllrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrlll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1b56a6b4d438dad1c36cd5871b8e0db1cb4d68e66c733607873672c386d8d59b2e43c36c70399a6c9b33636706b8e3935b1c7381cd9ad35a06b635b0db606ace58e59cb0e6cd583669b606ce3635c70d9b1d86b63835b1c762763a3a4366b4d6872d35a366731b3340e59cb1ad1b563566ac0e5c9cb91cb361b35a6a356a6b34d906ccda6b40366b4d6872e4e5a3666cc6ccd980d99b1ccd86e38e70d9c706cd8ec36c70d66cd8761d8e06d5a8d69ad1cb939680
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1db0e398db1c730db3561c76386d68e39c0d9ab1b3961b8738dc1b368dc35b072ce5c8e59cb0db1ab356a0d9a736835b1b1b635b06b6035ad351ad35a399c9cce40
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrlrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x6ad4d69ad0e5c9cb91b33663666cc0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrlrrrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.r.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x6d35a38d9c39c71b38366ac6ce586e1ce361b368dc366c0d699cc6b61ccd8ec1ad33698d7360d5b31d80d59ad35a1cb4e5a366731b33980e71c726b638e70762e4ec5c86d5a8d69a9cb4d680
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrlrrrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.r.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x6d8d69a9ad35a0d8e6b61c36c6acd5871cd8e0d69ad1cb939686ccd36668d99b31b33606e1ab3563566cb0d86ad4e5a6a365b26cce364370d69ad1b035a6a6b36367078cf11ce1ad8d9b0db606acd9723639c366c6d81acd8d9c35a6b61ce0f16366b4d6874ba439672e46cd86d8d59ab5039c72738c66b5a6361ad34da6b600d5a9ad35a1cb4e5a3666cc6ccd980d9c6cc6ce361b36363670d9b1b81ccdc3b0d6c70d99cd8761ad8e81b35a6b435a6b472e4e5c80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrlrrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.r.r.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.r.r.r.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrlrrrrlll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrlrrrrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrlrrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1b3393667237619b8c6e33660e6cd871b63873638d986cd69a8d9d8c36369b46c35b1b1b1ce36039b35a6b40e5a6b46ccd8d99b06ccd8d9c3671b1ae381b6ac0d99c9b3346e33663667307338d98d9c6c3666c6cd86cd8ec07366b4d681ab365b239672e436d80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrlrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.r.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.r.r.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrlrrrrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrlrrrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrlrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1b56a6b4d6838db35a6b41c36ad4d69ad071b66ac38371cce4e6723719cc6e33981b86e5a72d1ccd8e66c0e1b6399c9cce46e3398f19cc0dc39ab5399b1b21c0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrlrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.r.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrlrrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrlrrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrlrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrlrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrlrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrlrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1b56a6ad6838ee1c36b4d68e5a72d071d9b50e0db38e66c39c71ce3606db0766c3c1ce66c73398738e63b1c73036d836cb5396c8780
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x73398e6730db619e31b6c33718356a6b4d6872d35a3666c6ccd81b86b63672c361ab3563566cb90dc366c6c1ccd3968dc6731ccd83671b386ce386cd8d8d6c366c7039b35a6b40d59b2c72ce5c86dab0356a73363646ce3935b1c721cd9ad3506b4d68db600e6b4d68e5c9cb903969cb473398e66c1b8e3670d9c70d9b1b86b61b363c07356a6b4d680
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1cb4e5a399b1e339836ac6acd586c736386d368d8d9c1ab535a6a365c9b38e436d8369b46e0d6c6ce586ec1b8dc039ab535a6b40
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1d8d69ad1cb939720
  decide +kernel
