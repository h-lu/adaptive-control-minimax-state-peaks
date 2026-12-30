module

public import PeakReview.Proofs.BoxSmall.Part032

/-! Appendix B, small tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7995 leaves, numbered 254836 through 262830 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.SmallProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrllrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1b638d9c3671ce0d9ad8786ce1b63c370369ac73686b61cce70ec1ad36366c6ce5835ce0d6cd8760366b4d6872d3968d99b31b33660365c9b8e391cb93b161b56a35a6a72d35039c71b386ce38f1c1d8e3b13b1d1d21b35a6b43969cb46ccd98d99b01b39635a36ac6cd580
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.l.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrllrrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrllrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x6d69ad1cb4e5a0e36cd5870dab535a6a1c6da383673398e66c3b1c731ce3981b6c1b56a6ce390f06e399b1b26ce3639c7037439ad8780
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrllrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrllrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrllrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x738e70ec71cc3b1c738770e39c0e66c6c9ce38d9c1ad8e393b1c7621b635a6b472d39681ad8d68e6cd581cb39639672c36c6acd5a83667360738e371c39e1e1e383b1d1d89d9b0e8e90d69ad1cb4e5a1b3398d99a36c66cc6ccd80e59cb1ad1b3563566cb90397278b1b346ad4e5a6a3669b26ccd8d906ccd69ad80366b4d687339399c8dc66e31b8cd980
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x6b4d68d69ad0dc66cc6e33661cd9ad35a0e36d870e6cd69ad071b6c380
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1b6370d70d9b1e0d9b1b5b06b61adb0f035b4d68761e70e86b672c6b43cc3b310d69ad1cce4e6721b8cd98dc66cc39b3561c738e1cd8e36700
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrlllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x72e4e5c8f19cc7339839b56a1c6db0c736ad438dd861b35a6b435a6b46b935c83636c6b4d68e5a6b41b0d9ad35a1ad35a35c9ad06c6d8d59ab50d80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrlllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x6cce6c3b0ec70d5b4d68761e63a0e9d1d274ba4397272d1b33663666cc1b33663666cc366c6ce1ae36700e59b1ac6ad4d9a6c8d9726b8e3903b172762c6b472d353666c6ccd8359b1b386b38d6701b3366c6ce580d6ce58d87987663a1ae59cb18ecc3acc474b3473638dc6399c6cc366ad46c6c6cd8d86b6336366c0d6c73361ad35b06b4d99cc35a6b601ad363666c6ce1b38d8d71c1ad8e3935b1c762074b3a58d3671b31b38d86ccd8d9b0d9b1c1ad3b0e70e9d87380d72ce5c8e59cb00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrlllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1ab53969ad0d9c7386ce386d8e35c3671c0db35a6b40d6c72ce5c86dab503566ac6ce39371c721b66b4d681b35a36d80e66c73361ce3639c6c1b358dad0d6c366e1e0da6c73672c1adc1adb43b01d3969cb473398e67301b396397278b0e6b4d4e5a6b406cb64e671c8ec71e27638e90e72d3968e6731ccd80d69ad1cd59ab00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrlllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.l.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrlllrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrlllrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrlllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrlllrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrlllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrllll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrlllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1b65c9b2e436d83b47836ce586db06e3c0de38e4f1c7886d69ad1cb4e5a075a3b3606ce59cb0dab356a0e6d80f1c72762e474b361ad353969ad0d99a6c9b33636701b335b1ad81ad363566ac6cb3960d6cd81d8b3a58d68d99b1b3361b38d98d9c6c1b38d8d71c366e1d86b6380d99ab39639672c0d666cb93671c8e5c9d8b90769ac035a6b47339399c86e33663719b30ec6acd69ad071cdab0e1cd9ad350e39b4700
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x72e4e5c8f19cc78ce60e6cd69ad071b6c31cdab50e36d861b35a6b435a6b46b935c83636ad46b4d68e5a72d06c366b4d686b4d68d726b906c6d58d69ad1cb4e5a0d80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrllrrrllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.l.r.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1d9b0e8e93b4d1748e966c3719b31b3361b4d68e3670e71c6ce06cd8d8d9b0d9b1d835a6b473686b61ccdc3b00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrllrrrlllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.l.r.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x762e93b1636399a73346ccd98d99b06cd8e70e6b47380d99ab3658e59cb035a66cb64d9c6c8d9e30769ad03a59d2c66ce3670d9c6c366c6cd86b635b039d1e87a3d01ab65c9ce391cb3a581accd671ce1ad38e9c1e2c3b3636035a9d9a61d3a874eb30e9d039ba741c6db0e1cdd30e36d1c1ab35a6b435a6b474e83636ad46ad4e5a6a1b0d9ad35a1d3a3a741b1b56366ac3606ccd8d59ab1b1b0d9b1ad3360d69b2e4d9c634e706b4d9a67300
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrllrrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.l.r.r.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.l.r.r.r.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrllrrrllll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrllrrrlllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrllrrrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1b34d8d59ab51b2cd9720d6d36835ad8d6c1d835a67338d93671c7383b1c727638e41d6c6b41ae59cb1b343b3035cb39635a1d9875a627a59d2c6b43a3b310dd866e31b8cd986d8d69a9ad35a0d8e6b61c36c6acd5871cd8e06cd5a8d5a9b3636436369b46c35b1ad86c6e360e5a6a6ccd8d9c1b338d935b1c7381cdab506b635b0db606acd9639672c39b56a0d9b1b600
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrllrrrllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1cdad35a0e39b56a1c39ba741c6dab0e0d5a9ad35a1ad35a3cc7981b1b35a6b435a6b472e4e5c8361ab535a6b435a6b4798e836366b4d686b4d68e5c9cb41b03a7474e866c6b4d68d69ad0d69ad1d63b0361d3a3a7433635a6a6b4d6874cec46c1ad3666cc6b3661acd98d66cc1d63b0eb1e07360d69acd8d9b0d66cc6cd83c5e239b00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrllrrrllrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1abad1d6875a3d0635a66cd8d6c35b1c35b1ad86b4ec0f4787a20d78f0f131ae9c7274e391a0d69acd6c761d3b074ecc3a741a1ad35d2cd8c0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrllrrrllrrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1ad698ecd0ecc7435e2cc7661d3a0d6399c7368e1cce367074b33635a6b1b0d9b1ccd81ad35b0e9ad83ad875a03669b1b38d8d9c70d9b1ae1b363835b1c76386b63b0ec40
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrllrrrllrrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1ce33c4cd9cc6cd86cd8d9b078bc435a66cb53671c8e5c9d38e40d5b36339b1e0d1ad6c6cd035763b0ec7831b3371c726e38e472cd81ae71e1e3c18f2ce58d03a751e87a3d039ba471cd9ad350e1cd8e39b3561c1d3a3a74336366b4d686b4d68d9b1b3606c3a7474e866c6cd5a8d59b0d81ad3a5d266c35a6b360ecce61d6c03b4d68747989d69b0e8ea474b3a586da38d98dc71b30db1b36586c738e1b368d8d9c0d69b1b86cd8733635b06ce58d3b1b0e67360da674c7600
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrllrrrllrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrllrrrllrrrrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrllrrrllrrrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrllrrrllrrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1b33698ec35cc760d5ad31e707663a0e9d19e8c399c9cce46ccdc63666cc1acd98d66cc359b361acd6c039674b1ad1cb4d4d99b1b3836671b26ce38e700
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrllrrrllrrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x6ce393671c8f1636c74ce9d035b1ac735b03672c66d8d86cce6c0d9c72738e466b4d68d726b43b1d87621ad36366ac6cb396072cd3356a6b4c6c35b4d680d69ad69874ecc1d35ad30e9d40d99cc6cce46ccdc63666e306b3670d66cc359b4cd86b3666c035b1d876386b66c3b0ec4798ba4ecc5872d3968d99b31b33983719b31b3361b3638d9c3671ae00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrllrrrllrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrllrrrllrrrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrllrrrllrrrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrllrrrllrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrllrrrllrrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrllrrrllrrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrllrrrllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrllrrrllrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrllrrrllrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrllrrrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrllrrrllrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrllrrrllrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrllrrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrllrrrllrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrllrrrllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrllrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.l.r.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.r.l.l.r.r.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrllrrrlll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrlrrrllrrrllr
