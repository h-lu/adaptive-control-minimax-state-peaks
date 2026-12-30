module

public import PeakReview.Proofs.BoxExtended.Part040

/-! Appendix B, extended tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7819 leaves, numbered 316720 through 324538 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.ExtendedProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrlrlrlrr : extended.l.l.r.l.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x6e8dc39c798ecd81eb46d6c073c3e439c76cc06b4d9c678dd0c3669e3e0d8e70ed1e730763e3606e0356c9ace7186ce639569ad3c35a7a0e97623c700738d66f83781ad3b479b078f3600ef85f43e037c782ed8db079c00f1e1ada6c3671be0d7281ce36cf161bd36c1e781ce38f800d69ce339c61ad8eb4766cd07968eccd981cc796cc3b3635a6cd80eb661b669b33980dd46e01cb93c786738c399cc6ada8de3660d69cc6cd8e9d80e783ad1b6c66c86b4d535a6a873800
  decide +kernel

theorem pass_llrlrlrlr : extended.l.l.r.l.r.l.r.l.r.ok :=
  Task.join extended.l.l.r.l.r.l.r.l.r pass_llrlrlrlrl pass_llrlrlrlrr

theorem pass_llrlrlrl : extended.l.l.r.l.r.l.r.l.ok :=
  Task.join extended.l.l.r.l.r.l.r.l pass_llrlrlrll pass_llrlrlrlr

theorem pass_llrlrlrr : extended.l.l.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1f47f083ce0e71b4dae07c0
  decide +kernel

theorem pass_llrlrlr : extended.l.l.r.l.r.l.r.ok :=
  Task.join extended.l.l.r.l.r.l.r pass_llrlrlrl pass_llrlrlrr

theorem pass_llrlrl : extended.l.l.r.l.r.l.ok :=
  Task.join extended.l.l.r.l.r.l pass_llrlrll pass_llrlrlr

theorem pass_llrlrrlll : extended.l.l.r.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1b536c8e71b8738d8738e70dc71ce036d839c6b6635ce341e0d9726cb91b363364d9b19ce306e36366c39c71b387338d981cd86ad635a6ce2d90d9a6b4738e70d99b30367380ec9d91b8dc3a761d8f0371b8736c3b1d806cd5a9ad39681ce35ce391cb9c73039b56a06cd8e364d9b1b1b3630d9b1b31ace63664366c6d86d8f06b370d6706cdb360ec760f61b63b00dab51ab53969cb40d69ad2d91ad365b21e3c3c70d9c6cc3b1d1d8c7638ec606cd9ab00
  decide +kernel

theorem pass_llrlrrllr : extended.l.l.r.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x72e4f1af17278bc4173cb90da6b4e65b20f03b1c763c1f1788f363c39b1ce0399cc6cd8cd9b18738e70d9b1ce1b363603c6ea0f62e46e6c726e21ad3665b235a738b9c41b4d80
  decide +kernel

theorem pass_llrlrrll : extended.l.l.r.l.r.r.l.l.ok :=
  Task.join extended.l.l.r.l.r.r.l.l pass_llrlrrlll pass_llrlrrllr

theorem pass_llrlrrlrl : extended.l.l.r.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1ce673c0f2770e36d878d9b00f36c1e6d81e367360f1b36c06da35b1b360db661b35c3666ce039b1b3986d8d6c6cd80738e7361cd9ce03b636b40f1b86cd9ce0da738e701cf0e6b47399ce00da7361ccd8d9b1b06d8e6b0d9b1b38738dc366c06cd98db1c6ce70dc0e6c6cd86ccd8d9b1cc00dd86ef1b83ce01f0be18f61b6359b36078e6d9a06db0dad83c76c03ce1738dc6e83ce06e370d9b1b361b3639c6c0e71b66c36cd80e6c73706ce635b1b306f0dd8366b86cd9b000
  decide +kernel

theorem pass_llrlrrlrr : extended.l.l.r.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1f8f1d8f07d836d1d8d9b0077c781b9c78e0f1e1d8d9b0ee1b36003f3e07c7a078db1cd9b03d36b600fd8783e8f039c79366c3c9b36076b61b5b000
  decide +kernel

theorem pass_llrlrrlr : extended.l.l.r.l.r.r.l.r.ok :=
  Task.join extended.l.l.r.l.r.r.l.r pass_llrlrrlrl pass_llrlrrlrr

theorem pass_llrlrrl : extended.l.l.r.l.r.r.l.ok :=
  Task.join extended.l.l.r.l.r.r.l pass_llrlrrll pass_llrlrrlr

theorem pass_llrlrrrl : extended.l.l.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x72f1371b39e0787366e4db208ec71e63c1e3f20f1788f5a1d68e9d03b91f387339c078d8ec6e0ec7387635cd80739ab968039e1f07c273d11b368e71cd83c7878dc1cf0f1bb00e6ad4d69ad01ce3c3c7839d87b41ec3c0dd686b4d68e9ae40e6c9b6478d98ec6cc1f0d9c3c6ce0ed86cdb0768d66e01b355ad3501ad3cd879c1f0e76c0f1ec06e3a6b474e80f15a7a2f447636c3b1b60ec6e707b340ed1b9b06f341d3b43d0356a6b4d5a1cb4d68d731ad9800
  decide +kernel

theorem pass_llrlrrrr : extended.l.l.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x7e1d9bc03e63b3603d87668d9e31e3c3c7807c36cd9b00
  decide +kernel

theorem pass_llrlrrr : extended.l.l.r.l.r.r.r.ok :=
  Task.join extended.l.l.r.l.r.r.r pass_llrlrrrl pass_llrlrrrr

theorem pass_llrlrr : extended.l.l.r.l.r.r.ok :=
  Task.join extended.l.l.r.l.r.r pass_llrlrrl pass_llrlrrr

theorem pass_llrlr : extended.l.l.r.l.r.ok :=
  Task.join extended.l.l.r.l.r pass_llrlrl pass_llrlrr

theorem pass_llrl : extended.l.l.r.l.ok :=
  Task.join extended.l.l.r.l pass_llrll pass_llrlr

theorem pass_llrr : extended.l.l.r.r.ok := by
  apply Task.checked _ 0x7fa0f80ffc23f3841e700e70ff17c20cf3ec2e411eb63d8e6d81e6e07d0e6b46ce71b8e03cdb00d9b1e3c39ae7076c0e786e3740f31e61b39b873a0ecd81d8ec35ad1b66c0077c2f84737385b8e6d837801d7a3ac7998373a0e61add98e86e9d06c0f58f93300753f1f20bce840
  decide +kernel

theorem pass_llr : extended.l.l.r.ok :=
  Task.join extended.l.l.r pass_llrl pass_llrr

theorem pass_ll : extended.l.l.ok :=
  Task.join extended.l.l pass_lll pass_llr

theorem pass_lrlllll : extended.l.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1b38ed4e2a4
  decide +kernel

theorem pass_lrllllrl : extended.l.r.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x7370b6731ad44da54d9cda1ba3a6b710726d3963c5cdb09b62da6d10d672a6cf0b6c536c6d17283472d789a355cd8b6522ea50d73515ca5ad35396e31b62d94368b572a948
  decide +kernel

theorem pass_lrllllrrl : extended.l.r.l.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x72dc4b65b24dbe245cbc935a72e4736e0b9b61c396dc8838791e4bc93bc979225cb792f2448e396d25ca9cbc93969e46d748b6d6470f20e359b2a6ccd636d4717286c396c8db2dcaa4b951c5ca1c39720
  decide +kernel

theorem pass_lrllllrrrlll : extended.l.r.l.l.l.l.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x738f385769b5a0b4792bbb85a385a0
  decide +kernel

theorem pass_lrllllrrrllrlllll : extended.l.r.l.l.l.l.r.r.r.l.l.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x6ed4da85376a4a2
  decide +kernel

theorem pass_lrllllrrrllrllllrl : extended.l.r.l.l.l.l.r.r.r.l.l.r.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x78b2db8673a24ed2a8
  decide +kernel

theorem pass_lrllllrrrllrllllrrlll : extended.l.r.l.l.l.l.r.r.r.l.l.r.l.l.l.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x6adca6ee14753a864d5ba538ea4c8b9c4
  decide +kernel

theorem pass_lrllllrrrllrllllrrllr : extended.l.r.l.l.l.l.r.r.r.l.l.r.l.l.l.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1cf0f839c6e8dcb41e7036e1ce79c0738f1be206da378bb8436c6dc397381cdb0ed8371b86371b61b63673607370e39c73a00ef168dd9b0b40396e8e1e472de4a49b788da8ece1cd9b1b8e606d6c8396d79223762f311b1b2d98f239749366c73386cb6c706b636364e5d20dd287792903b16dc386cd6d22c6e7a0cdc770dcbc701b60da6bb12dd2619ab964e556cd68b221b8e34e52eb46d6cc1b6a1cd874dac8e3646ab5aa4a8379c29b1ce34cb746b9d21b361ce3a468dcaa0
  decide +kernel

theorem pass_lrllllrrrllrllllrrll : extended.l.r.l.l.l.l.r.r.r.l.l.r.l.l.l.l.r.r.l.l.ok :=
  Task.join extended.l.r.l.l.l.l.r.r.r.l.l.r.l.l.l.l.r.r.l.l pass_lrllllrrrllrllllrrlll pass_lrllllrrrllrllllrrllr

theorem pass_lrllllrrrllrllllrrlr : extended.l.r.l.l.l.l.r.r.r.l.l.r.l.l.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x6d79c2374a365cb98d1b550ed48e714
  decide +kernel

theorem pass_lrllllrrrllrllllrrl : extended.l.r.l.l.l.l.r.r.r.l.l.r.l.l.l.l.r.r.l.ok :=
  Task.join extended.l.r.l.l.l.l.r.r.r.l.l.r.l.l.l.l.r.r.l pass_lrllllrrrllrllllrrll pass_lrllllrrrllrllllrrlr

theorem pass_lrllllrrrllrllllrrr : extended.l.r.l.l.l.l.r.r.r.l.l.r.l.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x78de4366da0ecda0e714f1b71f01bc6dc1dc0e787370dc763703b8db401cf439e2c793b16cd881b4de28d7346cbc678f0681ab9b1b864d5b4da3a74322e710
  decide +kernel

theorem pass_lrllllrrrllrllllrr : extended.l.r.l.l.l.l.r.r.r.l.l.r.l.l.l.l.r.r.ok :=
  Task.join extended.l.r.l.l.l.l.r.r.r.l.l.r.l.l.l.l.r.r pass_lrllllrrrllrllllrrl pass_lrllllrrrllrllllrrr

theorem pass_lrllllrrrllrllllr : extended.l.r.l.l.l.l.r.r.r.l.l.r.l.l.l.l.r.ok :=
  Task.join extended.l.r.l.l.l.l.r.r.r.l.l.r.l.l.l.l.r pass_lrllllrrrllrllllrl pass_lrllllrrrllrllllrr

theorem pass_lrllllrrrllrllll : extended.l.r.l.l.l.l.r.r.r.l.l.r.l.l.l.l.ok :=
  Task.join extended.l.r.l.l.l.l.r.r.r.l.l.r.l.l.l.l pass_lrllllrrrllrlllll pass_lrllllrrrllrllllr

theorem pass_lrllllrrrllrlllr : extended.l.r.l.l.l.l.r.r.r.l.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x6f1e0dc6e3b0de1ce7600e6c7374371b83b8e078d8f1ce0e761b670d9e3635ce01e36e43ad86d99b301b7236bc90dce1cf1c78d81ad6b4803d1cd78874f16cd88d726dc339e86da86035cbcdd0472bce176ba47086cdc58e5e31ce6c3366d10d972a738ce5c8d72717280
  decide +kernel

theorem pass_lrllllrrrllrlll : extended.l.r.l.l.l.l.r.r.r.l.l.r.l.l.l.ok :=
  Task.join extended.l.r.l.l.l.l.r.r.r.l.l.r.l.l.l pass_lrllllrrrllrllll pass_lrllllrrrllrlllr

theorem pass_lrllllrrrllrllr : extended.l.r.l.l.l.l.r.r.r.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1bc3a7371d0371cdad039c6da368395db0b4792bb4e1687527388
  decide +kernel

theorem pass_lrllllrrrllrll : extended.l.r.l.l.l.l.r.r.r.l.l.r.l.l.ok :=
  Task.join extended.l.r.l.l.l.l.r.r.r.l.l.r.l.l pass_lrllllrrrllrlll pass_lrllllrrrllrllr

theorem pass_lrllllrrrllrlr : extended.l.r.l.l.l.l.r.r.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1b8e371cdc0db46b5a1ce1ce2371cdbc073706e36f10e6e1b8e6b7101b3c535b1b62e4399f0738a7370f0e6c737035c9ab999173883672dc90de29bb368510
  decide +kernel

theorem pass_lrllllrrrllrl : extended.l.r.l.l.l.l.r.r.r.l.l.r.l.ok :=
  Task.join extended.l.r.l.l.l.l.r.r.r.l.l.r.l pass_lrllllrrrllrll pass_lrllllrrrllrlr

theorem pass_lrllllrrrllrr : extended.l.r.l.l.l.l.r.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x72f384f370770738daf611be1766c20f380f385e709dbc46e5dc6de2083ce0e71bb3685d9b08ddf0a6f3142ecd841e700
  decide +kernel

theorem pass_lrllllrrrllr : extended.l.r.l.l.l.l.r.r.r.l.l.r.ok :=
  Task.join extended.l.r.l.l.l.l.r.r.r.l.l.r pass_lrllllrrrllrl pass_lrllllrrrllrr

theorem pass_lrllllrrrll : extended.l.r.l.l.l.l.r.r.r.l.l.ok :=
  Task.join extended.l.r.l.l.l.l.r.r.r.l.l pass_lrllllrrrlll pass_lrllllrrrllr

theorem pass_lrllllrrrlr : extended.l.r.l.l.l.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x7368e6ef0436f06f8371c6e39b80738f1e1e39c0e71e3c7078e6dc0e73d0371cdc8736c39b5b000ebc4f85e73608e5e49f1c2ecdc8d840
  decide +kernel

theorem pass_lrllllrrrl : extended.l.r.l.l.l.l.r.r.r.l.ok :=
  Task.join extended.l.r.l.l.l.l.r.r.r.l pass_lrllllrrrll pass_lrllllrrrlr

theorem pass_lrllllrrrr : extended.l.r.l.l.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x738db1cdce03ce0d9b1b4dc738b0e5a6d8dc3c8e716079c0
  decide +kernel

theorem pass_lrllllrrr : extended.l.r.l.l.l.l.r.r.r.ok :=
  Task.join extended.l.r.l.l.l.l.r.r.r pass_lrllllrrrl pass_lrllllrrrr

theorem pass_lrllllrr : extended.l.r.l.l.l.l.r.r.ok :=
  Task.join extended.l.r.l.l.l.l.r.r pass_lrllllrrl pass_lrllllrrr

theorem pass_lrllllr : extended.l.r.l.l.l.l.r.ok :=
  Task.join extended.l.r.l.l.l.l.r pass_lrllllrl pass_lrllllrr

theorem pass_lrllll : extended.l.r.l.l.l.l.ok :=
  Task.join extended.l.r.l.l.l.l pass_lrlllll pass_lrllllr

theorem pass_lrlllr : extended.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1be13e1766d08d8e96b66c49e550c
  decide +kernel

theorem pass_lrlll : extended.l.r.l.l.l.ok :=
  Task.join extended.l.r.l.l.l pass_lrllll pass_lrlllr

theorem pass_lrllr : extended.l.r.l.l.r.ok := by
  apply Task.checked _ 0x738da6bce10dc72dce260cfb83e07cf1e5d881ee8079e0f3839b1cd8d9b6079c0f873e0db1b8d6e01e7c46d35d881cde6e0f380df09ce36cd8703678bc478bc6e0d9b85b36886f0e6e17388dc66e36c1ce39b4370d9b1039c6af8dc168f85766c2d006d39789cda2e7443716d8d9b09e29b8db83c39c74dce21ce3726b9c4136c6b985d4ea206cd8e766d4540
  decide +kernel

theorem pass_lrll : extended.l.r.l.l.ok :=
  Task.join extended.l.r.l.l pass_lrlll pass_lrllr

theorem pass_lrlr : extended.l.r.l.r.ok := by
  apply Task.checked _ 0x7df8413df3846f9208
  decide +kernel

theorem pass_lrl : extended.l.r.l.ok :=
  Task.join extended.l.r.l pass_lrll pass_lrlr
