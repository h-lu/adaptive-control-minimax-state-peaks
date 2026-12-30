module

public import PeakReview.Proofs.BoxSmall.Part010

/-! Appendix B, small tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7904 leaves, numbered 84320 through 92223 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.SmallProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x763ac3b1d60ce636678c6ccf186ce3b361c3671b6a6d68381ad35a6b4798f219b0d69ad35a3a7433609ad69ad0d731ae610eb1d61d63ac19cc6ccdc63666e30d9c6d9ad35a0e1b38db35a6b41c0d69ad35a3a743361ad35a7474e866c136ad46b98d73083b38dcc70d9c6dad18e0ec760b5a6b474e847671b5a6b4763b0386ce366b4d68ec76070763b05ad35a3a7420eb475a13666cc6ccd98758eb075a3ad08
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrlr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x73398e6730d66b1acd60d69ad174e89b1ab52e5c9cb44d86b4d68ba744d8d5a972d39689b04
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1cd69ad1cb4e5a0e36cd69ad070e6b4d68d69ad071b66b4d68382e5c9cb91b33663666cc1acd98d66cc3b31d981ce1ad35a366726cce43666cc6ccd986d38d98d9c6cc0db6072e4e5c8d99b31b33660d66cc6cd61d98eb039c35a6a6ccd399a1b3363670d9c6c6ce381b6c04
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x6ba59a63b30ea4d6a751d234d66b1b361b358d9b06c7386acd97239672c39ad5a81b38cf18ce635a6b4736c06cd68e6b0b3a7458d9c725cb26cb5a6a43c7859d32c6cb4d96a06b4d6cc3a6b60eb587a035a6c6cd8db0d6c35b1d83569ad4761ada3b035b361d87627563a3ac40e9674b19acce6399cd835b1d8356b1ab5a1ad8ec0e9d1e87a21aec71c9d8ba474b3602
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrllrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1ccdb43b0d6c78359ad4761da3a0ecd8d61d1d627568e8e90e5c9cb91cce6399cc1b6366ac3639c70d9b46c6ce0d596cb26d1ad361ab5368d9b00e59cb1ad1ab5399a6c8d9c71c9b3638ec700
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrllrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.l.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1ad8f0f1c35b1e1d88ecc59d62c3969ad1cce6399a1cd8e3670d9c6e0d5a9b1b361b3635b00
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrllrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.l.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x6cd9639c7278b90dab535a6a0d9ac6d68369ad1b66ac1b370365c9762c9ae669b3446b4db21b2d4d6cb235b40e966c6b1b38d8e71c371c6e1b38e0d9b1d876386b58ec3b1c06b9672c72cd81b3365c9e38e472ce960ed341ab4db1b61ad86b63c16b63b0e9235cb2d435e38e4ba591d580e67273391b3398d99cc1ad69a8d69ad1cce4e6683636c6acd5a870dab51ad3535a6a1b1b4d68e0d69ad16ccd98d99b309b46ad4b66c6c9361ad35a2d66c6ce1368d96c9b00
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrllrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.l.l.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.l.l.r.r.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrllrrrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrllrrrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.l.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.l.l.r.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrllrrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrllrrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.l.l.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrllrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrllrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.l.l.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrllrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrllrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.l.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrlll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrllr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x733636c6b4d68d726b9070e66c6d8d69ad1ad35a0e0bd3a3ac7583361e9d1d63ac19b04
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1f47a1e899d68eb43ad1d6830eaeb475a1d68f4182
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrlrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrlrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1e9d1d8ec19b0f4b3360eb475a0cf31e61d63ac18d9a6c9acd8d9c1ce3c3d1e0735a6b474e81ad8e59b0dab356a06cb3658d639d33a4366c6d6c06b370d9c2f14d59763b08e596a6ae66c6c90e71c966cbb146acd72c81ad3566ce3939c7383435a6b966c60d69ae71961d3ab01cce6399cc3671b4c6ccd9835a6cd69ad0e9748d86b4d9ab1a6c1ad35a6b45a6c35a6b4cb3600
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrlrrrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.l.r.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1cce6399cc3671b4c6ce369835a6ad4d69ad0e9d1d3a0d86b4d9ad35a1d3a3a741b06b4d726b91758eb09b0d69ae4d68bb1d84d80
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrlrrrrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.l.r.r.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x6b4d6c79874e874ecc3a741a6ce36c70d9c6ce0d9c734e1b38d9c0eb61d6875a3d00d69d2cd8cd9c6ce1acdc1ae3670d66e07a3c3d1035a74ea32cd69ad3361ad359b05e8f421ad3566b4d6c3a760b40
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrlrrrrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.l.r.r.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1cce6399cc36678c6ccf18359b3361acd9b0759b0eb6039ad35a3cc7980e5a72d1cce6399b07363c3670d9c783669b61ad86cd8ec0735a6b472e4e5c80e67273346cce63667306b35b0e6b60eb61d681cd69ad1e63a06ad4d9c6c8d71c727638f10e6b4d68e5a72d00d9c76386ce369c175b0eb609ab52f31e611d8e398e71b0b5a674d86b6c1ae63b04d973398e673086ce3670d9c6ce0bad1e84d5a9798ec239c71b25d8e3a49b2e6731ccd840
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrlrrrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.l.r.r.r.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.l.r.r.r.r.r.l.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrlrrrrrlrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrlrrrrrlrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrlrrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.l.r.r.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.l.r.r.r.r.r.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrlrrrrrll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrlrrrrrlr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrlrrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.l.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x7b1d8763b066c3d8ec3b1d83360eb475a0cf31e61d63ac18
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrlrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.l.r.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.l.r.r.r.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrlrrrrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrlrrrrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrlrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.l.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.l.r.r.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrlrrrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrlrrrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.l.r.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrlrrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrlrrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.l.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrlrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrlrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.l.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrlrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrlrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrlr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1cd69ad1cb4e5a0e36acd69ad070e6b4d68e5a72d071b66b4d68382d99c9b3391b33663666cc1acd98d66cc3b3876701cdd21cb4e5a3666cc6cce60dc66cc6e33661b4e369c369c6d380db607339399c8d99b31b33660d66cc6b3661d9c3b3039b0e5a6b46cce6366721b33663666cc369c6d386d38da701b6c04
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x7669b0e8ea4ead1748e966c356a6cd8d91b2e4d71c721b6c1b4da3706cd8d9cb0db60e66e06cce364bb1c724d6b4d688d96a6b643965b26b5646b35a072e4ec58d6356a6b4d46ad4d9b183666b4d6835a66cd58d9a1e703a5966ccd3668b9c7846ad96c86b36596a3ad00
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x6b366359b30d66cc6b3660eb1d61d63ac0e6e90d99c9b3346e33663719b306ccd98d99b30d9b1b361ad8d6c07366b4d680d66cc6b3661acd98d66cc1d8f0f1e07361ccd364d99b1b338359c6ce1ad38e9c0e6cd69ad00d673361ace66c1674e8b1b635a38e71c366c71b382d6c73361ad8d6c13565ad35a21acd9b0d66cd82ce9d163671b386ce385ad3b0e9c26cb5a6b440d69cd68e743d1e8335a6b474e861ad3c599d3a3a74307d159d63b0b0ebb1580
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x6cd33569cb363366ac61ad3666cc1ad3599b3b18c35a6b6607a2c3666ad9b0ec3b1c35b4d68761e623a5d274b0356b4ec3a760e9d874e831e9674b1ad0356b4d763c3c7830e9ad982c6ad6ce58d61d1d98974b21ae9d1e858f4b2d03a747a1e88
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.r.l.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrlrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrlrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.r.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrlr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1cb939c723366b4d46c3666d36836699b3631ae702e9d9874e84d99b31b336616b3670d66cc23b1c7625d2c9cb4e5a2d99b1b33610d6cc761d8e85a9b3398d99cc2d66cc6cd611b2d356a5b33920
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrlllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1ad8d68d8d9b0d9a6c6cd83672c6c7361b3636c1b4ce635b035b1ad86b63b06b4d6cc3a76035a6b472d396872e4d72359b31acd980d71c726b638e4762e4ec586cd69ad0e5a6a6ccd8d9a0366c71ad8e1ccd8ec3b1c1d38e93a7461ad35a3969cb435a6b46b366366c072ce58d68d9ab1ab36580
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.r.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.r.r.l.l.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrllll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrlllr
