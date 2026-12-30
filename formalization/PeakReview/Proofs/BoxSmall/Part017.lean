module

public import PeakReview.Proofs.BoxSmall.Part016

/-! Appendix B, small tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7953 leaves, numbered 131235 through 139187 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.SmallProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrrrrrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.r.r.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1b38d9c3671b3835a6cd86b4d9b0766c3b360366b4d686ce636730ecc7660366e46e5ce1b9c0dad35a35a6b40f38766d40e6ce366e0e786cf01b5a6b46b4d681e5c9b90dab5356a03bc387366c6cd8736366c07636d4e5b206b9c73c1e39c0d9b398d730d9cc6ce603b93721b572d1cce399b001b6a399cc733986e33c63719e300
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrrrrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.r.r.r.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.r.r.r.r.l.l.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrrrrrllrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrrrrrllrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrrrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.r.r.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.r.r.r.r.l.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrrrrrlll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrrrrrllr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrrrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x738dc3b1c73839e1e1d8f0dc0
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.r.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.r.r.r.r.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrrrrrll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrrrrrlr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1b93723cc738e6e1b36c1dc3b807637a38de61e83c71ba3c01ad639726e46cdb0e9b583b61da03b1b37966878768e1ba3c3b1c01d3678ec3c780ec6f16e3c1cbc700d9b38ec7a1e3c074d9b8f0ec4f1c7200
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.r.r.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrrrrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrrrrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.r.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrrrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrrrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x6ccda72ce583b60d7368760d99b36397272e41e6c1ada6b43a0f2ce58d687476627669b0e8ea43719cc6e33986d5a9ad350e36d1c36cd5871b8e06acd5a8d59b2e4370d9b1b0d6c6b61b1b360d9a6c9b3363646e38e4d6c71c87366b4d681ad8d68db606ce58e59cb0e6cd583669b600
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrlrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x6ccdc63666e30d9c6d8dd3a0e1b38db1b1c0ecd8766c1d68eb40dad351d3a3a740d99b31b33661cd9ab0e3718e6c71b306d3363670e66c6ce0d9a66c738dc1b33635b01b6356a6b4d680d99b31b33661b38e99c36673381d68eb43ad1d681b63a7474e81b3363666c3671b31b38d8366c71ae386b63b0d6c7036c6ad4d69ad00
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrlrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1ad35a3666cc6cce60d66cc6b3661d98ecc0dc35a6b472e4e5a1b3398d99a3666cc6cce606e0d69ad1b3398d99cc1acd98d9ac3b31d606e1ad353969a8e669b26ccd8d9c0dc0
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.l.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.l.r.l.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrlrlll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrlrllr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1b66b4d6838db61c36cd69ad071b6c30e72d35a399cc7339071b5a6b472d396838735a6b47339399c838dad353969cb41c0
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.l.r.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrlrll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrlrlr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrlrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1d2e93a58cf4787899d3a3a7431cb39634d5a9ad351ab3c606ae97498d99b363581abb1d8763c18d9a66b36364d66c6ce0f1e1e20d78b31ab659cb91a07a3d0f443666ada6d0ec3ce1d0d6cd8d9a1e61d9a23ad31749d4b03599ad98ecc35a760d69d6c61d3b30347a59d2c6b40
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrlrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x76698e8ea4ea74748d35a6a6cd8e46c6e1ad8d6c37606cd8cd8d9b1b81b363c39b1e0cdd3a1a3672c6cd1b63566ac0d7899ba4c6d3369b406b4d6cc3a6b60eb61e80d699b363b0d6c70d99cd8761d8e0ec747627663a3a40d9a66ccd8d6c35b1d8356cc6b9c1ad8ec0e9d1e87a21ae5c9d8b1b340
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.l.r.r.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrlrrll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrlrrlr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrlrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1b70f0ec4ed871d88ea59d2c399c9ccd1b8ce63667306d366c36d8366e0db1b61ae0d6c6b1b66c1b36c1b336c35b00d69a6acd96c8dc71c9d8e3c40
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrlrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1d3b83c39da1e0e79b07b0736cd83e035738e4f1c723a59b075a68766c6c3a1aec71c9d8b91ac3b30eb4c740e67273391e33c63719e306cd69a8d9b1b361ace70d9c0db60da72ce586e0d9ab1b2e4e71c86db0735a3703969ad1ccd8e66c1acd70e70e9ad87381b5a6b46b4d681b356397278b90dab535a6a06acd96c8e71c9ce30dad35a35a6b40da6b46d9ab00397272e46cd1cb4d68e66c73360db1e1ae1b38e1cd8dad0d6c366e1e00
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrlrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.l.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.l.r.r.r.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrlrrrll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrlrrrlr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrlrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1e38dc39c6e0ec761b874ec3c0d699ad8e59cb9076c1ad9ad0ec1b33566cb1cb93960ecd83ad35a1d035a6b46b4d686dab50e374636d871b30e6b4d4d69ad071b5b0e1cd59ab0e36c700e5c9cb91d2ce961b356a399b1ccd86ce39c3671c0371c7386e38f1c1d8ba4f3161ab535a6b436c71b31b38d87368e3670dc71b806cd36366ac6cb93671c80
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.l.r.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrlrrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrlrrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.l.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrlrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrlrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.l.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrlrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrlrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrlr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1b8cf18dc678c36ad4d69ad071b66b4d68386d5a9ad35a0e36cd587035a6b46b4d6872e4e5c8dc66cc6e336606e1b35a6a356a6ccd364361ab535a6b43969ad1b3363666c0dc366ac6cd961b06cce4d99c8dd866e31b8cd9839b3561c6d8e1cda38d986acd5a8d5a9b38d90d8da6d1b0d6c6b61b1b36039b35a6b40e5a6b46ccd8d99b06ccd8d9c3671b1ae381cdab0366726ccd1b8cd98d99b06ce3663671b0d9b1b1b361b363c07366b4d681ab365c8e59cb90db600
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1d2ce96358d9b1b1b386cd8e1b4d68db4366c399b87606cce6c3b0ec74356b4d68761e70e80d72e4e71c8e59b03666b638e70d6c71d88ec5c9d8b07669b03669b1b36358dab1b3560d7383666cda1d835a6c6acd96a3659b2e41ad9b41ad6c6b60ec0d6ce58d9b0798769b0e86b9672c6b43b30eb4c41aec5c9d8b1b341abb1d1d89d9b0e8e91d2ce960eb4c0
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x6f1789e2e439ccd8e66c3c6731cce603b1b566cb90366cd1b399b1b2733636701cdad80f2e4e586cec71ce1e38e70770f839c3b47a1b8076372e4f1c7206cd68dc738e371c366c7876380dce59cb00
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.l.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrlrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrlrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrlr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x6ccdc63666e30e66c6d8d9d3a0e1cce36c6ba741c0f3361e66c1d68eb40d6b4d6874e8e9d03719b31b8cd987366b4d6838db61c39b35a6a1c6da381b56a3a674e83636c6b61c36ac6c6c7363835a6b46b935a1d2f11b1ab3563566cb0dc1ab535a6a363635a6b46e01b6356a6b4d680
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrlllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1b33718d99b8c399b1b63a7474e8361ccd8db1d3a3a741b03b3361e66c1d68eb40d9ad35a1d3a3a740dc66cc6e33661cd9ad35a0e39b56a1c39b35a6b41c736ac381ad69a8d69ad1d3a0d8db1ab535a6b41c36ad46b4e8e9d06c6d8d5a9ad350e0d69ad1ae4d721d98ec3ac7581b1ad35a3969cb43667273346ccd98d99b303706b4d68d726b90ec761d63b03635a6a72d35a1ccd353666c6ce06e01b635a6b46b4d680
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.l.l.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrllll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrlllr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x72e4e5a3666cc6ccd98359b31acd987663b3039c35a6b4733939721b33663666cc36d1c6e31b638dc606ec0e5a72d1b33663666cc1acd98d66cc3b31d981b86b4d68e5c9cb90d99b31b33986e33718dc66cc0dc0
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.l.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrlll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrllr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x6d9ad35a0e36d5870db35a6b41c6db0e0e72d3968e6731cce6071cd69ad1cb939720e1ce5a72d1cce6399cc0e39ad35a397272e41c0
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrlr
