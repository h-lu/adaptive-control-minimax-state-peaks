module

public import PeakReview.Proofs.BoxSmall.Part034

/-! Appendix B, small tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7741 leaves, numbered 270260 through 278000 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.SmallProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrrrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x7339399c8dc678c6e33c60db1ab35a6b41c736ac3874d9ad350e39b4706b4d68d69ad0e5c9cb91b8cd98dc66cc0dc366b4d46ad4d99a6c86c35a6a6b4d6872d35a3666c6ccd81b86cd58d9b2c36039b35a6b40e5a72d1cce6399cc1b63366366730da6b46c6ce1ce3636701b6ad40e67273391b8ce63719cc1cd9ab0e39c70e6d1c6ce0d59ab51ab365c86e1b368d86b635b0d8d9b01cd9ad35a072d35399b1b360d99b1b386cd8e35c7036d5a80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrrrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1ad35a35a6b43667273391b8cd98dc66cc0dc366b4d6872d3968d99cc6ccd06c356a6b4d68733939723719b31b8cd981b86cd69a8d5a9ccd364360
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.r.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.r.r.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrrrrrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrrrrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x73398e6730db61c78c6db0e3c60
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.r.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrrrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrrrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1b33718d99b30d9c6d9ad35a0e1b38db5a6a1c0d6734d86b39a6c1e9d1d3a19b0f4e8e9d0cd80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1f5a3ad0eb475a0ceb1d61d63ac187ad1d6a1d68eb419d63ac3ac7583075a3f42bd68506799b0f3360eb47d15a0c3eb47a1e8f419d63ac3ac75830fa2cceb1d61d63ac183e8abad1d6851d75a3c2833ccd8799b07a74568f4e8ad060
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x6b4d69ace670d66ce0d69b361ad366c0f478788d9ad35a1d3a3a7406b4d66ce1b386b4d6c39d069b35a6b43a5d206b4d69b361ad35b075b0eb6066b4d68ecc7660c35a735a39d0f47a0cd69ad1d63ac181d68eb426b366359b30d66cc6b3660eb1d610
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x6b4d69ace6e9d070d67363835a6cd69ad0e9d1361ad366b4d686c6c0eb475a1d68eb40d9ad35a1d3a3a7406b4d6734e1ace6706b4d9d319b0d69b336075a3ad0eb47a06cd69ad0e9d1d3a01f4e8ecc7583361e9d1d63b066c1eb1d61d63ac19b30f58ec3ac78339819d3a3b31d9830d9e9d1d8f066c35a6ccd83e2f1339876673033a6b47663b306075a3ad09acd98d66cc3b31b3660eb1d610
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1ad35a397272e43666e31b337186ce39ae9d070d9c736b4d68380
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlllrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x75a3ad0eb475a0cec761d8ec18d59b2c69b61b4d68db3606b4cd8d9b60738cf1e0cdd31a35b1b1b63566cb903666cc6b366b601d35acc3a760e6b5874e81cce4e67236678c6ccf18359b386b3661b3666c359b3600
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlllrllrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.l.l.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1cce6399cc3666e31b33718359b8e1acd9c1dd3a19b0ee9d0cd80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlllrllrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.l.l.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1ae4d7236731b3983ac761d68f0374e8e9d0356a7334d46ce38dc70d6c7876381b56a6b4d680d69ad1b36366c1e3c3c46e9d1d3a06cd58e5c9cb0dab535a6a0359b31b3661acd9c366ce07a3c26e9d0e9d11ccd8d9c3671b1b8e0d6c761d386b4ec3a436c7339399a366731b39806cd8d9b0d9ac7360d374e874e88e59cb91cb3a586d8d9a6c9b363670035a73a33d1335a6b46cd6366c1b06b4d5ad33b18c1d5d63ac3ad1e830ebc7878980
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlllrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.l.l.r.l.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.l.l.r.l.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlllrllrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlllrllrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlllrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.l.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x75a3ad0eb475a0cec761d8ec18
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlllrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.l.l.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.l.l.r.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlllrllrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlllrllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlllrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.l.l.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.l.l.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlllrlll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlllrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlllrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x7670ece0eccd8766c0ce9d1d3a18e6b471b63873638d9c1b35635e2370e6d1b8369a6c6cdc06b6366730d6c6b60d69ab5a61d3b301ad35a3969ad0e5c9ae46b366359b300
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlllrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x7670ece0ee9d0cd877499b033a7474e8639ad35a35c9ad071b566ad438735a66b4e838dad8706cd69ad0d9cc6cd8758eb0370dab1b36364e66c6ce06e0d9ad351b363b0ec781b86d39672c3701d8f0f1336365c9b38e46b1d8dd20d99b1b396339b035a6b4e393a71c8cd69a9ad35a1d2c1ad396699ab3563406b4d68e5a72d0e67272e46b366359b300
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlllrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.l.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.l.l.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlllrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlllrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.l.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.l.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlllrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlllrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1b6399c9cb91cce6399cc0f0e72d35a399c9cce41c36c72e4e5c8e6731cce6078735a6b47339399c83835a6b472d39686ccdc70d99b8e0d66e9d1d3a0e1acdd3a3a741c06d9ad35a06cda8db619e31ba33c61b5a6b46b4d6838db356a1c36b4d4d69ad071b5b0e036d5a81ad35a3969cb43666e386ccdc706b374ba470d66d8e036cd69ad0366ad686e3398dc6730dab3561c6d8e1b5a38d9c06dab500
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlllrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrllll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x6b374e874e89b0d66d8e9d1360f4e8e9d0cd87a7474e866c0cd69ad1e63cc18
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x6b4d68e5c9cb90d99b8c6ccdc61b38db1d33a741c3671d3674e8380
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrlllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1cce6399cc3666e31b33718359cce1acd9c1dd3a19b0ee9d0cd80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrllllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1ad35a6cd8cda61ad3666cc1ad3599ae930d69ad981e8a6b6635cc359b31acd983ac758435a6b4d6c3a760e9ad874e8335cc6b91acd98d66cc1d8f083d762f130eb583ad987a0cecc7661d99b0ecd8187d1e87a267663b30ecd875a0c0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrllllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.l.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x6b366359b30d66ce1acd9c0eb475a1374e874e88f19e31b8cf186d9b0e3b1c36acd5871d8e06b4e8ec760d368d9ab1cb93961b56a6b4d40d7899b1b4d636cd80ec7878f06731b2e4e71c8d68db1ad35a366c7601b3398d6c66d8d9a01b56a399cc73391b3398d99cc0359b31acd986b3670d66ce075a3ad09ba743a7446e3398d99cc36b471b386d38e70359b1b36c1ad8d6c1ad8d99b360d6c76036c7339399c8d99cc6cce600
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrllllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.l.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1ae4d7236731b3983ac767075a3ad0374e8e9d035a6b47339399c873a5d238dad870e6c71b638366b4c762c6c6d39672c3706b4cd8d9ad1b806d69ad1ad35a035c9ae46ce6367307670ece0eb475a06e9d1d3a06b4d68e6727334399c6ce1b38e706ccd8dc6e0d9b1ae036b4d68d69ad00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrllllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.l.l.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.l.l.l.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrllllrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrllllrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrllllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.l.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.l.l.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrllllrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrllllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.l.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.l.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrlllll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrllllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrlllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1d68eb43ad1d6833b1d8758ec18
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrllll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrlllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrllrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x73398e6730d99b8c6ccdc60d673386b399c1e9d1d3a19b0ee9d0cd80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlrlrllrrrrlrlrllrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.l.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x7ec7878f06730ecce60eb475a0cecc7661d63ac187ad875b075a3d067663b30eb1d60c1eb475a1eb419d63ac3d6830fa3d0f47a0ceb1d61d68eb41819d9c3b383bd0cd8774e866c0c3f47a1e8f419e63b0eb1d60c3e2ccec761d8ec183e8b33ac75875a3ad061d763c3c783033b387670774e866c3ba74336060
  decide +kernel
