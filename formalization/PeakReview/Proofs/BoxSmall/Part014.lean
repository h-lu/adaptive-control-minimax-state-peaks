module

public import PeakReview.Proofs.BoxSmall.Part013

/-! Appendix B, small tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7594 leaves, numbered 108040 through 115633 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.SmallProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrlllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x6d35a38d9c39c71b38366ac6ce586e1ce361b36370d9b035a6b473686b61ccdc3b06cd8d8d9ab1b3560d738356d368760356a6b4d6872d3968d99b31b33980d9c726b638e7078b93b161ad69a8d69a9cb4d680
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrlllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1b38d98d9c6c366c6c6cd86cd8e0d9b1d86b6386cce6c3b0ec740d9ad35a1ad35a397272e40
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrlllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x6d8d69a9ad35a0d8e6b61c36c6acd5871cd8e0d69ad1cb939686ccd36668dc66cc6ccd81b86acd58d59b2c3706ad4d69a8d96c9b338d90dc369ad1b03969a9b33636706cce364d9b1c7381cdab506b635b0db606acd9639672c39b560d9b1b606ce363671c39c6c6b61ad8e0d6c71d8e1ae70ec3b10d9ad35a1ad35a3667273340e59cb1b346d58d59ab5039727638e472ce961b35a6a35a6a7334d906b4d369ad00d5a9ad35a1cb4e5a3666cc6ccd980
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrlllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.l.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.l.l.l.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrlllrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrlllrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrlllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.l.l.l.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrlllrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrlllrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.l.l.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrllll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrlllr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1b8e67273391b8cf18dc6730370dcb4e5a399b1ccd81c36c7339399a3719cc6e33981b87356a7336364382
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.l.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrlll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrllr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1e59b0d9d8ecd839d83b1b5b06e0ec6db272e41bb074db2ce5837600e9bc71e278b9036c6cdc8d6d87876386dad0ec3b8701b66cd80b5a69ad3399c6c9b38e39c1d8e393b1c720eb635a0d72ce58d9a1d983666b638ec70d6c761d8e0ec5d2762c1d9a6c1e59cb1ad0ea0f4b3a58d687476627669b0e8ea41e9674b1ad06bb4d1749d662e91b343b304
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrlr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrllrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x6b4d68e5a72d0d99c9b3391b33663666cc0
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrllrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1acd98d9ac359b31b3583c539a365b26cce391cb93a71c87366b4d40d9b1e1cd8f069cd1b3963668e6cd580eb61d6875a3d0674e8e9d0c6b638e70d6c71d8e0e59a356a6b4d686b4d68d9b1b3601e8f0f1e0ce9d1d3a18e59cb1a6acd5a8d9b00
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrllrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x6ad4d69ad0e5a72d1b33663667303635ad351ab53969a86c366b4d6872d35a3666c6b3606c6d8d9ab0d8397272e46e33663666cc1b33718d99b30e66c6d3386cd8d9c0736b4d41ad35a399a73343666c6ce1b38d8d9c7036d81cb93968d99b31b3360d99b31acd86b63670d69b039b56a0d59b2d91b2ce5c86db00
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrllrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.l.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrllrllrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrllrllrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrllrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrllrlll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrllrllr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrllrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x6b4d69ad1ad35a1d3a3ac7581b0d69ad35a35a6b43a74758ec0d835a6b98d730d66cc6b3660eb1d613986b4d731ae61acd98d66cc1d63b09cc0eb475a135a6b46b935c874e88
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrllrll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrllrlr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrllrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1ad35a397272d0d99c9b3391b33663666cc0
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrllrrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1dd3a19b0eccd83d3a3a743361d99b033a7474e8635ad351b3a61b1b4da386d8d8d8e71c1ad35359a6b343b19e3c0dc366c6cd86e0d59b2d91b1b1b363701b363699cc35b1ccd835a6b335a61ad35b301ad35a35a6b435c9ae46b366359b300ecd8766c1d9b0eb60674e8e9d0c6ccd8d9c366c6b835a66c6cd86ccd8d6c0d69d874ec1d3b0e9d0356a6b4d686b935c8d66cc6b36600
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrllrrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x6b366359b30d66cc6b3660eb1d613668d99b31b33661b6c38dc636c71b306ce3670d9c6ce0d9b1b3361ad8d9b01d8d9ad35a0359b31acd986b366359b30758ec27346ccd8d99b0d99b31b3360d71b1ace1ad35b0d69c0e6cd69ad00
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrllrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.r.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrllrrlrll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrllrrlrlr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrllrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1ab535a6b43969cb46ccd98d99b30370d9ad35a1ad35a397272e41b0d5a9ad35a1cb4e5a3666cc6ccd981b1b35a6b435a6b472e4e5a0d8399c9cce46e33663719b306ccdb18d99b8c399b1b635a746b4d68361ccd8db1d3a35a6b41b01cd9ad35a072d3968d99cc6cce60dc66cc6e33661cd9ad35a0e39b61c39b356a1c6d8e036d81cce4e5c8dc66cc6e33660d99b8c6ccdc61ccd8db1b3a61c399b1b6358e039b35a6b40d69ad1b339399c86e33663666cc39ad1c6ce1ce38d9c06db00
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrllrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrllrrlrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrllrrlrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrllrrll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrllrrlr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x6b4d69ad1ae4d721d3a3ac7581b0d69ad35a35c9ad0e9d1d63ac0d835a6cd98d9b30d66cc6b3660eb1d613986b4d9b31b3986b366359b30758eb09cc0eb475a135a6b46b98d73074e88
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrllrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrllrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.l.l.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrllrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrllrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.l.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrlll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrllr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x6ad4d69ad0dc71b8c6e38dc61ba7474e838dab535a6b41c374e8e9d071b56a6b4d68380db35a6b40d9ab5a1e3398f19cc36cd69ad071b6c386d9ad35a0e36d8606db0356a6b4d686e33718dc66e30dd2e9d071b56a6b4d68386dd3a0e36cd69ad0701b6ad41b35a6b4399cc733986d6b4d438db618db56a1c6db0c0db602
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrlr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1b36363a59d2c6b473638d9c3671b0da6d1b86cd86cdc35b0366731d86b63c1ab663b0ec7406ae5c9ce391cb39606ccd71c726b638f1c1d8b93a5d20ecd8d81d2cd8d8d6c6b47366ac1b3706cce6c3b072ce58d6366ac6acd960d6cd83666b4d687606b663cc3a7435a9d9874e80d7638e4ec5d23a59b03666b63b0ec4f361d1d88e9674b075a681ae9d19e898eb4d0ea7435a9d9874e80
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x74eb30e9d0e9d1e8335a6bc598ece58d0e9d983a9e59b1874eb034e66c6d8d6361b363699b06ad3566ad46c6c366c6b6336075b0eb43ad1e806b4e9d1d274b19b363670d6c6ce0d6c6ccd86b6366c0f47a1e881ad3a759874e874e8f419ad366c72738e7069cd835a6cd8ce60d69ce3c3c7833a7474e8686b4d666ba4c0f47a10d69accd69b33986b4d6c1ad35b30e9ad81a07a3d08
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrlr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x74e8cf44cd69ce3363356a6b4c6c1ad3599ad306b4d666b4e8d9ac760d0d69ad78981e8a35a66b335b1ad83b0d6cd8760d99b3658d9b0766c1da6c3a0e9d1d274e8e90356b4d6cc3a760e9ad9874e831aec5d2798b1b340d5d763c3c7830ebc5983af1661e831b335cb939c72358769876698e86ba5c9d2c63b30eb4c474b341af47a1e898f52ce96340
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrllrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x6b4d39a6d8761ad8e1b3369ad0ec35b8760766c3a3b13ad361d1e620
  decide +kernel
