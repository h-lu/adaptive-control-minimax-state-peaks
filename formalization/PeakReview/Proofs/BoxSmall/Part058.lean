module

public import PeakReview.Proofs.BoxSmall.Part057

/-! Appendix B, small tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7660 leaves, numbered 449960 through 457619 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.SmallProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1ace6c70d6738e0d69ba743a744d86b374e874e8f41b03ad1d6875a3ad0366b4d6874e8e9d036d871b8c6db0cdc61b56a35a6b46b4d68363a6acd69ad070db1ad35a35a6b41b1cd9ad35a0e06cd35a6b438d8d6cd8761b0d9b3619b1b5a38d835a6b47663b307c26c72d35a366726cce439c7386b35c359ae036d81ad35a3b31d60f14d8d69a9b334e668738e4d66c6ce06da01b56a35a6b46b4d680
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrrrlllrl pass_llrlllllrrrlrllrlllrrrlrlrllrrrlllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrrrllll pass_llrlllllrrrlrllrlllrrrlrlrllrrrlllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrllrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1cce4e5c8e6731cce60e69b1cd9ad35a0e1cd3639b35a6b41c1d3a3a74336356a6b4d686b4d68d6cc6b6606c3a7474e866c6acd69ad0d69ad1ae635c836039ab535a6b40d69ad1cce4e6721cdab0e3718db61c6e30d9ad351ad35a397272e41b1b6356a6b4d4386d5a8d69ad1cb4e5a0d8db1b3561c06d6ad40
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrllrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1cce4e6723719e31b8ce60e66c6d8d5a9ad35a0e1ccd8db1b35a6b41c1d3a3a7433635a6b46b4d686b4d68ecc6b6606c3a7474e866c6b4d4d69ad0d69ad1ad98d6cc0d80e6ad4d69ad03969cb47339399c87366b4d438db618e6d5a871b6c30d9ad35a1ad35a366726cce41b1b5635a6b472d3968361b35a6b435a6b4733939720d8db1ad3535a6b41b01b66b4d680
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrrrllrll pass_llrlllllrrrlrllrlllrrrlrlrllrrrllrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1ad35a35a6b43666cc6ccd986ccdc63666e3036d0d9ad35a1cb939723719b31b336606e0d5a9ad35a1b3398d99c8d99b8c6ccdc606e1b35a6a3969cb46ccd98d99b30360
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrrrllrl pass_llrlllllrrrlrllrlllrrrlrlrllrrrllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrrrlll pass_llrlllllrrrlrllrlllrrrlrlrllrrrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1e8f4333e8f4333b361d9b075b0eb6061b3575b0e6b43ad1e83075d68ed0fa0c3af47a1e89818d9a69d2cd8d3666c6b61b36386cce635b0e66c7606b4ec3a70e9d874e80d72e4e58d9a0d99ad8e393b1c788e966875a6835a66ad98ee0d6c760d6b1d9a1ad3b03d19e21ba59d2c6b41aec71d274ba468ecc0da9d661d3a1d3a8c0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrllrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1aeb47a1e8f418e66b598ec3b31d0d6cc7661d23660d7a3c331ba59d2c6835a6ba74749d3a31874eccc0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrllrllrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x74ba4e96339c78738f066e9d0d1b396358dab1b35606cd33698d99b4da078b33a7474e8636699ab356a366c0d5d2cc6ad6c6c074d6cc3a743d1e80d99ae6c3b0ec70d6cda1d87623b345d27662c0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrllrllrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x74b3a58d68e59cb1cb361b63566ad41b339b06b4d8da6b435b072ce58d68d5a9cb4d46cb64d99c6c8359b4d683599b3563672c1e701accd59b2e472cd83b360d6b6358760d99b38e4e9c7235875a6c1d9cb18e80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrllrllrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x6b3670d66ce0ecd875b03d1e13674e874e88d9c6c6ce38733635b0d9b1c1ad8ec3a70e9d874e06cd69ad0d69ad1ae4d680d66ce1b35875a39ad078a6ba743a51b2e4ec71c8e5c9cb0d6ad46b4d4d69a80eb61d6c1d68ed0674e8e9d0c6ccd8d6c35b1d8356cc761ad8ec0e9d1d27a30e5a6b46cce4d99c86b366359b30d66cc6cd601d68f43d1e833a7474e863b1c72762e91ac6b4d68e669b34366c6cd86cd8e7003e2ccec761d8ec186cd762f13075e3c3c4c3ad980
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrllrllrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1ae9d1e87a3d063d2cd8d60d6b31d9835ac75a61d3a0f458
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrllrllrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrllrllrlrrl pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrllrllrlrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrllrllrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrllrllrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrllrllrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrllrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrllrllrll pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrllrllrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrllrllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1e59cb1a3a3b313b331d1d48d98d59ab51b346c6cda361ad8d8d8d9b06cd364d9b1c8d8e70d69ad1b6c0d9b1a731b34db01ad8da66d30d6c6b9835a6ad9874dac035a69b3638d71c366c7876383b1c762763a3a40
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrllrllrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1d98ba4eb163668da6b46c6ce1ce3635c1ad8d9b0db4366e0d9b1b86b606b4d8e6b60d6c3667361d835a6c6cd58d9cb06b9c1ad9b43b00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrllrllrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1ad35a35a6b435c9ad1d63ac0d8d59ad351ab53666c6c86c35a6b46b4d686b4e8d6c7606c6cd8d9cb0d83666cc6cce61acd98d66cc1d63ac3ac7607361cb4d4d99b1ccd83666c6ce1ad8e359c0e6d5a81ace4d668d66cc6cd83b1e1e3c0e6c3566cb91cb39721b6c03c55a6ce393671c8d8db1d2c1acd8d9cb19b63606b4e71c9e319ad35a35a74360d69accd9b180
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrllrllrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1b63366c6b61ad8f06b635b0d6c76074e8e743d1e80d72e4e5c8e59b0399ad8e393a71d235875a6c0d666b635cc369d83a7661d3b0346bb1674b1ad06ba74749d2c63acc0e9e61d3a1d3a30
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrllrllrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrllrllrrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrllrllrrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrllrllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrllrllrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrllrllrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrllrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrllrllrrl pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrllrllrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrllrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.l.l.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.l.l.r.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrllrllrl pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrllrllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrllrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.l.l.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.l.l.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrllrlll pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrllrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrllrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x75a63a3a4eb31748d98
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.l.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.l.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrllrll pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrllrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x75b30f43d1e833d9d68eb43ad1e830ebad1e1e3c183ad1d6833d3a3a743361e9d1d3a19b075a3ad061ebc5987a87a3d067a747499b0eccd83ad1d5a0c1eb47a15d68eb428fa2b3ad1d685818
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrllrl pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrlll pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x6e9d1e8335ce29b3669acd6359b07c41ad635acd9c6ce0e06b4e9d19d3b0e9d066b366359b30d673361acd9c0f1e1da3c035a6b4cd66cc6b3586b3670d9ac1e3c3c407a3d0f47a03b19ad6b361d835d8c35b58e1e60d74b19b336359b0dc71b386ce360e9c74e1ad8ec35a701ad9cb1cb396073365c9b8e391cb93a5c83b4d80e9c749fa263d30f31d00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrlrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x74e8e9d0d73a3c3d87a0c6b6763a3a74186b7a3d063ba5c8c0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrlrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1ccd9b1b336359a1b39c7380d6cd66c3cb035ad359a6cc3738e41adad1d03a7474e86b9678e39c1c3b9630d6e71c8c7a607a586e8cd98d99b30db1b3635a6b41b1cd9ab4386d8d66b4d438e6d1c0d6c6b61ad8d6c1ccd8f2c66e0e66c74cdc01b3cc5d238d99ac6ccd86e38d98d99b078e3c70e66e1ad86b63b0074b3e58c7987a623a3666cc6ccd986d8d6c38e71c39b1c6ce06b63b0ec70d9b1b361ad8d6c03699b34d93666c6c8e71c9ad8e3900
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrlrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.l.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.l.r.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrlrrlll pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrlrrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrlrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1ba74748c
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.l.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrlrrll pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrlrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1ae9d1d3a0cd69e9d18cd9a6cd1acd98d66cc1e2f1e01af14e99b3358d66cc6b358378f006b4e9d874e875e3c3c7830d9ade3c1819acd98d66cc3b3361b3666c0eb475a10d69d3a3a743a6b78f061d3cc0cd66cc6b3661ace66c359ccd81d68f43d801e8f43ad1e80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrlrrl pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrlrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrll pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrlr
