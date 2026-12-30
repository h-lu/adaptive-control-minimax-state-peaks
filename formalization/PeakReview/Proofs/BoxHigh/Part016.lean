module

public import PeakReview.Proofs.BoxHigh.Part015

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7662 leaves, numbered 123886 through 131547 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrlrrllrrrrrllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.r.r.r.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x6cf1b1b360e6c7361b3636439b1cd1b3351b34d4d839e1b34d4734d4d61acd358359a6c9b1b26ad1b33635a0d9b1b346ac6ad26b3351ab34d636686ad5a0d59a6b1b346cd361acd3661ad363668d83669ac6cd1b34d61ad3636686cd363668d961acd35354d59a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrrrrrllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.r.r.r.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x73c37878db8e6c06ec3b1ce580f1cf3c06e39b981b71cd83c78733636683c786cd351b34d93560e734e46e393561ad34d980f1cf306e39b41b6c723c71ab0e69b1b30e6c6b31acd81e70d9cb4366b1acd0db1b346b360d9669ac6cd1acd3580f1e1cec3b1b3439b46cd81bc3c6d0dd1cd83669b31acd86b363581b8e6c371cd0d66c6b1acd0d9b1ac6b361acd8d40
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrrrrrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.r.r.r.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.r.r.r.l.l.r.l.l pass_llllrrrrrrllrlrlrrllrrrrrllrlll pass_llllrrrrrrllrlrlrrllrrrrrllrllr

theorem pass_llllrrrrrrllrlrlrrllrrrrrllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.r.r.r.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x6f0e6e0ec6e6c73606e6c7360f1b86cd8d90770d9cd8e60d9cd34734d36039e781f1e0dc6cd8d9a07378e0dcd1ccd581e370e69ac6cd0dc6c6cd86cd350d9b1b31ab1b2cd0e6c7346cb1b335346accd6039f1c1f18d9ab0736c36c6cc1e36365a3669a9a35669ac359a6b1b341b8d9a6a39a69ab0e59a6b0d9a6b1acd0d99b1b346cd36039bc1cdd0798d9ab0d9a6b0da6b1b341e36b0da6cc3a731b34359a6b1b346cd3607636366c39b1ac3669b1b34359a6b1acd1b34d40
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrrrrrllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.r.r.r.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1cde3c0de3c1cf0dd876372c1bb0ec6cd00f1b7873701b7873703c7873a39b0e6c6b00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrrrrrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.r.r.r.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.r.r.r.l.l.r.l.r pass_llllrrrrrrllrlrlrrllrrrrrllrlrl pass_llllrrrrrrllrlrlrrllrrrrrllrlrr

theorem pass_llllrrrrrrllrlrlrrllrrrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.r.r.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.r.r.r.l.l.r.l pass_llllrrrrrrllrlrlrrllrrrrrllrll pass_llllrrrrrrllrlrlrrllrrrrrllrlr

theorem pass_llllrrrrrrllrlrlrrllrrrrrllrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.r.r.r.l.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1cde0e6ec0f3c1b3c731b3606ce6c6cd839b1cd86cd3507c7839e1b3636439c6cb1ccd4d03c6de1cd81b71cd83c786cd8d981d8e73639a0e734d1b34d581cdc39b0da6c6b3439a6b1b361b50d9b1b26ac6acc39b1b26ac6cb346ccd80f1b71cd06d9a399ab07639ac39a6b073639a3563659a3599b0d666b1b341e38d9a6a3669a9b0d59a6b0d669ac6cd0d669ac6b4d80
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrrrrrllrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.r.r.r.l.l.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1cf3c0f3c1b3c731b8d80e6f1e06f1e0e786cd8d9a03c786cd369ac1b36366d0d86ce68d9b0d5ad0d5a6b3446f0e6c39a6c6cd0e66c6cd86b350d9b1b26ac6acd036736367341cd8e6c356ad07370e6c366a6b360d9ac6cd86c1cf0dc6c6cd83c6c6cd86b34d90e6c6cd1b2d1b34d4d06d4b394d5a6a6726ac0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrrrrrllrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.r.r.r.l.l.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1bc39b83c6d9cd81b9b1cd83c786ad681d8e73639b039cdc39b06f0e6e0d9a9cd3600e79e079e0d9cd366c07378f0378f073c367346e3601e3c368da935a6cd19c8dc73706b4d9a1b34da6b0c733639a6b0da8d6b440
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrrrrrllrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.r.r.r.l.l.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.r.r.r.l.l.r.r.l.l.r pass_llllrrrrrrllrlrlrrllrrrrrllrrllrl pass_llllrrrrrrllrlrlrrllrrrrrllrrllrr

theorem pass_llllrrrrrrllrlrlrrllrrrrrllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.r.r.r.l.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.r.r.r.l.l.r.r.l.l pass_llllrrrrrrllrlrlrrllrrrrrllrrlll pass_llllrrrrrrllrlrlrrllrrrrrllrrllr

theorem pass_llllrrrrrrllrlrlrrllrrrrrllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.r.r.r.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1cde3c0de3c1cf0de1e36e39b01bb0ec739b1cd003c6de1cdc06de1cdc0f1e1cf3c0f31b3960e761b636600
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrrrrrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.r.r.r.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.r.r.r.l.l.r.r.l pass_llllrrrrrrllrlrlrrllrrrrrllrrll pass_llllrrrrrrllrlrlrrllrrrrrllrrlr

theorem pass_llllrrrrrrllrlrlrrllrrrrrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.r.r.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x7c3e0ec739bc1cdd80739bb0737700de1cdc1d8dcd8e6e037370e6c1e3c39a6b4734d603b8739b1cd81ce6c7360db1cd86cd36401e70d9e39e780f1cf8e00d9e39f1c0f1cec0737839bb03e3c1b366c6c86cd968e69a68798e66c3669ac00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrrrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.r.r.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.r.r.r.l.l.r.r pass_llllrrrrrrllrlrlrrllrrrrrllrrl pass_llllrrrrrrllrlrlrrllrrrrrllrrr

theorem pass_llllrrrrrrllrlrlrrllrrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.r.r.r.l.l.r pass_llllrrrrrrllrlrlrrllrrrrrllrl pass_llllrrrrrrllrlrlrrllrrrrrllrr

theorem pass_llllrrrrrrllrlrlrrllrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.r.r.r.l.l pass_llllrrrrrrllrlrlrrllrrrrrlll pass_llllrrrrrrllrlrlrrllrrrrrllr

theorem pass_llllrrrrrrllrlrlrrllrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1ee0ee1b3d8763673760e6e807cf03cf06e3c7386e39a003f87c07e1f03673e3c0f8e1ce3669a839d9874d600
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.r.r.r.l pass_llllrrrrrrllrlrlrrllrrrrrll pass_llllrrrrrrllrlrlrrllrrrrrlr

theorem pass_llllrrrrrrllrlrlrrllrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1e7ec1be7007ec1be7803e1f81d8e73760e6ee00e73760e6ec06f0e6e0ec6e6c7341ce69a3669ab0798d9ac3669ac03cf06cf1cec1e39b01b3c7386e39b039ba1cdc1d358d668d9a6b001cf8e7c780f1cf8d803e39f1c0f1ce81f60fb03e3c1b8dc7346cd81b8dc6c6a3c6c726b2c1e68e66a8d69ac00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.r.r.r pass_llllrrrrrrllrlrlrrllrrrrrl pass_llllrrrrrrllrlrlrrllrrrrrr

theorem pass_llllrrrrrrllrlrlrrllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.r.r pass_llllrrrrrrllrlrlrrllrrrrl pass_llllrrrrrrllrlrlrrllrrrrr

theorem pass_llllrrrrrrllrlrlrrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.r pass_llllrrrrrrllrlrlrrllrrrl pass_llllrrrrrrllrlrlrrllrrrr

theorem pass_llllrrrrrrllrlrlrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r pass_llllrrrrrrllrlrlrrllrrl pass_llllrrrrrrllrlrlrrllrrr

theorem pass_llllrrrrrrllrlrlrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r pass_llllrrrrrrllrlrlrrllrl pass_llllrrrrrrllrlrlrrllrr

theorem pass_llllrrrrrrllrlrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l pass_llllrrrrrrllrlrlrrlll pass_llllrrrrrrllrlrlrrllr

theorem pass_llllrrrrrrllrlrlrrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x754
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1b34d8d4d8d593568d669a3a8d56a4
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x6ad68b3658d669a99b26ad0d8
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrllrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1b2cd4d5969ab0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrllrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.l.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x6cd358d668d9a6a3669a9ab0d59a6b0d9669ac6b0d59a6a6b46b235669ac6cd1acd1ab4d0d669a6a9aad0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrllrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.l.r.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1b34d8d9a35a6a35a6a70d59a6a35669ac6cd0d5a6b3439669acd870
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrllrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.l.r.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x72dc73478d83747387361acd4d66c0e71e1b363668734d8d9a359a839cd8e6878db0d9a6a1b8e4d58d59a0d5a6b361c6c9ab52d1b34d4d6359359a0d59ac6cd86d1b526b4d4e391b34d4d58d598d6686ad5a0d9a6a6ac6acd1b3361b34d636686acd4d66c1ab358d9a6c3683672c72cd86b34d61b34d636686ccd8d9a3669b06ccd8d9a3669b0d66c6cd06cd363668d9a6a3669a9ab035ad166cb1acd36638d93596835a6b346726d4b1acd8d9a368da4d599a1b50
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrllrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.l.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.l.r.l.r.r.r.r pass_llllrrrrrrllrlrlrrlrllrlrrrrl pass_llllrrrrrrllrlrlrrlrllrlrrrrr

theorem pass_llllrrrrrrllrlrlrrlrllrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.l.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.l.r.l.r.r.r pass_llllrrrrrrllrlrlrrlrllrlrrrl pass_llllrrrrrrllrlrlrrlrllrlrrrr

theorem pass_llllrrrrrrllrlrlrrlrllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.l.r.l.r.r pass_llllrrrrrrllrlrlrrlrllrlrrl pass_llllrrrrrrllrlrlrrlrllrlrrr

theorem pass_llllrrrrrrllrlrlrrlrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.l.r.l.r pass_llllrrrrrrllrlrlrrlrllrlrl pass_llllrrrrrrllrlrlrrlrllrlrr

theorem pass_llllrrrrrrllrlrlrrlrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.l.r.l pass_llllrrrrrrllrlrlrrlrllrll pass_llllrrrrrrllrlrlrrlrllrlr

theorem pass_llllrrrrrrllrlrlrrlrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1d4ab966a6b2cd619c9d528b4
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x6ae59a2
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrllrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1d4
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrllrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.l.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1acd68ce4da96366c6cda1b51b589ad35672c38e436b0d5ad139669ad68b4d961b1b23c74c73781ad359a86ad3672c387393658ec6c9ae36436b4356b4473d0dc39c9b2c76353c720f1a6b46cec6c86b5a0e9e1d8d986e8e7072cd3566b06cb35359a6b0d81cb34dac59cb06cb35356ad19a6d4b0d872cd4d65a6ac36369359acd19c8d669ac734d86ad686b4d9a31b34d4d8d90d5ab435a72cd1835a72cd0d5a6d2ce51c359cad19c9b52c6d4b358d669ad0da36a4d5a6cd1c721b51ad688
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrllrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.l.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1b52ce58d69b2cd471c9ad68b4368da9356cb3945c8
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrllrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.l.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.l.r.r.r.r.r pass_llllrrrrrrllrlrlrrlrllrrrrrl pass_llllrrrrrrllrlrlrrlrllrrrrrr

theorem pass_llllrrrrrrllrlrlrrlrllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.l.r.r.r.r pass_llllrrrrrrllrlrlrrlrllrrrrl pass_llllrrrrrrllrlrlrrlrllrrrrr

theorem pass_llllrrrrrrllrlrlrrlrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.l.r.r.r pass_llllrrrrrrllrlrlrrlrllrrrl pass_llllrrrrrrllrlrlrrlrllrrrr

theorem pass_llllrrrrrrllrlrlrrlrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.l.r.r pass_llllrrrrrrllrlrlrrlrllrrl pass_llllrrrrrrllrlrlrrlrllrrr

theorem pass_llllrrrrrrllrlrlrrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.l.r pass_llllrrrrrrllrlrlrrlrllrl pass_llllrrrrrrllrlrlrrlrllrr

theorem pass_llllrrrrrrllrlrlrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.l pass_llllrrrrrrllrlrlrrlrlll pass_llllrrrrrrllrlrlrrlrllr

theorem pass_llllrrrrrrllrlrlrrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1e55ab5a2ce51692ada96729ab4d9339365871b49ad359a2d1b3353668d9a6c356b0d69b344d9a6a6c6c8751ab95a26d4b2d669ac2e46cd35358d59a359a359a68d5a6a3566a6a70d6599a8751ab659a89aad528
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1acd8d6359b0d66c6cc359b1b31b2c3669a9ac6b3436699a9ab46b343659a6cc6b346b34d0d966c6cc6b346b34d1b34d8d4359a6c6a6ac6cb30d6699aa6ab46ad0d65a9725ac8
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1acd8d6359b0d9a6a359b1b26ac366666cc3659a6b1ac3566696b235669ac6b46b4d1aad43555a359669ac6b0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1ce69a39a6ac359a6b0d669b0d59a6b1ac6c8d59a6b1ac6c9accc35999a9ab0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x6e39b0d9b0d9a6b1b343669ac6cd1b34d4359a69ab1ab343659a6b1ac3669a9ab1ab346b46b343669a9ab1ab346b346b346b34b50
  decide +kernel
