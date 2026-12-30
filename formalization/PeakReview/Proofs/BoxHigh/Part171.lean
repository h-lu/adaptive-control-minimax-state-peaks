module

public import PeakReview.Proofs.BoxHigh.Part170

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7857 leaves, numbered 1324505 through 1332361 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrllllrlrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.r.l.l.l.l.r.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1fc7e01fb07c0ecdc8e99cd01fc3c0fc3c1e66c6cd8039d69b360f1e1c3c7c1b5686ce5369ad08f3368e66c1f0f0d5b341e36c359a6c8da6c6cd1b00d9e66d1ce3683e1e1aad66c0f1b86ad46d34d9a30ecd8d9a1b639b0d96873639a356365a981f8e70f1b03e3639b078f0da69b340f9b1cd079b1c8f1c6ac0e6a6b4734d61c6ad9a26ad4b46cd364d3564d6680
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrllllrlrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.r.l.l.l.l.r.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x7e1e31f3c0f3c1ecd00db9394f51ce273c2eb440db9394f66873c273c2ed3441f43d1a3e69ce6079a78d839da680f726a2a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrllllrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.r.l.l.l.l.r.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.r.l.l.l.l.r.l.r.l.r.l pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrllllrlrlrll pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrllllrlrlrlr

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrllllrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.r.l.l.l.l.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrllllrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.r.l.l.l.l.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.r.l.l.l.l.r.l.r.l.r pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrllllrlrlrl pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrllllrlrlrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrllllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.r.l.l.l.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.r.l.l.l.l.r.l.r.l pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrllllrlrll pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrllllrlrlr

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrllllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.r.l.l.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x7f363e1dc301fe707c783b507e3c0f8f81d9a6cda000f9a7360f50dad3672873639e3423cf18f7079e0f01b5a9b9371606db89cf0b91d5ad0e784f1e1c6ad9a883e1d6d0d91ed39a0f3639b06f0dad01ba95a00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrllllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.r.l.l.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.r.l.l.l.l.r.l.r pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrllllrlrl pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrllllrlrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.r.l.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.r.l.l.l.l.r.l pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrllllrll pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrllllrlr

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.r.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.r.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.r.l.l.l.l.r pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrllllrl pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrllllrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.r.l.l.l.l pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrlllll pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrllllr

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrlllrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.r.l.l.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x7cd8e78c1b56b506d9ca6dc4e6e1720e78dc47c3ada1e3c21c1f7079e0f07cf03e38756a0366e4db458f51b4e689cd8e4b640d9d5ad0d9cd84e6c73471ab523ab1cd34d1accd607b4e683cd391e38d83d61d8d983a95a6ad35803f1e07f07e7803b363b19e36d101fdc0fcc03fc60fb01f387875639a691d8e8e6b00734e6e42ea4e569b8b36a51639da39e11ed0ed3478e381b51b2b94e785c9ab2c278f0b6a4d69a968e669b26b3438d5ab440
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrlllrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.r.l.l.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1fb4e6c07e6c7c3b8600f6d0d371ada23cd39b073a8735a6ce9439b1cf1b8840
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrlllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.r.l.l.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.r.l.l.l.r.l.l.l pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrlllrllll pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrlllrlllr

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrlllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.r.l.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1f1f680ecd366e40f8cdb48ed39a1a6dad0da736107b0f3c1e0f9e07c783ab6680d5b68b3940
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrlllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.r.l.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.r.l.l.l.r.l.l pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrlllrlll pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrlllrllr

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrlllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.r.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.r.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.r.l.l.l.r.l pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrlllrll pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrlllrlr

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1ff5b40fcd8e6c007ff0ee18f9c1f1e0ed401ff1e07c783b34d41f8c3cc74000
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.r.l.l.l.r pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrlllrl pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrlllrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.r.l.l.l pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrllll pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrlllr

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x7ee07f1f800f70cdae688f8f076a1d69b360e6c73c61c03dc336b9a23e3eb9a01d9a76d0cdada207669d734336b9a20f878c7e3c0f8f0756cd01d7345407375cd03c78fd0f4723e69cd81e6c78ee18371ab672800d73455f0f18f707c783b503ca8d9ca6d939e1721372729d5b343c784f1e16adc9ca2176b45480
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.r.l.l pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrlll pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrllr

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.r.l pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrll pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrlr

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1ff703f8fae68001fff878c7cf03cf07b3400ffc3e03e3c1d9a6cd03f1e07c783b34d4001ffe30f31d0f61d3807f1cc7360000
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.r pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrl pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrl pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l pass_llllrrrrrrllrrllrrrlrrlrrrlrrlll pass_llllrrrrrrllrrllrrrlrrlrrrlrrllr

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l pass_llllrrrrrrllrrllrrrlrrlrrrlrrll pass_llllrrrrrrllrrllrrrlrrlrrrlrrlr

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1ffee07e7003fe703f38001ffd983c07f1800
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r pass_llllrrrrrrllrrllrrrlrrlrrrlrrl pass_llllrrrrrrllrrllrrrlrrlrrrlrrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r pass_llllrrrrrrllrrllrrrlrrlrrrlrl pass_llllrrrrrrllrrllrrrlrrlrrrlrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l pass_llllrrrrrrllrrllrrrlrrlrrrll pass_llllrrrrrrllrrllrrrlrrlrrrlr

theorem pass_llllrrrrrrllrrllrrrlrrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r pass_llllrrrrrrllrrllrrrlrrlrrrl pass_llllrrrrrrllrrllrrrlrrlrrrr

theorem pass_llllrrrrrrllrrllrrrlrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r pass_llllrrrrrrllrrllrrrlrrlrrl pass_llllrrrrrrllrrllrrrlrrlrrr

theorem pass_llllrrrrrrllrrllrrrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r pass_llllrrrrrrllrrllrrrlrrlrl pass_llllrrrrrrllrrllrrrlrrlrr

theorem pass_llllrrrrrrllrrllrrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l pass_llllrrrrrrllrrllrrrlrrll pass_llllrrrrrrllrrllrrrlrrlr

theorem pass_llllrrrrrrllrrllrrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x7ff0f807d00fa0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r pass_llllrrrrrrllrrllrrrlrrl pass_llllrrrrrrllrrllrrrlrrr

theorem pass_llllrrrrrrllrrllrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r pass_llllrrrrrrllrrllrrrlrl pass_llllrrrrrrllrrllrrrlrr

theorem pass_llllrrrrrrllrrllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l pass_llllrrrrrrllrrllrrrll pass_llllrrrrrrllrrllrrrlr

theorem pass_llllrrrrrrllrrllrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x7aaad254
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x7396a39a78d18d68dc6a9cb64c6a3553696d26696aab498
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrllrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.l.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1cd3c6c2ed24e539b1e361ab51b4b69a31ccd0bab52d351353c6c6e361ab51ad34d69a31ad1ce3639c68d535a5ad26351aa9ab5334b556931a8
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrllrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.l.l.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1bc39e6c78d81e69cd0f1e1b2d90770df0e63747340dcb91b8e68d503de0770de398dc6d01be3e03e3e06e371b4738da01e3e0e731ad1cd98d6837687361e3ad0e6c1ad34d69a0d9b1ccd1a6b2d64c39b873707366358e66b1a87639ab0e668ec6cd1acd0d696b48734b693355aa40f7074d86ec39a86ccd54b55a46e5c8dc7346a8d568dc6ad478b64c6a3550
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrllrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.l.l.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1cddc781e70d6cb641be3c0f386e365b2039be3c078e771cd8072d9a73360f87347a39875439a73471ab648de1ce3639b1b41f0e70dd87360d69a6b4d0736366c36365ac980e6e1e39c1b35a6353666b4c6a1d8d9ab50e668eb91e3c356a1b33435a5ad20
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrllrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.l.l.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.l.l.r.l.r.l.r pass_llllrrrrrrllrrllrrrrllrlrlrl pass_llllrrrrrrllrrllrrrrllrlrlrr

theorem pass_llllrrrrrrllrrllrrrrllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.l.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.l.l.r.l.r.l pass_llllrrrrrrllrrllrrrrllrlrll pass_llllrrrrrrllrrllrrrrllrlrlr

theorem pass_llllrrrrrrllrrllrrrrllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1f3c0f3c1cf61cd1bb0e680fe1f7007e1e0de1ce368e9b1a80dec1bd81cba8d724d536ad472e4c6b41dc7835ab64369cb923e3c1cd96c86ce5c9836ad4b48738d39a4cd696b491cdda0f1cea0e6ad472e4c6b4733365b26350f8dc1bc365b486cce5b261e6c7343c786d2d90d99aa86ad4cd2d55a439a5b499aaa0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.l.l.r.l.r pass_llllrrrrrrllrrllrrrrllrlrl pass_llllrrrrrrllrrllrrrrllrlrr

theorem pass_llllrrrrrrllrrllrrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.l.l.r.l pass_llllrrrrrrllrrllrrrrllrll pass_llllrrrrrrllrrllrrrrllrlr

theorem pass_llllrrrrrrllrrllrrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1f3c0f3c1cceb40fc781f870db3723758735803cd1573639bd03ca8d5e8dc4dc5d21357364d685d520e6751ae6c26d39b0ba91d9b91bae683ae7078e3a80f61d8f41cde69cd8072af1e1d1ab6689ab668a0f61d3c1cdd072ae666ad26a1e8d71359723cb1e33a86b34307d4a950e67668734e6c26cce4ba91d9a723c6c6e1aad50d699a1d51d4ab9a6a73496ab549a88
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.l.l.r pass_llllrrrrrrllrrllrrrrllrl pass_llllrrrrrrllrrllrrrrllrr

theorem pass_llllrrrrrrllrrllrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.l.l pass_llllrrrrrrllrrllrrrrlll pass_llllrrrrrrllrrllrrrrllr

theorem pass_llllrrrrrrllrrllrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1fb81fc700fc3379a23e3c1d69b37207669b36839b1cf075403770f0d66b48f31d9686d07cf03b1ada83f187638373455cd33365a93503f83f38073b1f5874d61ec39b01f1a723c6e1b4b541e783ec39cc375a1cd03b2d91cd8f1a35501cec71b4736350f9873987b0e6a1b4cd2d569039a7b4366d84da736175217a952754a766d1e3683787c1cab65a43999b4b523e34e478db0d5a5aa1b4cd0e55ad23d1b26b476363685d2ad696926a74e63539b26a3365a5ad263513555a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.l pass_llllrrrrrrllrrllrrrrll pass_llllrrrrrrllrrllrrrrlr

theorem pass_llllrrrrrrllrrllrrrrrllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x754a
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1eab5152
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllllrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.l.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllllrlrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.l.l.r.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x6b4d3669a2eb24
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllllrlrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1acd364b93536669ad0bab44ea535a6c6cd1ab1b2d31ab3342
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllllrlrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1dc734738e6839b873706ccd8d6359a6b039b1e361acb591cd3639a6b0e0dce39a399b078e639b0d66c6cd078d8e6c365a8d9b1b26c0d65ad25ab526a6b2d4cd598d683b1b31b3347358d9a1ad2d6686ccd8d68d69b0d5a86b2d64cd91cd358d9a3658d9a6a68d599ac1d69a0d5a99a6b1ab5334d61c6b4b5a48e6cd351cd8e68d58734d34d5986cd3598d6686b36358d69b06cb34d63668d669ac359a6c86b34d6359b0d8d65a983ab52d350
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllllrlrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r pass_llllrrrrrrllrrllrrrrrlllllrlrrrlrl pass_llllrrrrrrllrrllrrrrrlllllrlrrrlrr

theorem pass_llllrrrrrrllrrllrrrrrlllllrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.l.l.r.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.l.l.r.l.r.r.r.l pass_llllrrrrrrllrrllrrrrrlllllrlrrrll pass_llllrrrrrrllrrllrrrrrlllllrlrrrlr

theorem pass_llllrrrrrrllrrllrrrrrlllllrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.l.l.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1dc9ca2aeb9a1cf09cf0bb3447c731e39a0f86f06d353669ac0f1e1b2d647334e69b0c1ea951d9a2aec71b4763636687546e4ab9699b26b09aad64b909d4ab56a669ac2ea90bea952a4ea94
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllllrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.l.l.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.l.l.r.l.r.r.r pass_llllrrrrrrllrrllrrrrrlllllrlrrrl pass_llllrrrrrrllrrllrrrrrlllllrlrrrr

theorem pass_llllrrrrrrllrrllrrrrrlllllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.l.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.l.l.r.l.r.r pass_llllrrrrrrllrrllrrrrrlllllrlrrl pass_llllrrrrrrllrrllrrrrrlllllrlrrr

theorem pass_llllrrrrrrllrrllrrrrrlllllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.l.l.r.l.r pass_llllrrrrrrllrrllrrrrrlllllrlrl pass_llllrrrrrrllrrllrrrrrlllllrlrr

theorem pass_llllrrrrrrllrrllrrrrrlllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.l.l.r.l pass_llllrrrrrrllrrllrrrrrlllllrll pass_llllrrrrrrllrrllrrrrrlllllrlr

theorem pass_llllrrrrrrllrrllrrrrrlllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.l.l.r pass_llllrrrrrrllrrllrrrrrlllllrl pass_llllrrrrrrllrrllrrrrrlllllrr

theorem pass_llllrrrrrrllrrllrrrrrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.l.l pass_llllrrrrrrllrrllrrrrrllllll pass_llllrrrrrrllrrllrrrrrlllllr

theorem pass_llllrrrrrrllrrllrrrrrllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrllllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1e398f1cc355ac8e69ac734d61c365b2668f1cd1b8e686b2d647334d636669ac361b2d4cd0ea8d56b497526a6b4b593356a4d44
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrllllrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.l.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1ead4b4d454
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrllllrrlrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.l.r.r.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x73669b4d0f1b1e3686ad4397266cc3c7c1b4d369a1b8da39c6d0d5a86cb64cd9835a69ad34369a6b4d19b2d931ad1ad34d69a3365b2635a1d90
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrllllrrlrlrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.l.r.r.l.r.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1b2d93364d6365ac99b31ac2d56b4d1394d96a66cc6b46b34d61ab51ad34d668c6ccd0
  decide +kernel
