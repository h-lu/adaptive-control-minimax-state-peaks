module

public import PeakReview.Proofs.BoxHigh.Part139

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7972 leaves, numbered 1085101 through 1093072 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrlrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x78f83aa3669ccda13669b345d48f87c1ad34d69a1cd8d68e6cc6b4356c86d34da68cd5a90baa55b34d8d9a6c2d56b24d44d56b4d14f87c1ad34d69a1cd98d68e6b1ad0d96c86d34da68cd5a986e39b0d669b239a6b1b346ac3669b266acc1ad34d69a1b34d8d69b0cd65b2635a3669a99ac6b43aa1ad34d69a3356a42
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrlrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1fc780fe3c03d46b9b09ae4b91d96c8f1b1e361d4397266c83e3e075733681d5b23c787507e1f03ce368e71b40ecb6478f0d5a81d4ab69a6d345ab526a0ec71cd1d8e39a1aad691b3364d68d99b31ad08fe3c07f1e01b65b23c6c78d86ad4397266cc39b2d91e3639b0d5a872e4cd981f87c0f38da39c6d03b2d91e3c356a0fc3c1e66d1b360765b239b1cd86ad40d69a6b4d19ab531ad1ad34d668cd5a98d681d8e39a3b1c73435a5ad23666cc6b46b933663586ad40eb4d35a68ba9350
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.l.r.r.l.r pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrlrrlrl pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrlrrlrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.l.r.r.l pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrlrrll pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrlrrlr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x6e2af1fc0751b34f866f109b34f19b42f2a42f7152a4f54a94
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.l.r.r pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrlrrl pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrlrrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.l.r pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrlrl pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrlrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.l pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrll pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrlr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1da95ca2
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrlrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrlrllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.l.r.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1cd8e68d58d9a6a635666a35666b1ad0d5ad0d59a9ad36135a6c6b3471ab523669ac6b346ac6cd35346accd60ea3a95a6ad3584
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrlrllrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.l.r.l.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1b68b394e6c73616d49ad352d0b9356ab51639a6a69ab26b346b34d61d46ad359a26b36364b642
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrlrllrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.l.r.l.l.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1ab56ad16728
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrlrllrrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.l.r.l.l.r.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1f9a683e83c6e1ab1b34d4c6accd472ccd636683cd8e6873c365878e35636598758d9a3666b06acb3535a6c0f2c73346ccd61cd6359a1b34d6359a1ab33635a35a6c35a6a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrlrllrrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.l.r.l.l.r.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x7e6c73980fe3639b00e785b526b4d9a8b1e3c36a8d6a6d36139a6b1b3471ab520ed39b06e1cdad0e69cda11e6c7360d9ab5a0dc6cd36473639b0e06e5683ce63c7306cd6a6d3606cda6c6cd0e6d1cd86ad41e6c73439e1b34d43c71ab1cd35341b568ae53565a6b07368e6c38d5acd1359a6c97239b1cd1b1ab26ccd0e0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrlrllrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.l.r.l.l.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.l.r.l.l.r.r.l.r.r.r pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrlrllrrlrrrl pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrlrllrrlrrrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrlrllrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.l.r.l.l.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.l.r.l.l.r.r.l.r.r pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrlrllrrlrrl pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrlrllrrlrrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrlrllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.l.r.l.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.l.r.l.l.r.r.l.r pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrlrllrrlrl pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrlrllrrlrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrlrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.l.r.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.l.r.l.l.r.r.l pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrlrllrrll pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrlrllrrlr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrlrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.l.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x78f0e356b44d9a6cdc85c8fc1f5cd01ab7167286cd8f1a6b6909db43371ae688f3639b06da86d69b350e6e4739a10da8e569b4e6c2e4dab45842d5b52b944f68a9573639b642da93956cb35168e73478da1b5a1ab35359b09ad363668e35642dcad13a956acb4d4514
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrlrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.l.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.l.r.l.l.r.r pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrlrllrrl pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrlrllrrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.l.r.l.l.r pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrlrllrl pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrlrllrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.l.r.l.l pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrlrlll pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrlrllr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1b95a2ce539c59b5a29e3c38d5ad136729b7137172172175272b4d5b5a2ce5166d4a2c2
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrlrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1e568
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrlrlrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.l.r.l.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1e3f036a35a6d3584da6b91db43939c6b9a21c6e5688fae681f9b1cd01b8b394e785b526b4d4b078d9365b48ed39b073c3873c36a39a6c90e1e6c7360dc6d43786b4d473639a23cd391e38d587334d598356ab50da7361726cb1b3353353568438
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrlrlrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.l.r.l.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1fc1f700ecd8f19b640f70cf1b88f3c1ea1d69b343c7841f683f34e6c0395a738b936b4503fc780fe3c01f3871dad0e7847c783ab5a0ecd366878dc3807e3c1d69b360766c6cd83c786ad41f1e0ecd350ecb1b34d03f3639b01f9681e3c38d5ad13669b345c8f1cd1ab1b2c9ab3340356b39459d4a6ba4da73458d9b51b4e6c273639b0e356a42dcad136a5729b2cb4d61720
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrlrlrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.l.r.l.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.l.r.l.r.r.r.l.l pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrlrlrrrlll pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrlrlrrrllr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrlrlrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.l.r.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x7f1e03fd83f3c003c6da2734e6c2e4756b9439b1cda139e347d0ed39a1c8751ab4e59b68a20f3c1ea1d5b343c7847c7e03ad366c0ecdc8ee19e371078fb40dcad01ab6a56a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrlrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.l.r.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.l.r.l.r.r.r.l pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrlrlrrrll pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrlrlrrrlr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrlrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.l.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x7e0fcf00d69b3694366e4770cf1b884f38676a39e11f1e0ead683b34d9b9078f0e06e5686e2b94e785d49ad3668b08
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrlrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.l.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.l.r.l.r.r.r pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrlrlrrrl pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrlrlrrrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.l.r.l.r.r pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrlrlrrl pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrlrlrrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.l.r.l.r pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrlrlrl pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrlrlrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.l.r.l pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrlrll pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrlrlr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1b8abc7871ab6689b34f19b90ba90ba93dc54a94
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.l.r pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrlrl pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrlrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.l pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrll pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrlr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x7ab72b45728b3a9454
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x772b459ca6ad4b4d58d669ac2da93569a9617275528
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1f9b1cd03eb03c786b34d46d363668d586cd364d35661b8e4d3566359a0f3639b06e3669b21cf0d96a39b1b26879a68f19b0e669b306cb53353568d669ac0f34e478e3561e334d59874d98d99a1acd358d66c1b34d4d358d668d669ac3596a0f87c1b33635a35a6c1d366359a39a6b0d66c6c873635a369b0d9a6a359b1b268355a6b36172729b34d4cd4d5a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x7f8f01fc603f8783ccd8d9b03b36366878dc36583e387669a875639a69a03f1e0ecb50e6b4c3cc7473581f9683e8371cd1b1b2cc6cd1accd635a03f60f81ec747358738e681e9c73473360f86e1b34d6359a036734d6366c1e39a39b0d669a873639b0d8d65a9873c365a39a7268e5a9a6b06acb4d4d9a6b06b4d8d9a3563659356668d599ac6b43a86cd363669b0cd65b247334d98d668d669ac359a6c8d69b1acd1ab0d669b266acc0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.l.l.r.l.l pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlllrlll pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlllrllr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlllrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.l.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x6da8da736139b91ce6a1c6b95a236cd4da6b0736a3c7343878e68e6c356a35a6c6b34438e569ab59a2cda944d966a6ad3585c9ab52c6b34d933564d5a16d52366cd8d91cd8e68d587363934d59878e36396635666c1ab4d69b06cd352d93568d669ac386ccd35a35a6c36a359a6c90
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlllrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.l.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x7f8fa01fe1e00fc783ab5a0ecd366d078f0ea0fc3e0766c73360799b46cd83c786ad36403fa1f03e3368e71b40f38e68e66c1f0f0d69b1b340f8f0799b1b341d9b1b23c6d1ab01fc731cd80fcd8e40f8786ab59a1b4d58e69ac2734d6366c363569b2478f0d9a6a366c6c9a3669a9a6b00ff1e03ec07e3c1d9b1b341d9a6a3c7346c1e63ab0e9acc07e31d587635987638e6c0fac1f06d34d366359a359a6b00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.l.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.l.l.r.l.r.l pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlllrlrll pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlllrlrlr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlllrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.l.l.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1bccd8d9b078f0d669b21e370d96a366c6c9a1d9a6a371c9b0e69a69b303f1b1cd81e6c734371b34d41f34d0eb1ccd0734d63668d58d9a6a4d599a8d599ac6b40f9b1c879a68f19a1ec3a6cc1b34d4d358d668d669ac1ce35639a6a68d599ac3666b1b3435a6c6b340
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlllrlrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.l.l.r.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1fb0ec70f47380fb0e9c3c730739a9b34734d603f1cc736079b1cd8371b34d903b4732733351d366359a1d472b4d66a26ad358d66c2da91cd358d9b0d58d669a98d9666a0db64d968e69ad07c3a6c8f1cd0dab41e39b0f1b43569b34359a6b1acd8706cda6c6cd0e6c7361b2d439b1cd1ab1b2d4d06ad5966a0
  decide +kernel
