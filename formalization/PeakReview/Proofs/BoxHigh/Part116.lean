module

public import PeakReview.Proofs.BoxHigh.Part115

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7937 leaves, numbered 898807 through 906743 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrrrrrllrllllllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x77cc1e0fa1e1e70e679a0d746b9b08e9e6c6f01e71e0dc786ad9b003c71d35d0f46b88ddc707c70e66ae6806f33c0ecf078e3a837987635cd8e6f0035b1749ca78e356cd0d9a78d8750e69cd874766880
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.r.r pass_llllrrrrrrllrlrrrrrllrllllllrrrl pass_llllrrrrrrllrlrrrrrllrllllllrrrr

theorem pass_llllrrrrrrllrlrrrrrllrllllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.r pass_llllrrrrrrllrlrrrrrllrllllllrrl pass_llllrrrrrrllrlrrrrrllrllllllrrr

theorem pass_llllrrrrrrllrlrrrrrllrllllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r pass_llllrrrrrrllrlrrrrrllrllllllrl pass_llllrrrrrrllrlrrrrrllrllllllrr

theorem pass_llllrrrrrrllrlrrrrrllrllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l pass_llllrrrrrrllrlrrrrrllrlllllll pass_llllrrrrrrllrlrrrrrllrllllllr

theorem pass_llllrrrrrrllrlrrrrrllrlllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x1ba36c4db1723cda39b81e398dee03957a3c4e581ce3e8357393943726a763670d6748740f54b30e956e93a53af0738ea1cce8dcd10ea36b668b93513e62cd1613956cd3a71b90e3cac4f2b4585d48
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l pass_llllrrrrrrllrlrrrrrllrllllll pass_llllrrrrrrllrlrrrrrllrlllllr

theorem pass_llllrrrrrrllrlrrrrrllrllllrllllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.l.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1b8cd5b23666cd1b0da66c3734f0738e356c86ce36983566d334d60d5b26726b1b33668da356b2636687543599ad3471ab648e9ae69b81d8d9c1ba39d81ab933698d68e66d1ab931b341cd8f0d5b23699b346d0da66c35b34e4734d3561accd983669b1b3363581b34d639b1ad0d5b23599ad346c0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllrlllllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.l.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x6b7c61d36b41cdd037473ce381cf072d9b1e360dc6c7386b2da68399e1b51ab64c3b8c78ce69b1b8d81ad97239a6e1b500e787878d98d9a39e1cd81d35b436730dd87360e669ac6cce635a03b8c78ce79c70798d6cb907a37601af1b873839b8786e3663668e9b1cd00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllrlllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.l.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.l.l.l.l.l.l pass_llllrrrrrrllrlrrrrrllrllllrllllllll pass_llllrrrrrrllrlrrrrrllrllllrlllllllr

theorem pass_llllrrrrrrllrlrrrrrllrllllrllllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x1be30e9b9b86e039ba0f19d35b439cc374736073cce0ec6b83d1bb03599b49ad1ada35c98e6681e3639e0d69a734d83669ac7363686ad641b9b87839e1c7635b436730dd61cd60396e363c6c1b8e639e0d699b4d00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllrllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.l.l.l.l.l pass_llllrrrrrrllrlrrrrrllrllllrlllllll pass_llllrrrrrrllrlrrrrrllrllllrllllllr

theorem pass_llllrrrrrrllrlrrrrrllrllllrlllllrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.l.l.l.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x7a37c60e7835ba39c39e078dc39c359cc6b476358d9a0738e3666cd0e69b1b8d86ad907c6396e8e6c3c6c0dcd8dc1ce3c365b340373743c1cf0e3b8c78cd9686b6359873b0e9ac07339c6d1e360dd87361cdc1b34d8d9b1ac074d78dc39c0f38c78cd9b1b3406d63971c359b0e9b61cd60d9a6c6ccd8d60d5a99cc6b46ccd636686ab5a683596b4d1b1ab64c371ce1ce1b36358d9b06cd8d6366c359b1b341b363668d5a8d96a700
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllrlllllrlllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.l.l.l.l.r.l.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1ade473733073740f46f3073c1ad9b1cc39b1cc6ccd0e666ac6b360ec6b61b4d6039e1c7635b0da6b0dc736074d6c3a6b0dc7383669ac6cd1b363580
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllrlllllrlllrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.l.l.l.l.r.l.l.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1cf3c383cc6b669cd80f46f3039b1e1b4d39a6c1cd8d6366c356c86cb9a38da986b66c730e6c6c6cd350d99ac6ace03719cd8e68d9b0736398d9b0d66c6cd073639c365b30d9a6cc6c1b9b1c39c71b334399ab1acd81acd366c3a8ea4e5a3666a6b1b346ccd80
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllrlllllrlllrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.l.l.l.l.r.l.l.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x7374370ef0f06e38e9b1d8d91bb0e9ac0733761cd878dc0dd874d873706ce39358d9b1b34074d78dc39c0f38e1e339a6c6cd803e31ccde1d8d47a3701add1ba1cf039b86e1b635359a39b1cc073cf0e0f31ad9b1cd806e3b1b23761d360d669b2cd60e59a6acd586c35c6c9acd1cd8d9a1ab59a1ad359a3839b8786cd3668e69b0734d9a399b0d69b341ccd8e6c366c6cc3669b31b00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllrlllllrlllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.l.l.l.l.r.l.l.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.l.l.l.l.r.l.l.l.r.l.l.r pass_llllrrrrrrllrlrrrrrllrllllrlllllrlllrllrl pass_llllrrrrrrllrlrrrrrllrllllrlllllrlllrllrr

theorem pass_llllrrrrrrllrlrrrrrllrllllrlllllrlllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.l.l.l.l.r.l.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.l.l.l.l.r.l.l.l.r.l.l pass_llllrrrrrrllrlrrrrrllrllllrlllllrlllrlll pass_llllrrrrrrllrlrrrrrllrllllrlllllrlllrllr

theorem pass_llllrrrrrrllrlrrrrrllrllllrlllllrlllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.l.l.l.l.r.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x73cf0f03e31adf1874dcd8dc0737403d1bb8c0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllrlllllrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.l.l.l.l.r.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.l.l.l.l.r.l.l.l.r.l pass_llllrrrrrrllrlrrrrrllrllllrlllllrlllrll pass_llllrrrrrrllrlrrrrrllrllllrlllllrlllrlr

theorem pass_llllrrrrrrllrlrrrrrllrllllrlllllrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.l.l.l.l.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1b8ce9ae6f8c1cf01e7870f19d35e363703ac78cd6a0dd1cdcb801bcc39b9ba1e00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllrlllllrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.l.l.l.l.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.l.l.l.l.r.l.l.l.r pass_llllrrrrrrllrlrrrrrllrllllrlllllrlllrl pass_llllrrrrrrllrlrrrrrllrllllrlllllrlllrr

theorem pass_llllrrrrrrllrlrrrrrllrllllrlllllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.l.l.l.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.l.l.l.l.r.l.l.l pass_llllrrrrrrllrlrrrrrllrllllrlllllrllll pass_llllrrrrrrllrlrrrrrllrllllrlllllrlllr

theorem pass_llllrrrrrrllrlrrrrrllrllllrlllllrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.l.l.l.l.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x6ec3a6e839ba0e5a6a6db0d9e1c366720d746d89b8b91dc70f19ab66c0d6d1cb98e07a966839c9ad1cd8e68759a1aae669ac30dc674d6cb983c6b30df1874db01d37363c0ec7335c83746eb039a6e1b51ab663873346b65cd0d9a7386b50d666cc06e8dc39e0d9a6c736358366cc6b474d639a1acb5a680ea55b4b935359c6b931b343aa35cb4d44d6c9720
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllrlllllrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.l.l.l.l.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x7c6399bc3c68f46f00d6e3639c1e370dc35a69cd8d80e79e1c1e635b8da39b00d9b1bb0e6c1e561ab59d26b09ab69a2ea47370f0d9c9ad1cd8e683b1b386b361ceb0e6b06ab99a6b0399b1e361ab646b2d69a380
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllrlllllrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.l.l.l.l.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.l.l.l.l.r.l.l.r.l pass_llllrrrrrrllrlrrrrrllrllllrlllllrllrll pass_llllrrrrrrllrlrrrrrllrllllrlllllrllrlr

theorem pass_llllrrrrrrllrlrrrrrllrllllrlllllrllrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.l.l.l.l.r.l.l.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1ae69ce0e6c6e1d68371e1d91ab66c23b8c78cd9b47a3701ae69ce0e6c6e1ab6603956d34dc6d0ea8dad344da9720d5ccd85d49d4a6ec39b0e6e0e566ce4d68366726b1d8d63668754369a73361d46ad6487950
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllrlllllrllrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.l.l.l.l.r.l.l.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1bcc3cc6b9a73603d1bbc3c039c751b9a26b9a2e46b9b1cde039b1cf41abc7272c0e6c6e1abc69ad06e4d4e7a1e3643a80e66b4e6c1cd8e6c3ac1cd8e783ac3578d358479bc1b8371e1b3563678e40dc78734dc8dd87635c06f0f86c8dd874d6c0e55b2cd9601cab6729e34d9a1d46d689b659ca2e40
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllrlllllrllrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.l.l.l.l.r.l.l.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.l.l.l.l.r.l.l.r.r.l.l.l pass_llllrrrrrrllrlrrrrrllrllllrlllllrllrrllll pass_llllrrrrrrllrlrrrrrllrllllrlllllrllrrlllr

theorem pass_llllrrrrrrllrlrrrrrllrllllrlllllrllrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.l.l.l.l.r.l.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x739358dec1f0dc60f4a8d5af0cea4e944d5b8ce93a51748
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllrlllllrllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.l.l.l.l.r.l.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.l.l.l.l.r.l.l.r.r.l.l pass_llllrrrrrrllrlrrrrrllrllllrlllllrllrrlll pass_llllrrrrrrllrlrrrrrllrllllrlllllrllrrllr

theorem pass_llllrrrrrrllrlrrrrrllrllllrlllllrllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.l.l.l.l.r.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1dc78371e1d3c3c788de7079c399b9a00f1c6f0f1e237987635b9806ee0ec6ce83d1cee3700f1669b37343673870d9b871d480f31ccdd1d3cd8dc0737c601ae6ee3073c0e6f306e1dc78371e1b4d37878e40f19b34dc6c1b368f1b836b4d03a6b7473c1cf01b9c783719cd8d6371b000
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllrlllllrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.l.l.l.l.r.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.l.l.l.l.r.l.l.r.r.l pass_llllrrrrrrllrlrrrrrllrllllrlllllrllrrll pass_llllrrrrrrllrlrrrrrllrllllrlllllrllrrlr

theorem pass_llllrrrrrrllrlrrrrrllrllllrlllllrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.l.l.l.l.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1cddc780e6e835cd8e781cdc370d678d4d7481bc3c359ccdc839a6c6f83e1b307950771e0f1c6ebc0ee1ce3a837987635cd8e7800e66ee0e9ae83c6ec06ec3a6e69e039ba0e6746b9a26b98ba479b1e0dc71ab66c0e66d1b2e63800
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllrlllllrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.l.l.l.l.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.l.l.l.l.r.l.l.r.r pass_llllrrrrrrllrlrrrrrllrllllrlllllrllrrl pass_llllrrrrrrllrlrrrrrllrllllrlllllrllrrr

theorem pass_llllrrrrrrllrlrrrrrllrllllrlllllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.l.l.l.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.l.l.l.l.r.l.l.r pass_llllrrrrrrllrlrrrrrllrllllrlllllrllrl pass_llllrrrrrrllrlrrrrrllrllllrlllllrllrr

theorem pass_llllrrrrrrllrlrrrrrllrllllrlllllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.l.l.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.l.l.l.l.r.l.l pass_llllrrrrrrllrlrrrrrllrllllrlllllrlll pass_llllrrrrrrllrlrrrrrllrllllrlllllrllr

theorem pass_llllrrrrrrllrlrrrrrllrllllrlllllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.l.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x74d737983780f3c3c1b8cf26bc6ebc073d01b9e1e0e71c7635c3668dd8735806f8c3a6f1b86e0037c61d373743700
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllrlllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.l.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.l.l.l.l.r.l pass_llllrrrrrrllrlrrrrrllrllllrlllllrll pass_llllrrrrrrllrlrrrrrllrllllrlllllrlr

theorem pass_llllrrrrrrllrlrrrrrllrllllrlllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x6f0e3cc733d1d3cd8dc0737c601ae6f8c1cf039ba1b8771e0dc71ad367340e66cb9a1b3639b0ea0e9af1b87381e71c3c66cb66801cf3c383cc6b791cdce3c0737400
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllrlllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.l.l.l.l.r pass_llllrrrrrrllrlrrrrrllrllllrlllllrl pass_llllrrrrrrllrlrrrrrllrllllrlllllrr

theorem pass_llllrrrrrrllrlrrrrrllrllllrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.l.l.l.l pass_llllrrrrrrllrlrrrrrllrllllrllllll pass_llllrrrrrrllrlrrrrrllrllllrlllllr

theorem pass_llllrrrrrrllrlrrrrrllrllllrllllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x6cdc8f474f40db2e4e50e566ba36c4d7174870d59e35935a1c79588e6f306e1d6e0d9e1d43671b923a6b66c7381b58e671b407c70f19ab66d035ab9a1cd39c3a83a6e6e1e07c63c66cce680db345a729e3639c356d343669cd8d874356c99c81d36c39cc37473835a69ace635a0d666d26b46b68d66399a1b5a680d5ab573471d49ac2ea4ea50
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllrllllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1dc783c71b34de1e3503c66cd371b06ce68e6e0dad3503a6bc6eb073c079e1e0dc67358d9a37873600d5b36867549d52c6ec3a6c39ba0e59a6d8d66399a0d7476272d1d63c66e4359b4c1e56839a6b1ce3687591aad69a20
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllrllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.r.l.l.l.l.r.l pass_llllrrrrrrllrlrrrrrllrllllrllllrll pass_llllrrrrrrllrlrrrrrllrllllrllllrlr
