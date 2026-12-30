module

public import PeakReview.Proofs.BoxHigh.Part209

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7983 leaves, numbered 1625906 through 1633888 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrrlrllrrllllrrrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.r.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x78f83c6e6ec1cdd806e6ec1cdd03c7c1d8dcb0dac6cd0ec7346ccd8076373743c7380e78e70f1cc1b70e6e0e6b1b34734d80377079e0d9e39d8371cd806f8f03e3c1b8dc7361b8d8078f0f1dc7341b9a68f19ab07636b0db1b303761dc372c1bcc3b1b341e38d99a8d9a6a6c35669ac3669ac6b340de61d8d9a1cec3a6b07334d98d66c359b1ac1cd6359a3666c3666c6cd0d9a6b1acd80f86dc1d8e68d66c39b1ad073a39ac39c6cd0d669ac6b360738d9a39a6b0d66c6cd0d9a6c6cd1b2d00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrrrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.r.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x1b78737603c7873f0de03bc39bb01e3c39dc781f1b839e1ad3641e36d8e683734d1ccd803c6e6ec1cdd806e6ec1cdd03c7c1d8dac369b30ec731acd800
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.r.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.r.r.l.l.l.l pass_llllrrrrrrllrrrlrllrrllllrrrlllll pass_llllrrrrrrllrrrlrllrrllllrrrllllr

theorem pass_llllrrrrrrllrrrlrllrrllllrrrlllrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.r.r.l.l.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1cf0e9e69cd81e6c738371e1ad366a073ce3c0f8dc1cf0d9b1b34037c70798f3639b01bb0ec6e6c73406e3c36a35ad13669b361c6c8f1c6b4d9a1b34e6c387363668d8d66a40dd876373639b01bb0ee1b9a681e38da6b1b360d9b47361b50e6c6cd86b351b34d4e0f1e1b34d46cd353586cb34d981b9b1cd839c786b4d9a0f1e1b34d91b363663560dcd8e478d8d586cd3635660d5ad169b2c6accd4d680
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrrrlllrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.r.r.l.l.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x78f0ece1ce387336b4369cd11f1c35ab683b34e6c1cd8e70d80e9db41e69b83c78706ecf03e3c1ccd66cd01b4b394da7345c9b5a2c0ddc6e077878399b34d9b01be383e31ad9cd478d8073639b0e36a4d69b3585c8e71bc1acd9a1ad366c31e3368d9cd0da8d5ab441e38d5ad0d69cd86366c73986d46b5a235b36366c1cd8e6c36a1cd8e783569b34366a734d870359cb340
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrrrlllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.r.r.l.l.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.r.r.l.l.l.r.l.l.l pass_llllrrrrrrllrrrlrllrrllllrrrlllrllll pass_llllrrrrrrllrrrlrllrrllllrrrlllrlllr

theorem pass_llllrrrrrrllrrrlrllrrllllrrrlllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.r.r.l.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1f30ec6f473cd8e701cddc7003761d8dcddc0e73cc00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrrrlllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.r.r.l.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.r.r.l.l.l.r.l.l pass_llllrrrrrrllrrrlrllrrllllrrrlllrlll pass_llllrrrrrrllrrrlrllrrllllrrrlllrllr

theorem pass_llllrrrrrrllrrrlrllrrllllrrrlllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.r.r.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1e3c39e6f8f01cf98079be381bd03c787c78366b4d9b035b368e763073639b8356b40f31e6c736079b873c0de8786cd58e69ac0073bd0de03bc39bb01e3c39e78781f1b839e1b3636681e3b8e683736391e38d5800
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrrrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.r.r.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.r.r.l.l.l.r.l pass_llllrrrrrrllrrrlrllrrllllrrrlllrll pass_llllrrrrrrllrrrlrllrrllllrrrlllrlr

theorem pass_llllrrrrrrllrrrlrllrrllllrrrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.r.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1de87c0e78763ce98e6f00f376839bcf006f43c39c9b8b1dc364d9c6d2039e6ee06f601df307c0f1c79c35c3ada1b4dc23a767341e6c6e0f1e1b5000
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.r.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.r.r.l.l.l.r pass_llllrrrrrrllrrrlrllrrllllrrrlllrl pass_llllrrrrrrllrrrlrllrrllllrrrlllrr

theorem pass_llllrrrrrrllrrrlrllrrllllrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.r.r.l.l.l pass_llllrrrrrrllrrrlrllrrllllrrrllll pass_llllrrrrrrllrrrlrllrrllllrrrlllr

theorem pass_llllrrrrrrllrrrlrllrrllllrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1cdd839bcf00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.r.r.l.l pass_llllrrrrrrllrrrlrllrrllllrrrlll pass_llllrrrrrrllrrrlrllrrllllrrrllr

theorem pass_llllrrrrrrllrrrlrllrrllllrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x6f1cfc378078f1b9bb07377000
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.r.r.l pass_llllrrrrrrllrrrlrllrrllllrrrll pass_llllrrrrrrllrrrlrllrrllllrrrlr

theorem pass_llllrrrrrrllrrrlrllrrllllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x76378e77cc1f00f1cfc36f000
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.r.r pass_llllrrrrrrllrrrlrllrrllllrrrl pass_llllrrrrrrllrrrlrllrrllllrrrr

theorem pass_llllrrrrrrllrrrlrllrrllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.r pass_llllrrrrrrllrrrlrllrrllllrrl pass_llllrrrrrrllrrrlrllrrllllrrr

theorem pass_llllrrrrrrllrrrlrllrrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r pass_llllrrrrrrllrrrlrllrrllllrl pass_llllrrrrrrllrrrlrllrrllllrr

theorem pass_llllrrrrrrllrrrlrllrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l pass_llllrrrrrrllrrrlrllrrlllll pass_llllrrrrrrllrrrlrllrrllllr

theorem pass_llllrrrrrrllrrrlrllrrlllrllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x6ae568
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllrlllllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.l.l.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x6ec3b1b83761d3660e569b2d35835a6cb1ccd4d6870da6c9acd1acd3586ad686ad359a239c7361ce361b34d8d6686b34d6359b0d5a86b36364d58d96683569b2cd436a59ca6ad352e4d5870
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllrlllllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.l.l.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x7c6de03c786b4d9ac0f1e1ccd8f1a6e3641b3c68de1d8e435ad0373760e6ec078f83c69ad1d8e4e66a078f83b1b1b351d358d9a0dd874d98738e686cb3535a6c0356b459b2c6cd96371b26ad0e36a4d69acd168366c6cda1c6d49ad359ca2e46cf1b239d874d60d5ab4395a6cb351365a6b1b34d61b1b5a21b50
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllrlllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.l.l.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.l.l.l.l.l.r.l pass_llllrrrrrrllrrrlrllrrlllrlllllrll pass_llllrrrrrrllrrrlrllrrlllrlllllrlr

theorem pass_llllrrrrrrllrrrlrllrrlllrlllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.l.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x75b0e718e66d1ada23e3c1b8da86e35a6cd0e69cd8703572b4395a6b68b369618e69cd86726ad68b1cd8dc78d0da8d5ab44d9ca6ce4d961c6d486d1ab5688
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllrlllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.l.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.l.l.l.l.l.r pass_llllrrrrrrllrrrlrllrrlllrlllllrl pass_llllrrrrrrllrrrlrllrrlllrlllllrr

theorem pass_llllrrrrrrllrrrlrllrrlllrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.l.l.l.l.l pass_llllrrrrrrllrrrlrllrrlllrllllll pass_llllrrrrrrllrrrlrllrrlllrlllllr

theorem pass_llllrrrrrrllrrrlrllrrlllrllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x6b62cda58f1b871b526b4d9a2e438da93569b52ce517239b1cdc1ab5686b4d9ac26d358ec69ce3690e36b44737703c73b0359ca738d9365a0f1c9b2d1d8d93666a1b50f31b386cd351d366359a1ad359a1b2cd4d69b0c1ab95a1cad3572b459cb09cad35969ac2e4d5ab458d9a6b1acd1b51ab526accd438dad10
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllrllllrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.l.l.l.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1b6f0737603c78738db1b23b1b61b4d603c7878db0da6b0e9b1b341bb0ec730dd1cd836669ac6cd3580dcdc39b81f0de0e9b1b34734d607c36c39a6b1b360e71b46cd86b34d40f1b2732e4758d98d99a1b51ab5689ab3535a6c38da91b358d9a3669b0d5a6c8d66c6cd1c3669a9a6b20
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllrllllrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.l.l.l.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x78f1b9bb073700dd87637370f1b00dc6ec3cc6ce0e761d8d9a078e760f1ce8365a6d2c6ccd935681e39d83e1cd8366c6b26b346b363583b1b346ccd46cd636686ad359a078f0e747361cd8d9a0dd874d86e39a1acd8d6359b0371cd1b361ad3636686cd358d668d9680
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllrllllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.l.l.l.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.l.l.l.l.r.r.l.l pass_llllrrrrrrllrrrlrllrrlllrllllrrlll pass_llllrrrrrrllrrrlrllrrlllrllllrrllr

theorem pass_llllrrrrrrllrrrlrllrrlllrllllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.l.l.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x73c37c781f1e0dc6cf1c8de1d8d901cfc3780fc3781e3c39d8763661ce8d9b003c73bc39bb006ec3b1b9bb0737006cd9b1b3720e6c73986d439cc78e7681ab4d967286ce53726cb0e0e78733c6c8e761d366078e70dd876368395a6cb3581bc3c6d0dd1cd8365c9ab1acd35836c6c9acd1b3635a1b5a00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllrllllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.l.l.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.l.l.l.l.r.r.l pass_llllrrrrrrllrrrlrllrrlllrllllrrll pass_llllrrrrrrllrrrlrllrrlllrllllrrlr

theorem pass_llllrrrrrrllrrrlrllrrlllrllllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.l.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1b379e07c70dada06f3c0f3c1ce69b3600e6ecf01e39f1e01ae369369cd17239ad686d39b09cd8e6c368d6b440e6f8f01e39f86f006e69cd839b1cd870db1cdc1ab5a1ad366a2366cda371d8d073639bc0d5acd073760e73cc0d6729ce364d69683c7272d1dc364d9c6c86d407c78366ad9a0d9b34d9b41cd8e730da83e3e073c366c73372073c399e36473b0eb47320f1cc6ec3b1b6072b4dc59ca036a59ca6cd369b2c3393572b4580
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllrllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.l.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.l.l.l.l.r.r pass_llllrrrrrrllrrrlrllrrlllrllllrrl pass_llllrrrrrrllrrrlrllrrlllrllllrrr

theorem pass_llllrrrrrrllrrrlrllrrlllrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.l.l.l.l.r pass_llllrrrrrrllrrrlrllrrlllrllllrl pass_llllrrrrrrllrrrlrllrrlllrllllrr

theorem pass_llllrrrrrrllrrrlrllrrlllrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.l.l.l.l pass_llllrrrrrrllrrrlrllrrlllrlllll pass_llllrrrrrrllrrrlrllrrlllrllllr

theorem pass_llllrrrrrrllrrrlrllrrlllrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x73399b91b3c6c839d8c7a3781ab95a0f46ec1ce76701b2ce535726da2c1b937163b46e2738e364360e786ec3ce1b30e79c1f1e0dc6d601e39db037878dcd39b00d9672c6e38da4d9cd1681e39f1b80de1e373639bc00d9b51ada2734e6c336473c35a6cd0e69b36870e731bc3b1a1b586b4d66a20f37073c3878f0dad0da6cd11b9b1cd83c786ad683c7c1b35369cb06cd8d9ce4381ad36a59a80da966a72b4d6d16728b936b160
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1be3c0f8f06cde1dc3991bb83cf073600e7c7c07c7c0e786f8f03e3c1b35a6cd039f1f01f87c0e786cd8e6739000e6e1cf6072b4d9ca1b3963c6c9ab438763539c8f31b86db0d9c436b0d69b4b3511cddc0e6f8f00e6c9b8b46db439b13c6e1c6d483b1a6e36c479e0e6d439ad9a1cd39b0c1ab95a0ee1b5b41b9a7360dc7361c1f1e0d9b34d9b0366ce68de1d8e41cd8e6f0356b3501b52cd4d69b351726d4b06ce68b936b1639b1cd86d46ad689b353726cb0ce4380
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.l.l.l.r pass_llllrrrrrrllrrrlrllrrlllrlllrl pass_llllrrrrrrllrrrlrllrrlllrlllrr

theorem pass_llllrrrrrrllrrrlrllrrlllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.r.l.l.l pass_llllrrrrrrllrrrlrllrrlllrllll pass_llllrrrrrrllrrrlrllrrlllrlllr
