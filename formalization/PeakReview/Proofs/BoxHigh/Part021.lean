module

public import PeakReview.Proofs.BoxHigh.Part020

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7972 leaves, numbered 163071 through 171042 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x7370e6ec0ec6db1cd81b39b1cc3c6d1b2c1dc3672d0d9ac6b340e79e06f1c39c6cb073730db1b341e3c3669a8d9a6a6ac3659b1b30d9a6c6cd1acd80f1b9a1b58d9a1d8e68d9a6b0734d358d668d66c359b1b341ccd6359a359b0d66c6cd0d66c6b1acd80
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrlrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x73b83cf06ce6c736039bc781bc70e71b34d40f1e1b8e68d9b07398d9b0d9a6c6cd06cd8d9b0d96c8d9b1b26ac1e370d9b1b30d9b1b31ab0d9a6a6c6b340d9cd8e6c1b8e6c39a6c6cd073639b0d9b1b2366c6c9ab06e39b1b30e6c731ab0e69a6b1acd0734d8d9a3669a8d9a6a6b0d599b30d59b1b31acd80
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrlrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1e36e0e79e1e06f1e0dc6e8e6c371cd01cde3c0de36c1e3c366c6cd803761d8e7370e6c06ec3b86ce6c73601e33a6b58763661b8e70375874d61e3706b34d63668d9b1ac0f1b873986b36358d66c1cd8d6366c359b1b3039e1b8e68d9b073639b0d66c6cd06cd8d9b0d9a6a3669a9ab00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.l.r.l.r.r pass_llllrrrrrrllrlrlrrlrlrrrlrrlrlrrl pass_llllrrrrrrllrlrlrrlrlrrrlrrlrlrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.l.r.l.r pass_llllrrrrrrllrlrlrrlrlrrrlrrlrlrl pass_llllrrrrrrllrlrlrrlrlrrrlrrlrlrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.l.r.l pass_llllrrrrrrllrlrlrrlrlrrrlrrlrll pass_llllrrrrrrllrlrlrrlrlrrrlrrlrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x6e39bc780de1d8db4d039cd8e6c1e36c39a6c6cd06d8e6c366c6c8d9b1b31ab06ce6c6cc39b1cc6cb0e69a6c6b340de3c1b8d9b1b36073c366c6cc39b1b31b2c1bc6d0f1c6cb0e66b1ab341b36366c3669a8d9a6a6b0d59a6cc3659b1b31acd80db8e6878e3669a8734d58d59a1b358d668d9a6b06cd35363668d66c359b1ac1b34d4d6359a359b0d66c6cd0d66c6b1acd80
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrlrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1dc367363c7303672e686e39b0d5a8378f073c371b1b36078f0d9a6cd0d9b1b346cb5039b1b361b51b2d64c6cd1b36366c356c8d666c9c3666839b87370734d39a6c1ce35a39a6b0d65b21b2d98cd5a9873639b0d66c6c8d9b1b31ab0d9a6a6c6cc1b5336358d599b1ac0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrlrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x7635ba39d60e6e0367370e6e078db83a6b1b3473636680ee1b39b873981b8e731b360e6c7361cd3636680ddc61d35ac1e39d0734e36365a63668d69ac6b341e33666a36669b0d666b0e9b31acd83666c6b1b34d607398d639b1ad0d96b235a69acd1b06e39b0dc734366c6b1acd839b1ac6b361acd8d983669b1b346cb51b34d4d80
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrlrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1cddc0f1cf8f00dcf0f078e3a6d9721cd986ec3b1b01bc371b1b8da0f1b86e39b06b4d3669a06f86dc0f1e1ba39b0e71cd03c6f0738d68e69ac1b8e68d9b0d9a6c6cd00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrlrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r pass_llllrrrrrrllrlrlrrlrlrrrlrrlrrlrrl pass_llllrrrrrrllrlrlrrlrlrrrlrrlrrlrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.l.r.r.l.r pass_llllrrrrrrllrlrlrrlrlrrrlrrlrrlrl pass_llllrrrrrrllrlrlrrlrlrrrlrrlrrlrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.l.r.r.l pass_llllrrrrrrllrlrlrrlrlrrrlrrlrrll pass_llllrrrrrrllrlrlrrlrlrrrlrrlrrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x7639cdc39bb00d9cde0e73b806dc39b83c6f1bc06dc7360f1e1b36366c07639cd8e6c0d9cd8e686d8e68d9a6a00f3c1b39bb078e79806e3c737306e3c6d80e6ec1ce76079c36734d0d9ac6b3436c6cd1b34d600
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.l.r.r pass_llllrrrrrrllrlrlrrlrlrrrlrrlrrl pass_llllrrrrrrllrlrlrrlrlrrrlrrlrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.l.r pass_llllrrrrrrllrlrlrrlrlrrrlrrlrl pass_llllrrrrrrllrlrlrrlrlrrrlrrlrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.l pass_llllrrrrrrllrlrlrrlrlrrrlrrll pass_llllrrrrrrllrlrlrrlrlrrrlrrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1b4d366c36a356b26399a39c786cb646d34d9b0d86d3360eb4d0ea566ad64cd935a1355ac975235b2e61cd8dc356c86b33661b367360dc7361b2d90dcc66ad4c1ccd358da99b1ac1b2d9a38d5a98d68d9a6cd86d46cb64c6cd0d56b486b4b5a68cd5a983d4a8
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x78dd839c35b472e4c733476396d0d9b03ccf06e3365b21ae3569874dcd3703b1b306d4b4d4d97266d31ad039b1b46e3986b2d646cd34d9a6b0ea0e6e1ceb0e6b0e761e3981ba39b60dd878e6b40e671ab931b346e368d72636681cd8de1cd0d696b4d0e6c6b1cce63586ad90355b34d1749a9ccd358d99b1ac356a3596b4935a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.l pass_llllrrrrrrllrlrlrrlrlrrrlrrrll pass_llllrrrrrrllrlrlrrlrlrrrlrrrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x6ad64ba4d4d699ad3471ab64c6cd0cf2d344
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1d2ad6b45a729ab36364d668751b5a26d662c2ea4ea5359b1ac6cd361ab4d9a1acd3668e1b34d4d8d591b34d935635668d9a6b072ad59ac1b2cd4d669ac386b4d3669ac3a8db2438
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1aadb25a6a6cb5335935a19d527528
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlllrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.l.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1ad9730d9b1ce1ad43599cc3b31ccd586b3660d9a6c6ccd8d60d65b319acc6b46acd358d9a1aad690
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlllrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.l.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x74d6e8e760e780f3c3c1b8ce6c6b46cd80df1874dcd8d80de58735878dc1b336358d66c6b41ccd8d663668e6c6cd0d666b341b4d39a6c368d96c98738e39a6b1b360e69b1b361b34d4366c731ab46cb4e03c6e86e1ad6359a3666c39ac6cd0758d9a359b0e9b1cd0d669ac6cd360738e68dc6c35a69acd83669b1acd86cb506b66c7360d9b1ce1b34d90e71c6ccd46ccd4d81acd358d69b0ea356cd136968d9a6c9ab1ab346ccd80
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.l.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.l.l.r.r.r.l pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlllrrrll pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlllrrrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlllrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.l.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x6d34d9b0e356b24d68e6c6e1ab646d33668e1b4cd83aa3956ad93393584
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlllrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.l.l.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x6ba3cc4ec58f33706e3c36cd078cdb23669cd860f52a356b366d0cf2a4ea51356d334d45d23c9adc6c736079a70dc66ad906f8c3a6e5a06cd3c6c3a8dad344d968e71c6cb646cd364d86ad33981e370e70d669cd360e69ac734d8750da69b3471ab52396cd8e61b36398d58733363660d56acce4d606b3698d68ec6cc6cd0d56b4c35a69acd8d61d40f54a8
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlllrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.l.l.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1e3367391bcc3a6e80dd87635d07376701cab5d1ae6c26b2e903d1b873c1ab39a6b078e4d63a6b1cd0ea8378dd837073c3c3ce3c1e3356cd06b635c9874dcd3703ac6ce01e339b1b46e3983761cd878dc1b34d8d66c6b00ee2d351669ada396c636668ec6b686ce60dad343a959b2e4cda935a18d56b4c67520
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlllrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.l.l.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.l.l.r.r.r.r.r pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlllrrrrrl pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlllrrrrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.l.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.l.l.r.r.r.r pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlllrrrrl pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlllrrrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.l.l.r.r.r pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlllrrrl pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlllrrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.l.l.r.r pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlllrrl pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlllrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.l.l.r pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlllrl pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlllrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.l.l pass_llllrrrrrrllrlrlrrlrlrrrlrrrrllll pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlllr

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x6abb1669b8f0ecd0d5b3721356cda1795219f2a549ea9528ba4e94
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.l pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlll pass_llllrrrrrrllrlrlrrlrlrrrlrrrrllr

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x73d0f0f38f06e3365b341ad8d7261d3734d83b1ae03cc6b71b473606e69c39c71ab641be30e9b581ccd8f1b0d5a8d65acd1c3666c39c71b2d46cd35361ab33980dd87361cdc1b34d8d9b1ac1acda635a3b1b31b343596b20d6e8e7439b81e374370d6c6cc6b361cd8e681b8db0e6c6b1cd360e71cd1b361acd36680d5a99cc6b46cb9336a635a1b591acd3669b0c6b53346cd8d98d9a39b1ad0d696b343669ac6b361ab64365b266cc0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x74de3760dc0ee31e339b1b46e3980dd87639cd8e6c037473873706cce635a366cc6b41ad5c8e5b1c3666c3b1ada1b39835a69b34d81cd36371b0d6a3596b4c61e38e9b1cd1b8e683758735878dc1b336358d66c6b03c6c78d86cb591b4d39a68d80
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.r.r.l.r.l.l pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrlll pass_llllrrrrrrllrlrlrrlrlrrrlrrrrlrllr
