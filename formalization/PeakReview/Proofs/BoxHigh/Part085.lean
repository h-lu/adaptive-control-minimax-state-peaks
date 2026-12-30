module

public import PeakReview.Proofs.BoxHigh.Part084

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7958 leaves, numbered 658275 through 666232 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrllrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x7c7e307837a1e1b9e87839e1c798e5bcc3a6d839b80dcdd0f073c3c3a6b1b361ce3980df1874d73639c00e66f8c3a6b9a6e03c6e81bc8e6e71c0e6e83c6738e68e6c1b8d8e6c359b1b3607363c365b30d9a6cc6d07718f19b3350d6ac6b3600e9af1ba1b81dc63c6736c3a6b0f1b800
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.l.r.l.r.r pass_llllrrrrrrllrlrrlrrlrlrlrrllrlrrl pass_llllrrrrrrllrlrrlrrlrlrlrrllrlrrr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.l.r.l.r pass_llllrrrrrrllrlrrlrrlrlrlrrllrlrl pass_llllrrrrrrllrlrrlrrlrlrlrrllrlrr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.l.r.l pass_llllrrrrrrllrlrrlrrlrlrlrrllrll pass_llllrrrrrrllrlrrlrrlrlrlrrllrlr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x7c63c673ce30e9add1b87380f1bc80d9e37436c1cdd0f0dce386e3369a6cd81ada3969c1cdccc3b1b3600
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1af9874dcdc3c073740f473ce381cf06b79874dac1cdd037473b3073c1ad9a7360dc6c7386ad983971c6d4c3e31ccd9a78d81ad68e5c6c039e1e1cd98d68e71cd81d35c366c3761cd83669b1b3363580f8c78ce771874d6ae41e379806bc6e1b839b8786e3663668e9b87360039e1e1f18e66cd39b035b472ce0e771874d6d01d35b8d8e780dcce1ce3356c8379874dcd3c0366c7361ab591acce69a3686d4ce61e3369a6cd839c6c78d86cb590e5a71b5300
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.l.r.r.l pass_llllrrrrrrllrlrrlrrlrlrlrrllrrll pass_llllrrrrrrllrlrrlrrlrlrlrrllrrlr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x6fc703e0
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.l.r.r pass_llllrrrrrrllrlrrlrrlrlrlrrllrrl pass_llllrrrrrrllrlrrlrrlrlrlrrllrrr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.l.r pass_llllrrrrrrllrlrrlrrlrlrlrrllrl pass_llllrrrrrrllrlrrlrrlrlrlrrllrr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.l pass_llllrrrrrrllrlrrlrrlrlrlrrlll pass_llllrrrrrrllrlrrlrrlrlrlrrllr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x6ce3a4d635ab91cb9a3686cce60dcb34356ad938e935870d5ad3471d48ecc78cd96cc1ad8da61cdce383b1ada06d4ce635a3971b46ad931b341b34e6c36a365acc70e66c3719b2d9a1b4d371b0d5b21ab933660d669b3363581b34d8d9b1ac356c8d666b4d1b40d5ab5a68ba9350
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x733c6c6cd1ec39b039d873987cc3a6b81cb34d9c6d31b340f1b478e1acb5a686cd3639b1ac36c83e370dc1e3d0f0dac72e386ccd874d6b43c6cc078ce69b1b8d839b1b478dc1accd9a680d5ccd358675274b1acd98d68e9ae1b360d666cd360d9a6c6d336358750d5ac9c6d4c0
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.r.l pass_llllrrrrrrllrlrrlrrlrlrlrrlrll pass_llllrrrrrrllrlrrlrrlrlrlrrlrlr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrlrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x6ad9a6c33a939639b1ad1ce39a1b2d69a1ad34e66c6b0ec86ad933660f2b0d5ab5a68cea4d44
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrlrrlllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.r.r.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1e54
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrlrrlllrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.r.r.l.l.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x6ad9a33a9358d9b1e361ab646b2da68e86d4ce60eac356ad93393584
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrlrrlllrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.r.r.l.l.l.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1ab71749d28ba4ea535b39c1cd370eb07338ea35b3461f18e66cd8e6c0d734dc1cd8e356a072b3669cd8751b6689b52e41ad9a2e4e94d9b1cd86b35a1acd6386ccd4e3660f2b06d334d63671b31b343ab0d5ccd35860f2b0
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrlrrlllrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.r.r.l.l.l.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x73c370d66cdc83c69a9be0f86cc1e560d9b1b8e6c1d5a1ad6726b0c399bb0e9ae83c6e81ba39b5c0e6e8399d1b9a26b4b91dc70dc66ad9b035b46b98e01cdc3c39cc6b473639a0ec6cc6cd86ec39b06ad399b1ac03959b2e4d4dae1cce3a86cce43ca8db64b935135ad345d20
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrlrrlllrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.r.r.l.l.l.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.r.r.l.l.l.r.l.r.l.r pass_llllrrrrrrllrlrrlrrlrlrlrrlrrlllrlrlrl pass_llllrrrrrrllrlrrlrrlrlrlrrlrrlllrlrlrr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrlrrlllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.r.r.l.l.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.r.r.l.l.l.r.l.r.l pass_llllrrrrrrllrlrrlrrlrlrlrrlrrlllrlrll pass_llllrrrrrrllrlrrlrrlrlrlrrlrrlllrlrlr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrlrrlllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.r.r.l.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1ab573619d49d4a2e93a94
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrlrrlllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.r.r.l.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.r.r.l.l.l.r.l.r pass_llllrrrrrrllrlrrlrrlrlrlrrlrrlllrlrl pass_llllrrrrrrllrlrrlrrlrlrlrrlrrlllrlrr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrlrrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.r.r.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.r.r.l.l.l.r.l pass_llllrrrrrrllrlrrlrrlrlrlrrlrrlllrll pass_llllrrrrrrllrlrrlrrlrlrlrrlrrlllrlr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrlrrlllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.r.r.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1cacdcd172729b8e356cd8369a6e39a1d50d99cd8746d921e546dad351727289ae5a6a2e90
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrlrrlllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.r.r.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x7a3a7839bcc0e59a7c35c4d974835d1d89cb1e70f1c6e68399e61ae6c307a95839c9cb1d35e4371b307a5686b5b8675272c30de1e1d8d6b9b035b370734f0eb03771874d6cd8e70074d7363703b8f06e38d69b8da037c61d35e370dc039a6e1d46b69a26b668ba478cd9b46e8e7037878d47a3781cab5c6d26b40f1b1ce1aada686b4d39b1b0ea01bcc3a6d839ba0d9c6b931b346d6399c6d4359cc0e66cb9a1b34e6c3a86b33987718f19b339b035b46b4e072b4d5b271b4c6cd00
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrlrrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.r.r.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.r.r.l.l.l.r.r pass_llllrrrrrrllrlrrlrrlrlrlrrlrrlllrrl pass_llllrrrrrrllrlrrlrrlrlrlrrlrrlllrrr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrlrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.r.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.r.r.l.l.l.r pass_llllrrrrrrllrlrrlrrlrlrlrrlrrlllrl pass_llllrrrrrrllrlrrlrrlrlrlrrlrrlllrr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrlrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.r.r.l.l.l pass_llllrrrrrrllrlrrlrrlrlrlrrlrrllll pass_llllrrrrrrllrlrrlrrlrlrlrrlrrlllr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrlrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x6ad7368679527528ba93a94
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.r.r.l.l pass_llllrrrrrrllrlrrlrrlrlrlrrlrrlll pass_llllrrrrrrllrlrrlrrlrlrlrrlrrllr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrlrrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.r.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x6b75874d61e37603e61d36c1cdd073368d5cc70e668dcce1b8cd5b21ae36980e6e1e1cd358e6c6d07398d68e787360d669b34d80ee31e33a6e69e07636706e8dd601adc6c73c0f1b87386b36358e6b1cd00d66726b1b6359c399b0759a1ab6a6726b0c6ad6638ea474d6b90e6cc37473703666c6b1b38da63668396c71b531b346b572399cc6d0d99cc1acd399a6b035a69cd8d61ad91b2d69a380
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrlrrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.r.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x7cc3a6f1b1b80de83c673639a371cd81cdc39b0f46e0d669ace635a078d8e70d96cc35a69cd361b506e787839e1c76358d9a3761cd80e66cd8e6c1b8da39b0d65b4d00
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrlrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.r.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.r.r.l.r.l.l pass_llllrrrrrrllrlrrlrrlrlrlrrlrrlrlll pass_llllrrrrrrllrlrrlrrlrlrlrrlrrlrllr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrlrrlrlrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.r.r.l.r.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1e8df1839e0d6e3639c1e36370d669cd3606ccd6c8d96cd1c1e635b8da39b03733c1ce38d5b2037370dc1cf0f0e6cc6cd1cf0e6c078cd9a7360dc6c78d86cb5981d35e8dc39c0f38e1b8ce69b1b8d806cd358e6c6d0eb30d5b34d8636a672371ce1cf06cd3639b1ac1ace635a39b1b343596b4d06cb668da356c980
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrlrrlrlrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.r.r.l.r.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x78cddc781dc63c66e39c8dd1b806e8e6e78700ddc707c6396f30e9ada0e6e807a377181b8e3a6b87391bcc3cc6ced00e9d6c1d70d9c706f30e9ae69b8074b34e679a1ab9b0c6b9c33a903761d35878dd81cb34d746b8c73341b33a4e58f33c1b8e3b21ae36983d4b340d7a3771839e0737c60e70f38dc1b8f0d66cd81e33669b360d9b1cd875a074d6cd8e703738e1ce38d99a01ce33a6b5721b8d986f30e9b80e9b9a6c1d8d9b06e8e76072d8e35a98d9a35ab1acd86ccd800
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrlrrlrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.r.r.l.r.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.r.r.l.r.l.r.l.l.l pass_llllrrrrrrllrlrrlrrlrlrlrrlrrlrlrllll pass_llllrrrrrrllrlrrlrrlrlrlrrlrrlrlrlllr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrlrrlrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.r.r.l.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1bdc703e835ad873370ea1b38e8ea4798e66cd39b035cd39c1cd8dc3b3403b8f06e3c356cd81e38d5cd0d9a78d8741e635e8d8e6e80d73637073c370dc9a9bc3c7201d9a2d34f1b1cde06da6a1aaf1b26cb431ab9a6c33a903cc73357341adcc35b8706ee383cc72d973601d2cd39c7876686ad9b0c6ae4e3a41cce6c38ea4ea58dc71b4d371cd06cd8dd1cd83acd06cd8e70db2356d34703d4b340
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrlrrlrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.r.r.l.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.r.r.l.r.l.r.l.l pass_llllrrrrrrllrlrrlrrlrlrlrrlrrlrlrlll pass_llllrrrrrrllrlrrlrrlrlrlrrlrrlrlrllr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrlrrlrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.r.r.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1ff183c0fd0e1ccf31ae69ce06b9a6e0e71e1ad9a07b8c3a6bc6c73800f473e37983700
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrlrrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.r.r.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.r.r.l.r.l.r.l pass_llllrrrrrrllrlrrlrrlrlrlrrlrrlrlrll pass_llllrrrrrrllrlrrlrrlrlrlrrlrrlrlrlr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrlrrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.r.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x7f46eb81bd8079bb07837a1e1dc3670d71d23a6e69b81d6399b5007e383c9add1cdcb81cf400
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrlrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.r.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.r.r.l.r.l.r pass_llllrrrrrrllrlrrlrrlrlrlrrlrrlrlrl pass_llllrrrrrrllrlrrlrrlrlrlrrlrrlrlrr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrlrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.r.r.l.r.l pass_llllrrrrrrllrlrrlrrlrlrlrrlrrlrll pass_llllrrrrrrllrlrrlrrlrlrlrrlrrlrlr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrlrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x7c738738e4798d6cf878d9035b4f1cc1cda3d1bc0dab4d00f87c3c741f8e6c37b3c00f8e637ae01be0fcc0dc9ca75e0e78750e71d1e688072d34dd1ec3a6ba06b65c9a86ccd746b9a26b62e4386abd1b6278b0cea9039f0770dc707b8f80f8f078cd9a6e3601cb34e6c6f076686abc726b0c6ada68e3a9078e3a4e963f07c1b9353b1cce86b39078e4e5a3c9ad7307635983d2cd0734d63c73436b34356cd358703d4b340
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.r.r.l.r pass_llllrrrrrrllrlrrlrrlrlrlrrlrrlrl pass_llllrrrrrrllrlrrlrrlrlrlrrlrrlrr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.r.r.l pass_llllrrrrrrllrlrrlrrlrlrlrrlrrll pass_llllrrrrrrllrlrrlrrlrlrlrrlrrlr
