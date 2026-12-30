module

public import PeakReview.Proofs.BoxHigh.Part095

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7846 leaves, numbered 744246 through 752091 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrlrllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.l.r.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x6ee3c0f8e1e38de70798e66d39a07a39e71b800de61d373743700
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrlrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.l.r.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.l.r.l.l.r.r.l pass_llllrrrrrrllrlrrrrrllllllrrllrrlrllrrll pass_llllrrrrrrllrlrrrrrllllllrrllrrlrllrrlr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrlrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.l.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1b8f0e9e6ec1b81de1e0dc7874dcd3703ce3706e3c35a6cd037c70798e66cd8e6c006f8e0f26b7473ce3c0737400
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrlrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.l.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.l.r.l.l.r.r pass_llllrrrrrrllrlrrrrrllllllrrllrrlrllrrl pass_llllrrrrrrllrlrrrrrllllllrrllrrlrllrrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.l.r.l.l.r pass_llllrrrrrrllrlrrrrrllllllrrllrrlrllrl pass_llllrrrrrrllrlrrrrrllllllrrllrrlrllrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.l.r.l.l pass_llllrrrrrrllrlrrrrrllllllrrllrrlrlll pass_llllrrrrrrllrlrrrrrllllllrrllrrlrllr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1be30e9add1cf38e073c03c6f8c0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.l.r.l pass_llllrrrrrrllrlrrrrrllllllrrllrrlrll pass_llllrrrrrrllrlrrrrrllllllrrllrrlrlr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x733771e07c6399bb8e0e9add1cf38e073d00f1be3006e8e79c700
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.l.r pass_llllrrrrrrllrlrrrrrllllllrrllrrlrl pass_llllrrrrrrllrlrrrrrllllllrrllrrlrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.l pass_llllrrrrrrllrlrrrrrllllllrrllrrll pass_llllrrrrrrllrlrrrrrllllllrrllrrlr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1b34d8e6c6b0ec8d56b4d18d99a371b473706b2d69a1b34d8e6c6b0d5b21ab64cda60db2d350ea566b2d69a38d5b24d6870
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrrllllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.l.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x6db52d35172728
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrrllllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.l.l.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x6bc6e1ce0e6e1b8734d9a39b1b03c673636366c1ce3639b0d669b340f26b66c7381b9c70e71c6ccd0359a6b1cd8d9a1d6686ad6689ab64cea46cd8e6c366c6cd0d9b1b31ad0d99a9b1b380e69b34738d86b4d6686b4d9a386b363668da8d6a61cd8e70d9a6a3669a9ac3566c6cd072b3599a6ac0e69ce1b51b2d4e1ccd872d58d66c3666b06ace669ac1b339358d66c6cd0eac0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrrllllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.l.l.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1ae70e3a93ac58dc71b34de1cd06cdc8dd874dc0dcb3506cda39b836b4d0d5734d68703d4ad0d5aad59ac38e4ea961356ad938ea4d619d48
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrrllllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.l.l.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.l.l.l.l.r.l.r pass_llllrrrrrrllrlrrrrrllllllrrllrrrllllrlrl pass_llllrrrrrrllrlrrrrrllllllrrllrrrllllrlrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrrllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.l.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.l.l.l.l.r.l pass_llllrrrrrrllrlrrrrrllllllrrllrrrllllrll pass_llllrrrrrrllrlrrrrrllllllrrllrrrllllrlr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrrllllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.l.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x6b5cd85d49d4a2e93a53c66b366c1b363c6c3aa1cb98e36a46e71e0e71c6d34d9b0396b91b2e6381cab65b31c6d49ad06b5a68ba4e539b1b1b361ab661acd3668ea1ad4ce43ca86b4d3666c6b0ea36b4d10
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrrllllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.l.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1cdd0dc3b86cc6ce3a474d734dc0f3386e33b203cc6b7341adb0d9b8706ee3c0f8c733669e3601d2cd39c6e1d9a1ab66d0c6ad9b0cea40e9d878d986e8e781d2cd35c6d31b341ae38ea4e58d6b4734f0da86cce60f2cd035be30e9b9a780e6e81ba39e71839e0d6e39a39b81ba39c39e0d669cd8d681ce3c365b30da69b361d41dc63c6733639b035cd39873636365a8073c3c3b1b386b361ceb0e6b03a6b65cc1b8d661bcc3a6d81b4ce635a359c6acc6cd00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrrllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.l.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.l.l.l.l.r.r pass_llllrrrrrrllrlrrrrrllllllrrllrrrllllrrl pass_llllrrrrrrllrlrrrrrllllllrrllrrrllllrrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.l.l.l.l.r pass_llllrrrrrrllrlrrrrrllllllrrllrrrllllrl pass_llllrrrrrrllrlrrrrrllllllrrllrrrllllrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.l.l.l.l pass_llllrrrrrrllrlrrrrrllllllrrllrrrlllll pass_llllrrrrrrllrlrrrrrllllllrrllrrrllllr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1d4b34d9b1cde076686af1e272c31abc726b433aa43a3d4ad13d52cd168
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.l.l.l pass_llllrrrrrrllrlrrrrrllllllrrllrrrllll pass_llllrrrrrrllrlrrrrrllllllrrllrrrlllr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1e3798370d78dc3707370f0d9cc6b473639a078cd96cd0e66c78d86ad9074d6e8e70e780dce386e33666cd80373c386e33a6b5721b8d986f30e9b806b71b47360dc73873c1b34d8e6c6b01d373743c0f8c7339c6d1cd80763670d9b0e761cd835a69ccd8d60da6726b46ce3698d9a1b5a683596b4d1b1ab64c3c6e1ce1acd98d68e9ac6cd06d8d98d66c39b1cd0d9a6c6cd360734d8dc6c356b23599b346d00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrrllrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.l.l.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1af1be3073839ba1b86e787839c71cd3668d9b0396cd8e6c1b3639c366c6cd03a6e6c6c1d98e66ac03c674dcd8dc0ec7335837473b01cf38e0e9ad60f1ba0e71c6cd351b3353586ace3661ad8d9a359b00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrrllrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.l.l.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1b8e3a6e69b81dc78371e1ad9a06f8c3a6b71cc73c00ddc781f1c3c66cd8f473c01bcc3a6e6e1b806e3c35b3435a6cd870d9a6e39a1d1e59a2399b8f1a8f1b81b8e98e6e0d669b3581cdc39c35726a73636683c69acd1cd8e686b59a00de61d3733c073741e3356cd0d9a78d87435a6748dce3c1b8cd99b3606b68d9731c06b66c7360f1b1cf06ae69ac0e71c6ad91b2d9a3a0f8c78ce71b1cd81ae69ce0e6c786ad903acd169a9cd36366c35b23599b361d0da99c80
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrrllrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.l.l.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.l.l.r.l.r.l.l pass_llllrrrrrrllrlrrrrrllllllrrllrrrllrlrlll pass_llllrrrrrrllrlrrrrrllllllrrllrrrllrlrllr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrrllrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.l.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1be30e9add1cee3073c03c6f8c0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrrllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.l.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.l.l.r.l.r.l pass_llllrrrrrrllrlrrrrrllllllrrllrrrllrlrll pass_llllrrrrrrllrlrrrrrllllllrrllrrrllrlrlr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrrllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x78cddc781f18e66ee30e9ada0f1bb006e8e77180
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.l.l.r.l.r pass_llllrrrrrrllrlrrrrrllllllrrllrrrllrlrl pass_llllrrrrrrllrlrrrrrllllllrrllrrrllrlrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.l.l.r.l pass_llllrrrrrrllrlrrrrrllllllrrllrrrllrll pass_llllrrrrrrllrlrrrrrllllllrrllrrrllrlr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1e635cd39b80dcd8dc1cd8f0d5cd3603771874d6e3639c0367361c7589d4b1cf0e369a9b8e6839a9b46ec39b06d69a0d9a7361b646ada68e039b1cf06b726a1b34e6b1ce43a1b34dc6d0ea3acd11e339e1ce46e8dc0de61d35c1e37606b8ba4d4d6b472e386ccd03c6c6e1ad34e6c6b06cd8d639b1cd0d6b301ab956b364d6871d52752c0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1cde60de0ecf06e38db341e38dcd0d5cd870798d9e3639bb00d73639e81cde0dc369ca7635d0dc6c803e38733669e3607339a7360e6c73781b727281d373760dc0f3d0dc1b8f0e9ae86e8d6c46ee383e31ccd5cd8006ae6c38ea93a9639bc1cf41b4d4ee1cce86ce8f3441e371365c8ec6b5cd81ad6e0e66e1d40de68b4d41e364d5c8e9d6e075c3667503762d350e55b3c3a8db344db345c8700
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.l.l.r.r pass_llllrrrrrrllrlrrrrrllllllrrllrrrllrrl pass_llllrrrrrrllrlrrrrrllllllrrllrrrllrrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.l.l.r pass_llllrrrrrrllrlrrrrrllllllrrllrrrllrl pass_llllrrrrrrllrlrrrrrllllllrrllrrrllrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.l.l pass_llllrrrrrrllrlrrrrrllllllrrllrrrlll pass_llllrrrrrrllrlrrrrrllllllrrllrrrllr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1bcc3a6d60e6e83c66ad91b2e68e1b4cd1b99e0dc66ad90d71b4c0d6cd8e6c1b8d8e70d65b4d07338da356c987c6399ccd8f1b035ad1cd3c36a06ad92e4d4d99b346d1ab64c73340
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1bc38f31cce6c737806b9b1b839b8786b39a6c073b8c3a6b71b1ce00e9ae6ec1bc079e1c3719d358e68dd873601bcc3a6e6e1e01cdc39ba0d59e364d5c839c9ca798d9d835d1ac87950e726b1ce39a1d586ae669a88f19d36b0f1b30dd1cf01cee30e9ada0f1bb0399e1d46d9272d1ae5cc39a6e1b50d667301e370e70d9a6c73635836731ad1d3639a1aad69a00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.l.r.l.l pass_llllrrrrrrllrlrrrrrllllllrrllrrrlrlll pass_llllrrrrrrllrlrrrrrllllllrrllrrrlrllr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1e8ddc0e6f3035749d29d9e0dc71d60f1c75a1ab9b083d86bc31af0cea47c70e66cd3c6c0e66cd39b073639b83b3406b56cd85d275283b86e386ce3a474d734e703ac6b3606ad5cd19d49a874b34e6c6e1b6686ae69b0c6b64ce43a0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.l.r.l pass_llllrrrrrrllrlrrrrrllllllrrllrrrlrll pass_llllrrrrrrllrlrrrrrllllllrrllrrrlrlr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1d8d7379c0e6ec0373790dc1cdd0f0f387337341ad730da73870737363c0f8c73365cd003771874d6e8e771839e00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.l.r pass_llllrrrrrrllrlrrrrrllllllrrllrrrlrl pass_llllrrrrrrllrlrrrrrllllllrrllrrrlrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.l pass_llllrrrrrrllrlrrrrrllllllrrllrrrll pass_llllrrrrrrllrlrrrrrllllllrrllrrrlr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrrrllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.r.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1b6b169ca2e4e5369cd86c6c9ad3668e391b8f0d69b3435a6cd1c366c6ce686d686d68c1ab966b06b4e59ac386d68b4e5359a6cd61b46d26b4d9a38e43a8dad10
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrrrrlllllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.r.r.r.l.l.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1be383e31ccdc74d473700dd1cf38e0371e1b36367341b363673436b41b8ec6c8f4738359a6cb358359a6b358741cb71d31cdc0e6c73c1acd366b039e1e1cd3668e69b0734d98d9b0d69b3403c71b3639cc1b3639b0dad078d8e6e0d669b3583669b3586d06b9b1cf039b1b86cd366c0dc6734d8d9b0734d8e6c35a6cd01b5a334da58d9a6cd61b46d26b4d9a38e40
  decide +kernel
