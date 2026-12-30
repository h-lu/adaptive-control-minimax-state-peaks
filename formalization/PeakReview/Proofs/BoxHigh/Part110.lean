module

public import PeakReview.Proofs.BoxHigh.Part109

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7590 leaves, numbered 851925 through 859514 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrrrrrlllrllrlllllrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x6b79874dcdd0dc073740dd1cf3c381cf41cbd1cee3c073740e6f8e073d06e6c6e0e66e1b58371e1ad366c1ad366c360f8c7335a73606b66c73839b1b86b358039e8787718f19b3639b035cd8e70736370d9b1b3039e71c1e635ab01e635b3639b0373638738e3669a8379874d6c0d9b1cd86b35a1acd68e1b34d4d8d986e336668d5a6c359b1b300ee31e339b9c70798d6b07a37406bd1ba1ce0f1ba1b86d8d9a359b0e6c73400
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllrlllllrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.r.l.l pass_llllrrrrrrllrlrrrrrlllrllrlllllrlrlll pass_llllrrrrrrllrlrrrrrlllrllrlllllrlrllr

theorem pass_llllrrrrrrllrlrrrrrlllrllrlllllrlrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x74b34f1c6e686ae6c386b9b0e3a90ea3d4b344dd4b345a35cd8e707370dc366a74d39a06e3369a6cd839a6c7361b5907935b8d8e703738f0738e3669a81ab9a6b433a93a96371cc7361acd366c1acd8d9a3a86cb6638d6606cd58e673436b435ad1c355b361c748e6c7386b3636686cd8d9a36a1b34d4d58d66c0d5b533396072e638da98d9a396ad1ab361b3360d5b34d839669b33635a1d40
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllrlllllrlrlrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.r.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1af1be3073839ba1b879e1e0dc71b358d9cc0e66e39a39b06e3639b0d669b3603a6b9b1b81dc63c66ccd00dc674dcd3703ac6ce0dd1cec073738e0f31ad583d1bb039c786cb661b34d93686b4ce61ad6359b0d9a6b00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllrlllllrlrlrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.r.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1b8e3770770e71c1bcc3c9ae69ce00de707c70e66b9b01bb0e9b9b86e01af0e3a93b16399cd39b073639b0db341cd8e7836d350d6734da1c0379874dad073741cce8ed13968dccf0738e35b21ae36981ccd7360e69cd8750e5c71d923b8c78ce69b1b8d81ad72399b86d40d56b366c3a3a939680
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllrlllllrlrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.r.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.r.l.r.l.l.r pass_llllrrrrrrllrlrrrrrlllrllrlllllrlrlrllrl pass_llllrrrrrrllrlrrrrrlllrllrlllllrlrlrllrr

theorem pass_llllrrrrrrllrlrrrrrlllrllrlllllrlrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.r.l.r.l.l pass_llllrrrrrrllrlrrrrrlllrllrlllllrlrlrlll pass_llllrrrrrrllrlrrrrrlllrllrlllllrlrlrllr

theorem pass_llllrrrrrrllrlrrrrrlllrllrlllllrlrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1bb8f03e31e33761d35878dd8037473ce380de86e1e39358ddc1d8d9c074d70f1c8de70798e66e680d5af0cea4e9606f0e68dd1ce0d5ace4d60e59a9ada359c399a1d41ade61d372e073740dd1cf38e073c1ae69cd839b1cf07668399e1b51ab66383e31e339c6c73606b9730e6c6e1ab64039e1e1e3663668e761cd81d35b436730dd874dc0e669ac6ccda635a00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllrlllllrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.r.l.r.l pass_llllrrrrrrllrlrrrrrlllrllrlllllrlrlrll pass_llllrrrrrrllrlrrrrrlllrllrlllllrlrlrlr

theorem pass_llllrrrrrrllrlrrrrrlllrllrlllllrlrlrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.r.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x6e3c3a766c1dc78371c6b5a06f8e0f31cce6c73600dd9c1f1c39c6b681bcc3a6b9a6e01b38d8e4d6b471c8e66b686b68e1cd39b0da8da40de61e63673639b01e8ddc701e38d9a6cd83669cd8750d9b1cdc1d9a1ab66c30d73639b81cd8dc35a6cd6073c3c39a6ac7339a0e69ac6cd86b35a01ccd9a7360e69cd86d0e6c7386b4d9a1ad3668d83cd8dc1b8f0d69b341b8cd9b1b360d9b1b361ad680da59ca6b4d9b0d8d9356b471c80
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllrlllllrlrlrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.r.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1cdd7039e835d1d89cb1e6399d0d7686b98c0ee1b8c738e391e635b0d6d361b4d8e06ada59ca0ec7331ae3a473b3703b3c1e38db3406b5b86752752c1d2cd371e1d686d68c6ad9b0e3a43a0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllrlllllrlrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.r.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.r.l.r.r.l.l pass_llllrrrrrrllrlrrrrrlllrllrlllllrlrlrrlll pass_llllrrrrrrllrlrrrrrlllrllrlllllrlrlrrllr

theorem pass_llllrrrrrrllrlrrrrrlllrllrlllllrlrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1d35cde60dc0f3d0dc1b8f0f31ad6c1b6c35e1c1bb8e0f8e1ccd9a7360037c70798e66ec3a6b9b1b80e6f8c00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllrlllllrlrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.r.l.r.r.l pass_llllrrrrrrllrlrrrrrlllrllrlllllrlrlrrll pass_llllrrrrrrllrlrrrrrlllrllrlllllrlrlrrlr

theorem pass_llllrrrrrrllrlrrrrrlllrllrlllllrlrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1bc3c3cc6cf46f07379806b9b873d039bb06e1ce4e58e9aec1bb0d78601bb8f03b8e1e33771c1f1c399b34f1b01bb0e9b9b86e000
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllrlllllrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.r.l.r.r pass_llllrrrrrrllrlrrrrrlllrllrlllllrlrlrrl pass_llllrrrrrrllrlrrrrrlllrllrlllllrlrlrrr

theorem pass_llllrrrrrrllrlrrrrrlllrllrlllllrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.r.l.r pass_llllrrrrrrllrlrrrrrlllrllrlllllrlrlrl pass_llllrrrrrrllrlrrrrrlllrllrlllllrlrlrr

theorem pass_llllrrrrrrllrlrrrrrlllrllrlllllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.r.l pass_llllrrrrrrllrlrrrrrlllrllrlllllrlrll pass_llllrrrrrrllrlrrrrrlllrllrlllllrlrlr

theorem pass_llllrrrrrrllrlrrrrrlllrllrlllllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x7b8f03e31e337c707935ba39b99c0e7a01e37c600f473ce380
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllrlllllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.r pass_llllrrrrrrllrlrrrrrlllrllrlllllrlrl pass_llllrrrrrrllrlrrrrrlllrllrlllllrlrr

theorem pass_llllrrrrrrllrlrrrrrlllrllrlllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l pass_llllrrrrrrllrlrrrrrlllrllrlllllrll pass_llllrrrrrrllrlrrrrrlllrllrlllllrlr

theorem pass_llllrrrrrrllrlrrrrrlllrllrlllllrrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1ccdc74d473780f1b1cde06b34d9cb039bb81cf41e393719a3b1b31ada369078e4d99a3a6b1b636435a6b340f3d0dc1b8f0f1a6b8d1bc3b1b206e339da1d98e66c1bb0e9b40dd8798d9c1ba39d06cb39635b1b26b340359a6ce586d1b49ad39668d8d91d8d93671c8e9e1dc36435a72cd835a72cd1b0da59b2c7336364d99a1ad686b5a380
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllrlllllrrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x1bcc3cc6ce6eb81cde600f46ee380f1c6f0ec6c8dd1d36c06e3b1a8f1bb039669ab36581e8e9d6c0e6f380d9b1b26b638e475c35c70f1c6d61b4835c726b8e34770dc70e66d1b486b4e59a06b9bce073d039bb06e1d8d93671c8ec6b86b6c36c6039e878798e66d835b4e706d36360e7670798d6c074d6d0db4d86ce360dd9874d6c0db166cb1b336364d99a00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllrlllllrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.r.l.l.l.l pass_llllrrrrrrllrlrrrrrlllrllrlllllrrlllll pass_llllrrrrrrllrlrrrrrlllrllrlllllrrllllr

theorem pass_llllrrrrrrllrlrrrrrlllrllrlllllrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1b8e3a6b9b1b81e71e0dc71b363678e406f8e0f31b3c6c737600379c781dc70f1c6cd8d9cc06f30e9ae6c6f00736370d69b3435a6cd1b0d9b1b39a1ad686b5a38399b3639b06cd8e6c35ad073639ba0d9a6cd960d9a6cd586d00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllrlllllrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.r.l.l.l pass_llllrrrrrrllrlrrrrrlllrllrlllllrrllll pass_llllrrrrrrllrlrrrrrlllrllrlllllrrlllr

theorem pass_llllrrrrrrllrlrrrrrlllrllrlllllrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1f1c3c66cd8e6c0e67a37839bb01e8de0e7a0d59cb1e39366680e9e6e1b81dc78371c74e3b1b23761d8d70036731b8e986b4d6686b4d668e1b2ce58f1c9b33435ad0dad187378370d9cb1e34d71a0d9cb1cd39a1ad683a6b1da3646ec3cc73381acd3659cb06b34d9672c3680d9b1cd86b36686b35a386ce58f1c9ab0dad0dac61cf0dc366b1b39a0d9ac6ce61b5a0d9d8d91ba3a781acd3659cb06cd35672c3681cb358d6b471a6d2c0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllrlllllrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1e8ddc780e6f3035cd8e70736370dad0738f0d9a6cd835a6cd86d0771c3c71b34d9b0399b39a39b073639b0d69b34035cd8dc1ce370dac1b8e35a6cd835a6cd86c1e6399b34e6c0d73639c1cd8e70d69b3406d68cd3658d9a7361b46d26b4d9a38e40
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllrlllllrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.r.l.l.r pass_llllrrrrrrllrlrrrrrlllrllrlllllrrllrl pass_llllrrrrrrllrlrrrrrlllrllrlllllrrllrr

theorem pass_llllrrrrrrllrlrrrrrlllrllrlllllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.r.l.l pass_llllrrrrrrllrlrrrrrlllrllrlllllrrlll pass_llllrrrrrrllrlrrrrrlllrllrlllllrrllr

theorem pass_llllrrrrrrllrlrrrrrlllrllrlllllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x7cddc7037a03cf43706f43c3cc73366c73606b9b873d039b86e1b358e69b01bb8f03e3878cd9d8d91e8de000fc70798e66f30e9ae6ec1b80e6f8c00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllrlllllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.r.l pass_llllrrrrrrllrlrrrrrlllrllrlllllrrll pass_llllrrrrrrllrlrrrrrlllrllrlllllrrlr

theorem pass_llllrrrrrrllrlrrrrrlllrllrlllllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x733cc6b7474f363701cde601ae6f8e073d039bcc1b8771e0dc71cce68dc74d40e66ec3b1ae0f46ee01bb0e9ae0e6ee03659cb1e393719a03a6b9bc1cf4079ba1b839e8787636635b46d23761e70e71b0007b8f03e3878cddc707c70e66f30ec6b5b039bb8e006ec3a6e6e86e000
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllrlllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.r pass_llllrrrrrrllrlrrrrrlllrllrlllllrrl pass_llllrrrrrrllrlrrrrrlllrllrlllllrrr

theorem pass_llllrrrrrrllrlrrrrrlllrllrlllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r pass_llllrrrrrrllrlrrrrrlllrllrlllllrl pass_llllrrrrrrllrlrrrrrlllrllrlllllrr

theorem pass_llllrrrrrrllrlrrrrrlllrllrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l pass_llllrrrrrrllrlrrrrrlllrllrllllll pass_llllrrrrrrllrlrrrrrlllrllrlllllr

theorem pass_llllrrrrrrllrlrrrrrlllrllrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x1e8e9fc61e4d6e8e6e78780e6e8078fc600df8c0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l pass_llllrrrrrrllrlrrrrrlllrllrlllll pass_llllrrrrrrllrlrrrrrlllrllrllllr

theorem pass_llllrrrrrrllrlrrrrrlllrllrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x7fa1c1f18d74f3743703bc386e33a6e6f06e077870dc6734d8de1cd806f30e9b9b87800f9874dcdd0f001e8e79ba1e00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l pass_llllrrrrrrllrlrrrrrlllrllrllll pass_llllrrrrrrllrlrrrrrlllrllrlllr
