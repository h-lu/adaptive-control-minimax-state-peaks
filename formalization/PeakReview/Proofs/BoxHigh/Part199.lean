module

public import PeakReview.Proofs.BoxHigh.Part198

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7677 leaves, numbered 1541593 through 1549269 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrrlrllrllrrrlllrllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.r.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1b4b394da73871c9ab5a2d0e3a93b4b3516371e1b5a1ab5a26cd8d9b0e36a4733669b360d9b1cd86c39b1cdc1ab5686b4d9cb0c1ace5686ad36a59cb0c6b4d9ca33936b458e726e2c763535c6c86d46b5a272cd4d6969b2c38d90ea35ad10
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrrlllrllrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.r.l.l.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x737c7037a0f3639bc073e0dc3669b4d9606f43c3c6c9ccb91d8d4ed1b620e99e3646f0ee1ccc1ace5681de8783c71e339c8dc7637103c673b43b361ce3837987935b01bb83cc6b683d1bac0dc59b2c7338d93596803e3c1ccd9b1b3c6a073378770d47b0e9d80f46f0737701cb35369b2c0798de398e6ec03cdd9c0e7a073d0f0ec6c9cce391e635c369a806cd6399b43636a4d69b2ce519c8d9d8d91bb0e9e06b4e59a1ab4d59cb0e1ace4d6c58ed1ac9b3350da8d5ab440
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrrlllrllrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.r.l.l.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x6b7c70798d73639b01e8de6c6f400e6ee3c0737981ad69cd0e69cd870e6c6e1b5a1acd688f3639c1b8f0d5ad06e3c366a6cd8366c6cda1b00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrrlllrllrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.r.l.l.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.r.l.l.r.l.l.r.l pass_llllrrrrrrllrrrlrllrllrrrlllrllrllrll pass_llllrrrrrrllrrrlrllrllrrrlllrllrllrlr

theorem pass_llllrrrrrrllrrrlrllrllrrrlllrllrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.r.l.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1e38e9d6d079a6e0dc786c1bb3c0f8f07335a6cd00de707c70d9ab681f30e9e6c73601b362e4dac58f1c6d1b689ad39b0e3903798763cd8e6c078de7a1b8078f0db3435a6cd863669ce619d62399b363673073639b0dac1cdc39bb03569b365836729ce4d58701ae69cd839b1ce1b439b1bc1ab66a1ad366c383cd8dc1b8f0d69b341e38da6c6cf1c8366d1b3b1a1b5a03959ab5a2d36a580
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrrlllrllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.r.l.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.r.l.l.r.l.l.r pass_llllrrrrrrllrrrlrllrllrrrlllrllrllrl pass_llllrrrrrrllrrrlrllrllrrrlllrllrllrr

theorem pass_llllrrrrrrllrrrlrllrllrrrlllrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.r.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.r.l.l.r.l.l pass_llllrrrrrrllrrrlrllrllrrrlllrllrlll pass_llllrrrrrrllrrrlrllrllrrrlllrllrllr

theorem pass_llllrrrrrrllrrrlrllrllrrrlllrllrlrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.r.l.l.r.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1e38e66d1b3b1b20d9e351e3a61ab5683d874ec1cdd9c06cb394e66726b68b06b4da58ec6c9ce38e43a835bb0f31b83d1bb601cdd839bcc0d59cb1e39371681cdf183783b46b626cf0e3691d9c399c35ab1acc0f3873386b6c35b4474ed0f2c6cd81ad36966a036b16729cb34d966d2c38d93572b45a0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrrlllrllrlrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.r.l.l.r.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x6ef0f03e3c1ccde1f0dc46ee0f386b680379c1e635e8e9da7380e6f30039bc1cf606ab726cb06cd963c6a6e43878d4d5a3a76876c367860f2a355b8b39446e3c3b1b26ce391e63c3b686b883a71da3711bb0f3873381ad3659a8376707c78399b5a06f30e9b9a681ad8b4ea58dc786c6d49ad34ce41ce38d9366d168d6b686d3989cccd8d90dad00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrrlllrllrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.r.l.l.r.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.r.l.l.r.l.r.l.l.l pass_llllrrrrrrllrrrlrllrllrrrlllrllrlrllll pass_llllrrrrrrllrrrlrllrllrrrlllrllrlrlllr

theorem pass_llllrrrrrrllrrrlrllrllrrrlllrllrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.r.l.l.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1b8f0f8e1ccd69b3606b66c739839b1cd86b5a0798f3639b03cd8e6ec06f0f0d9ca73935600e79b1b81e71b83c71ad366c06f8f03e3873366e478e980734e6c38da4d69b3517239b1b86ad686b4d9a31b363678e436a36b440
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrrlllrllrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.r.l.l.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.r.l.l.r.l.r.l.l pass_llllrrrrrrllrrrlrllrllrrrlllrllrlrlll pass_llllrrrrrrllrrrlrllrllrrrlllrllrlrllr

theorem pass_llllrrrrrrllrrrlrllrllrrrlllrllrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.r.l.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x7379c0dec0f1d89e2c799b83c78750f1c76686b39b083cf07338733a8d7344798d6ce683cd8e6c1cd8dc36a06ad6b459ca0f386ba1ae8d738474f3639b80f363781b8f0d5e33601ab5736175275286b9b0ba93a94dc786ad9ac1b34d9b0e1b34de1e3643a8dcb3510e0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrrlllrllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.r.l.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.r.l.l.r.l.r.l pass_llllrrrrrrllrrrlrllrllrrrlllrllrlrll pass_llllrrrrrrllrrrlrllrllrrrlllrllrlrlr

theorem pass_llllrrrrrrllrrrlrllrllrrrlllrllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.r.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1bbc3c0f8f0733799b81d9e0f1c6d9a06f8e0f386b678d47a37800379c1e635ec3a79bb81cf98039bb8f000
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrrlllrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.r.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.r.l.l.r.l.r pass_llllrrrrrrllrrrlrllrllrrrlllrllrlrl pass_llllrrrrrrllrrrlrllrllrrrlllrllrlrr

theorem pass_llllrrrrrrllrrrlrllrllrrrlllrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.r.l.l.r.l pass_llllrrrrrrllrrrlrllrllrrrlllrllrll pass_llllrrrrrrllrrrlrllrllrrrlllrllrlr

theorem pass_llllrrrrrrllrrrlrllrllrrrlllrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x6f37837a03cf9837078f0ec6a78da474f0eb61ce300df1e07c70e66eb83e387336a0de61d8ed39b000f1d31cde06b4d59ca1b34da6cb0e1e364e7168ee1cc9ad8db10dad0d5cad11cdd837a0dc9b8b1d8dc4e671b20ec6c9ace474f0ed1ae21ad683cc768769cd0d9e1c1bb360ee3c1e38d6b4072cd4d6d169b52c1b62cd9639e1c6c9ace68b90d80
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrrlllrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1e3c3e38733678e46f0ec606b7707635c1e8e9d6c039bb81cde701ab4e963b1b49b38ce40763e8dda0e6f3803cddc780e6f301bd0f0ece1ce38738da8d5b447c70d9b6835ad39b073639c3800
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrrlllrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.r.l.l.r.r pass_llllrrrrrrllrrrlrllrllrrrlllrllrrl pass_llllrrrrrrllrrrlrllrllrrrlllrllrrr

theorem pass_llllrrrrrrllrrrlrllrllrrrlllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.r.l.l.r pass_llllrrrrrrllrrrlrllrllrrrlllrllrl pass_llllrrrrrrllrrrlrllrllrrrlllrllrr

theorem pass_llllrrrrrrllrrrlrllrllrrrlllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.r.l.l pass_llllrrrrrrllrrrlrllrllrrrlllrlll pass_llllrrrrrrllrrrlrllrllrrrlllrllr

theorem pass_llllrrrrrrllrrrlrllrllrrrlllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x7ce0f31af61d3cddc780e6f30073771e003d8763737439bc00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.r.l pass_llllrrrrrrllrrrlrllrllrrrlllrll pass_llllrrrrrrllrrrlrllrllrrrlllrlr

theorem pass_llllrrrrrrllrrrlrllrllrrrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1cf0de7ce06f4077b0783c71e637b0e9e0e6ecf003e37839bce01cf983783c789e2c7678399d9a0e676686b9b080de6f8e06f4079f306e0f1c798d73639bc03cd8e6f01cde0de0d5e371365d2039e6f381bd01e7cc1b83c71e635b60eb9a1cd370e0e9e69b81e71c3c66ad40001cf8f03e3c1b8df1e07c635be383c9ade61d3a1cdc03c6f8c01bb0ec6e6ec1cdd8000
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.r pass_llllrrrrrrllrrrlrllrllrrrlllrl pass_llllrrrrrrllrrrlrllrllrrrlllrr

theorem pass_llllrrrrrrllrrrlrllrllrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.l pass_llllrrrrrrllrrrlrllrllrrrllll pass_llllrrrrrrllrrrlrllrllrrrlllr

theorem pass_llllrrrrrrllrrrlrllrllrrrllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x7952ae69b871d9a27668b1e3c369a73d0f46e20dc73c46f383cc6bb01dc5a6a0dc7391ec3a7b01dc5a6a1cacf61adc26bc2ea421e546af159aec35cd84d7385d485ea549ea54a26ad59ec35e1365d485ea549d528b90
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrrllrllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.r.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1e6c6f40dc786e4d4e9e87a35c40f1e1b4d37a1e37106f0f1e2379c1e635e680db8ba4e940f8f0733771e07c78399ab6681bcc3a6f1cc73c006b7c61d36b41e37603d1bb8e073c1cb573439a7361d0e5c67523ce3c1e33699b341ada3972600d5e3939617527529e635e683e686b708de6c6e0771e0f19ab66c0395734e6c38ecd13b25835b85d49d4a78f0d5ccdc8366d1bb83b1ac1e54366d1e361d51aae69a88750d785d49a9ad5c8e6731c36668751b56c9726a20
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrrllrllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.r.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1e379c6e039be30366b39b073639bc0ea1cd8e6f03a8d5e39358479bc1cde40e7b06e1e371371723e386cd5cd06b5c8e69b8700de1c78d935a39e1cd81d3e439b2379874e0e55acce4d600
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrrllrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.r.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.r.l.l.r.l.l pass_llllrrrrrrllrrrlrllrllrrrllrllrlll pass_llllrrrrrrllrrrlrllrllrrrllrllrllr

theorem pass_llllrrrrrrllrrrlrllrllrrrllrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x7337c781f1c399acd9b406f30f31bd1bd0737c7000f61d3cd8e7b0073771e01e38d66cdc8366d1e8e781e5439b1cde07546af1e278b08d7b0e9e839bb8f007379e039f303746b626b62e479c6e0f1e1ab6683c71ab6686cd3e1cc3807379837a0f46b89b8b91dc7839c6ad9a0e66ad9a1cd39b0e03ce1ccf341af3435cd8474f3639bc03cd8de06f0f0d5e34dd201cab669e361c76689d9a2c00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrrllrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.r.l.l.r.l pass_llllrrrrrrllrrrlrllrllrrrllrllrll pass_llllrrrrrrllrrrlrllrllrrrllrllrlr

theorem pass_llllrrrrrrllrrrlrllrllrrrllrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x78f0f1a6c73d83d86f0837a1e3711be383ce1b3573406ad785d49d4a0de1e3647cc3b1b5cd806adc5d49d286e2e4e535ae6c1cd39c3a1cd370ea36cd10e0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrrllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.r.l.l.r pass_llllrrrrrrllrrrlrllrllrrrllrllrl pass_llllrrrrrrllrrrlrllrllrrrllrllrr

theorem pass_llllrrrrrrllrrrlrllrllrrrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.l.r.l.l pass_llllrrrrrrllrrrlrllrllrrrllrlll pass_llllrrrrrrllrrrlrllrllrrrllrllr
