module

public import PeakReview.Proofs.BoxHigh.Part042

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7314 leaves, numbered 333080 through 340393 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrlrrlrrrllrrrllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1b37876361bb0e9b039bb078e706b394d9a9ac0e6e1e39c1b353668d9a6b074d63668e69ac35a6cd039e1b8e68e66c1e39c371b0d9a6c6b341b8d8d9b0d669a8d66c6c9ab0395a6acd61726d4b1ad363668d8d5935666839c9cb1d3536686d46ad5a26b34d668ce4734d6359b0d69a8d9a6a70d59a6a1b5a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrllrrrllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x6f8f03e3c1b367346f0ec680e7c7c07c7c0e786e8e6b0e71cd00f1bc1ab5a1ad36689b36399ce43636b11cde0e6e836729cd935683c69ac7634d9a1b50ec6c6cd1cd8d686b4d6686acd4d66c3036734d9b073639b0da873639bc0d66b343669b4d961873c3678e46e39a83c731b8e6c1ab4d966a0f1ce1b8e6872d358d9a6c1cd4d68d9a6b0da81cad356ad1672c0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrllrrrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.l.l pass_llllrrrrrrllrlrlrrlrrrllrrrllrlll pass_llllrrrrrrllrlrlrrlrrrllrrrllrllr

theorem pass_llllrrrrrrllrlrlrrlrrrllrrrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1bce0f31b6d03770770e734e6c035b166cb1e3c38da935a6cd1720d71b49b398b4735b4367344dc7361c6d486d436d39b073370e1b8dc35ad0d69b344739b1ce60e6c7361ab5a0e6f0737606cd4d726cb06d358ec69b343606ad36a59ca1b52ce535a6cd45c9b58b0e0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrllrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.l pass_llllrrrrrrllrlrlrrlrrrllrrrllrll pass_llllrrrrrrllrlrlrrlrrrllrrrllrlr

theorem pass_llllrrrrrrllrlrlrrlrrrllrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1dc39cdd9e03c73e3c00d9ce7c780f1cf8f801cdc39bb03e3c1ccd5ad06cd9a6cd839b1cd8707c78371b34d9b039e1b372371d3641e398dc7360d5cb3400f8f06cdc737c36e01bb0ec6e6e1cdc006cdc78dbc39b806ec3b1b9b1cd8039bb81e39f1e01b7873703c787339b239b1b340f1e1ce39b0e6c6b06e8e6c371cd0d5a6b1acd80dcdc39b078dc39b1ac6cd81e36c369b1b34399b1b346cb400
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrllrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r pass_llllrrrrrrllrlrlrrlrrrllrrrllrl pass_llllrrrrrrllrlrlrrlrrrllrrrllrr

theorem pass_llllrrrrrrllrlrlrrlrrrllrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.r.r.r.l.l pass_llllrrrrrrllrlrlrrlrrrllrrrlll pass_llllrrrrrrllrlrlrrlrrrllrrrllr

theorem pass_llllrrrrrrllrlrlrrlrrrllrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x798d9b3c6a3d874e039ec3a783c73ae01cddc0e6ec0dc9b2c7637139c67203cf06cf1cec1bc3c6d9cd006cf1cf8dc06f0f1b9b1cdc00e6ec1cde78079b0e7870e786d46b5a2373639b078f0dac1e3c35a6cd43669b361c00f19b46cf1b21b51ab95a26cb35365c9b4b0e3646ec3b86cc39e707c78371b50395a6b68b3960d9672c6e38da4d6d16870d9b51ada26d39b0ce46e35a6cd0e69cd870e6c73986d46ad6886d686b4d966a20
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrllrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x7377039be3c03737839ec06f43c3672c78d93681e3c3b1a9e36474f0db686ce20de1dc3646ee0f31b81ad36966a06e6ec1cddc03c7c1d8d371b23b86da1cd9cd0d9cd8603c6f07636b683734e6c1e370e0ee1ce69cd81ce731e39839b1cde06b366806f3c0f3c1b35b340e7c781f1e0dc6cd8d9b900e71726d62c6d8e6c36a356b44d9a6d35867200
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrllrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.r.r.r.l.r pass_llllrrrrrrllrlrlrrlrrrllrrrlrl pass_llllrrrrrrllrlrlrrlrrrllrrrlrr

theorem pass_llllrrrrrrllrlrlrrlrrrllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.r.r.r.l pass_llllrrrrrrllrlrlrrlrrrllrrrll pass_llllrrrrrrllrlrlrrlrrrllrrrlr

theorem pass_llllrrrrrrllrlrlrrlrrrllrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x6cf1b23d874e0d5cad0d5a6ace58635726d2c7637139c6721b46d688e6ec1cde701b2ce58f1b26b8b41e3937163b86c9ae3690da879c399c35b46b688f31db41da7360d9e1c0d69b4b350e59a6b62d36a58703572cd0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrllrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1de8783c678cda3678d9035bc3b86c8ddc1e635b01ec3a7839bae03659a9ccb9369603cc6dd8763587a376806f46ed3981cddc78039f8e06f41da35b1367871c8ecd8738e1ccdac356d100d9cb1e353721c6d49ab4da59ca2e474cec6e23761e70e6703572b4395a6e2ce58639c6726da2c6b6a35b44e69ce1c6c86d46b5a20
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrllrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.r.r.r.r.l pass_llllrrrrrrllrlrlrrlrrrllrrrrll pass_llllrrrrrrllrlrlrrlrrrllrrrrlr

theorem pass_llllrrrrrrllrlrlrrlrrrllrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1cde71bc039be380e66b4d9b06cd8e6c3873639b0d6b435a6cd4479b1cd839b1cf06ad6839f0786ce53726cb06e4d8e99ce43680f3639c1ce370d5ad078f0d9a9b360d9b1b3721b41de1e0f1c6cd8d9b40e66ce72378763507c3a63d1bc0d69b2cd406d4b394d69b3586726b5a2c0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.r.r.r.r pass_llllrrrrrrllrlrlrrlrrrllrrrrl pass_llllrrrrrrllrlrlrrlrrrllrrrrr

theorem pass_llllrrrrrrllrlrlrrlrrrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.r.r.r pass_llllrrrrrrllrlrlrrlrrrllrrrl pass_llllrrrrrrllrlrlrrlrrrllrrrr

theorem pass_llllrrrrrrllrlrlrrlrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.r.r pass_llllrrrrrrllrlrlrrlrrrllrrl pass_llllrrrrrrllrlrlrrlrrrllrrr

theorem pass_llllrrrrrrllrlrlrrlrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.r pass_llllrrrrrrllrlrlrrlrrrllrl pass_llllrrrrrrllrlrlrrlrrrllrr

theorem pass_llllrrrrrrllrlrlrrlrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l pass_llllrrrrrrllrlrlrrlrrrlll pass_llllrrrrrrllrlrlrrlrrrllr

theorem pass_llllrrrrrrllrlrlrrlrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1b52ce535a6ce586726b5a2c38da93b2cd14f1a6d1b3c6c86d46ae5689b2ce53999c9b62c38da91bb0ee1ac3e61d3b6039669b8b36583659cb1e364d6c5a1c3b46b6273370e364769b8367870f1c6b5a1ace6886ad5a1ad36a59ca21ab95a1ab4da96728c6b4e59a2e4da96356b45a6d4b1b3639b0e36a4d69b3946721b1b589cad36b459cb0ce438dad10cd5cb344
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x6d4b394d5a6d4b3946726d62c38
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1ab6a59a8
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x7b3c0f8e1ccd69b340f9874f3639b00da6e19c9b5a2c78f0da8d5ad13669cd871b483c71b51ab5a2734e6c38d91ad69cd839a7361c39b1b86d686b366886ad5a0ecd8e6c1cd8e6c36a1cd8de0d69b350d9a6d361c1e6c73c0dc786b4d9ac0f1c6e4d58e99e3906ce7237876350d6b4072cd356b45a6d4b06ad68b4d96366c73361c6d49ad3966a2e4360
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x74f0ed1ad88f5b0799e0f1e1b035a6d2ce50da59a9b38ce4dac5870d9e1c6d26b3668b91e3356b435a734639b1cd86d1b5a21b586b396688
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.r.r.r.r pass_llllrrrrrrllrlrlrrlrrrlrrrrl pass_llllrrrrrrllrlrlrrlrrrlrrrrr

theorem pass_llllrrrrrrllrlrlrrlrrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.r.r.r pass_llllrrrrrrllrlrlrrlrrrlrrrl pass_llllrrrrrrllrlrlrrlrrrlrrrr

theorem pass_llllrrrrrrllrlrlrrlrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.r.r pass_llllrrrrrrllrlrlrrlrrrlrrl pass_llllrrrrrrllrlrlrrlrrrlrrr

theorem pass_llllrrrrrrllrlrlrrlrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.r pass_llllrrrrrrllrlrlrrlrrrlrl pass_llllrrrrrrllrlrlrrlrrrlrr

theorem pass_llllrrrrrrllrlrlrrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.l pass_llllrrrrrrllrlrlrrlrrrll pass_llllrrrrrrllrlrlrrlrrrlr

theorem pass_llllrrrrrrllrlrlrrlrrrrlllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1b2d36366359b0d66c6b0d669acd0d66a6b361c359b1b26ac6ac8d66c6cc6ac6cb346ccd60e569ab350
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrllllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x7378dc0de36878e3669a83b1b9a687358d9a0e6c7361b34d91b36364d586ccd4d8d98734d363598d66c0f1e1b3636687363668d961b34d4d635668734d58d59a359b06acd358d9a359a6b03c66ac6acd1b3361b33636686b36358d66c1acd8d6359b0d66c6c83b1b346ccd61d358d9a1acd8d6359b06b3635a3669b0d66c6c86cd363668d968d9a6a6835669a9b346cd3586ad686b4d9a26cd35363646b34d4d58d59a359a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.l.l.l pass_llllrrrrrrllrlrlrrlrrrrlllllll pass_llllrrrrrrllrlrlrrlrrrrllllllr

theorem pass_llllrrrrrrllrlrlrrlrrrrlllllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1ace59a2d36a58d969ac6cd361b1b526b4d4b90
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrlllllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1d8dcd8e6c0dcd8e6878d8d960ee1b399a1b358d66839b1cd86cd351b34d4d586cb34d61b2d34d98d6683c6e1b363646cd8d93561b335363661b4d363598d66c1ab334d63669ac0e69ac6acd1acd86b363586cd358d66c1acd8d6359b0d9a6a0
  decide +kernel
