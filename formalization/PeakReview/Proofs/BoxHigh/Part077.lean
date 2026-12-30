module

public import PeakReview.Proofs.BoxHigh.Part076

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7802 leaves, numbered 596007 through 603808 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrlrrrrrllrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1e63d3cf1c8f874d603ec3a6b839eb8078f60dec0d9672c76364dc6680fd1ec1bd01de8783c71d8e670d6d1b48dda1e70e67000
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrrllrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.l.l.r.l pass_llllrrrrrrllrlrlrrrrrllrllrll pass_llllrrrrrrllrlrlrrrrrllrllrlr

theorem pass_llllrrrrrrllrlrlrrrrrllrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x7f0e1ccdb1ccf1c81ae9e1da3647b60ece1ce3603e1d8e61ec3cc6b6072cd3719a6cb01d3ec3ae1b8c3d874d6d00fcc3a6b5b039f8e01e8f66c0df30399b1b49b3638e4766c3671c3c66d46d8803e707786f6039f07363c69b2c07be0fb803be703e81f60e3b1b2738e391e6399b0d6b61ad8c01b8de30d66b4366cd1c366b1ccd36586d46d48f8763707a3da06cb396399c726d2c1b3963c726e2d0dac1da3693671c723b38738e1ccdb435b460d69cb350d69b2cd61b00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrrllrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1fb81f980f63b836736c1ce3683ce1dc6d81ae7347c3b1b20dc6f186b4e59a00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrrllrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r pass_llllrrrrrrllrlrlrrrrrllrllrrl pass_llllrrrrrrllrlrlrrrrrllrllrrr

theorem pass_llllrrrrrrllrlrlrrrrrllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.l.l.r pass_llllrrrrrrllrlrlrrrrrllrllrl pass_llllrrrrrrllrlrlrrrrrllrllrr

theorem pass_llllrrrrrrllrlrlrrrrrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.l.l pass_llllrrrrrrllrlrlrrrrrllrlll pass_llllrrrrrrllrlrlrrrrrllrllr

theorem pass_llllrrrrrrllrlrlrrrrrllrlrllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.l.r.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1cde60de0ed361b3c3878e35ad0d5b461f1c399ab6835cd39b0734e70d80ece1e38da1b359b4369cd1c1d35b4e683cd8dc1b8f0da81b2cd4d9b46726d4b03a6b9a736079b1b8371e1ad36681bb8f03e3873366c739806cd39b0d8da4d66b467239c6e1ab5a1ad3668e1b36366d0da8da90736370da8dac4d69b3471c8f1c6b4d9a1ad366c386cd8e6c35ad0d5ad10d69cb340
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrrllrlrlllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.l.r.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x6ece0f31ccdb03d1bccdc036719c9b4b1ccda36c4da6e1c720e71c726b68b46b5b0d6c636786c6d21ab5a0ed39c1b4dc386e3c35ad0d5ad18771c3c66ad68366cd39b073639b0da072cd35ad169b2c1b2cd6359b46726d4b0da0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrrllrlrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.l.r.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.l.r.l.l.l.l.l pass_llllrrrrrrllrlrlrrrrrllrlrllllll pass_llllrrrrrrllrlrlrrrrrllrlrlllllr

theorem pass_llllrrrrrrllrlrlrrrrrllrlrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.l.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x74fcc3a75b039bce00f37c7039e81cde60dc3ccf06cf0da1e3359ad0d69cd1c1e635ad39a0f3639c1ce370dac00f9e86e0771e0f1c6f38dc0ee3878e35a6cd80de61d8d73639b000
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrrllrlrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.l.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.l.r.l.l.l.l pass_llllrrrrrrllrlrlrrrrrllrlrlllll pass_llllrrrrrrllrlrlrrrrrllrlrllllr

theorem pass_llllrrrrrrllrlrlrrrrrllrlrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x7d0e3e3878cdd6c1d9e0e71b41bcc3a6b69cd006cdf1874d73639b01cddc7803d1bce3701cde6073359b4369cd1c39b1b86d46d623cd8dc1b8f0dac1e38d69b343669b361c01d373771e039bcc03cde60dc1bd0f0f8e1ccd69cd81ae6c7360e6c7361ab5a074dcd8e703cf0dc1b8f0d9a9b36000
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrrllrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.l.r.l.l.l pass_llllrrrrrrllrlrlrrrrrllrlrllll pass_llllrrrrrrllrlrlrrrrrllrlrlllr

theorem pass_llllrrrrrrllrlrlrrrrrllrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x77bd0f01f980fe3071e6f073d037b078734d963b1b26b8e40f1e1d8d98d6c6d237687670e71c074d70ed1b88ddc1e6399c0e59a6cb39603e3878e3a78763711bb83cc6b601ade7074d6d81e8dd9e00f46eb60737981cce364d6c5a3ad86b8c738d8da400
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrrllrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.l.r.l.l pass_llllrrrrrrllrlrlrrrrrllrlrlll pass_llllrrrrrrllrlrlrrrrrllrlrllr

theorem pass_llllrrrrrrllrlrlrrrrrllrlrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x7d874f06f700dec1f981b3963b1b26cce40fcc1e1dc371399b1b23cc6b61d6c366c701dc36635b46d23a7687670d9c70359a6d2ce580fd0f0733b1ae1da3691bb60f38733806b76707c70f19b581f30e9da73803e70798d6b681e8de67806ce38e4db45a35b686b68c734dc3636403659cb1e39371686d46d626b4d966b0e364770d98d6c6c8e9da1d9b0d9c7035a6cb358359a6d2ce586c35b19c9b52c78cda8db1369cd1c721ad686ad68c0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrrllrlrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1bdf381f403f8e03f0ee1b23d874ec07b0ec6b83d1bb03966b1ace4da581e8dd9c0df3035c6c9ad8ce475c3671c3c66d46d883b46d26ce38e479c399c35b686b68c1ad396681e6f381cf40df3078768d939c71c8f31cce1adb0d6c603c78798e66d0d6d3986d370e0dd9b81dc783c71ab5a01d3ad83ccdc1b3c36837670798d6b4e680db45a6cb1b3c36369359b467200
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrrllrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.l.r.l.r.l pass_llllrrrrrrllrlrlrrrrrllrlrlrll pass_llllrrrrrrllrlrlrrrrrllrlrlrlr

theorem pass_llllrrrrrrllrlrlrrrrrllrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x7f1f01f1c35cd3639e36407cc3a7d874f07377000f47b98f1e01bdec1f401ccda6cd8371b61b439cd1f0ec6a1acd6686b4e59a383ce723e1d35073c723d1b835a72cd07a37837b035672c78e4dc5a0da6cb1d8d93999c86d600
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrrllrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.l.r.l.r pass_llllrrrrrrllrlrlrrrrrllrlrlrl pass_llllrrrrrrllrlrlrrrrrllrlrlrr

theorem pass_llllrrrrrrllrlrlrrrrrllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.l.r.l pass_llllrrrrrrllrlrlrrrrrllrlrll pass_llllrrrrrrllrlrlrrrrrllrlrlr

theorem pass_llllrrrrrrllrlrlrrrrrllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1ff30703ec0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.l.r pass_llllrrrrrrllrlrlrrrrrllrlrl pass_llllrrrrrrllrlrlrrrrrllrlrr

theorem pass_llllrrrrrrllrlrlrrrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.l pass_llllrrrrrrllrlrlrrrrrllrll pass_llllrrrrrrllrlrlrrrrrllrlr

theorem pass_llllrrrrrrllrlrlrrrrrllrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1f7079c366d39b01f30e9e6c78d803f381f71f006cdb0dc639b86c6d235b4e6c1b8db0da8739a39c359acd0d69b34700fb8fb007f181ad9b1ce6836c73986ad683e1b1be06b34d9cb06b34da6cb0d83e3639f01cf0fa0d9a734d581f43c3c726ac74cf1b20ec6a7391bc3b1b21acd5a01d9b839c6d36683e1f41b358e726ac1cd8f19b0da83f83c1f0cd9ac73539a06ba678e47c3b1ac0f1e3647b0e9c1ad3659a80d5ad19c9b4b1b3963c726c36a36a4d69cb3471c80
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrrllrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x778f07c3b1cdc039f606ce58dc6c9b8b40f8ee07e6e01cd8d939c71c8dc6cda1cdc386e39cd0dac35ad1078d8d9b1b23b86cda1b8d6d0e6c7035a6cb3580
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrrllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.r.l.l pass_llllrrrrrrllrlrlrrrrrllrrlll pass_llllrrrrrrllrlrlrrrrrllrrllr

theorem pass_llllrrrrrrllrlrlrrrrrllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1fe1f600ff98380
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.r.l pass_llllrrrrrrllrlrlrrrrrllrrll pass_llllrrrrrrllrlrlrrrrrllrrlr

theorem pass_llllrrrrrrllrlrlrrrrrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x7fb0f386cdb40f9c1f870d73639b001fe61d3ce6a3d1b806f9ec1e000
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.r pass_llllrrrrrrllrlrlrrrrrllrrl pass_llllrrrrrrllrlrlrrrrrllrrr

theorem pass_llllrrrrrrllrlrlrrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r pass_llllrrrrrrllrlrlrrrrrllrl pass_llllrrrrrrllrlrlrrrrrllrr

theorem pass_llllrrrrrrllrlrlrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l pass_llllrrrrrrllrlrlrrrrrlll pass_llllrrrrrrllrlrlrrrrrllr

theorem pass_llllrrrrrrllrlrlrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l pass_llllrrrrrrllrlrlrrrrrll pass_llllrrrrrrllrlrlrrrrrlr

theorem pass_llllrrrrrrllrlrlrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1ffe61d3f30e9d6c0e6f3801be7a1e003fe60f8007ff0fc01fec1f70000
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r pass_llllrrrrrrllrlrlrrrrrl pass_llllrrrrrrllrlrlrrrrrr

theorem pass_llllrrrrrrllrlrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r pass_llllrrrrrrllrlrlrrrrl pass_llllrrrrrrllrlrlrrrrr

theorem pass_llllrrrrrrllrlrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r pass_llllrrrrrrllrlrlrrrl pass_llllrrrrrrllrlrlrrrr

theorem pass_llllrrrrrrllrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r pass_llllrrrrrrllrlrlrrl pass_llllrrrrrrllrlrlrrr

theorem pass_llllrrrrrrllrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r pass_llllrrrrrrllrlrlrl pass_llllrrrrrrllrlrlrr

theorem pass_llllrrrrrrllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l pass_llllrrrrrrllrlrll pass_llllrrrrrrllrlrlr

theorem pass_llllrrrrrrllrlrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrllrlrrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x754a
  decide +kernel

theorem pass_llllrrrrrrllrlrrllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x7572cd1692
  decide +kernel

theorem pass_llllrrrrrrllrlrrllrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x6
  decide +kernel

theorem pass_llllrrrrrrllrlrrllrlrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.l.r.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1d4b34d96cc71ad4c6cd0cf2a4ea536669ac6ce1ccd1b34d8d9a1ad2d9a46b34d63669b0ea1ab52d0cead92d24
  decide +kernel

theorem pass_llllrrrrrrllrlrrllrlrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.l.r.l.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1ad3966b0e393ac536999b2c6b4d9a36364d671c86b35a1ab5a3872cd63599ac3a8da43ca8
  decide +kernel

theorem pass_llllrrrrrrllrlrrllrlrrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.l.r.l.r.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x7958ab5ad1c726d2c6b34d66c368da4d69a9b1c8751ab5a272ad99a6a2d0
  decide +kernel

theorem pass_llllrrrrrrllrlrrllrlrrrlrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.l.r.l.r.r.r.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1b36358d9b0d9b1b30d66c6cd1b34d8366c6b1acd86ccd8d9b03666c6cd86cd8d986cd3536668399b1b361b363661b34d4d99a1b334d6366c0d9a6c6cd86b36686b4d6386cb538d646cd35356359b0d9a6b0359b1b346b351ad4e1ab363661ab363668d66c1cb3536669ac0
  decide +kernel

theorem pass_llllrrrrrrllrlrrllrlrrrlrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.l.r.l.r.r.r.l.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1b4d8dac3698d59b1b2366b1b361b34d83966c6cccd60d669ab3586d60d669b346cd8d61ad359b06b4d9a360d9a6b1b361b363586cd3663666c1b34d8d66c35a6cd06b363668d9a6a3669a9ab036b19a6cb1ad366c36364d669c720
  decide +kernel

theorem pass_llllrrrrrrllrlrrllrlrrrlrrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.l.r.l.r.r.r.l.r.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x6b34d63669ac35a6b34359ad1b0d9b1b346b51b538359b1b346cd3661b34d4d61ab3636683659cb1ab4e39366683966b1b38d3561ad683566c6c9acd1ad3636686b34d66b06b4d66c3683569ac6cd86cd361b34d8d9b06cd358d9a366c6b06b34d9a3669b0d669acd81b34d8d66c359b1b34366c6cc6b4d40
  decide +kernel
