module

public import PeakReview.Proofs.BoxHigh.Part212

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7698 leaves, numbered 1649451 through 1657148 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrrlrllrrllrlrlllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.r.l.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x733a75cd81d7360dc787506f3637c03b8fa078e369a7633c6c803f1c1e63b34e7301e8e9e6e1cdd801b8f0ea356b44d5b345c8f1e1ad366c1b36366d0e1b3c6c8f61d8e0dcad0d5a6ace5840
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllrlrlllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.r.l.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.r.l.l.l.r.r.l pass_llllrrrrrrllrrrlrllrrllrlrlllrrll pass_llllrrrrrrllrrrlrllrrllrlrlllrrlr

theorem pass_llllrrrrrrllrrrlrllrrllrlrlllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.r.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x78f0da69f0d4dd20d9b91baf03bc1ccea07a54366e47b83b86ba07a5472ad751ae689b9a2d08
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllrlrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.r.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.r.l.l.l.r.r pass_llllrrrrrrllrrrlrllrrllrlrlllrrl pass_llllrrrrrrllrrrlrllrrllrlrlllrrr

theorem pass_llllrrrrrrllrrrlrllrrllrlrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.r.l.l.l.r pass_llllrrrrrrllrrrlrllrrllrlrlllrl pass_llllrrrrrrllrrrlrllrrllrlrlllrr

theorem pass_llllrrrrrrllrrrlrllrrllrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.r.l.l.l pass_llllrrrrrrllrrrlrllrrllrlrllll pass_llllrrrrrrllrrrlrllrrllrlrlllr

theorem pass_llllrrrrrrllrrrlrllrrllrlrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x6f83e83669b4d960da6ac78cdc870ec66e91bb43b361cf0c1e5472adc59cb08f1c78d935723ce1c768d6c41b8ed1b88ddc1e783670359cb3506ece0f8f07336b40fc70798f34e6c035b459cb1b3c38da935a6cd1720e71c6d26ce68b91ad6d0da7344e6c6e1b1b5a21b50356d62ce50
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllrlrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1d3ce639bc03cd8e7e01f43c372729dc399357480de7b81be601df30783c71e70ed0eb9a1cd370c3a769cd079b1ce0f1e1b5a003669cf1a871ae5689dc9a8a7b0f31e0f46eb60395a6e2cda58369b4b1e37139e1721c3b686ce273c2ea4799b83c71b0e66ad9a1b34e6c307951cab5ad1672c20
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.r.l.l.r pass_llllrrrrrrllrrrlrllrrllrlrllrl pass_llllrrrrrrllrrrlrllrrllrlrllrr

theorem pass_llllrrrrrrllrrrlrllrrllrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.r.l.l pass_llllrrrrrrllrrrlrllrrllrlrlll pass_llllrrrrrrllrrrlrllrrllrlrllr

theorem pass_llllrrrrrrllrrrlrllrrllrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1e364d5d23e31d5cd075cd0e69ce183d4a8e95734e6c3a8d5b344db9351613a55ccdc2ecd13b251748
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.r.l pass_llllrrrrrrllrrrlrllrrllrlrll pass_llllrrrrrrllrrrlrllrrllrlrlr

theorem pass_llllrrrrrrllrrrlrllrrllrlrrlllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.r.r.l.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x6f37837a03be60f078e3b1a7636c474ed0ed361cf0e00df1e07c70d6ece0f8f07336b40df1c1e63cd39b000f874c73781ab659a86cd4da6cb0e1e364dc5c8eb87389ccda36d10ea3572b447377037cc0dc9b62c768d7139e1c720ec6c9b3391e63c3b61ad886d683e386b68769cd0e69b87074ed39b03cd8e706e3c356b4072cd356d169b52c1ada2cda58dc7871b526b4d9a2e4380
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllrlrrllllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.r.r.l.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x1e3c3e3c1b366e46f0ee1a81ad9b91f383b1e80f1bd07379e01cab5c6d26b62e40798fb0f31d83d1bb4d803e8e79b1ce039bb8f0073e60de0eb686cf0c6e3c36a356b4479c6e0f1c6d439c6b4d9b06cd8e6c3800
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllrlrrllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.r.r.l.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.r.r.l.l.l.l.l.l pass_llllrrrrrrllrrrlrllrrllrlrrlllllll pass_llllrrrrrrllrrrlrllrrllrlrrllllllr

theorem pass_llllrrrrrrllrrrlrllrrllrlrrlllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.r.r.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x79be3c06f9c03c78771e0f1c6ad68399b34d9b06cd8e730da83e386b66c6cda06d9e351f0e9839b1cdd81ab4d9ca00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllrlrrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.r.r.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.r.r.l.l.l.l.l pass_llllrrrrrrllrrrlrllrrllrlrrllllll pass_llllrrrrrrllrrrlrllrrllrlrrlllllr

theorem pass_llllrrrrrrllrrrlrllrrllrlrrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.r.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x7dc1d8f41e8de69b8039bcf01be606ba35b44d6c5a3b4e6c1b3c3878f0eb435a6cd1039f306f41e8d6c4f163ccdc1e38ecd078e3b34359cd841e70d766835d1ae6c23a79b1cd81e6c73780df0786af1b26cb40356cd366d0ba93a940
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllrlrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.r.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.r.r.l.l.l.l pass_llllrrrrrrllrrrlrllrrllrlrrlllll pass_llllrrrrrrllrrrlrllrrllrlrrllllr

theorem pass_llllrrrrrrllrrrlrllrrllrlrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1cfc780dbcc0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllrlrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.r.r.l.l.l pass_llllrrrrrrllrrrlrllrrllrlrrllll pass_llllrrrrrrllrrrlrllrrllrlrrlllr

theorem pass_llllrrrrrrllrrrlrllrrllrlrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1be61d3e8de0e6ecf001ce79f8e06f400
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.r.r.l.l pass_llllrrrrrrllrrrlrllrrllrlrrlll pass_llllrrrrrrllrrrlrllrrllrlrrllr

theorem pass_llllrrrrrrllrrrlrllrrllrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1d8fe383cc6b761dc39987cc3cc76c00f474fa379a6e039be3c000
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.r.r.l pass_llllrrrrrrllrrrlrllrrllrlrrll pass_llllrrrrrrllrrrlrllrrllrlrrlr

theorem pass_llllrrrrrrllrrrlrllrrllrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1f1c3bae683ad86cf0e0f71f01f1e0f19b34d9b9003eb83e1ce23f1e07c70d6ae6c01f30e9d736039bcf0de8039e19d9a274a733669b3720e6c7a37a07950e6c73707546af46e278b080
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.r.r pass_llllrrrrrrllrrrlrllrrllrlrrl pass_llllrrrrrrllrrrlrllrrllrlrrr

theorem pass_llllrrrrrrllrrrlrllrrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.r pass_llllrrrrrrllrrrlrllrrllrlrl pass_llllrrrrrrllrrrlrllrrllrlrr

theorem pass_llllrrrrrrllrrrlrllrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.l pass_llllrrrrrrllrrrlrllrrllrll pass_llllrrrrrrllrrrlrllrrllrlr

theorem pass_llllrrrrrrllrrrlrllrrllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1b93658ed1ae273c336438d5ad13956ada2d36961723b38738e1b36b4369cd11f1c35ab683cd39b073639c3606b4da967286d2ce5369cd86726b5a2c3873639b0e36a4d69b3517239c7c1ab5a1ad366c31ccd8d9e36436a356ad10da8d672cd10
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x7ee07e60399d8dc4e671c8f386b876d0d9cc40d798d6d0eb9a1cd39c383769cd81e6c738371e1ad6807b4d83b8f078e36b40fc781f1c35b34e6c035b45a6cb1ce370e36a4d69b345c80f8e1e9d6d079a738371e1b41f38dc0ee3c1e38d69b3401f9c6e07c783c66cd366c07e383cc6b678d91f0e9803e61d3cd8e6c07379f078078f0d5ad0d69b3618d9b1cf186d46b5a2399b36366e41cd8e6c36a1e3639bb03569ab39436729ce4d961c00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.r.l pass_llllrrrrrrllrrrlrllrrllrrll pass_llllrrrrrrllrrrlrllrrllrrlr

theorem pass_llllrrrrrrllrrrlrllrrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x7fa1e03f303e3c6c8f70798f01e8f837ae039669ab9369606f83f8e035669ec369cc4d785d483d87389b8ba91e78399b50d6ad9a1cd39b0e079507e61d3ada07379b1b803f8f01f981d8d6c4e66e19c8ed39a1b3c3878f0da8d66cd103ec1e1e69cd83c786d43c786ad9a86cd366c383b8f078e35a6cd073366c6ce720e78d47c3b186d6807c63ad39b03cd8e6c1cd8dc35ad03a79b1cd81e6c73d80fa1e1b394e726ac0356b459b2c6cd8d9b438da935a6ce517200
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.r pass_llllrrrrrrllrrrlrllrrllrrl pass_llllrrrrrrllrrrlrllrrllrrr

theorem pass_llllrrrrrrllrrrlrllrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.r pass_llllrrrrrrllrrrlrllrrllrl pass_llllrrrrrrllrrrlrllrrllrr

theorem pass_llllrrrrrrllrrrlrllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l pass_llllrrrrrrllrrrlrllrrlll pass_llllrrrrrrllrrrlrllrrllr

theorem pass_llllrrrrrrllrrrlrllrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1ee0f3e07f1f01f87c0f1e1cf8f03e3c1b8df1c1e635f30e9da736039bb8e006ec3b1b9bb073740039f1e06f1bc0f1e1bb83cf06ce73878e680e7c781f1e0dc6cd8d9b0001fc3ec03f60dec07c3e0f1b78737806e6e1cdd80f1f073e3c0de36878e365a0f1b69a1b58d9a01d8dcdd839ba039cdd0e7381bc39b83b1cd1b3361cd8d68000
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x7f983c0f8f0738e9f46f34dc0737c7801e6f8f01cf980de878771e0f1c6ad68399b36366c1b3639b0da83e386b66c73606b9cc737039b1cf606ad3672c006ef983c0ee3c1e38e9e6c7378079bb06f40dc7878e4d963b1a9e36901bbd0f03e3c1ccdd875b0e7186f383e386cda0000
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1fa379b1cf8037e3c00ef71e03f301f983c3cf0dc1e3c3c726b1d33c6c81e38d9a6f43c6e20de1e3647cc3cc76d01adc5c9d281f1c399bb0ece1ce38379c1e635b68035be383cc6b57340f46f3639c01e8de71b80e6f8e0399b51ada2734e6c3391da7360e69b870dc786ad686b4d9a3000
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.l.l.l pass_llllrrrrrrllrrrlrllrrlrrllll pass_llllrrrrrrllrrrlrllrrlrrlllr

theorem pass_llllrrrrrrllrrrlrllrrlrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.l.l pass_llllrrrrrrllrrrlrllrrlrrlll pass_llllrrrrrrllrrrlrllrrlrrllr

theorem pass_llllrrrrrrllrrrlrllrrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1d8
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.l pass_llllrrrrrrllrrrlrllrrlrrll pass_llllrrrrrrllrrrlrllrrlrrlr

theorem pass_llllrrrrrrllrrrlrllrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1f30
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r pass_llllrrrrrrllrrrlrllrrlrrl pass_llllrrrrrrllrrrlrllrrlrrr

theorem pass_llllrrrrrrllrrrlrllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r pass_llllrrrrrrllrrrlrllrrlrl pass_llllrrrrrrllrrrlrllrrlrr

theorem pass_llllrrrrrrllrrrlrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l pass_llllrrrrrrllrrrlrllrrll pass_llllrrrrrrllrrrlrllrrlr

theorem pass_llllrrrrrrllrrrlrllrrrllllllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1e39db1cd03e1d8dac0d9b36366873639b0d9a6a1cd8e68d58d9668738d58e59a35666b03e36c1e3c366c6c878f0d9a6a3669a9b079a68e66b0d9a6b06cd35358d598d66c359b1ac0f34d1e33561ccd3661b4d98d6686accd635a35a6c1b2cd358d9a3669ac359b1b20
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrrlllllllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.l.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x7c7c0dc6e8e6c39c6d039e1ce39a399b078e639b0d69b1b340f8db078f0e66c6cd078f0d9a6a366c6c9ab03a6c6cd1cd8d61ad3636686cd358d668d99a86b36364d58d59a1b363663563659a3666c0f1ce1e3986b36358d66c1cd8d68e69b0d66c6c8734d6359a365a3669a9b0736366c3669a8d9a6a6c35669ac1b34d4d8d598d66c359b1ac0
  decide +kernel
