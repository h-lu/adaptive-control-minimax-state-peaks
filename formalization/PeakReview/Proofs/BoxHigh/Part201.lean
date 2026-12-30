module

public import PeakReview.Proofs.BoxHigh.Part200

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7621 leaves, numbered 1556838 through 1564458 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrrlrllrlrllrllrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.l.r.l.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1bd0f0dc9ca76358d9a0ec7a1e3591bcce0ec6b075a5a6a0dc6d1b8da1d646b4d3669a23c73781d8db0d9b0ed1bc36a1b336073cf03b1b8c3c6e6c73606d7239b1c0d7266cc6b472d9336a635a06e368f1b1b343596b236669ac6d334d61b036b4d35a68ba9350d785d49ca73356c8d9a73463699a17b2549d529bc365b239a6cd86c35a99b0f1e1b2d91b363668d586ad4ce60d56b4d0d96b266c9ad1b2d336635a1d43596b266d484d5a969a9ab5334d617548
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlrllrllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.l.r.l.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.l.r.l.l.r.r.l.l pass_llllrrrrrrllrrrlrllrlrllrllrrlll pass_llllrrrrrrllrrrlrllrlrllrllrrllr

theorem pass_llllrrrrrrllrrrlrllrlrllrllrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x6ec3b873c6c78da0379e07c78366cd8d9a03c78738da39b1ad06ec39b0dc73435a69ad341b36366c363596b261f0f0e69b1b34366c6cd86cd350d9b1b346ac6cb3037370f1ce07c3783a6c6b34734d606dc39b0e69ac6cd839c6b4734d86b2d9073c6c6cd839b1cd86cd8d90e6c7346cd351b34d4d81b358d68d9a6c365b235a69b346356a668d669a9ac6acc6b340
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlrllrllrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x78f0e7e1f01f86dd03c7873b0ec6cc3c746cd8073bc39b80f370e6c1e3c39b1ad1cd3600f876373760e6e01bb0ee1b9cc73601cf0df1c1e6366b073b0e9b303c73b078f1b41b3658e69a68d669ac3669ac6cd03e1d8da1ba3a6c1b34d98d668d669ac1d8d9a359b0d9b1ad0d9a6b1acd03c78738d9b0e6c6b06e8e6c371cd0d669ac6b3606e39a366c359b1b30d69b1b346cb00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlrllrllrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.l.r.l.l.r.r.l.r.l pass_llllrrrrrrllrrrlrllrlrllrllrrlrll pass_llllrrrrrrllrrrlrllrlrllrllrrlrlr

theorem pass_llllrrrrrrllrrrlrllrlrllrllrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.l.r.l.l.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1cdde03e1cde39b00db8e6c1e370d96d21ce3365b261cf1b1b8da0e6c78e706d34d69a0e6c7361b1b2d9303bc1b3c731bc39a0739a6cd0e6c78d86cb5906de1cdc0f1e1cec39b0ec6d8733603c7c1ccd8e69ac1b8da39c7343596b206e3639c6c356a35a5ad346399a39cc6b4736635a1ab51ad34d69a31b3340
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlrllrllrrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.l.r.l.l.r.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x7379e03c73f0dbb0037e30e9d720f1bac0737c60e6f03ab9a1cd39c31ccf0cec91e6c6e0f1e1b4d3668371b51b2e4c078de0e6cc6b4736635a0e9d6873661e36b90d9b306ab99a6c06cde1e37339a06f3c0f3c1ce69b2039bcf01ce7c701b9b1cd83c78734d8d9b03c6e1ab51b34d9a30dcd8e686e39b0d9a6a1cd8e68d58d969a039bb078e7681b63698d9a366d472d31b341de0d9cb64399ad30f8c738d587338d660d99a6b1ab334d600
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlrllrllrrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.l.r.l.l.r.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1b8de61e378dc39b806f8f03cf06e3e1cd86ec39cc00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlrllrllrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.l.r.l.l.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.l.r.l.l.r.r.l.r.r.r pass_llllrrrrrrllrrrlrllrlrllrllrrlrrrl pass_llllrrrrrrllrrrlrllrlrllrllrrlrrrr

theorem pass_llllrrrrrrllrrrlrllrlrllrllrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.l.r.l.l.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.l.r.l.l.r.r.l.r.r pass_llllrrrrrrllrrrlrllrlrllrllrrlrrl pass_llllrrrrrrllrrrlrllrlrllrllrrlrrr

theorem pass_llllrrrrrrllrrrlrllrlrllrllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.l.r.l.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.l.r.l.l.r.r.l.r pass_llllrrrrrrllrrrlrllrlrllrllrrlrl pass_llllrrrrrrllrrrlrllrlrllrllrrlrr

theorem pass_llllrrrrrrllrrrlrllrlrllrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.l.r.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.l.r.l.l.r.r.l pass_llllrrrrrrllrrrlrllrlrllrllrrll pass_llllrrrrrrllrrrlrllrlrllrllrrlr

theorem pass_llllrrrrrrllrrrlrllrlrllrllrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.l.r.l.l.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1de0e734d9a0e6c72e4c3e39b078f0d9a6d341cf0d8d96c98356a669ac6ad4cd8d60e6c78d86ad91b4d369a31b3346e368d9b0d96c8d69a6cd18d99a1ad2d690
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlrllrllrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.l.r.l.l.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x7379e03c73f0de00dcdc3c7381f0e7c0e731ad1cd98d681e370d96c8d9b1cd3586c1b3761cd86e8e6c0e6e873706cd98d68d9b1ac0e6c78e61acb5a4736358e69ac356a03e3c1b37878dc1bcc3b1b3406cf1cd1b8e6839b878e706cd358d99b1ac07c7c0dc6ec3a6b0e71cd039e1ce39a399ac1e39b0dc6d0d9a6b1acd01ced0e6c3c6d61b3660d69a6cd343666b531ad1cd336635a1ab590d65ac99b530ec6d1b3361cd636686cd34d6686b36358d66c365a86b4b64cd5a980
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlrllrllrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.l.r.l.l.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.l.r.l.l.r.r.r.l.l pass_llllrrrrrrllrrrlrllrlrllrllrrrlll pass_llllrrrrrrllrrrlrllrlrllrllrrrllr

theorem pass_llllrrrrrrllrrrlrllrlrllrllrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.l.r.l.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1e37c0f3637078cd5ccd81ad5b23669cd187c783786e3639c6d03786cb64734d9b0e03a79b1cf01e71e0f1c6d34e6681e37370f1b80dce39b078de0e69b1cd35806cda371cc3aa355ad351356c94f1cc6ec39b06b4b5a687398d6399b31ad0ea1b2d64cd903761ce61cdae683c6cc1b4cd3535a669ac1b8d5a8e5c98d9a3c786ad46cd3668c6ccd0eb20
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlrllrllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.l.r.l.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.l.r.l.l.r.r.r.l pass_llllrrrrrrllrrrlrllrlrllrllrrrll pass_llllrrrrrrllrrrlrllrlrllrllrrrlr

theorem pass_llllrrrrrrllrrrlrllrlrllrllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.l.r.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1bcf03cf06e3e1cdb906ef03bc1ce5b200e7e1be01de1cddc03c7873f0e6e03e39b078f0d96c83b1b9b1cd81b9b1cd83c6d86cb6400
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlrllrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.l.r.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.l.r.l.l.r.r.r pass_llllrrrrrrllrrrlrllrlrllrllrrrl pass_llllrrrrrrllrrrlrllrlrllrllrrrr

theorem pass_llllrrrrrrllrrrlrllrlrllrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.l.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.l.r.l.l.r.r pass_llllrrrrrrllrrrlrllrlrllrllrrl pass_llllrrrrrrllrrrlrllrlrllrllrrr

theorem pass_llllrrrrrrllrrrlrllrlrllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.l.r.l.l.r pass_llllrrrrrrllrrrlrllrlrllrllrl pass_llllrrrrrrllrrrlrllrlrllrllrr

theorem pass_llllrrrrrrllrrrlrllrlrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.l.r.l.l pass_llllrrrrrrllrrrlrllrlrllrlll pass_llllrrrrrrllrrrlrllrlrllrllr

theorem pass_llllrrrrrrllrrrlrllrlrllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x7c78366ee0f3c1b3c78dac1bb0ec6d00df1e07c78371ba39b0dc6c00d9be3c0f8f81cf0dd873586e3680e7c781f1a3c66ccc078ec6e6e1cd80f61d8dcd340d9bb0ec6d0dd1cd6073760f1ce0dac6cd1acd86cd8d6078e70f1cd0e66b1ad1ad343a6b1b34734d1acd35073c371b1b23c6c726b330d9a66a6ab00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlrllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x79e0de3c6e7c1cdde003d8763737c780f1cf8f000367c39be1cdc037781de0d9e39c3761cd801ce79e03c737c36f0036f0e6ee01e37839bc73606da39c61de0e736371b039cb64734e68d8078de0e71b476398d683761ce61cdb90d9b306ccd34d699a6b01cf1cf36078ec6e69a039bb0737981f1e0e786cd8d9b03c786cb646cd3668d83b8e6878e365873356356680e6ec1ce760768d98d9a36b1b31ad0770e72e4399ad30f31b361b335835a99a6b1acd35800
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.l.r.l.r pass_llllrrrrrrllrrrlrllrlrllrlrl pass_llllrrrrrrllrrrlrllrlrllrlrr

theorem pass_llllrrrrrrllrrrlrllrlrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.l.r.l pass_llllrrrrrrllrrrlrllrlrllrll pass_llllrrrrrrllrrrlrllrlrllrlr

theorem pass_llllrrrrrrllrrrlrllrlrllrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x7e0dbe380f8f073c371b1cd8d81b8d5396c9879b1cd83e1e1cd8d4d90e699b2d483b1b9b878e701b9b1e360de1cdc1cd2e69079e0e78e68e68366cd351cd8d36581f0e6c3761cd0d696b48d9b4c6b46ccd63586ad4355aa5a371cd1b346b2c6cd34d4c6b40
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlrllrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1e73e3f0078e76e8737003ec1f607e1f0371be3c0f8f073c399b1b340e7c6d076c723c71ab00f1e1cf360e9b30f1e69a1b36607b0f1b9720dd87639a0e786ad46cd3668c6ccd1ccd8d598d6680fd836e81e3c39d61d8d98763636681e3c3b1b46cd873635837474d61b8da1acd8d635900
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlrllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.l.r.r.l.l pass_llllrrrrrrllrrrlrllrlrllrrlll pass_llllrrrrrrllrrrlrllrlrllrrllr

theorem pass_llllrrrrrrllrrrlrllrlrllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1f87377803c7c1e373767039bcf0036f0e6e078de0ec6c6b47636636680f3c1b3e1e373639b01bcf03cf0739b1b360073c7386ee0ec73039bb078e7681d68e718d99a39ad4734e68c6ccd003c7c1cee39b03b91ce383bc1cf1b1b8da073972399cd181bbc0ef0739a6cd039f873701f1b83c786cd39a680f1f06d2da686e3639c6d0d5a86cb64ce61cdc3c6e0da69ad3439cc6b4736635a1ab50d96c99a80
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.l.r.r.l pass_llllrrrrrrllrrrlrllrlrllrrll pass_llllrrrrrrllrrrlrllrlrllrrlr

theorem pass_llllrrrrrrllrrrlrllrlrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1f9e03fc3e00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.l.r.r pass_llllrrrrrrllrrrlrllrlrllrrl pass_llllrrrrrrllrrrlrllrlrllrrr

theorem pass_llllrrrrrrllrrrlrllrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.l.r pass_llllrrrrrrllrrrlrllrlrllrl pass_llllrrrrrrllrrrlrllrlrllrr

theorem pass_llllrrrrrrllrrrlrllrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.r.l.l pass_llllrrrrrrllrrrlrllrlrlll pass_llllrrrrrrllrrrlrllrlrllr
