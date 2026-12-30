module

public import PeakReview.Proofs.BoxHigh.Part046

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7910 leaves, numbered 363856 through 371765 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrlrrlrrrrlrllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.r.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x7636936719c8db361cf0c73c36a36b4435ad0d672cd136a59ca6d366c33935ad161c6d48db8e6c1e3c36a1e3c35a6cd43669b361c1ce6c7370371cdc1ad366b03787361cd358d9b07336369b0d6a06cb35359acd169b52c1ab5a2d3658d9a734d61c6d49ab52d0d86cd8d9b0da8d5ab44d669b31c6c8d9b1b346ac6ccd4c6acd350d5ab435a6cb3510
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrlrlllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.r.l.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1b3c73cf01b8e6f1e00e6f07376079e0d9b4d9a0d9cd8d9b41cd8e6c36a0de3c1cf0d9b1b3681cf0d9cd1b360e731b361ab4d9a00e6ec1cddc079e0d9ce6371cd0371b8e6366c1cd8e6c366c6cd0378f073c366c6cd078f0d9a6a39b1b26ac078dbc39b036e39b078f0e66c6cd03b1ce6c73606ce6c730dc7346cb039b1cd86b4d6686cd366c38734d8d9a368d5a91cd8d9b0d9a6a3669a9b0d59a6b00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrlrlllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.r.l.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x739bce07376037a1cdc1d70e71399c6d23cc6cda1cd6d0d9cd180de1cdc1e635ada0dcd39b0738dc360ec739a73606ce6c7360dc73706ad68073b3c0f8f07335ad039bc781bc7839e1b34d9b00da731726d4b1b8e6c368dac4d69b3519c80
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrlrlllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.r.l.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.r.l.l.l.l.l.r pass_llllrrrrrrllrlrlrrlrrrrlrlllllrl pass_llllrrrrrrllrlrlrrlrrrrlrlllllrr

theorem pass_llllrrrrrrllrlrlrrlrrrrlrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.r.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.r.l.l.l.l.l pass_llllrrrrrrllrlrlrrlrrrrlrllllll pass_llllrrrrrrllrlrlrrlrrrrlrlllllr

theorem pass_llllrrrrrrllrlrlrrlrrrrlrllllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.r.l.l.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x6ec3b1b9b87360377079c3673639a0371b39a371cd07363c7383569acd078e70dc6c35a6b1acd0e69ac6cd86d41e3c399b1b360dc6c6cd86b34d4366c6cd1b2c6cb4d037370e6e078de0d9ac734d6078dc39a6b1b360dc6d1ccd86ad3641b39b1cd839b1cd86cd8d9839b1cd1b34d46cd353606cd4da6b0e364d5a968d66c6c9ac6ac9b3340
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrlrllllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.r.l.l.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1e3c39f1e07c78371b36366d01cde3780de3781e3c371cd1ccd8037876373639b01bb83b86ce6e1cd806e35a6cd0e69cd870e6c73986d46ad688f1e1b36399cd06ce6371cd0d6b41b8e68dc6c3569b34359a9acd8700
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrlrllllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.r.l.l.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.r.l.l.l.l.r.l.l pass_llllrrrrrrllrlrlrrlrrrrlrllllrlll pass_llllrrrrrrllrlrlrrlrrrrlrllllrllr

theorem pass_llllrrrrrrllrlrlrrlrrrrlrllllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.r.l.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x73c375c1e70e66c1bce0f3c1b3673403d873ad81b8e6d9b80738ce4da58d9b46b689b4e6c33903c73e3c06e39bc6f006b56d0da7318e71cd86c6d48d9cd366c1cd8e6c36a1cd8e6e0d69acd0d69b3586076783c71b0e71ab5a1ad39a30de37078f0d66cd078f0d9a73360d9b1b39a1b50395a6b5a2ce580
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrlrllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.r.l.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.r.l.l.l.l.r.l pass_llllrrrrrrllrlrlrrlrrrrlrllllrll pass_llllrrrrrrllrlrlrrlrrrrlrllllrlr

theorem pass_llllrrrrrrllrlrlrrlrrrrlrllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.r.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1bb0ec6ce6ec1cddc00e79e079e0d9e39f1e0371cde37000
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrlrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.r.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.r.l.l.l.l.r pass_llllrrrrrrllrlrlrrlrrrrlrllllrl pass_llllrrrrrrllrlrlrrlrrrrlrllllrr

theorem pass_llllrrrrrrllrlrlrrlrrrrlrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.r.l.l.l.l pass_llllrrrrrrllrlrlrrlrrrrlrlllll pass_llllrrrrrrllrlrlrrlrrrrlrllllr

theorem pass_llllrrrrrrllrlrlrrlrrrrlrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x6f30ec73d1bb073770039e781e783678e79e0371cde3c003c787393563a6739074ce7237876364356b41bb0ec6b0de61d36d0395a6e2ce583659ca6ce4dc587078f0e7876364736e0dcdc1cf0e03761d8dc1bb0ec735b406cb3539c5c9b52c0de1e36ce681bb0ec739b1cd806ce364d6d168e786b5a1b36689cd366c38da906da35c4e7871b239b4e6c1b39b0e1b8e6c35ad0d5b344356ad00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrlrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1e3e0e6e7b06e06dc783c7874e3b1b23761e70e6601e36f0e6e036f0e6e078f0e79c1f1e0dc6d41cde370378de078f0d69b36000
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrlrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.r.l.l.l.r pass_llllrrrrrrllrlrlrrlrrrrlrlllrl pass_llllrrrrrrllrlrlrrlrrrrlrlllrr

theorem pass_llllrrrrrrllrlrlrrlrrrrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.r.l.l.l pass_llllrrrrrrllrlrlrrlrrrrlrllll pass_llllrrrrrrllrlrlrrlrrrrlrlllr

theorem pass_llllrrrrrrllrlrlrrlrrrrlrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1e38f1a9b46e3b1b20d9e3646ec3a706b396683d874f07375c06cb35359c9b4b06ad3658ec6c9ce3390da835bb0f31ae0f46ed807a3760e6f303659cb1e364dc5a073e60de0ed1ae2738e391d9c399c366d86b6883b87331ada36c474ed0ed361b3c381ad3659a80d6b459cb1cb34d969b4b0e364d5ab45a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrlrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1ef43c0f8e1ccde1dc3646ec3a7600f9876378dd9b039be3800e6f06f41b394e726cb06d3658ec6a7390da876353c6d2376875c39c60d672cd0e569b8b3961878e3b1a9e391d3c3b61b88378763711bb83cc6b81ad3659a8379c1e635b41e8dda6e01ae2cd9639c71b49b39a2d07338e4d6c58eda1ad89b3c38da90da80
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrlrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.r.l.l.r.l pass_llllrrrrrrllrlrlrrlrrrrlrllrll pass_llllrrrrrrllrlrlrrlrrrrlrllrlr

theorem pass_llllrrrrrrllrlrlrrlrrrrlrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x78e3e3c1ccd9a6cd81ad9b478e9839b1cdc1ab59a074f398e6c0f37839ec06f43c3672c78d9356803a79b1cd81e6c6f40de1e1b3539a6c07cf0f03e38733678e46f0ec6a01b3639cc36a35ad135a6ce5867239b1cf81ad366a1b34da6ac3878d363a678d90da8d5ab440
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.r.l.l.r pass_llllrrrrrrllrlrlrrlrrrrlrllrl pass_llllrrrrrrllrlrlrrlrrrrlrllrr

theorem pass_llllrrrrrrllrlrlrrlrrrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.r.l.l pass_llllrrrrrrllrlrlrrlrrrrlrlll pass_llllrrrrrrllrlrlrrlrrrrlrllr

theorem pass_llllrrrrrrllrlrlrrlrrrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x7b0f1be61d3cdd839f30078e771e003d876378e6f1e03d87636f0e6e000
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.r.l pass_llllrrrrrrllrlrlrrlrrrrlrll pass_llllrrrrrrllrlrlrrlrrrrlrlr

theorem pass_llllrrrrrrllrlrlrrlrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x7fcc1f01f1f0371d3e3639bb00f377037a06f43c3c6c9ccb91d8d63b46d880e79f30781f1e0e71d3b43b361cf0e0dd9e07c70e66b5a0007f0fc03f0fc078f839bc781bc7c0f1e1bcc3b1ce69cd80de781e78367398dc7340078dbc39b80db70e6f01e3c39f1e07c7839e1b8e68dc6c078dbc39b036e39b078f0d9b1b30000
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.r pass_llllrrrrrrllrlrlrrlrrrrlrl pass_llllrrrrrrllrlrlrrlrrrrlrr

theorem pass_llllrrrrrrllrlrlrrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l pass_llllrrrrrrllrlrlrrlrrrrll pass_llllrrrrrrllrlrlrrlrrrrlr

theorem pass_llllrrrrrrllrlrlrrlrrrrrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x738e364d5b45c8d6ada1b4e631ce370da36a435ad0d672cd136a59cb1ad3668e3935ad161b1b523cd8dc1b8f0da878e35a6cd0d69cd8707c70e66b4d9b035b3639b073639b0d6b406cb35359b345c9b52c1b5a2cd9639a7361c6c9ab5a2d0da1b3639b0dac356b44d9a9b4d961c6d239b86f41b34d9b2c1b35399b0d87634f1c8de1d8dc4356ad0d69cb3518359cb343569b52ce51c0d69cb34395a6d62ce5870
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x1cf60dc366cb1e364d5c83c726ac74cf1b21b583a7876c35c46eb83ce1ccd81ab4da59cb06cb35371726d2c383c71d38ed1b88dd879c399c06ec3b87330f9874ed039669b8b4d9607cc3a767340e6ee3c039c71c9ada2c6b6c35b44e69b871b4835b46d89b3638e4769b0d9e1c3c71b586ada21ab5680da59ca6b4d966a33936b160d5ab45a6d2c6cb39635c726b62c3636a4d69b2cd46721b50
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.l.l.l.l pass_llllrrrrrrllrlrlrrlrrrrrlllll pass_llllrrrrrrllrlrlrrlrrrrrllllr

theorem pass_llllrrrrrrllrlrlrrlrrrrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x6cd8d9b0d8da935a6b3467239cc73706b359a1ab4d9cb0e1b4d963b1b26b8e436a35ad10d5ad0d69cb3518dac59cb1cb34db1672c38d9356ad16871b588
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.l.l.l pass_llllrrrrrrllrlrlrrlrrrrrllll pass_llllrrrrrrllrlrlrrlrrrrrlllr

theorem pass_llllrrrrrrllrlrlrrlrrrrrllrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1d3b4e703ce3706e3c356b40ddc781f1c399b34e6c0369cd19c9b58b1ce370da8d6b44d9a6cd871b20e66e1b1b49acd9a3391e38d5ad0d69cd18e6c7361b51b5886ad683c71b34d9b06cd8e6c361ce639b0d66ad0d69b351c1ae731cd839b1cf06b4d9a0e7b06e1b3963c6c9ab41cd358e678e436a072cd4d5ab45a6d2c1b52ce58d69b361c726b5a2c360
  decide +kernel
