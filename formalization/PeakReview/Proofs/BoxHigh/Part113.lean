module

public import PeakReview.Proofs.BoxHigh.Part112

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7921 leaves, numbered 875250 through 883170 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrrrrrllrlllllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x752ad5e364d5c867952754a73ae0f1ac37473c0e9669ae3698d9a0d9c751d989cb46b9730e69e1b50d99cc1e560d9a6c736358751aad69a21e546b55b2d98e3a93585d49d4a26ad969a8b90
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrlllllllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1d378d8dc0ecc78cd96c837473733c0366c7386ad91accda68e1b533478cd99b34366c78d86ad90e5a66d3039b878734d639b1b41cd635a378734355ad341b34e6c36a356c986b71cc7383c6e1b86cd3639b1ac0dc66ad91b4d3668da0764b353596d346c6ad931b340
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrlllllllrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.l.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x74dc3c788de70798e66e680d6bc2ea4ea50e9669e38ecd0d5cd8635cd867521c39669ad8d698d9a1c796688dd1cf38e073d073357360d9a7361d50e5c71ad48f38e1e3369a6cd81ad5a39731c06b9b1cf039b86e1b34e6b1b40dc66cb66873363c6c3a83cc6b71cd1cdc06e6c7839c71b2d9a035b4d172729ce363c6c356b235a69b34d8750d6a67207635b0d9b0dd8735835a69b33635835c99b26b46cd8d5c98d9a1b5a680
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrlllllllrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.l.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x771e0f1c6eb83b8738ea0de61d35cd39c00e5bb0e9ac3c6ec06e8e6d60e6e8399d1b9a26cb47970dc66b64359b4c03a6f1be306e07718f19d372d83b1b30dd1cec00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrlllllllrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.l.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.l.r.r.l.r.l pass_llllrrrrrrllrlrrrrrllrlllllllrrlrll pass_llllrrrrrrllrlrrrrrllrlllllllrrlrlr

theorem pass_llllrrrrrrllrlrrrrrllrlllllllrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1cdf1839c3cdc3706f43c3726a74f60f1ae206e339a6b1b8e683787346e8e706b65a6a07c635be30e9ad720f1bb00de370dc1cf0f0e6cc6b473639a00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrlllllllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.l.r.r.l.r pass_llllrrrrrrllrlrrrrrllrlllllllrrlrl pass_llllrrrrrrllrlrrrrrllrlllllllrrlrr

theorem pass_llllrrrrrrllrlrrrrrllrlllllllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.l.r.r.l pass_llllrrrrrrllrlrrrrrllrlllllllrrll pass_llllrrrrrrllrlrrrrrllrlllllllrrlr

theorem pass_llllrrrrrrllrlrrrrrllrlllllllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1bce0f31cce83d1d3cd8dc037172729ccd5cd839a7361d439a7361d46da6a20e6746ae689ae68ba46e6c6f039c6e1abc6a6e40dc786ae66e41b34de1e3643ca81bb345a6a0d761ae709adc2ea4771e0dc71acd9b0396ae46cd39b0ea06db345c9a8752b366c6e39a1d51ad5a6a26ad92e90e0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrlllllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.l.r.r pass_llllrrrrrrllrlrrrrrllrlllllllrrl pass_llllrrrrrrllrlrrrrrllrlllllllrrr

theorem pass_llllrrrrrrllrlrrrrrllrlllllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.l.r pass_llllrrrrrrllrlrrrrrllrlllllllrl pass_llllrrrrrrllrlrrrrrllrlllllllrr

theorem pass_llllrrrrrrllrlrrrrrllrlllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.l pass_llllrrrrrrllrlrrrrrllrllllllll pass_llllrrrrrrllrlrrrrrllrlllllllr

theorem pass_llllrrrrrrllrlrrrrrllrllllllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1d4ab95733a357344d7317217952754a79b1b839c786b5a0dc71ab6686cd366c383e38733669cd81b36731cd839b1cdc1ad366a03a959b34d9b0e364d5acd1720d5ad19c9d4b1b3639b0da36a4d69b35871b21d43669e361c7589d9a2c737837a0d9ca76364d9c720e69b2c74d4f1c86d683c6a6ae91bb60ecf0738e06db1672872b35c669b4b0c1ea546ad5ad19a752c21d51ad5ad17275289ad5cace71d61ab9a26b9b0ba90e3ca93d4a9617527528b90
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllllrlrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1ea562cd3659cb1ad8d93671c721d46b5a26adac59cb0ba47670e71c399b61b623cc6b6c1ada738366e1b039669b4b365839669b62d36586c369cd86c6c9acd68e391b8f0d66b4359ad1c366c6cda1b51b5886ad6686b4e59a381b966a1aada59cb0c752adac59ca6b4d9cb0d8d9359ad1c721d46b5a26b6b16728b90cea90
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllllrlrlllrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1ab966b0ce4ea5356b4669b52c6cd8d9b0da36a4d69acd871c86b5a1ab5a31cb358d5a99a6cb0e8da90
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllllrlrlllrlllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.l.r.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1f18e66ce9a8f1b80de370dc1cdc3c39a6b1b36039dc61d35b34d03674d46e39c1ad359ac1ad359ac361b34d6366c356b4359ad1c1ce3c366c6cd0d9b1b346ad43669c9ab1ab360371cc7361ab4d9ac1acd366c361cd36366c359ac35a6cc7078cd9b1b34366c7346b3439a69ab1acd81b2ce58d66a71c9b2c0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllllrlrlllrlllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.l.r.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x73771e039ba0d73639c1cd8dc356b41bc3c366b1ccd8366c6cd86d41dc783c71b36366c0d6ce68f1b06ce639c35a6cd803b8f06e3c359b341e38d9b1b39a0d9b1cd86d60798e66cd8e6c0d73639c1cd8f0d9a6cd806b35a38e4dac58d9b1cd86d61b589ad366c363640
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllllrlrlllrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.l.r.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.l.r.l.l.l.r.l pass_llllrrrrrrllrlrrrrrllrllllllrlrlllrlllrll pass_llllrrrrrrllrlrrrrrllrllllllrlrlllrlllrlr

theorem pass_llllrrrrrrllrlrrrrrllrllllllrlrlllrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.l.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1bb8f03e387335a7360379874d73639c0371b86d46d626b4d9b0e3647335a7360d69cd86c39b1cd86ad686b35a380f1c6d61b689ad39b0d8d91ada7360e69ce1b0e6c6e1acd686b4d9a381ad3659cb0399b3639b073639b0d66b41cde0e7a0d9ca78e4d960d9cb1e34d686d6079bc1b8371e1b358e66d0371c74d3b1b23761d3581b8ec6c8dd1cd835a6cb35806ad68b93a94d9cb1e34d61b51b589ad3659ac38d906b35a38e4dac58d9b1b39a1b586d689acd3566b0d8d90d6b40
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllllrlrlllrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.l.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.l.r.l.l.l.r pass_llllrrrrrrllrlrrrrrllrllllllrlrlllrlllrl pass_llllrrrrrrllrlrrrrrllrllllllrlrlllrlllrr

theorem pass_llllrrrrrrllrlrrrrrllrllllllrlrlllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.l.r.l.l.l pass_llllrrrrrrllrlrrrrrllrllllllrlrlllrllll pass_llllrrrrrrllrlrrrrrllrllllllrlrlllrlllr

theorem pass_llllrrrrrrllrlrrrrrllrllllllrlrlllrllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.l.r.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1ae6ec1cf039ba1b876364d9c723a6b1cd03719d35a39b0dc7341ce8e6c3c6c3566b1b34d80f31adc73473606e6c7839c71b3636680dc726b33476366359a1b5686b4d668e1acd3669b0e3ac4738e68f1b0d66c6b360d66c6cd86d4366c6cd1ab51b2d380ec6c9ae391ce39b06b4d6686b4d66a386ad358d9a6c35ad0d6b461e3639c359b1b360d66c6cd86b50d9b1b31ab46acd81cb34da969b2c0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllllrlrlllrllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.l.r.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1be383cc6cf1b1cdd803d1cf3c380f1c6cd8d9cd06cd8d9cc36b41b8ec6a3c6f03569ab3960e59a6cd961b06cf1cc737039b1cdd06b34d9ac0e6e87878e4d668e9ac7341e364d668e71cd0d69acd00e66cd8e6c1cd8e6c35ad07370e7a0d9a6cd960d9a9cd3561b41e6c6e0de1b86cd4d9b03719d3539a371cd06ce68dc6c35a6b3406d68b4d963669b3561b1b49ad359a38e40
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllllrlrlllrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.l.r.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.l.r.l.l.r.l.l pass_llllrrrrrrllrlrrrrrllrllllllrlrlllrllrlll pass_llllrrrrrrllrlrrrrrllrllllllrlrlllrllrllr

theorem pass_llllrrrrrrllrlrrrrrllrllllllrlrlllrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.l.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1e6366b9b035ae6c1cd8dc3a839e71b81dc783c71b363678d00dcd169a9cd8dc356b435a6cd1c366a6ce687475a20e69cd8746d26b668b91b8f0d69b3435a6cd1c366c6ce61ad686b5a307966a0e71b8751ab6689ab668ba478e366e46ec3a780de1e351cdd81cab566cb03c6c73741cabc6c9cb41b9394ec73386b3643aa06f2cd169a874ab59a9b4d961d1b49b966a2e430
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllllrlrlllrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.l.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.l.r.l.l.r.l pass_llllrrrrrrllrlrrrrrllrllllllrlrlllrllrll pass_llllrrrrrrllrlrrrrrllrllllllrlrlllrllrlr

theorem pass_llllrrrrrrllrlrrrrrllrllllllrlrlllrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x77878371e1d3cd8dc0f38dc1b8f0d69b36037c707c70e66cd8e6c00f1c6ee3c0f8e1e38d9a6e3980de61d35cdd839e006f383cc6bc6c737600f46ef0f00f1c6cd3678d06cd8e730eb41b368e6f03acd0d5739396186cf1b87376039b873d06cd639a6cb039bc86e1d8d9366723a6b86d8d981d8d935c6c8e7874d60d672cd6003cc7337474f370dc0737c601ae6f8c1b839ba1e1de1e0dc674d39a371cd80d6e8e6c39b06e39c39c3669ac6cd80e9bc6c6e07718f19b3639800
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllrllllllrlrlllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.l.r.l.l.r pass_llllrrrrrrllrlrrrrrllrllllllrlrlllrllrl pass_llllrrrrrrllrlrrrrrllrllllllrlrlllrllrr

theorem pass_llllrrrrrrllrlrrrrrllrllllllrlrlllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.l.l.l.l.r.l.r.l.l.l.r.l.l pass_llllrrrrrrllrlrrrrrllrllllllrlrlllrlll pass_llllrrrrrrllrlrrrrrllrllllllrlrlllrllr
