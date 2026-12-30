module

public import PeakReview.Proofs.BoxHigh.Part085

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7897 leaves, numbered 666233 through 674129 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrlrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x74dcd8f03b1ccd720f473ccc0e69b8751ab668c6ccd1ad99cd0d9b1ce1ab64359c6d3039c786cd399b0734d6371b43acc1b2e68e36a61af1b1ce0e6e1b86cd3639b1b03719ab646cb9a3681d4ad3596d3471ab649b340
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrlrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1f9838ee3878e356cda073359cd839a73707581d35cde0e780f3c386e339a6d1b8e6803cc6be1cd1cdf006bc6c737039b873c1ad3c6cc6cd01cf3743c0f8c78ce758735878de006cd3c6c3aa356e4e5135b9351748e6ec1b878dc4d9723a6b5ce076359c076399d0d746e623a6e6c781e6399ab90395734dc3a8db4d136a5c81d3639b0dd1ce0d59b34d60d969a9ae366366875600
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrlrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.r.r.r.l.l pass_llllrrrrrrllrlrrlrrlrlrlrrlrrrlll pass_llllrrrrrrllrlrrlrrlrlrlrrlrrrllr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrlrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x6f83f3c03669dcc36e18d717520f1c9cb1e7839c6d9a0e71d9a1ae6c307a9583c7272c79c399d9a0d6d1ae4e07a95a1ab5cd86752752c30
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.r.r.r.l pass_llllrrrrrrllrlrrlrrlrlrlrrlrrrll pass_llllrrrrrrllrlrrlrrlrlrlrrlrrrlr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x7f83f300fe0fa07c33c738738e474f34e6c0f339c1ce3c36c803e61d37b8e0f26b669ce03c6f8c00
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.r.r.r pass_llllrrrrrrllrlrrlrrlrlrlrrlrrrl pass_llllrrrrrrllrlrrlrrlrlrlrrlrrrr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.r.r pass_llllrrrrrrllrlrrlrrlrlrlrrlrrl pass_llllrrrrrrllrlrrlrrlrlrlrrlrrr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.r pass_llllrrrrrrllrlrrlrrlrlrlrrlrl pass_llllrrrrrrllrlrrlrrlrlrlrrlrr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l pass_llllrrrrrrllrlrrlrrlrlrlrrll pass_llllrrrrrrllrlrrlrrlrlrlrrlr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x7fdc1dc371b607f0c3cc6b9c7347a39b000fe3de1e03e800f9f1ce1f00fcc07f8703e0fb0f1b83d1ceb01e8e760df30366d1b70e1b3391b9b1ce0f1c786cb69a0d71b46ad93806f0f8366c6b1e36636683c731b3474d6d0d9cc1ad34e66c6b01fa1c3e19f18e66cd8e6c0d72d8734f0da83771874d72d8035bc39b0f1b81ec39b0e6e8366731ad1d8d66366800fe861f87c0d9cf8dd0dc0ee31e339b61cd878dc03dc1e78371cdc39b000
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r pass_llllrrrrrrllrlrrlrrlrlrlrrl pass_llllrrrrrrllrlrrlrrlrlrlrrr

theorem pass_llllrrrrrrllrlrrlrrlrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r pass_llllrrrrrrllrlrrlrrlrlrlrl pass_llllrrrrrrllrlrrlrrlrlrlrr

theorem pass_llllrrrrrrllrlrrlrrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l pass_llllrrrrrrllrlrrlrrlrlrll pass_llllrrrrrrllrlrrlrrlrlrlr

theorem pass_llllrrrrrrllrlrrlrrlrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x738dc4db46723e1f6078e4d68ee1b3686cce6078e70dc723b1b367381cd8d9c0d5ae638ea4d681cd8da39b1b343566b4d0d69a733635875035b969a8b93943959cb353678e1b646b5a68e1b4ce43a8dd4b35136b4d1684
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1f0f1ce0f9f6c01e7b1e78e00e7df007363b706de0dcd0737836b4d0d734d61c00e5c9ca6cf87c3c6d80d738e93a58369db0db1c36c6748750e69b8db0db870dce1c7548751ba59a20e71e26e2e473ee039b476c371b9a0dc6e686e6d0e03c7347cdcd03cf878e41cf878e7035cb93501aade368747549e54b03e1e391df03cf86e390371b39b1cd06cf1cd8372cd406adcd61c752752c1cb34e7c3c7381b96686b9c7272c386b71c9ac38ea43a81b74b345a6a0
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.r pass_llllrrrrrrllrlrrlrrlrlrrl pass_llllrrrrrrllrlrrlrrlrlrrr

theorem pass_llllrrrrrrllrlrrlrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r pass_llllrrrrrrllrlrrlrrlrlrl pass_llllrrrrrrllrlrrlrrlrlrr

theorem pass_llllrrrrrrllrlrrlrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l pass_llllrrrrrrllrlrrlrrlrll pass_llllrrrrrrllrlrrlrrlrlr

theorem pass_llllrrrrrrllrlrrlrrlrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1ce39a3d1b835a69b34d0d99b1ac6cd98d686ad64365a99a371cdc1cd2e6c474d8da3c731ad0d65ad21ab53343a956b48d669b34d17526a7334b699b133596b2624
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x754ab95a6cce4d6871d527529ae3698d9a3b1ac6cd0d666b4d0e669b1b4cd8d61d4356b266c87546ad56b4d17526a275928
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrrllrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.r.l.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1b9c7839c66d34d9b0396b46cb9383b1ce6c6e07368e6c6d0365b271b531ad1cd36368d96c98d6839b1b1b8d86cb591ad34d9a6c36a1b53361ce39c369a6cd0e6c6c6d8d86ad90d96c99b306ab6669a0
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrrllrlrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1cd8dc35b2366734d870da99c8d6cd39b06e3639c356c872e38da98356d4cd350ea59a6b4d39a6c36a356b26399a1d0d69a6cd347475923b8c78cd9a73606b68e59c1cf38c3a6b681b2d9336a635a399e1b51b2d931b341b8d8e6c365ac8d69a734d86d0da99cc3c66d34d9b0738d8f1b0d5ac872d336a60d69a6d3363581ccd358e731ac356c8d666b4d1c0
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrrllrlrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1e33a6e6c781e6399b2e41ba39d980ddc61d35b3639c078de6073c38e69b1b8da0e6c6d1b8e686ad69a0d9a7361b51ab64c35e363707370f0d9b1ac7363681e3365b23669cd86d403c6f06e1ae3663668e9ae1b3606e58d99b50d6730e9b97078d98399a6b1b4ce635a0373c386e33a6b71cc73c06e670dc66cb641bcc3a6e69e006cdd87361cdc0dd1bc1cdc1ae3698d9a3b1ac6cd00
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrrllrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.l pass_llllrrrrrrllrlrrlrrlrrllrlrlrll pass_llllrrrrrrllrlrrlrrlrrllrlrlrlr

theorem pass_llllrrrrrrllrlrrlrrlrrllrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1f8c3a6b7473873c03c6f8c0e787876399b4359cc39e5c1e3581d35b34e7036c6b3837c61d36d0357271d49ac7336a365c9c399b01b8e68e6e0d69a6cd360d9b1ac7398d686ad641af46f073839ba1e1b96399c6d4359cc3a6e5a1e36603719cd8d8dc6c1ce39a3c6c35a66b4d00
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrrllrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r pass_llllrrrrrrllrlrrlrrlrrllrlrlrl pass_llllrrrrrrllrlrrlrrlrrllrlrlrr

theorem pass_llllrrrrrrllrlrrlrrlrrllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.r.l.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.r.l.l.r.l.r.l pass_llllrrrrrrllrlrrlrrlrrllrlrll pass_llllrrrrrrllrlrrlrrlrrllrlrlr

theorem pass_llllrrrrrrllrlrrlrrlrrllrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.r.l.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1cd8e70ec8d5b4d8636a6723c66d34d9b0738d8f1b0d5ac872e638da9835b52e4d43a95a6b4d3669b0ea356b24e5a18
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrrllrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.r.l.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x79c35b39b9035b39cd06d8f1cd83cac0e9f474f41cde601f1b86e0e78787364d68e9b873600db345c9ca7c3c6a3c6ec0d5ae3a4e5a0e5a729d6c3678743671b48750d69a9cd8d687546d69a20d9f0f1a87951ab65d274a26b5749ac2e91cdd780de835d1b626e2e47c70f19ab66c0d6ae473398e80ebc1b3c3a8738ea36cd11e6396cda39b80dcd8dc1cd8f0d5b4d01cab669e361d46d9a89b64b903b1b386b361bac39ac1ab366726b41ae4b935399b51ab931ccd0ea81b7668b4d45c9ca0
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrrllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.r.l.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.r.l.l.r.l.r.r pass_llllrrrrrrllrlrrlrrlrrllrlrrl pass_llllrrrrrrllrlrrlrrlrrllrlrrr

theorem pass_llllrrrrrrllrlrrlrrlrrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.r.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.r.l.l.r.l.r pass_llllrrrrrrllrlrrlrrlrrllrlrl pass_llllrrrrrrllrlrrlrrlrrllrlrr

theorem pass_llllrrrrrrllrlrrlrrlrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.r.l.l.r.l pass_llllrrrrrrllrlrrlrrlrrllrll pass_llllrrrrrrllrlrrlrrlrrllrlr

theorem pass_llllrrrrrrllrlrrlrrlrrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1e8ec4db1723ce3706e3c35b36078cd5b30d9a7361d40f52cd0d56cd3787343a3cb344dac9684e566b4ce4d685d523c9adc731cdc06e69e0e71c6cb641be30e9ae69ce01b363c6c3ac8d5734d84da99c8e71c6d34d9a1cd8d8dc6c356c86cb9336981e370e7835a6a73635a0dc6cc6cd1d370e6c1b5a68369a6cd86d46cb5930e66e39a3c6c1ba39b0e6e0e669ac7398d607363c365b2369a6cd1b40ea956b335a68e356c935a06ce35a635a3b1b31b34355ac8e669a6d334d460
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x77bc07e603f307c1de0e78750e78751b6688f8e1ccd9b46e8e6c06b66c7360f1b1cf06ab9a6c00fa19d70e6750d6730e9b96c1d8d981e635b34e6c0db46b8e0f71c1d8d6b40d6cc5d26a733c35a8d96cc70d99a03e31b3a79b8781f18f19ce363c6c07a39e71c01cf473b0737603c6ec1cde06b9730e69b86d43599cc3cc6cd9721ccda600
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.r.l.l.r.r pass_llllrrrrrrllrlrrlrrlrrllrrl pass_llllrrrrrrllrlrrlrrlrrllrrr

theorem pass_llllrrrrrrllrlrrlrrlrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.r.l.l.r pass_llllrrrrrrllrlrrlrrlrrllrl pass_llllrrrrrrllrlrrlrrlrrllrr

theorem pass_llllrrrrrrllrlrrlrrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.r.l.l pass_llllrrrrrrllrlrrlrrlrrlll pass_llllrrrrrrllrlrrlrrlrrllr

theorem pass_llllrrrrrrllrlrrlrrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x735a3b706fc0db4e5073f035b93960d9e398e71c8740dd2cd0e55b3c731cb90e3cac4f2cd1684e5673539b1ad0ea36b344d6a5c85e548
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.r.l pass_llllrrrrrrllrlrrlrrlrrll pass_llllrrrrrrllrlrrlrrlrrlr
