module

public import PeakReview.Proofs.BoxHigh.Part032

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7713 leaves, numbered 256473 through 264185 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlrlrrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.l.r.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x77a1e0f1c798d73639b03cd8e6e0738dc356cd40de71b81dc783c71ccd8d9e36400f1c74f363780f38dc1e3c356cd037c781f1c399bc3c6c8f61d3ae70006f8e0f31adc731cdf003d1d3cde60de80371e1ab99a1b34dc78d90e86cd37878d43a3ab4d44733787c3711bb83cc6b603761d3c1cdd701b2cd4d9726d2c0f46eb60737c701b2e93a53ae686cdc386cf0ea35ad1076c35c4d9e1c7523b3c1ccd87335a734369cd870372cd400
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlrlrrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.l.r.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1e6c737700e6ec1bc1b9394ef0733a8733a35cd1037a1e1b9394ec6ba1ae8d6c41d8dc3c7623799b81d9e0f1c76680dae68b93940
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlrlrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.l.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.l.r.r.l.r.r.r pass_llllrrrrrrllrlrlrrlrlrrrrrlrlrrlrrrl pass_llllrrrrrrllrlrlrrlrlrrrrrlrlrrlrrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlrlrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.l.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.l.r.r.l.r.r pass_llllrrrrrrllrlrlrrlrlrrrrrlrlrrlrrl pass_llllrrrrrrllrlrlrrlrlrrrrrlrlrrlrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.l.r.r.l.r pass_llllrrrrrrllrlrlrrlrlrrrrrlrlrrlrl pass_llllrrrrrrllrlrlrrlrlrrrrrlrlrrlrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.l.r.r.l pass_llllrrrrrrllrlrlrrlrlrrrrrlrlrrll pass_llllrrrrrrllrlrlrrlrlrrrrrlrlrrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x6b8ba9394e66ae68734e6c3a1cd39b0e8ed3510e3da6a2d3513b69a8b4d458
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.l.r.r pass_llllrrrrrrllrlrlrrlrlrrrrrlrlrrl pass_llllrrrrrrllrlrlrrlrlrrrrrlrlrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.l.r pass_llllrrrrrrllrlrlrrlrlrrrrrlrlrl pass_llllrrrrrrllrlrlrrlrlrrrrrlrlrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.l pass_llllrrrrrrllrlrlrrlrlrrrrrlrll pass_llllrrrrrrllrlrlrrlrlrrrrrlrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x6ada2e4ea539b1b86d1b589ad366c38e43a8d6b44dad68b4d458f1c6b4d9a1ad366c386cd8e6c36b4356b446b66c7360e6c7361ad6839b86f41b34da6cb06ce58f1a6d0d81ab4da9672c1b2cd4d66cd19c9b52c386ce539c9b2c3636a4d69cb3519c8ec6a78d91bc3ae1ce306b395a1ad3659ca386b8b4da9639c6c6d26d39b0e390da8d6b443ad0d69cb3443ca8
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x7a952ad9a7361c6d26b668b473639c356b435a6cd46369ab1d33c721d46d688751ab96689ab9666e2cd9617279528b90
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1b3676351e8e9e03c6c7376072b4d9cb039bb81cf981ab9394ed86e2738e369076364e671c8f31ae1adb0d6c436ad03cddc0e7cc06f43c3c6c9b2d1d8d635b46d881b8f0f3873361ad5b4369cd1c1d3b4e683cd8dc1b8f0dac03a76c1e66e0e786c1bcf03e3873359cd01b4b396366e1c726b5a2d00d5cb351727529ab4da58ed1b89ce38e436a35ad139669ab68b4da5871b20
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1be383cc6be1cc7375e003d1bcde60de80371e1b34e66e41ccdc8de1dc3643aa1b368dd8763c0f2a3956b8e93b1611ccdd8770e661bce0f31ada03d874ec1cdd9c06cb39635c726b62c0f1bccdc0737c701cce8db44d7345c8ed39b073370e1b8f0d6b435a6cd1075b0d9c63c78751b5a23e3c1ccdac1ccd69cd839a7361c0d5b2ce500
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.r.r.r.l.l pass_llllrrrrrrllrlrlrrlrlrrrrrlrrrrlll pass_llllrrrrrrllrlrlrrlrlrrrrrlrrrrllr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x78e3cc79b1cd81e6c73e039c786b4d9ac06f38dc0ee3c1e38e66d1b3b1b200ddc781f1e0e66cd8d9cd01f30ec7c6c737801cd8dc36b4356b44d9a9ccd871b523c786cd366c1b36366d0d86cf1a8f1d38359cad0d69b394700
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.r.r.r.l pass_llllrrrrrrllrlrlrrlrlrrrrrlrrrrll pass_llllrrrrrrllrlrlrrlrlrrrrrlrrrrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x73e60dc3d1af09b8ba91f1e0e66ad9a0e66ae68734e6c380f387336b41adcd0e69cd861d3cd39b03cd8dc1b8f0d66cd01d4ab5a7361c7275a2c0f31af341e8d6e11bce3703b8f078e356cd8072ae69ce19d92752872e70ba93a94f1e1ab99b41b363678d0ea1b34f1cc3a8d6d39443a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.r.r.r pass_llllrrrrrrllrlrlrrlrlrrrrrlrrrrl pass_llllrrrrrrllrlrlrrlrlrrrrrlrrrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.r.r pass_llllrrrrrrllrlrlrrlrlrrrrrlrrrl pass_llllrrrrrrllrlrlrrlrlrrrrrlrrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.r pass_llllrrrrrrllrlrlrrlrlrrrrrlrrl pass_llllrrrrrrllrlrlrrlrlrrrrrlrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r pass_llllrrrrrrllrlrlrrlrlrrrrrlrl pass_llllrrrrrrllrlrlrrlrlrrrrrlrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l pass_llllrrrrrrllrlrlrrlrlrrrrrll pass_llllrrrrrrllrlrlrrlrlrrrrrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x770d9cdc39b03673639b073639b0d9b1b340f8f06e39b1b341cf0d9a6a39a726ac0f1ce1b8d86cd358d66c1cd358d66c3669a86b363668d96365a6c1b363668d99a3666a6c35669ac0de1cd8734d6366c1b8d8d9b0d66c6c86cd8d9a36668d99a9b073639a3669a8d9a6a6c35669ac1b34d935635668d99b0d9a6b1b340
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrlllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x1cdd839cf3c03cf0f078e3c9ad99a1d6359a1ba3a6c073c3761d361b8e683d1b878e706b363668d9a6c06f1bc0f1e1b8e68d9b03c786e36366c1b8d8d9b0d66c6c80f31ade473b073701ce6e1cdc0dc6e1d358d9a39a6b01dc3673639b03673639b073639b0d9b1b301cf330ec6b43d1b8399a6c6cc6b361acd8d9a0e66c6b346b361b3636686acd6359b039ac6cd1cd3586b3636686cd363668d66a0e731b361b34d8d9a1cd36366c3669a86b36366356356680
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.l.l.l pass_llllrrrrrrllrlrlrrlrlrrrrrrllllll pass_llllrrrrrrllrlrlrrlrlrrrrrrlllllr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrllllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x6d62ce58d5a71c9ab4368da93569acd871c8d669b346cd361ad36686ad3668e1b34d4d8d590
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrllllrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.l.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1e374370d6ac6b361b34d61d358d9a0eb1b361ad358738e686ccd8d9a3669b039c7361b8d86cd358d66c1b34d6359b0d9a6a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrllllrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.l.l.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1ad9b1cd8366c7386cd350e71c6ac6acd83ccc73361ad3583669a9ac6b31b3346ccd8d9a0d9a6a6ac6acd1b3361b34d636686b3535a6c0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrllllrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.l.l.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1e4d6ec3a6c39b80f370f06e339b1ac7336037c61d3734e40e758763587a3706b2d358d669ac1accd35a3669ac35ad06cd8d639a6c359a6cd0d66c6cd1b0738e366c6cd0d9b1b346ccd43669c9ab1ab340f1b87386b4d4d9a39b1ac1d35359a39b1b0d69acd073636366c359b1b34359b1b346d072d9b1cd0d9b1cd1b34d43999ab1ab341ab568b93658d99a9b1b26b340
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrllllrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.l.l.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.l.l.r.l.l.r.r pass_llllrrrrrrllrlrlrrlrlrrrrrrllllrllrrl pass_llllrrrrrrllrlrlrrlrlrrrrrrllllrllrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrllllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.l.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.l.l.r.l.l.r pass_llllrrrrrrllrlrlrrlrlrrrrrrllllrllrl pass_llllrrrrrrllrlrlrrlrlrrrrrrllllrllrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrllllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.l.l.r.l.l pass_llllrrrrrrllrlrlrrlrlrrrrrrllllrlll pass_llllrrrrrrllrlrlrrlrlrrrrrrllllrllr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrllllrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.l.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1cf330f26b60f1b839a69ab1ab346ccd86b4d636683c66ac6acd1b34d61d358d9a1acd358d9a6c0e9ac6cd1cd8d61b34d8d9b06cd36359b0d9a6a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrllllrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.l.l.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x6e398e70d66c6cd0d9a6c6cd1b34d4366c6c9ab1ab343c66ac6cb361acd3583666a6c6c9acd1b33636683669a9b1b26b346ccd8d9a1ad359a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrllllrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.l.l.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x6b791ceb073740f1bb06e1ad668d9a70d669a8ec6b1b3603719d8d6366c39c7341d368e6c371cc3669ac6b3603e31ae71b1cd81b9b1ce0e71e1b34d40f19ad1ab49acd351b4d6359b06b4d66a1ab4d66b0e1b34d6359b0da8d5a91cd8d8d9b0d66c6cc359b1b346b0d9a6a6b1acd03ccc6ccd86b4d9874d8e6c1b2cd4d69ac1b2cd63669ac3686b34d6359b0d69b30d5a6cc706e398e70d66c6cd0d66c6cd1ab43669a9ab1ab341cb353565a6ac0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrllllrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.l.l.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.l.l.r.l.r.l.r pass_llllrrrrrrllrlrlrrlrlrrrrrrllllrlrlrl pass_llllrrrrrrllrlrlrrlrlrrrrrrllllrlrlrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrllllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.l.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.l.l.r.l.r.l pass_llllrrrrrrllrlrlrrlrlrrrrrrllllrlrll pass_llllrrrrrrllrlrlrrlrlrrrrrrllllrlrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrllllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1bc6f8c1b839e1e1e78783c6798d6b0ec6cc371cd80d6e8e6c3c6c1e8dc39c359b1ac6cd80e9bc6c6e07718e66cd3500f19d37363703e31cb66c73037473ac06f8c3a6e6c6c0e6e839c71cd363668734d8d9b0d9a6a1b36398d58d59b06b65a3966c3669ac03b1add1cec1cdc0739b87370371bc1d358d9b0e6c6b00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrllllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.l.l.r.l.r pass_llllrrrrrrllrlrlrrlrlrrrrrrllllrlrl pass_llllrrrrrrllrlrlrrlrlrrrrrrllllrlrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.l.l.r.l pass_llllrrrrrrllrlrlrrlrlrrrrrrllllrll pass_llllrrrrrrllrlrlrrlrlrrrrrrllllrlr
