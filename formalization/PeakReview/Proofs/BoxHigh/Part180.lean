module

public import PeakReview.Proofs.BoxHigh.Part179

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7789 leaves, numbered 1394143 through 1401931 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrllrrrrrlrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1f8f80f8f073771bdc01dc7d80e66d353b871b5901bf9839ef003f0dec06f0e9e5c873661dc372d90d9b93000fe1f601f87dc039c78f37c7c03c73cdc39b800f3760f1ceb901f0fc0f8f06e365b21cce5c9879c7360f1e1b4b690e719b2d9300ec7c763e398e6c07b0ee1e69a01bd878dcb907ce0f31b56036f8f01cdd81e6c7360f1e1b2d439cd19b2d4c372c6d34d1accd6000
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.l pass_llllrrrrrrllrrllrrrrrlrllll pass_llllrrrrrrllrrllrrrrrlrlllr

theorem pass_llllrrrrrrllrrllrrrrrlrllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1fe1f01f1e0e6cd36681bcdc39b80ee39b078f0da69b480e6fc39e01e39e6e1e39c01b3c71cd1d8d8d9a0f7078e1f383b1b06ccd358e5c99b1ac0f1b1e3686b2d64734d3669a30f1f076398e668eb4738c6ccd06f360ed1b30e79a7341d63660e5c99b1ac6cb64cd8d606e368e71b43596c8d9a69b34d180
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1e783bfc780df8fc003f60fe3c01b8f8e1d9a78da079723c6e1c1f1f036e368e71b40db2d91cd8f1b0d5a80379bf60dec01cde6ec1cdc0079be3c078de6c73600f1f07e1bc0dc738da39b1ad0371b2d91e363c6c356a0f370e7381e3c39b31ad1cd8d6078f0d96c8dc6c73361ab5000
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.r.l.l pass_llllrrrrrrllrrllrrrrrlrllrlll pass_llllrrrrrrllrrllrrrrrlrllrllr

theorem pass_llllrrrrrrllrrllrrrrrlrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1d8fad83ad873383f1f7801f1f700d6cd3b87a8735cd1003eb703af0733a83f1f01f1e0db34d9a01bdc780e7f0f80399d1ae689ae68b1b669d8e3683e1e31f23a7075950f1b1e361d51b4d39a6880
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.r.l pass_llllrrrrrrllrrllrrrrrlrllrll pass_llllrrrrrrllrrllrrrrrlrllrlr

theorem pass_llllrrrrrrllrrllrrrrrlrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1c
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.r pass_llllrrrrrrllrrllrrrrrlrllrl pass_llllrrrrrrllrrllrrrrrlrllrr

theorem pass_llllrrrrrrllrrllrrrrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.l pass_llllrrrrrrllrrllrrrrrlrlll pass_llllrrrrrrllrrllrrrrrlrllr

theorem pass_llllrrrrrrllrrllrrrrrlrlrllllllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x6cd366d0b9356cb35163c673647638e686d472b4d59a89ab4d6359b0e36a438dcad136a59ca6ad4b4d585c8e71b46d361b34d46b36364e1b34d4d3646cd3534d598d6686ad5a1ab2cd4d69ac26b34d6359b0d8d5a90
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrlrlllllllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.l.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1b3b1f1cc736079b1cd83c786cd3641e783cd8d90ecd351b4e4d80f61d8f3639b01f3c0f3879607c3c39a6c6cd0e66c6cd86cd350d9b1b346ac6cb343c7346ac6cd35346accd603dc1e70f34d41f30ec6d078db0d96a3669a9a3659a6b0e5a69ac6b341e6c7343c71b2c3c69b1ab30eac6b346ccd835666b1ad1b34d80
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrlrlllllllllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.l.l.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x78e7c73878e700f61d8f8d8e6c03e1f0763993666a3a6b1acd06ec3b1b30e747360d69acd073a39ac39c73435a6b1acd0d99a6b46b4d86d41f0f0e69ac6cd839c6d1ccd86b34d4399b1b346cb1b34d4d03cdd0f1ce078f83b1b26cb51cd636681f0f83a6b1b34734d60dc7361ce3686b4d8d9a07c731cd83e1e1cd358d9a0f1e1b363646cd8d9a35606cb356359a6b0cda93569b25a359b1b346c6ac9b3340
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrlrlllllllllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.l.l.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x6e79b1ce6079cc78e7603c7c1b3653c6c9b2d01e3e39c3c74e03f0e9c3c7307c3e0e6a6cd1cd35803c73cd8e6e8078f1f1ce1e398078f0d5ad0d9a6cd84d9b91ce3a6c86d46ad966a23e1f06e4d9639a9ad07339a8e71cd0da8738e6c39c6d0d5a6cd0d5a6b1acd8700
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrlrlllllllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.l.l.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.l.l.l.l.l.r.r pass_llllrrrrrrllrrllrrrrrlrlrlllllllllrrl pass_llllrrrrrrllrrllrrrrrlrlrlllllllllrrr

theorem pass_llllrrrrrrllrrllrrrrrlrlrlllllllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.l.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.l.l.l.l.l.r pass_llllrrrrrrllrrllrrrrrlrlrlllllllllrl pass_llllrrrrrrllrrllrrrrrlrlrlllllllllrr

theorem pass_llllrrrrrrllrrllrrrrrlrlrlllllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.l.l.l.l.l pass_llllrrrrrrllrrllrrrrrlrlrllllllllll pass_llllrrrrrrllrrllrrrrrlrlrlllllllllr

theorem pass_llllrrrrrrllrrllrrrrrlrlrllllllllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.l.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x7cf03e3c1f1b46cd80fc781f1e0db34d40de1cd86cd358d66c1cd8d9a39a6b0d669a8734d6366c3658d9a6a6873639b0d99a8d9a6a68d9669ac0f8e68f1b07c3c39a6b1acd81e36c359b1b2399ac6cd1ab0766c6cd0e6c7361b2c39b1c9ab1ab306b4d8d9a38d593565a35666b1ad03b3636686d8e6c3669a873639a3563666a686d58e69a68d666b06accd63668d9a6b06cd8d9363566359b0d99b1ad0d669b340
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrlrllllllllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.l.l.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x7d8763ac1ec3b1d03f07d81da3993999b23a6cc6b340fb07c1d8d98d99b0e6c6b41d8e8e9ac3a71cd0d5a6b1acd80fa39c3c7341f0f0e6c6b1ad3607c36c35a6c6cd0e66b1b361b335039c5c9b2c6b33535a19b526ad3668b91b34d6359a358d69a935666a0e768758d98763a39ac1ab4d66a1ccb4d58d99a6b431b33535a3669ac36a3569b34474e39a399ac359b1b235a6c6cd1b0d669a9a6acc1ab95a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrlrllllllllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.l.l.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x78f1f1e31ec3b1d803d8763ec3b1c3c73600f1f606ad9ca1b34e66e4276339b23b8787639a436a359b2cd447e60fa0dc9acb1b4d935683b8678d91d8e8d9a86d60ec74735874d8d9a1ab4d66c1b2d358d69b0e03cd8f1e3078f8356b507c3f0366ca78d9365a0e66d91cf0ec6c86d41f61d8f07b0e9c0fc1f41b93658e6a6b40fa1f074d4d668e69ac1d8e8e6c39c7343569acd01d4ad395a6acd45c9b52c0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrlrllllllllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.l.l.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.l.l.l.l.r.l.r pass_llllrrrrrrllrrllrrrrrlrlrllllllllrlrl pass_llllrrrrrrllrrllrrrrrlrlrllllllllrlrr

theorem pass_llllrrrrrrllrrllrrrrrlrlrllllllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.l.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.l.l.l.l.r.l pass_llllrrrrrrllrrllrrrrrlrlrllllllllrll pass_llllrrrrrrllrrllrrrrrlrlrllllllllrlr

theorem pass_llllrrrrrrllrrllrrrrrlrlrllllllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x6fc3ec03f83ee01ce7c73ac1f0e701f1e387a39c0f87c1d366359a39a6b01d8f8e70f1b03e398e6c1e3c366c6cd0037ee07f1c01fe3c07d80dc79e0f3636683b34d46d8e68d583e31b561b4d6600
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrlrllllllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.l.l.l.l.r pass_llllrrrrrrllrrllrrrrrlrlrllllllllrl pass_llllrrrrrrllrrllrrrrrlrlrllllllllrr

theorem pass_llllrrrrrrllrrllrrrrrlrlrllllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.l.l.l.l pass_llllrrrrrrllrrllrrrrrlrlrlllllllll pass_llllrrrrrrllrrllrrrrrlrlrllllllllr

theorem pass_llllrrrrrrllrrllrrrrrlrlrlllllllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.l.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x7c3b1e6c73980f70770f8e63c73403c7871b526b4d9b0b91e36e0d5ab4366a6d3584e69ad1cd35871ab56883b4e6878f0e1e3c36b435a6cd11e6c739a0f1f06ad683e1e1b35359b073368e66b0e06ae5683cec63d1ce07e0f835a6d3581f0f836a6b46cd3583a673473361ad681f1cd1b360f86d86b4d8d9a0dc7361acd351b363668d581b568b394d669b25c9ab06cd8e99cd0e36ad1356a6b345c8e66b1b361ab46b34d49b2cd350e0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrlrlllllllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.l.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1ce783c73ae680e569b8b36a50dc9b8b1e37139e16d4870eb6873c278f0e356b4479b1cd83c786d43e1f606b4d9ca1b363c66e4306d6872b4d66cd166d4b08
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrlrlllllllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.l.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.l.l.l.r.l.l pass_llllrrrrrrllrrllrrrrrlrlrlllllllrlll pass_llllrrrrrrllrrllrrrrrlrlrlllllllrllr

theorem pass_llllrrrrrrllrrllrrrrrlrlrlllllllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x7e3e03f0f81b75b41e69cd83c787073cd39b03ce63c78c1e3e0d69b350037f07d807ec1f9e00d9e3cf18f47380fa39c3c7307c3e0da6b1b4d80ee1f1b1cd81e6c7343c6e1b34d400
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlrlrlllllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.l.l.l.r.l pass_llllrrrrrrllrrllrrrrrlrlrlllllllrll pass_llllrrrrrrllrrllrrrrrlrlrlllllllrlr

theorem pass_llllrrrrrrllrrllrrrrrlrlrlllllllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.r.l.r.l.l.l.l.l.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x7ee07f1e00e763b4e683cd8e7341e3e0dad03cf079b46ce681dc7346e39a0de1cdc1acd4d69b003679e0f3b1a3d874d80fb0e9b0dc7341f436e0d9a9ad1b34d603e3c1dc7346cd81dc6c6cd839b1cd86b3636407b0ee1f474e1e39a03e781f1e0ecd8d9b00fb07c1ad35a6b06cd8e9a6cd0e1d8e3668e6c6b435ad0d56a6b3611cdc39b0d9a6b1acd0e69ac6d361ab50da6c6cd1ab1b2d4d00
  decide +kernel
