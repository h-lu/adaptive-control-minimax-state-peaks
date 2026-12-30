module

public import PeakReview.Proofs.BoxExtended.Part005

/-! Appendix B, extended tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7787 leaves, numbered 46035 through 53821 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.ExtendedProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllllrlrlrrllrrrrlrrrrrrlr : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.r.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1d3a39d0f2e49d9d41cee039c78f03ce39e06733399c366c6ce60e71ce8758eb01e5c8cd69b34e66c1d6c786b63b0076786d3b03399c73386ce6366cc1d3a3a743ad1d680f2e466b4e66c73360eb63b0d6c76006f1d853e3c2738d9b0cecd8766c10f1e15d8ec29ce39c2f47a136731cce61e3b0799b0f9c336080e5a72d1b34e67306d69ad1d3a0e36b358d69ad070e6b4d68e9d071b59ac6b4d6838359ae9d1386b3674e89b00
  decide +kernel

theorem pass_llllllrlrlrrllrrrrlrrrrrrl : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.r.r.r.r.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.r.r.r.r.r.l pass_llllllrlrlrrllrrrrlrrrrrrll pass_llllllrlrlrrllrrrrlrrrrrrlr

theorem pass_llllllrlrlrrllrrrrlrrrrrrr : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1ce371b82e6ad6339c738763b01cda6771e1b8f006cd67331ad8d9b0738e70eb1d60366b4d5b343ae3c35b1e006cdf1dc10da7e135e70f382035a6b46ad686d69ad1d3a0e36ad4d69ad070dad35a3a741c6d66b1ad35a0e0d66e9d1386b374e89c039c6e3616de5c83a3768f2e41d0de71b8dc1e701bcb93ce01f24d738dc39c6e0e71b3700e6e5c9ce371b8006b4d68dad0db356a1c6f0c6d9ad35a0e376186d69ad1b5a0e36d4dad070dad35a35a6b41c6d69ad1ad35a0e00
  decide +kernel

theorem pass_llllllrlrlrrllrrrrlrrrrrr : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.r.r.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.r.r.r.r.r pass_llllllrlrlrrllrrrrlrrrrrrl pass_llllllrlrlrrllrrrrlrrrrrrr

theorem pass_llllllrlrlrrllrrrrlrrrrr : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.r.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.r.r.r.r pass_llllllrlrlrrllrrrrlrrrrrl pass_llllllrlrlrrllrrrrlrrrrrr

theorem pass_llllllrlrlrrllrrrrlrrrr : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.r.r.r pass_llllllrlrlrrllrrrrlrrrrl pass_llllllrlrlrrllrrrrlrrrrr

theorem pass_llllllrlrlrrllrrrrlrrr : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.r.r pass_llllllrlrlrrllrrrrlrrrl pass_llllllrlrlrrllrrrrlrrrr

theorem pass_llllllrlrlrrllrrrrlrr : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.r pass_llllllrlrlrrllrrrrlrrl pass_llllllrlrlrrllrrrrlrrr

theorem pass_llllllrlrlrrllrrrrlr : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r pass_llllllrlrlrrllrrrrlrl pass_llllllrlrlrrllrrrrlrr

theorem pass_llllllrlrlrrllrrrrl : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l pass_llllllrlrlrrllrrrrll pass_llllllrlrlrrllrrrrlr

theorem pass_llllllrlrlrrllrrrrr : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x771b874e8e9c1e7036b4d68d69cb903b3639c7383ce06d5ad1ad35a036cd8791e71b361e7036ea0f38d9b0f21f035ce398e9c730e71b8dc06e6b4d681b99b1ccd8738dc6c0db603746e1f384dad35a3e03e709b6b479006ea35a72d1cce4e67301ccece1e1d8e1b65b26e4370ec781b8dc3c9e7074ec039ad35a397272e4037b36186f66c381f384d6ce6367383c7603e709b99b1cce61ce371b800
  decide +kernel

theorem pass_llllllrlrlrrllrrrr : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r pass_llllllrlrlrrllrrrrl pass_llllllrlrlrrllrrrrr

theorem pass_llllllrlrlrrllrrr : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r pass_llllllrlrlrrllrrrl pass_llllllrlrlrrllrrrr

theorem pass_llllllrlrlrrllrr : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r pass_llllllrlrlrrllrrl pass_llllllrlrlrrllrrr

theorem pass_llllllrlrlrrllr : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r pass_llllllrlrlrrllrl pass_llllllrlrlrrllrr

theorem pass_llllllrlrlrrll : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l pass_llllllrlrlrrlll pass_llllllrlrlrrllr

theorem pass_llllllrlrlrrlr : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1e71b361e7036eb40ed4e1b6c0d9d38d8ec78730dc6c738d81cd5a9cb4e641b35a6b46cd36683b40decd879c06f21e71ce135ce34d9a39c6cd80f2e709d5a980
  decide +kernel

theorem pass_llllllrlrlrrl : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.l.r.r.l pass_llllllrlrlrrll pass_llllllrlrlrrlr

theorem pass_llllllrlrlrrrll : extended.l.l.l.l.l.l.r.l.r.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x73f84366f8ec20
  decide +kernel

theorem pass_llllllrlrlrrrlrl : extended.l.l.l.l.l.l.r.l.r.l.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x79c2d93e709e70b792dc6e1cde5836c1ce39c06d738e4e581cf16e3871b9c3a3a4e583a6ccd60738f51c07c9396dac37436b1c39c6079663746c74ec361cb91ace59a6a35a8e93a960ecc6cd8d681ce3746e81ccccd3669be2e91d0e8dd31d0f29d18e9646ae9a1aba59a68e87a31b236669b52cd358355cb29ab50ed443ce178dc387935b2cd83c9ad9a0eb1ccd61d6366c0e71b8dc0d666b31b334d986ad359a1b4da3ad00
  decide +kernel

theorem pass_llllllrlrlrrrlrrl : extended.l.l.l.l.l.l.r.l.r.l.r.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x764e71bcbc708dd905cde591ba1cd6b0db079c1ad663a3a4d839b8d8d938d9a0d969b58e34d8d9872d3669a0f51e86d636b00
  decide +kernel

theorem pass_llllllrlrlrrrlrrr : extended.l.l.l.l.l.l.r.l.r.l.r.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1d39c6f38f9c73847ce39c208de71ec8f4105b7c71e3846e873ce17638ec70e71cf00e6f38f1c01e706b4dc9b0d5a72d39a0f510e6e37e47a1ba8e10e79c2c74f25d62cd80f38369b86ae6586ae6c35ab0794e8ea40e5ce169d8f1c6fc83879c1d8e3b1c39b87c54dcb9280e7ce0ee38e9036b26de5c83a37c8f2e41d0fce11f21ba8f40ec71d8e1ea886d4f8e391d0366ea1cd8356a6ab69a8753a846cb4e73d0d9c3c8c739666b06b3a9669c35a86e8e391ae68e8e936039c77280
  decide +kernel

theorem pass_llllllrlrlrrrlrr : extended.l.l.l.l.l.l.r.l.r.l.r.r.r.l.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.l.r.r.r.l.r.r pass_llllllrlrlrrrlrrl pass_llllllrlrlrrrlrrr

theorem pass_llllllrlrlrrrlr : extended.l.l.l.l.l.l.r.l.r.l.r.r.r.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.l.r.r.r.l.r pass_llllllrlrlrrrlrl pass_llllllrlrlrrrlrr

theorem pass_llllllrlrlrrrl : extended.l.l.l.l.l.l.r.l.r.l.r.r.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.l.r.r.r.l pass_llllllrlrlrrrll pass_llllllrlrlrrrlr

theorem pass_llllllrlrlrrrr : extended.l.l.l.l.l.l.r.l.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x738de71e8f046f38e7083ce0
  decide +kernel

theorem pass_llllllrlrlrrr : extended.l.l.l.l.l.l.r.l.r.l.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.l.r.r.r pass_llllllrlrlrrrl pass_llllllrlrlrrrr

theorem pass_llllllrlrlrr : extended.l.l.l.l.l.l.r.l.r.l.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.l.r.r pass_llllllrlrlrrl pass_llllllrlrlrrr

theorem pass_llllllrlrlr : extended.l.l.l.l.l.l.r.l.r.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.l.r pass_llllllrlrlrl pass_llllllrlrlrr

theorem pass_llllllrlrl : extended.l.l.l.l.l.l.r.l.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.l pass_llllllrlrll pass_llllllrlrlr

theorem pass_llllllrlrrlll : extended.l.l.l.l.l.l.r.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1b9536a8
  decide +kernel

theorem pass_llllllrlrrllrll : extended.l.l.l.l.l.l.r.l.r.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x6e3b1c399b361b9c3b039c731ad8db0e9c0e6ccd9c1e4db871b3636c06b4d9b1b86cd835b31b334d96c80d9b1b638e986cd3699b06b36670e719b31ce398d6c0d66cc6cd8d635a7403a7174e26ca6cd8d68d3a66c6b44d996a1b2d9353665b326a8356cd35a1ad9a35b30669d39699b34e5a0cd1b33668d6c8d731d0cd359a66cd36686cd3668e66cc19a1b2ad566c54d56ca8399b19733635a6c326b4cb66c646c4
  decide +kernel

theorem pass_llllllrlrrllrlr : extended.l.l.l.l.l.l.r.l.r.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x6cd98d68d9b1ce361b3366c0d6cc6b46b399a35b30356b4d1ada436656b4d68e63346aad699b191cc356a9ab5464
  decide +kernel

theorem pass_llllllrlrrllrl : extended.l.l.l.l.l.l.r.l.r.r.l.l.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.l.l.r.l pass_llllllrlrrllrll pass_llllllrlrrllrlr

theorem pass_llllllrlrrllrr : extended.l.l.l.l.l.l.r.l.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x6b4d72366c73390d9b31ad1cd8d9b0d9a6e360366ae5c9a83559b32bb1ce866878355ca9ab59471396c99cdb839b9c0d9b3b074d9b40e71b6d8e0dd601acf16e278b4798e3a4dac5c81add6169ca3cab541cab39c73865d35ab0c8f08
  decide +kernel

theorem pass_llllllrlrrllr : extended.l.l.l.l.l.l.r.l.r.r.l.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.l.l.r pass_llllllrlrrllrl pass_llllllrlrrllrr

theorem pass_llllllrlrrll : extended.l.l.l.l.l.l.r.l.r.r.l.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.l.l pass_llllllrlrrlll pass_llllllrlrrllr

theorem pass_llllllrlrrlrl : extended.l.l.l.l.l.l.r.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x6db0e3b13b14d9cb4e5a3b1c727638d076c1cd6ac2735a2d0e5a6a72e4d46b34cd69c6c586e1ad3626ca735aa38d98d535a6732c6b2b946daa1accd1aa35a6c736166b4d35a6b0b0daa6ab719435aa9ad136650
  decide +kernel

theorem pass_llllllrlrrlrrlll : extended.l.l.l.l.l.l.r.l.r.r.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1d3a363b31d986e0d99b30d566ad4c6b4369b361ad46b598d66b4c35a6cc1b63639b46c1ad6935a0
  decide +kernel

theorem pass_llllllrlrrlrrllr : extended.l.l.l.l.l.l.r.l.r.r.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x798f30ec760f334799b07671b0ece3603a7474e874e8e9d035b8e347961ab39c698e56b286d63a35a6c1d38d98e6686cdb0e70d69a8dc6c635a59a36c786c6b2738d31ad2cd0e6699ab1b346cd35835a69acc6b3341d335a70e668d5a3599acd1acd1ad03731b3a706d8d9cc1b99b0dccd9836ce361b399b1ad01d368e9b43a9b661d8dcc074e398e9c68d96c8d699b1ad1acc6cd8d68d86cccd990d96c99accd64d680
  decide +kernel

theorem pass_llllllrlrrlrrll : extended.l.l.l.l.l.l.r.l.r.r.l.r.r.l.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.l.r.r.l.l pass_llllllrlrrlrrlll pass_llllllrlrrlrrllr

theorem pass_llllllrlrrlrrlr : extended.l.l.l.l.l.l.r.l.r.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1b339c73835cc36c71cc6ce9c366c36c6873335b1b4730369b1cd8e6c1ce369b06ccd69a6b4366cc0d6cc6d1ad53686cd98d730d69b40
  decide +kernel

theorem pass_llllllrlrrlrrl : extended.l.l.l.l.l.l.r.l.r.r.l.r.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.l.r.r.l pass_llllllrlrrlrrll pass_llllllrlrrlrrlr

theorem pass_llllllrlrrlrrrl : extended.l.l.l.l.l.l.r.l.r.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x72d9b0f3836db06de06d9d0dce81ce36b9738706d6d8e00d9b5a1b6c3b0db1e0db61d86d8e0db386d986e63b06b66c3ac36cd87600f1b361e706de0db7039ba1b35d80e71b6d8e0db6c7006cdad0ec71e31e33c4798e3b1c36b1c6d8e00e673873398738e71ce06b98d9cc35b1ad836cd9a1b66cd06b66366cc06cd698dc67266b638da635681ce39c3c6788e71ce3436731b8e706cd8e6687366cd0e6ce66c0d69b31ad366035aa6b4b65b240
  decide +kernel

theorem pass_llllllrlrrlrrrr : extended.l.l.l.l.l.l.r.l.r.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1d3636b4366763b0e9b40d9b36398e78738738e700d69b474d686d3636c7361ad35a06cd99cb935a03666b4d686b9c6c1b35ad306ccd726b4366cd8d8366b40
  decide +kernel

theorem pass_llllllrlrrlrrr : extended.l.l.l.l.l.l.r.l.r.r.l.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.l.r.r.r pass_llllllrlrrlrrrl pass_llllllrlrrlrrrr

theorem pass_llllllrlrrlrr : extended.l.l.l.l.l.l.r.l.r.r.l.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.l.r.r pass_llllllrlrrlrrl pass_llllllrlrrlrrr

theorem pass_llllllrlrrlr : extended.l.l.l.l.l.l.r.l.r.r.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.l.r pass_llllllrlrrlrl pass_llllllrlrrlrr

theorem pass_llllllrlrrl : extended.l.l.l.l.l.l.r.l.r.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.l pass_llllllrlrrll pass_llllllrlrrlr

theorem pass_llllllrlrrrll : extended.l.l.l.l.l.l.r.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1cb4f14db61762768a36a6ae51acb536719a6a1cda1b35a26b4d68a72d3968ec6727638e4369b1b1b26ca6cd8d63663664d996a0d9ad5435ad3946ab65a6a1355cb4c6b545b20
  decide +kernel
