module

public import PeakReview.Proofs.BoxHigh.Part081

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7947 leaves, numbered 635289 through 643235 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x74de39c39e03ce386e33666cd80f9874dcd8f00dc6d1cdc1acd39a6c1b34d8e6c6b4356b21ab6638da9878ce71b1e360dc7347361ad34d9b1ac0e69b86b646cb668d80f46e1b86b398d68e9ae1b3606d8d670e66c3a6b47360d9a6c6b363581cd36371b0d5ac8d666cd361b5072dc7361cd8371cc7386cd8d6366c0e71c6cd366c1b363668d96a06b33669b0da8d5b270e668d9b1ac73361b2d986b34d9b0da86b533980
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.l.r.l.l pass_llllrrrrrrllrlrrlrrlrlrlrlrrlrlll pass_llllrrrrrrllrlrrlrrlrlrlrlrrlrllr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x76c36c6da68366d1b9383b8f07c339b1ac73639a073365cd0e69e361ad903a9669ad34e6c6c36c8d5ad3470d99a0d734d871d5274b1cd8d9a39e1cd835a69b34d60d9a6b1b3398d686d668365acd1b1b5306ea59a0e669ac6b9336636686d6686ab669b0e0
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.l.r.l pass_llllrrrrrrllrlrrlrrlrlrlrlrrlrll pass_llllrrrrrrllrlrrlrrlrlrlrlrrlrlr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x7ec1f40f70ece6c7340d9b61b70db20f31e6d87361ec39ac06f1b1e383c71bc1ad34e69b003e19e36c36730e75c1d8d981ec3c7383e61d8d6d03671b4c6cd1cf0d6c8d96cd1c3666c03a7f1e8781f18f19cd8da3c6c07a39e71807d1cdb06f03c7b07c1ae673839b1b86ad90d671b4c3a6b66686d6359c00
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.l.r pass_llllrrrrrrllrlrrlrrlrlrlrlrrlrl pass_llllrrrrrrllrlrrlrrlrlrlrlrrlrr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.l pass_llllrrrrrrllrlrrlrrlrlrlrlrrll pass_llllrrrrrrllrlrrlrrlrlrlrlrrlr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1b58cd3658d59b1b26b3435a6b34359ad1b0d66b1b34d86d686b5a383669b1b361b363586b358d99b06b36366c35ad06b363668d9a6cc3669a9b039669acd68e393699a0
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrrllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x6ad68e393a96366c6cd1ad46b4e1acd8d98372cd0d5cb361c355b34d61c7523566c6cd1ad361b34d8d9b06ccd358d9a6b06b3358d9a6c359ad06cd358d66c359a6cd0d9b1b346d40
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrrllllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.l.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x7a3760f835cd346b4d61acd8d9a1d35a366c0dac6cd86cd35874d639b06cd8d6366c359b1b340e9ac7361b8e61acd8d9a3669b06cd8d63666c3666c6cd80
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrrllllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.l.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1e4d73639b0f1cc0f8d8dc1e38f0d66c6cd80f71c1e635b34d03b1ad1b361e39a1ab358d9a6b06b358d9a6c359ad06cd36366c359a6cd0d9b1b346d41ce3c366c6cd8366c6cd1b34d60d9a731b3346acd80f1cc6e1acd6359b06cd8d9b0dad06cd8d9a3669b30d69a9b078cd9b1b30d9a69ab43569ac6cd81ad68e393699a3669a9b1b31b363503c66cd8d9a1b34d98d99a1b334d58d9b06d6359b0d9b1ac1b2d4da359c399a366c6cd1acd81ab36366c3666c3669b1b360e59a9b34d980
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrrllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.l.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.l.l.l.l.r.r pass_llllrrrrrrllrlrrlrrlrlrlrlrrrllllrrl pass_llllrrrrrrllrlrrlrrlrlrlrlrrrllllrrr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.l.l.l.l.r pass_llllrrrrrrllrlrrlrrlrlrlrlrrrllllrl pass_llllrrrrrrllrlrrlrrlrlrlrlrrrllllrr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.l.l.l.l pass_llllrrrrrrllrlrrlrrlrlrlrlrrrlllll pass_llllrrrrrrllrlrrlrrlrlrlrlrrrllllr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1bb1c3e1dc366c0e59ac6e38d3658366c7336586d68366c6c9ada38e4738d9ad0d6d1c366c7346d46d306cd3659cb06b4e59ac3683dc1f1e0d9b3681f30f26b99a07370da364d69b346c6c8dc786b4d9a1ad366361b34d356359c0736364db1c72366cd1b386cd8d983669b2ce581b3669cc39a69b0d66c6cd836b1b361b34d60d69c726ccd1b36358d9a0d99a6ac6b34d9a1ad359a035ad1c726d3346b34d9672c36b0da635a6b361b1b20
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrrlllrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.l.l.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1e36370d9a6b1b360d99b1b361ad3668366c6cd1b34d46ccd4d60d6cd8e61b34d3561acd6366c0d69b361b1b26ad38e46ccd4d58d9c3669ac0d66b1b1c9b38e46b36366359b06b4e59ac0
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrrlllrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.l.l.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1df0783e1e1b358e66c0f19d353a68dc6e074ce68f1b0d9a6b3603c9adc7347381e71c39c66cd8d9a03672c734e686b35a1ad68e1acd359ac36b0da61b8e68e70d66b1cd360d669b361b58399b1b361ad36686b4d98d80d9b1b361b5a1b58c6b4d66c368d91cd8e70d9a6cd835a6cd86d0d9b1b346b4d46b34d81cb3636999b2c0
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrrlllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.l.l.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.l.l.l.r.r.l.l pass_llllrrrrrrllrlrrlrrlrlrlrlrrrlllrrlll pass_llllrrrrrrllrlrrlrrlrlrlrlrrrlllrrllr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrrlllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.l.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1b39b8371b0f1bc61acd686b68e0ed8e7307370d9ad078e9c37b03966b1e34d960d9b1ccd961b5a03659cb1ad3668d8e4d6b471c83659cb1ada38e4dac6686b35a0d9b1b336586d686d631ad3966b0da36476364d71a3a6c7360d9a6acd60d69acd61b43669ac6cd361ad36686b35a36072cd3699a6cb06b34d9672c3ac0
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrrlllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.l.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.l.l.l.r.r.l pass_llllrrrrrrllrlrrlrrlrlrlrlrrrlllrrll pass_llllrrrrrrllrlrrlrrlrlrlrlrrrlllrrlr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrrlllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.l.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1fc86399e6366d39b035ce68f1b06e639c35a6b36039e6c6e07718f19b34d98035cf8d8dc0ee31e3366c7303d1ceb01ee383cc6b66683d1ec0e71e1acd8d9b06cd8d9a359a86cd34d5a3566c1ae668d66c366c6cd00
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrrlllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.l.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1fce07dc7c00f87d81e3c366d86e383b87370738da735839b61b403f381f07731be039f0734d9cb037b07d078e4d9c68ec6ce1ad341e33998ec6c6cd0d69acd80fd0e1f0cf1c9acd1ce39a06b71cd878d83c7347386b358d9b00770f38366d8e7341cdc366b40f2771b607c731b8371c6cd8d9b00d9b61b46c9ad3668d8d91ce63c73435a6b360d69b346c359b1b361acd686b58e00
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrrlllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.l.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.l.l.l.r.r.r pass_llllrrrrrrllrlrrlrrlrlrlrlrrrlllrrrl pass_llllrrrrrrllrlrrlrrlrlrlrlrrrlllrrrr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.l.l.l.r.r pass_llllrrrrrrllrlrrlrrlrlrlrlrrrlllrrl pass_llllrrrrrrllrlrrlrrlrlrlrlrrrlllrrr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.l.l.l.r pass_llllrrrrrrllrlrrlrrlrlrlrlrrrlllrl pass_llllrrrrrrllrlrrlrrlrlrlrlrrrlllrr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.l.l.l pass_llllrrrrrrllrlrrlrrlrlrlrlrrrllll pass_llllrrrrrrllrlrrlrrlrlrlrlrrrlllr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1ce6c6b90e8f2b13ca963b86ce6d81cf835e335a0d9bc687507f07d039c6d8e66cd03e19d8dc366b0e9b1cd81e39b0f1cd0d66b1b34d601ae6a2e4d4f1a6ccc76366366c6a1ab59b06b4d9a3872cd359a6b43a3a906e38d936b45a3c6e61acd686b68e1b36359b0dad0dac60dcb341b39b1b43a8eb344e963c73478d86b4d3666c1b34d8d9b0d6c86ad98e36a60dd4b350d56ad9a38e4e5a1c0f52cd0d5ab966b0e393a9618
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x770d9b70371b9b07378c3a83cfb01b8db1cdc7207e0fb80ec7386e3b0dc479c366da0e6f81b34d9cb06d39b0da03c7639878ec3673706e36072cd4dc71a6cb00dcd1726a78cd998ec731b8d8d90d5acd0d69b3470e55ad68e3936b16871d48371c6c9b68b47370d66b435b470d9b1b336586d686d6306e59a0
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.l.l.r pass_llllrrrrrrllrlrrlrrlrlrlrlrrrllrl pass_llllrrrrrrllrlrrlrrlrlrlrlrrrllrr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.l.l pass_llllrrrrrrllrlrrlrrlrlrlrlrrrlll pass_llllrrrrrrllrlrrlrrlrlrlrlrrrllr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x7f9c1e6367363981ec3a6d601f9874dac1e3d03d1ec1f41ae69a359ac359b1b343b1b346b3601ef60f03e31ae6c7361e3600fe1f01f87c0e67368d9b0e71cd01f30e9bc6c6e01e8e9d83c7b0366d39b0738da1b33568d66c1ad98d9b0d9b1b340ec6cd86cd8d9c1d8db0da6c1b2ce58d9b1a6cd036c6cd86b4d61d8d8d9b06cd8d6359b0d66c6cd06cd363668d9b1ac359ac6ccd80f86763668d66c39b1cd0736366c3c730d66c6cd1b34d81ce398e6c3669b1b360d66c6cd86cd8d9a00
  decide +kernel
