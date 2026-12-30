module

public import PeakReview.Proofs.BoxExtended.Part001

/-! Appendix B, extended tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7682 leaves, numbered 15656 through 23337 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.ExtendedProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllllrllrrrlrlrlrrr : extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1aec63b0ec743d2c66b34d99a6ca359b8e3907335a741d3366ac75835b03967a63a3a60e5c9cb46e8cd9366721cccd6359a359ad351b99a1b1ce386d3a38d980e59d2c746ab56356ca0e969ad8b1e961ab36563566ccb06cd0
  decide +kernel

theorem pass_llllllrllrrrlrlrlrr : extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.r.l.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.r.l.r.r pass_llllllrllrrrlrlrlrrl pass_llllllrllrrrlrlrlrrr

theorem pass_llllllrllrrrlrlrlr : extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.r.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.r.l.r pass_llllllrllrrrlrlrlrl pass_llllllrllrrrlrlrlrr

theorem pass_llllllrllrrrlrlrl : extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.r.l pass_llllllrllrrrlrlrll pass_llllllrllrrrlrlrlr

theorem pass_llllllrllrrrlrlrrl : extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1b369b43a746ad43639ab35a6b41c36b474cd6871b6ac30e669cb46b366359b306cd8d9b0eb1d606d86b4d4e5a72d0d72791acd8d66c0dc1cb4e5a359c9b390d9b1b38758eb03635672d35a1d3a359c6b306c0d69ac763b0763b09b3a51ab935a35b31ae4366cc6cd986ce6366c0db541b363b1e0f1c4d8d5a9b4da1cd3639c7306c1d3a2ba54e669b34758ec1d63b09aae9d0e9d10e9c569b3398ec760ec784e680
  decide +kernel

theorem pass_llllllrllrrrlrlrrrl : extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1ce33c78335b1ad86d3875b0eb6078e235ce8e466b54d73835a6d835b1ab36586b6366b039d1a6d38e700de26738e63ad1d839474cd69d1d386cd6c36b606ae6680f47a15d68ed0a6b63b0e9d0f47a0cd6c6d86b4d87668eb0758eb087a2aec7614e9c7495b34d9a3ac783c7840
  decide +kernel

theorem pass_llllllrllrrrlrlrrrrll : extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1ad33566b2e46b0e730d9b4c730d6a6cd61ad366c0d69b361acd9c1e8f40e71b1b8c6cd3586ad4d67630d6a6b981ad366c359b0ec7603ad1e859d63ac2c6b34d8d99726cd8e391b4b3606cb3b19635b4d81b38d59b28d9c7506ccd6cb0d67435b1d1d21b2cd8dab1ab361c359b1cd8e0da6cad1b4d568366cb361ad66c1b3636680
  decide +kernel

theorem pass_llllllrllrrrlrlrrrrlrll : extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.r.r.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x74e8b8d8d59ad35a1ad35a3c9e41b0e9966c6b5a6a35a6b4793a0e0e6b46c74e8b346cd8e9d15a0d69ad1b1d63ac2cd86ce3a7459b06ab636c35a6c0
  decide +kernel

theorem pass_llllllrllrrrlrlrrrrlrlrl : extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.r.r.r.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x6cd663675a3d0b0d99b3d1960d9b1b361ad8d6c0
  decide +kernel

theorem pass_llllllrllrrrlrlrrrrlrlrrl : extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.r.r.r.r.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1b359a8ead947aa167a74568ecad0a3671b2cead1e850
  decide +kernel

theorem pass_llllllrllrrrlrlrrrrlrlrrr : extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.r.r.r.r.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1d68eb42ceb475a1a6d0e99ce39c3ad875b0351ae59ae38e4741ae5c9f0f0635b63078cb3b1d858d69c6cd8e3935b1c7623a59b03659d8f0b1ad66c6b01d3a3a63ad61e81b3a743a713636c6b4d69a870db1cc9c735a383a7459b1ad353969cb4359a6a7630dc1d3a2cd8d59ab1b361b035a6e67238db606b4e99b81f1966b0ecb35803ad1d6859d68eb0b1ad6c63cc3731359b2c747588e966c36c6c9c6cc734e3586cb36366c6c3566c6b606b4d9b0d69c3b361ec00
  decide +kernel

theorem pass_llllllrllrrrlrlrrrrlrlrr : extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.r.r.r.r.l.r.l.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.r.r.r.r.l.r.l.r.r pass_llllllrllrrrlrlrrrrlrlrrl pass_llllllrllrrrlrlrrrrlrlrrr

theorem pass_llllllrllrrrlrlrrrrlrlr : extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.r.r.r.r.l.r.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.r.r.r.r.l.r.l.r pass_llllllrllrrrlrlrrrrlrlrl pass_llllllrllrrrlrlrrrrlrlrr

theorem pass_llllllrllrrrlrlrrrrlrl : extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.r.r.r.r.l.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.r.r.r.r.l.r.l pass_llllllrllrrrlrlrrrrlrll pass_llllllrllrrrlrlrrrrlrlr

theorem pass_llllllrllrrrlrlrrrrlrrl : extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.r.r.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1d35d3a0d8db56a18e6e91b1ba30d5738a6d58d69a98ead461ab95369a9d58c0e9d15a6b4d4d69ad0e96361ab4d59a66c1d5a3b40
  decide +kernel

theorem pass_llllllrllrrrlrlrrrrlrrr : extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.r.r.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x6b66ad18d730d6d31d8355ad33b131ad69ac1ad98ec0e9d19e88d99cc6cce46ccdc63666cc1acd9c359b30ecd875a03b172762c6b472d353666c6c8d99b1b26cd8e35c40d731d1d89d3a3a469b339399a3666cc6b360d66b1ce1d68f01accd6cb1ab9603a7547a856b366359ac29ab3671c6c9ce391d38e486ae6b1e14d9cb34d40d78f0a6ce9c72738c61ad4d9cacc1d68eb40
  decide +kernel

theorem pass_llllllrllrrrlrlrrrrlrr : extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.r.r.r.r.l.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.r.r.r.r.l.r.r pass_llllllrllrrrlrlrrrrlrrl pass_llllllrllrrrlrlrrrrlrrr

theorem pass_llllllrllrrrlrlrrrrlr : extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.r.r.r.r.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.r.r.r.r.l.r pass_llllllrllrrrlrlrrrrlrl pass_llllllrllrrrlrlrrrrlrr

theorem pass_llllllrllrrrlrlrrrrl : extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.r.r.r.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.r.r.r.r.l pass_llllllrllrrrlrlrrrrll pass_llllllrllrrrlrlrrrrlr

theorem pass_llllllrllrrrlrlrrrrrl : extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x763a6733a70d43a6b5cc60e99ad58dcb06b61ad9c35a0dc6e1b4da369b035b31ad986ccd98e5ac1b336356c3666cc6b36035b668e1b986ba63a1af463359a6b1d98ecc1e323a66b3656372c0e99ab4e98d46b6701d2ce9d1d3a06cce4e5a39a66e31b33643a671b31b33586b4dab1d1c35a6ce00
  decide +kernel

theorem pass_llllllrllrrrlrlrrrrrrll : extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x6dab0cdc63719b236c74e89c735ad350c74d938db618359a74e86c9b1ad68e8e1ab98cd8e99c1b8d3969ac6ce4d68738e4eb1e06e83669ab35a6b435e30d80
  decide +kernel

theorem pass_llllllrllrrrlrlrrrrrrlr : extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x7a58cd66b1b33663666a1cb35a71ce035acd66c3cb0399ad359a6b0dcb906b6b1c0e9d1d3a1d6ac3b6069acdc6359b30eb3876703ad875b061d2cf631d1e63a0e8d99a9b334736b438dc637466cc1e38e70e66c6b61ad8d70074ba4f61e83359b31acd47663b3078f08dd3a3a466b4d63666cc6ccd0e59ad8e3c7003d31d1d3a1ad35ae74730c35a7cb180
  decide +kernel

theorem pass_llllllrllrrrlrlrrrrrrl : extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.l pass_llllllrllrrrlrlrrrrrrll pass_llllllrllrrrlrlrrrrrrlr

theorem pass_llllllrllrrrlrlrrrrrrr : extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x6b6c743678f067663ac3b1d83c78435cc6d8ce9c763b078c8396763a3b1d071ad353969cb4366726b358d66c0796335ab51ad99a06e9c7233566b4d686b3671b30399b4e80da6d1b4e1ade26374c369b40e5b4e993872e6a706e33668d99b341cce3663666cc37499b1d36cc38733639c700
  decide +kernel

theorem pass_llllllrllrrrlrlrrrrrr : extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r pass_llllllrllrrrlrlrrrrrrl pass_llllllrllrrrlrlrrrrrrr

theorem pass_llllllrllrrrlrlrrrrr : extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.r.r.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.r.r.r.r.r pass_llllllrllrrrlrlrrrrrl pass_llllllrllrrrlrlrrrrrr

theorem pass_llllllrllrrrlrlrrrr : extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.r.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.r.r.r.r pass_llllllrllrrrlrlrrrrl pass_llllllrllrrrlrlrrrrr

theorem pass_llllllrllrrrlrlrrr : extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.r.r.r pass_llllllrllrrrlrlrrrl pass_llllllrllrrrlrlrrrr

theorem pass_llllllrllrrrlrlrr : extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.r.r pass_llllllrllrrrlrlrrl pass_llllllrllrrrlrlrrr

theorem pass_llllllrllrrrlrlr : extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.r pass_llllllrllrrrlrlrl pass_llllllrllrrrlrlrr

theorem pass_llllllrllrrrlrl : extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l pass_llllllrllrrrlrll pass_llllllrllrrrlrlr

theorem pass_llllllrllrrrlrrl : extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x6b69d0d6c35b1c395d8e8e91c6ace5a6b4359b34d6074cdaa75074cdaa750d6c0e95adb18e8e983566cb4e5a1aaba9d9871b8c6ccd03966b62c6d61d53aa0
  decide +kernel

theorem pass_llllllrllrrrlrrrl : extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1ae6368db1c374b919ab35a6a356ccd0733a741ccda7435b03a59af298e8e9835672d351aae75a19b26ca0
  decide +kernel

theorem pass_llllllrllrrrlrrrrl : extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1b8ce4e5a39ab35a6a1c6e31baa3390d572d351d65871cb1d2cd46b3935a35a9b4366cc6cd61b3639c0dad50d572d351aacd99a6cb41c3566d346cd3539c6c1b1d3acd0c0
  decide +kernel

theorem pass_llllllrllrrrlrrrrrl : extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x6b96798e8ec7070f48f949d0e99ad3730d69d83b1ad1cd6837469b3606ba6726b98ec3b1c1e941ae9c726e8f41b50d6e58c0
  decide +kernel

theorem pass_llllllrllrrrlrrrrrr : extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x74b3cc7474e0e8e5a72d1b33939686b8e366399c6b1b38d80e99acd66a35cb40dd2c66ace5a6a356ccd06b69c0d6ce63707986b6c70ec1b36366b4d9a6cc35cc0d9ccb1ad6cd1d01d33a4e761ce81b70cd98dc6723671b6c31b33718365a6c733874cd8d986ccda7386a6c359b6338074e3a4d6d638761e63a0dd2c3969ad1b33939686ccd8d98ea671b31b33580798e8e935b2c6ba61ad8ec0d72d0d97272d1b3364d99c86ce358d663673386cd6035d8e3a466ace5a6a359accd600
  decide +kernel

theorem pass_llllllrllrrrlrrrrr : extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.r.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.r.r.r.r pass_llllllrllrrrlrrrrrl pass_llllllrllrrrlrrrrrr

theorem pass_llllllrllrrrlrrrr : extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.r.r.r pass_llllllrllrrrlrrrrl pass_llllllrllrrrlrrrrr

theorem pass_llllllrllrrrlrrr : extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.r.r pass_llllllrllrrrlrrrl pass_llllllrllrrrlrrrr

theorem pass_llllllrllrrrlrr : extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.r pass_llllllrllrrrlrrl pass_llllllrllrrrlrrr

theorem pass_llllllrllrrrlr : extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r pass_llllllrllrrrlrl pass_llllllrllrrrlrr

theorem pass_llllllrllrrrl : extended.l.l.l.l.l.l.r.l.l.r.r.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.l.r.r.r.l pass_llllllrllrrrll pass_llllllrllrrrlr

theorem pass_llllllrllrrrrll : extended.l.l.l.l.l.l.r.l.l.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1b4d6e379c73878e0371bb2e40ec7606b39c76731b31d8e0ecd8d98ec701ce3aa7541d8ec0369adc6e1b31d8e0d738e70d98ec7600
  decide +kernel

theorem pass_llllllrllrrrrlrl : extended.l.l.l.l.l.l.r.l.l.r.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x6e9c7670ecd0738e7079d0f303733c63668f387603731b987386e2d8dab50d99ab4c35a639d51ad86cc1ccd35a9a738d8d980
  decide +kernel
