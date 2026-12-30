module

public import PeakReview.Proofs.BoxSmall.Part065

/-! Appendix B, small tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7948 leaves, numbered 511123 through 519070 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.SmallProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrlllllrrrlrllrlllrrrlrrrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x763b0ec7435ada6c386b6b479606b6ce18dd8e0374e8e9d0366731b3391b33718d99b8c1acd9c359ae0d66e70cd86b399b00e9c726e70ec3b1d81e961cb93968d99cc6cce4359b1b3876338d9c399c6ce00ec7474e1aec63cc3731d81d87339399c8d99b8c6ccd98359ae1acd86b399b0d66ce01b3b1d1d3838e5a6b47339399c86ce39c3671ae1b38d600
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.r.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.r.r.l.l.r pass_llrlllllrrrlrllrlllrrrlrrrllrl pass_llrlllllrrrlrllrlllrrrlrrrllrr

theorem pass_llrlllllrrrlrllrlllrrrlrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.r.r.l.l pass_llrlllllrrrlrllrlllrrrlrrrlll pass_llrlllllrrrlrllrlllrrrlrrrllr

theorem pass_llrlllllrrrlrllrlllrrrlrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x798e8e9d0d74b93a79874ec0c6b74e8e9c186b674e8e9d063e58c0e8
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.r.r.l pass_llrlllllrrrlrllrlllrrrlrrrll pass_llrlllllrrrlrllrlllrrrlrrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1e8f43d1e833e8f60eb475a0ceb1d98758eb061f47a1d68ed06798f30eb1d60c1d68f5a3ad0aeb1d61418
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.r.r pass_llrlllllrrrlrllrlllrrrlrrrl pass_llrlllllrrrlrllrlllrrrlrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.r pass_llrlllllrrrlrllrlllrrrlrrl pass_llrlllllrrrlrllrlllrrrlrrr

theorem pass_llrlllllrrrlrllrlllrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r pass_llrlllllrrrlrllrlllrrrlrl pass_llrlllllrrrlrllrlllrrrlrr

theorem pass_llrlllllrrrlrllrlllrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l pass_llrlllllrrrlrllrlllrrrll pass_llrlllllrrrlrllrlllrrrlr

theorem pass_llrlllllrrrlrllrlllrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x7a3d0f44c
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r pass_llrlllllrrrlrllrlllrrrl pass_llrlllllrrrlrllrlllrrrr

theorem pass_llrlllllrrrlrllrlllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r pass_llrlllllrrrlrllrlllrrl pass_llrlllllrrrlrllrlllrrr

theorem pass_llrlllllrrrlrllrlllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r pass_llrlllllrrrlrllrlllrl pass_llrlllllrrrlrllrlllrr

theorem pass_llrlllllrrrlrllrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l pass_llrlllllrrrlrllrllll pass_llrlllllrrrlrllrlllr

theorem pass_llrlllllrrrlrllrllrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x6cba9668f45ba386e46ccd4dc71b8e1cb91ad69ac3a3a4ea58356ccd43572cd3587436ccd1d47520
  decide +kernel

theorem pass_llrlllllrrrlrllrllrllrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x7e3c28f50
  decide +kernel

theorem pass_llrlllllrrrlrllrllrllrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x753ad0f50af8569b339c724e6b4d68c1d8e2b4d99a9cd90789f8a8a39669a9ad636cd0dc356d1c36c71d23572ccd1d475260
  decide +kernel

theorem pass_llrlllllrrrlrllrllrllrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x73d90e7cb20cf514d5a6b66e1b39c18dad35a3d01ab4d9b8e70d9b83c4735a6b474e80763b07ab51d685758eb0a3e8abac761423d1c7a3872c754b279726c36ad4d5a83b1e60ee38e4e586d69a9ab50758eb03746ec1b68dd80d99ccd475b06b58e87a27a29b33718d99b30d9b31b360d69ab361ad35b061d2cd35399b1b26ce391adb0f0ec4e96074b2b666c6ce1ce31ce8f08d5cb34d60753cb28f500
  decide +kernel

theorem pass_llrlllllrrrlrllrllrllrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.l.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.l.r.l.l.r pass_llrlllllrrrlrllrllrllrllrl pass_llrlllllrrrlrllrllrllrllrr

theorem pass_llrlllllrrrlrllrllrllrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.l.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.l.r.l.l pass_llrlllllrrrlrllrllrllrlll pass_llrlllllrrrlrllrllrllrllr

theorem pass_llrlllllrrrlrllrllrllrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1e4f2d9c3839e60ecc6e71c738d86e701d3b380e7a1b3740
  decide +kernel

theorem pass_llrlllllrrrlrllrllrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.l.r.l pass_llrlllllrrrlrllrllrllrll pass_llrlllllrrrlrllrllrllrlr

theorem pass_llrlllllrrrlrllrllrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x6f0b4
  decide +kernel

theorem pass_llrlllllrrrlrllrllrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.l.r pass_llrlllllrrrlrllrllrllrl pass_llrlllllrrrlrllrllrllrr

theorem pass_llrlllllrrrlrllrllrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.l pass_llrlllllrrrlrllrllrlll pass_llrlllllrrrlrllrllrllr

theorem pass_llrlllllrrrlrllrllrlrllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x74d6cf439e830e9e59a0dcce591b6a0
  decide +kernel

theorem pass_llrlllllrrrlrllrllrlrlllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1b39668e5e31b91ccea59a365b26e46cd9b0db60d9c369b61e0d69b58761d8e035a6ce5c9cb036669b2d93658d6c71c9cb0759a83a6cced1c726875a879669a8ea0369cced1749ac0
  decide +kernel

theorem pass_llrlllllrrrlrllrllrlrlllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1ade61c6eb0e1cb90dc9c7d1c6f30f072f44399dc9b90ed83b1e0db2e670e5b381b6c1e70f03cc76706e877270ead4d83a7600ecc6dc71ce3c1e2dc700d73b9360f60ed61c3d1c721b3637336399b0e71c738e06db0766c3c1b3671c9b3390db60dad1b81e5ce1cb90dab5356a0ecc7660dcb346d59b074ec01e59a367638dc39c70dc71e203b31add1e1d3b23741b9c074ee4e0764d9e4ed4c3760e9b51e0e78720df166803b31ae9dc9c1e873cb343d07a38f440
  decide +kernel

theorem pass_llrlllllrrrlrllrllrlrlllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.l.l.l.r pass_llrlllllrrrlrllrllrlrlllrl pass_llrlllllrrrlrllrllrlrlllrr

theorem pass_llrlllllrrrlrllrllrlrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.l.l.l pass_llrlllllrrrlrllrllrlrllll pass_llrlllllrrrlrllrllrlrlllr

theorem pass_llrlllllrrrlrllrllrlrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x6e4d8
  decide +kernel

theorem pass_llrlllllrrrlrllrllrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.l.l pass_llrlllllrrrlrllrllrlrlll pass_llrlllllrrrlrllrllrlrllr

theorem pass_llrlllllrrrlrllrllrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x7d987a1e8e1cb0
  decide +kernel

theorem pass_llrlllllrrrlrllrllrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.l pass_llrlllllrrrlrllrllrlrll pass_llrlllllrrrlrllrllrlrlr

theorem pass_llrlllllrrrlrllrllrlrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1da8ef850
  decide +kernel

theorem pass_llrlllllrrrlrllrllrlrrllrlllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.r.l.l.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1bc785395b38d9c33ab47a10f63c29b2b66c6ce1e278a0
  decide +kernel

theorem pass_llrlllllrrrlrllrllrlrrllrllllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.r.l.l.r.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1de135b36366c3c780f31b65b272e40d6a6cd9b1e1874dcb360366e87383e3c29ab5a787269a1d3cb284db19b631b6337186ce9c366d381d3a2b4d69ad1ad8e8758f0c6e9d183569ab534f14dd283ad1e80e761e1ec387a2e4759a2e93478ce63c6730ec71cc738d83566ac738e4e586d9ab506cd636c1b358dad0d6c1aad8d6d0d5a7600
  decide +kernel

theorem pass_llrlllllrrrlrllrllrlrrllrllllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.r.l.l.r.l.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x78b761c372399ac6e38e71e0f1c6e8e0d6b63587987663a1e594ea3a906b726c6cd06af1c7278b1d2cd0eb306adc94ea3aa4399cc78ce61ce363a71b06b4d68e5a72d0dad1c6d8e1b638d9c1ad38d6a70d671b380dab535a6b40d5a9b51b38d8d9c3671c721b5ab5035a6a72d351b38e70d9c70d6786b381b566b4d681b34e59cb0db560366c6cd8675a3c26e9d11b38e5c98dad353606cb64cd374a359a9b6600
  decide +kernel

theorem pass_llrlllllrrrlrllrllrlrrllrllllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.r.l.l.r.l.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x74dbc30de703a6e71b361874ecd80e71cf40f1e15d8ec29cb9c38d39b1d8ec1b363b1d81b374366e81d6cc3ad83d441abb475a14e5999b3639c35b1ad839b873a0f47a107a88db1c770c6d8ced861b39c3674e074e8ad35c9ae46b98d7307670ece0eb1d606e9d1d3a03a74569ad35a35cc6b60ece1d70763c0dd3a3a7403d3a2b475680
  decide +kernel

theorem pass_llrlllllrrrlrllrllrlrrllrllllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.r.l.l.r.l.l.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.r.l.l.r.l.l.l.l.r.r pass_llrlllllrrrlrllrllrlrrllrllllrrl pass_llrlllllrrrlrllrllrlrrllrllllrrr

theorem pass_llrlllllrrrlrllrllrlrrllrllllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.r.l.l.r.l.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.r.l.l.r.l.l.l.l.r pass_llrlllllrrrlrllrllrlrrllrllllrl pass_llrlllllrrrlrllrllrlrrllrllllrr

theorem pass_llrlllllrrrlrllrllrlrrllrllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.r.l.l.r.l.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.r.l.l.r.l.l.l.l pass_llrlllllrrrlrllrllrlrrllrlllll pass_llrlllllrrrlrllrllrlrrllrllllr

theorem pass_llrlllllrrrlrllrllrlrrllrlllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.r.l.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1d8ecc3743b31da9b074ec0dc786e8f40
  decide +kernel

theorem pass_llrlllllrrrlrllrllrlrrllrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.r.l.l.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.r.l.l.r.l.l.l pass_llrlllllrrrlrllrllrlrrllrllll pass_llrlllllrrrlrllrllrlrrllrlllr

theorem pass_llrlllllrrrlrllrllrlrrllrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.r.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1cb938f2e4ce9d4646d9b307c71c99a3acd0788
  decide +kernel

theorem pass_llrlllllrrrlrllrllrlrrllrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.r.l.l.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.r.l.l.r.l.l pass_llrlllllrrrlrllrllrlrrllrlll pass_llrlllllrrrlrllrllrlrrllrllr

theorem pass_llrlllllrrrlrllrllrlrrllrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1cf0e7a0cfe147e3c284da7724dab5a306d3ce39c31b5a6b46078ec1ec7685758eb0a3da3ad42bac758508
  decide +kernel

theorem pass_llrlllllrrrlrllrllrlrrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.r.l.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.r.l.l.r.l pass_llrlllllrrrlrllrllrlrrllrll pass_llrlllllrrrlrllrllrlrrllrlr

theorem pass_llrlllllrrrlrllrllrlrrllrrllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.r.l.l.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x6d4fc26cbb877410da9af14e5c99e9b43b6820
  decide +kernel

theorem pass_llrlllllrrrlrllrllrlrrllrrlllrlllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.r.l.l.r.r.l.l.l.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x6e4bd38769b04dd3a23674e39c3b271ce0e7873c06d69ad1ad35a0365b2675b0eb426e9d11cce9c6e1ae38738c36b4d68d69ad00
  decide +kernel

theorem pass_llrlllllrrrlrllrllrlrrllrrlllrllllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.r.l.l.r.r.l.l.l.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x1ab5356a39ad35a35a6b41c6d5a9ad35a0e1cd69ad1ad35a0e36ad4d69ad0706bb1e613637334e5a365b36070d9798f309b1ae5c9cb91b36366c0e036ad4d69ad03679b0e3b18db56a1c7630ecd871d8e1b56a6c38ec701b66b4d40d69ad1ad39686d69ad1ad35a0e36cd69a870dad335a741c6d9ab0e0d99d8ec26c6ce5a6a6cd8c386ce9d136366acd1c06d5a9ad35a06cd8db471cc6e38e61b668e39c369c6e036cd5a80
  decide +kernel

theorem pass_llrlllllrrrlrllrllrlrrllrrlllrllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.r.l.l.r.r.l.l.l.r.l.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.r.l.l.r.r.l.l.l.r.l.l.l.l pass_llrlllllrrrlrllrllrlrrllrrlllrlllll pass_llrlllllrrrlrllrllrlrrllrrlllrllllr

theorem pass_llrlllllrrrlrllrllrlrrllrrlllrlllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.r.l.l.r.r.l.l.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x7336399b0d9738e0
  decide +kernel

theorem pass_llrlllllrrrlrllrllrlrrllrrlllrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.r.l.l.r.r.l.l.l.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.r.l.l.r.r.l.l.l.r.l.l.l pass_llrlllllrrrlrllrllrlrrllrrlllrllll pass_llrlllllrrrlrllrllrlrrllrrlllrlllr

theorem pass_llrlllllrrrlrllrllrlrrllrrlllrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.r.l.l.r.r.l.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1b938de38f1c39721b938ecc6cd9b86ce707370d9b8076372dc70f178e01b9c73878c371b39c36738367386ce700ecd1ce71c738e1b8e371c01d35e3b08e9e5e2703a6cbb8770474d6e3c371c360076635bce0f0e766c1ec0f61c6ecc3806cf166c3978e1b91b358d9b91b39c366c366d873a03a6ce5c9e38e40d999ab5365b239c6738c1ad9ad0356e4bd1e11b678b306ae5c99a3b3500e9ccdb5a1c7627a2c06d78f08e9e5c98372f147a80
  decide +kernel

theorem pass_llrlllllrrrlrllrllrlrrllrrlllrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.r.l.l.r.r.l.l.l.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.r.l.l.r.r.l.l.l.r.l.l pass_llrlllllrrrlrllrllrlrrllrrlllrlll pass_llrlllllrrrlrllrllrlrrllrrlllrllr

theorem pass_llrlllllrrrlrllrllrlrrllrrlllrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.r.l.l.r.r.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x6e8f0e747b037835e3c29cbb8770639c6e3c1bc1d9b0ecd983b1da806aec7614dc99e8f426e370e71ce0e71cdc0eb3d1f061d99d3a3b1d83076a3d401d8f03a71d31d38ec61b36367381d3a2b4d7272e46b635b07670ece0eb1d606e9d1d3a03a74569cb935c8d731ae60ece1d9c1d63ac0dd3a3a7403ab475680
  decide +kernel

theorem pass_llrlllllrrrlrllrllrlrrllrrlllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.r.l.l.r.r.l.l.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.r.l.l.r.r.l.l.l.r.l pass_llrlllllrrrlrllrllrlrrllrrlllrll pass_llrlllllrrrlrllrllrlrrllrrlllrlr

theorem pass_llrlllllrrrlrllrllrlrrllrrlllrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.r.l.l.r.r.l.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x72d9372399d8e3b1c36cd871dc383a71d386d363cc701b5a6b46b4d681b9c6c738e706e38e9c7036cd69ad01b36374d68e9ad071d9b0e1cd69ad1ad35a0e36d4d5a8706ec761363b64c70d763b09b1b65b346c380dad35a35a6b40d9d8e39c3b1c7383b1c6e1e638e701b66b4d6806bc761374e88f2f1c386d69ad1b5a039770ee09ba7446dc71d38dc1cb9c0dad35a35a6b400
  decide +kernel
