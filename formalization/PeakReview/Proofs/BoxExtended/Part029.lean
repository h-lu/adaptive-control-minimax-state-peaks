module

public import PeakReview.Proofs.BoxExtended.Part028

/-! Appendix B, extended tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7948 leaves, numbered 224630 through 232577 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.ExtendedProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrlllllrrrlllrrrrlrllrr : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.r.r.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1ad35a3a6b43b31d98763ac0db0d9ab51b38d8e66c3671b31b38e606db0356a6b4d686cd98d9b0ecc6b36701b61b63666cc6ccd8e66c0db03a747a19b1ad35a35a6b43671b386ce36706cd9c359b380db53a6b4074d68e9d0eb1d987b036c356a6b4d686ce3663671cc3671b386ce36701b5ab500
  decide +kernel

theorem pass_llrlllllrrrlllrrrrlrllr : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.r.r.l.r.l.l.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.r.r.l.r.l.l.r pass_llrlllllrrrlllrrrrlrllrl pass_llrlllllrrrlllrrrrlrllrr

theorem pass_llrlllllrrrlllrrrrlrll : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.r.r.l.r.l.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.r.r.l.r.l.l pass_llrlllllrrrlllrrrrlrlll pass_llrlllllrrrlllrrrrlrllr

theorem pass_llrlllllrrrlllrrrrlrlr : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x75a3e8b360f5a0f613a7987b07b08
  decide +kernel

theorem pass_llrlllllrrrlllrrrrlrl : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.r.r.l.r.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.r.r.l.r.l pass_llrlllllrrrlllrrrrlrll pass_llrlllllrrrlllrrrrlrlr

theorem pass_llrlllllrrrlllrrrrlrr : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1b36359b1b36a366ce1acd9c1d9c3b380db3d01e8f43d84da366ad46ccd9c3671cc359b386ccd9c06d9b01ad3a6b474e8758ece0f581bd1e80d69ad35a35a6b43b386b3670758ece0374e8e9d007ad1d6c1eb41f09d3a3d0f610d69cd6c3b1d83ad86cd6c0f1e1e3d035a6b474d687663b30ec75803ad1eb475b07b0674e8f4301cce4e67236731b390ed386b36c70758ece00
  decide +kernel

theorem pass_llrlllllrrrlllrrrrlr : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.r.r.l.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.r.r.l.r pass_llrlllllrrrlllrrrrlrl pass_llrlllllrrrlllrrrrlrr

theorem pass_llrlllllrrrlllrrrrl : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.r.r.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.r.r.l pass_llrlllllrrrlllrrrrll pass_llrlllllrrrlllrrrrlr

theorem pass_llrlllllrrrlllrrrrr : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1ce9e61ec0e39cb93972399c9cce41e0d9e636730f31e60761ce5c9cb91cce4e6720f03666c6d8e6731cce61b398d9cc0ec1ba743b1d84da36ad473398e678c3666d8c6ccdb181d80
  decide +kernel

theorem pass_llrlllllrrrlllrrrr : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.r.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.r.r pass_llrlllllrrrlllrrrrl pass_llrlllllrrrlllrrrrr

theorem pass_llrlllllrrrlllrrr : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.r pass_llrlllllrrrlllrrrl pass_llrlllllrrrlllrrrr

theorem pass_llrlllllrrrlllrr : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r pass_llrlllllrrrlllrrl pass_llrlllllrrrlllrrr

theorem pass_llrlllllrrrlllr : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r pass_llrlllllrrrlllrl pass_llrlllllrrrlllrr

theorem pass_llrlllllrrrlll : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l pass_llrlllllrrrllll pass_llrlllllrrrlllr

theorem pass_llrlllllrrrllr : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1cd69cb472e4e6720e39ab535a72d0636c72d35a399c9cce41c7356a72d3968383973398dc678c399b1e4e3c9c07c1ae5c9e3391b363a71d303c1ad3968d9a7339836dad071b6c31cdad35a0e36d861b5a6b47a0e36b4d68d5b341c36a75a1ae4d723b1d606c6e35a72d1cce63667303700db56b40d9ab1b8cf13719e30dad35a36b41c6d9c386cd69ad1cb9399c838dab536a1c06f00
  decide +kernel

theorem pass_llrlllllrrrll : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.l pass_llrlllllrrrlll pass_llrlllllrrrllr

theorem pass_llrlllllrrrlrllllllll : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x6ad69ce372e461d399e5c8c1d5da3b428fb47a141d68f423a7a707cc1ea31e8a6dac363761c39b46e1b383672729d38e9c35a6b987a0d1b4d4ed8cc6d06aba71d2668d5cd03666c6cce706b4e87aa20
  decide +kernel

theorem pass_llrlllllrrrlrlllllllr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x78b335a6ce7873873b0e7607a3c3d106b4dc78b9c723075da3b428ebb47685075a3ad08f31db701e63ce074f3343d6681f30f431b8f1b1c9d8e3b11d8e393a583671ad360dd86b53586e360e789d8e3a70d69afa3d061ad35f47a0c0c7366cd0d6d8e36c70797206f0d9b13a71d386b4d7d1e830d69afa3d06063b1ad3476c71b6383cb900e66b1d8e8d86e70cd8dac66e076695b30eab500
  decide +kernel

theorem pass_llrlllllrrrlrlllllll : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.l.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.l.l pass_llrlllllrrrlrllllllll pass_llrlllllrrrlrlllllllr

theorem pass_llrlllllrrrlrllllllr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x1f0f0f44e3a747387a3d066b4d9b0d69b360eb475a0c6dac6e71c81af478335a6cd86b367075a3ad06374e06cd98e7338e71ce0e71ce1ec3c0366c735e278b01b4da369ad0eb475a039c73878f0ec781ba586e70d6c36c6b60d9ad3669c8e71c9d8e3906cda6b41cd69ad0e68369a6cc6cda6366c366c6b8036673366e1cf075a3ad0636c35ce39c3b1e0c6d0d9a73661ad367039ac73875a3ad01ace9d1b838db1ad1ada1cd398e673073398d6c6b86b63c00
  decide +kernel

theorem pass_llrlllllrrrlrllllll : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.l pass_llrlllllrrrlrlllllll pass_llrlllllrrrlrllllllr

theorem pass_llrlllllrrrlrlllllrlllllll : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.r.l.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x7cc74748da366e1d86cdc3b06b353658e719a39ab3560e99cd8359a7361b606eb463a374c74355b2cd351d9a1d483a71cb935b163a0
  decide +kernel

theorem pass_llrlllllrrrlrlllllrllllllr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.r.l.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x7c78770ec0f638e9c0d9b8761b370ec1d633c71e386e370e71ce039ab535a6b40e7671b8e06dad35a0359ac72d9c1e38f1c39b1b61ad8e07356a6b4d681d8f2c39b5601bad18e8dd68c7439726b4dcc35a6d81c7334e668d66cc6b3660d9e1b3c1d63c07a5d2335a6cce63666c1cb935a6e1d2072e4f44ce669ccd1acd639c1b3c39c23a66b3658e59a00f2e471cb9366ec1b7073370db03aeac7943b0d73180
  decide +kernel

theorem pass_llrlllllrrrlrlllllrllllll : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.r.l.l.l.l.l.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.r.l.l.l.l.l.l pass_llrlllllrrrlrlllllrlllllll pass_llrlllllrrrlrlllllrllllllr

theorem pass_llrlllllrrrlrlllllrlllllr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.r.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x6ce70eb475a1d68eb419d3a3ac75830e6c768ceb4633a6758c60
  decide +kernel

theorem pass_llrlllllrrrlrlllllrlllll : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.r.l.l.l.l.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.r.l.l.l.l.l pass_llrlllllrrrlrlllllrllllll pass_llrlllllrrrlrlllllrlllllr

theorem pass_llrlllllrrrlrlllllrllllr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x6cce75a0dcb64e5b886d9ab503719ceb41cd96ce1ce38e71b039ad69ad00f2e4f21b399b1e3361b8d8e71b8077270db2d937206b97278e3e1b03678cd8f19b0ec71ce1d8e39c0372d9361b65b3472d900
  decide +kernel

theorem pass_llrlllllrrrlrlllllrllll : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.r.l.l.l.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.r.l.l.l.l pass_llrlllllrrrlrlllllrlllll pass_llrlllllrrrlrlllllrllllr

theorem pass_llrlllllrrrlrlllllrlllr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1b8dd9c0db31cdcb93972039c78f903b8733c78763b4187635b36381d3b983a9d680
  decide +kernel

theorem pass_llrlllllrrrlrlllllrlll : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.r.l.l.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.r.l.l.l pass_llrlllllrrrlrlllllrllll pass_llrlllllrrrlrlllllrlllr

theorem pass_llrlllllrrrlrlllllrllrllll : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.r.l.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x6ad5a72cf14da1d356d053d1e8669ad399c3972738f036e9d03acd879721b6c0d69ac6db07663cb0db603c6669b3a74473639c39c7383a78738788db1ad35a3a41ab668f19a6a6d8d590366b358e9d0c6cd69ad35a1f1e01ad66c7498d9ad35a6a381f455d8ec28f500
  decide +kernel

theorem pass_llrlllllrrrlrlllllrllrlllr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.r.l.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x7a8ab9c569ad35a3b1d83c784da1ab4da6c78f078f09b414f31d1d3a1cf43d41d2cc6b4d9a6cd0e5c9acdc39b80db740eb35879721b6c0d69b34e6872e4e6e1cf01b74e81d66b0f2e436d80f1cd86763c26ce9d11b66c38e71b86b635c1dc3b80dc6b4d68e9d01cd8e70f1e0f1e13674e88d9b1b398738e6c1d8d70ec6b83d87a06d8d69ad1d3a00d9acd63a7431b35a6cd36687c7806cd66b1d3a18d9ad35a6b43e3c01f47a15e63cc28fa3d0af31d8500
  decide +kernel

theorem pass_llrlllllrrrlrlllllrllrlll : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.r.l.l.r.l.l.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.r.l.l.r.l.l.l pass_llrlllllrrrlrlllllrllrllll pass_llrlllllrrrlrlllllrllrlllr

theorem pass_llrlllllrrrlrlllllrllrllr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.r.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x74ecd83d0e9d987a0f453671b6c386ce3761c1b9c33636ad466e0dc99b1b5a33701d68eb43af3861d79c300d9b5b1e1ad8f037638ec700d99b38dc6359b30e66c6d8cd86b63666c0eb475a1d730eb9806ceb63c35c781ec71d8e00
  decide +kernel

theorem pass_llrlllllrrrlrlllllrllrll : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.r.l.l.r.l.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.r.l.l.r.l.l pass_llrlllllrrrlrlllllrllrlll pass_llrlllllrrrlrlllllrllrllr

theorem pass_llrlllllrrrlrlllllrllrlr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1ce39b0e71ce0ec770763b0770ed83b1d6c036b4d6872d3968dc66cc6e337180ee466da8d69ccd8e66c039c73878f0e781bb0f0f61e81b5a6b43969cb46e33718d99b301e5c8cdab51ad399b1ccd00f38fa0c6d9a3ce0f271d386d638db370706cdc3674e01e71f0dc1e7039c74e398dba1c6f0c371b874e3a700738f0bd16399a733986cd8e66c1cd38e6cd1c3671cd8e0d69b4d874d5b00d9763b0e9d83e8781ab53636d6871bb0c6da38dd861b6718d8ece1c366c6c6d9b0d800
  decide +kernel

theorem pass_llrlllllrrrlrlllllrllrl : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.r.l.l.r.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.r.l.l.r.l pass_llrlllllrrrlrlllllrllrll pass_llrlllllrrrlrlllllrllrlr

theorem pass_llrlllllrrrlrlllllrllrr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x78e3a760f1e0f4718
  decide +kernel

theorem pass_llrlllllrrrlrlllllrllr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.r.l.l.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.r.l.l.r pass_llrlllllrrrlrlllllrllrl pass_llrlllllrrrlrlllllrllrr

theorem pass_llrlllllrrrlrlllllrll : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.r.l.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.r.l.l pass_llrlllllrrrlrlllllrlll pass_llrlllllrrrlrlllllrllr

theorem pass_llrlllllrrrlrlllllrlrlllll : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.l.r.l.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1f383d8e3b1c0d9b8761b370ec1f384dcc39d83738f1c3ce06d9ad35a06f9c0db56b401bad18e8dd68c743972738d9b81f1e07334e668d9cc6ce60d9e1b3c1d63ac07972335a73398e673072e4d6c6e1ad8dc01cb9369b61b4db03e3c0e669ccd1acd98d66cc1b3c36783ac7580f4ba466b4e6731cce60e5c9ad8dc35b1b8003e4672e4e71b86cdd83780ebacd61e5c83b0d759ac3cb907600
  decide +kernel
