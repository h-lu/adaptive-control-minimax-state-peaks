module

public import PeakReview.Proofs.BoxExtended.Part031

/-! Appendix B, extended tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7641 leaves, numbered 248049 through 255689 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.ExtendedProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrlllllrrrlrllrlllrrr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1d33a70f1f03c7863b35a1674d9ad0e9d0f846ccd66b1ad35a1b8dc371e0d66ce1ae367006d35a369b43d8335a6b46b4d6874ec1e3c2399acd8d69ad0dc71e386b8d70d6c6e006bb1d858d99cce6399cc399cc73398359b361ad366c1d9b0ecd8035d8f0f1e0c6b6731b39873366366cc1ad366c3a6cd83b361d6c00737a3d0f47a0c369b5e8f4183bb1e851de8f4280
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r pass_llrlllllrrrlrllrlllrrl pass_llrlllllrrrlrllrlllrrr

theorem pass_llrlllllrrrlrllrlllr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r pass_llrlllllrrrlrllrlllrl pass_llrlllllrrrlrllrlllrr

theorem pass_llrlllllrrrlrllrlll : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l pass_llrlllllrrrlrllrllll pass_llrlllllrrrlrllrlllr

theorem pass_llrlllllrrrlrllrllrlll : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x79e1cf079c0f1e1b8dd079c1d9b0db5365b20f85b1d3a3760dc0dad1cd5ad1ccd399a078ec3e0e70e9d1d8ec1b36a03771c6d8e8738e701bb9c738074e71b8e1e706d8e8de8c6d0de71b3846f2e48735b3c36783c76039b972738d9b000e9cb93ce0d9b8f0dbcb9076000
  decide +kernel

theorem pass_llrlllllrrrlrllrllrllr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x79c7387c0f1e1bd68c37981e7079c2ec7684d9b1cce61ce366c1d68eb43b61d6c0369b9c6ce0d69ad1b63636c7300f1f21f8f08dd9727901e7075a3d09cce9c3671b6c3839c738738e703ad1d6875cc3af8601b336e3c371e06d368ec6c763600d9bb8dc39b1cdf1e00f1e01b9c6cdc14f2e49ce371b83ce0e78b1ce5f1e01b359ac7a18d9ad36b43e3c01d8ed000
  decide +kernel

theorem pass_llrlllllrrrlrllrllrll : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.l pass_llrlllllrrrlrllrllrlll pass_llrlllllrrrlrllrllrllr

theorem pass_llrlllllrrrlrllrllrlr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1f24f385bd8ec3c7c0376738f1c03e3b09b9c2ed1d68770ed8074dab5371c6d8d8039c6cde71e3c100fc279c2dd86e1d37360e72d81ce379c78e11ba00
  decide +kernel

theorem pass_llrlllllrrrlrllrllrl : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.l pass_llrlllllrrrlrllrllrll pass_llrlllllrrrlrllrllrlr

theorem pass_llrlllllrrrlrllrllrrll : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x6e38e71b83ce0e79873b06ec376039c738738f1c1ce39c39b1d8f01ce366c7273d10d9c6bc783539d3883b361db06d8dc1b5a36d83786e00
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrlrlll : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x74e8f2760e9b61d6c36d80f1e1ba379035d3a2c6b3356a6cb6461e9d163666ad4d96c8c1d35a3a6b40e5a72d1cce6399cc1b38e670d9c7338359ad1ad35a036c6dad3680d9b61b636d81adb0d9b1b6c06dce3c0e9b56a6d40d6b9c7381b4dad3568079c58d99ab5365b230f38b1ad5a6cb9183a6b474e81cb4e5a399cc733983671cce1b38e6706b4d68d69ad01ccdb69b00
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrlrllr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1b38d9c3671b3836c71bb0e1b63c371c0d9b386b9b606cdb1c373a06ce9d1d3a1f08ec66cd5a8e5c90d738e9d0f1e11ccd9ab51cb920366b4d686ccf18d99e30d9c6d386ce369c0371e0d9c6e1ae3706cf0e71c3671b381b98db836c760f339c346cd6ad1b21dce18d9b5a3406cd69ad0d99cc733986ce369c3666d3806ce0
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrlrll : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.r.l.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.r.l.l pass_llrlllllrrrlrllrllrrlrlll pass_llrlllllrrrlrllrllrrlrllr

theorem pass_llrlllllrrrlrllrllrrlrlr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1b56a6d6838b5ad35a35a72e41c4f2761c766c6cd872e7036da83a0
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrlrl : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.r.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.r.l pass_llrlllllrrrlrllrllrrlrll pass_llrlllllrrrlrllrllrrlrlr

theorem pass_llrlllllrrrlrllrllrrlrr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1ec8bad613c8ecd176631d633a60
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrlr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.r pass_llrlllllrrrlrllrllrrlrl pass_llrlllllrrrlrllrllrrlrr

theorem pass_llrlllllrrrlrllrllrrl : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l pass_llrlllllrrrlrllrllrrll pass_llrlllllrrrlrllrllrrlr

theorem pass_llrlllllrrrlrllrllrrrl : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x792f61f3078f80d9c6cd8738dc6e0738d66c3c71ce339839e1ad8763b0d9b00
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrrrlll : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1e70b66c6d36a1ce366c0dad1c6b358d66b0d9b1acd603b1dc0f1c6e37079c1ad3966ad4b0d74e8b1b33356a76460d9b1b4da06b4e5a3669b360d66ce1b38d9c1acd68d66b407636da80
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrrrllr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x738e639c73839c6e360d9b1cce61b363673641acd639672c3666cc72ce3366d460366b4d6873398e6730d99b386ccd9c03b1c3c71ce1b38e70738e70ec71d8e06ce68d9b35cb90366cd86ce6e5c80d99ba7431ad8cd9ab5186ccf474e8636c66cd5a8f2406cd69ad0d99e31b33c61b33670d99b4e01e3c0
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrrrll : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.l pass_llrlllllrrrlrllrllrrrrlll pass_llrlllllrrrlrllrllrrrrllr

theorem pass_llrlllllrrrlrllrllrrrrlr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x738bc9c4e71b8e0
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrrrl : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.l pass_llrlllllrrrlrllrllrrrrll pass_llrlllllrrrlrllrllrrrrlr

theorem pass_llrlllllrrrlrllrllrrrrr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1e4bad176689e2f10
  decide +kernel

theorem pass_llrlllllrrrlrllrllrrrr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.r pass_llrlllllrrrlrllrllrrrrl pass_llrlllllrrrlrllrllrrrrr

theorem pass_llrlllllrrrlrllrllrrr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.r pass_llrlllllrrrlrllrllrrrl pass_llrlllllrrrlrllrllrrrr

theorem pass_llrlllllrrrlrllrllrr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.r pass_llrlllllrrrlrllrllrrl pass_llrlllllrrrlrllrllrrr

theorem pass_llrlllllrrrlrllrllr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.r pass_llrlllllrrrlrllrllrl pass_llrlllllrrrlrllrllrr

theorem pass_llrlllllrrrlrllrll : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l pass_llrlllllrrrlrllrlll pass_llrlllllrrrlrllrllr

theorem pass_llrlllllrrrlrllrlr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x72e70f383670
  decide +kernel

theorem pass_llrlllllrrrlrllrl : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l pass_llrlllllrrrlrllrll pass_llrlllllrrrlrllrlr

theorem pass_llrlllllrrrlrllrrll : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1d5d8eb428eaeb475a142
  decide +kernel

theorem pass_llrlllllrrrlrllrrlrl : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1be14e9e70bb879f0b04378ec29d3c786e37ad181f07e16763b0f1d830f8f0f833b1d61d8ec1820
  decide +kernel

theorem pass_llrlllllrrrlrllrrlrrl : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x6cceb1d68763b418f87ac1f06c6e71f03636b4d68e5b3607835ce3c781b1ada6d1cd8e6c0f039c7ce13b07363cd8e6c39c7381b66b4d68035a73670f1b3839ad8735b03d1ec1e8f40d69ad1ad35a1d8ecc3ac75806b4f1b878f073b0e7607b0f60f47a06b4d68d69ad0ecc798758eb007b87b078f0674e8ec760c3ec3d83d1e833a74763b0600
  decide +kernel

theorem pass_llrlllllrrrlrllrrlrrr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1acec761e3b063e178f0c738e70e9c7a98e0e71b8dc0d69e6367383c760f613d1d3a1ec21ad367387367079c39ce075a3b4274e8e9ad0ec76107e167a330f8ee0f833a74763b0600
  decide +kernel

theorem pass_llrlllllrrrlrllrrlrr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.r.l.r.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.r.l.r.r pass_llrlllllrrrlrllrrlrrl pass_llrlllllrrrlrllrrlrrr

theorem pass_llrlllllrrrlrllrrlr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.r.l.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.r.l.r pass_llrlllllrrrlrllrrlrl pass_llrlllllrrrlrllrrlrr

theorem pass_llrlllllrrrlrllrrl : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.r.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.r.l pass_llrlllllrrrlrllrrll pass_llrlllllrrrlrllrrlr

theorem pass_llrlllllrrrlrllrrr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x6cc
  decide +kernel

theorem pass_llrlllllrrrlrllrr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.r pass_llrlllllrrrlrllrrl pass_llrlllllrrrlrllrrr

theorem pass_llrlllllrrrlrllr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r pass_llrlllllrrrlrllrl pass_llrlllllrrrlrllrr

theorem pass_llrlllllrrrlrll : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l pass_llrlllllrrrlrlll pass_llrlllllrrrlrllr

theorem pass_llrlllllrrrlrlrllll : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1b3b1c726e9c3a3b1d06e960d6ba71c8e0d6ba71c8c6b9835e319b39678e39c1cb3b1c720e35b963a1372c66b6370dc78366c6cdc1b3635c0db1d874ec1b4d68e9b40761ccf1c7386b6370dc781d38e4e9d1ce80e83b19d31ad33a6074cdb1d8763874d74c39b6072b746c074cdcc5d89b396738e706e710e3794c61d2ba67483672cf61e0e80
  decide +kernel

theorem pass_llrlllllrrrlrlrlllr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1ce35a6b35878e39c36e1b86d8f00d9b58d738e40d9ad68e578e3906ce740e59d8e3b1c1cb3b1721cce6399a36d871b1ba3360d9b59acd06c6cdb4361b9c7235ce390e6b4d6399c9cb40dc3a746d669cb4d681c06b9c72372c35a6b1cce6366721b6370dc70d69b3741ad36c01ba71c8db0d69ac6ccd8d99b06d8d8f1c366d6b341c6cdd083a71b34e669ac39c726d370d9c00
  decide +kernel

theorem pass_llrlllllrrrlrlrlll : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.l.l.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.l.l.l pass_llrlllllrrrlrlrllll pass_llrlllllrrrlrlrlllr

theorem pass_llrlllllrrrlrlrllr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x738e70e9d874ec0d9e3c0
  decide +kernel

theorem pass_llrlllllrrrlrlrll : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.l.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.l.l pass_llrlllllrrrlrlrlll pass_llrlllllrrrlrlrllr

theorem pass_llrlllllrrrlrlrlrll : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1aeb9e3c1a1db3075a3b41e8a3a66dcb91b43730dcc760d9ce39c3d1e0f17886b95ce391ae581ad7898dd380e9d1d274e8e9d00fb0f43b47a0c6cec71c9b63b0ec706c0e9b335e3c29b371e1ce1b370e781d3a39c3d1e806bc54d9cb939c73837881e675b0eb83ad1d60c3b3b878763b0607a3d0874d6d35b4c3a6d83af178f061f303d140
  decide +kernel

theorem pass_llrlllllrrrlrlrlrlrl : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x6ccd66d8e1b36707670ece075a3ad08e74787b0f41e2c6ec33718dc66cc39cce471b66cd83873638db61c0da71b35b1ad1d3a073a36b36399a6b407336ce3a70366d66b34078f0f1e0cd98e59ce39c1ce339d1ce06d8e6731b391b398d9cc03666c6b9c63788d9ad35a35cc6b40035b36639b0ece1f03ad1e846b36366731ccd1b4e371c3671b306cdb90d9b6a0d6c6d8366c74ce6cd35a6d01d8d9b5b3000
  decide +kernel
