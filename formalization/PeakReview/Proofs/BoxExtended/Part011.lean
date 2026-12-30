module

public import PeakReview.Proofs.BoxExtended.Part010

/-! Appendix B, extended tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7980 leaves, numbered 84691 through 92670 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.ExtendedProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllllrlrrrrlllrrrlrrlrllrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.r.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1acd635c9cb439678e70370d66b4d61b9686c3669ad35a1ae71c86e1ad66c3a360d9c9ace47663b30758eb0ec76073674c1cb93968d99b31b3364359b1b3874ce3670e671b380db606b3935c8ecc7660eb1d8763b039b60e5a6b46cce4d9721ce39c3671ac6b8d606e03b19b36351b369d07336c635cc1ad39726d3b0e9d0746ad4d69ad0d66c758e80d69ae9c74e0cd9ad35a1ace9c00d69a9cb4d686cb93972359b31acd980
  decide +kernel

theorem pass_llllllrlrrrrlllrrrlrrlrllr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.r.l.r.l.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.r.l.r.l.l.r pass_llllllrlrrrrlllrrrlrrlrllrl pass_llllllrlrrrrlllrrrlrrlrllrr

theorem pass_llllllrlrrrrlllrrrlrrlrll : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.r.l.r.l.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.r.l.r.l.l pass_llllllrlrrrrlllrrrlrrlrlll pass_llllllrlrrrrlllrrrlrrlrllr

theorem pass_llllllrlrrrrlllrrrlrrlrlr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x6b36359c3ac71c73387338d9c0e9c726b98ec3b1d036c6b4d4e5a6b40e6726b36359c1ba71c8735ab503671cc6ce358d66b06bb1d1d381cd59ad3506cd9c730e8db40
  decide +kernel

theorem pass_llllllrlrrrrlllrrrlrrlrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.r.l.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.r.l.r.l pass_llllllrlrrrrlllrrrlrrlrll pass_llllllrlrrrrlllrrrlrrlrlr

theorem pass_llllllrlrrrrlllrrrlrrlrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x73969cb4733939720e36b358e5a72d070e6b4d68e5c9cb9071b5a6b4d6838366b4d686d8cf18dc6730dab535a6b41c6d6ad4386d9ad35a0e36d58606da1b56a399c9cb91b6c33718db4678c0f06cd69ad0dc6731cce46d9ad350e36d8636d5866e8c0dc36c72e4e5c8dc6731e33981c0
  decide +kernel

theorem pass_llllllrlrrrrlllrrrlrrlr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.r.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.r.l.r pass_llllllrlrrrrlllrrrlrrlrl pass_llllllrlrrrrlllrrrlrrlrr

theorem pass_llllllrlrrrrlllrrrlrrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.r.l pass_llllllrlrrrrlllrrrlrrll pass_llllllrlrrrrlllrrrlrrlr

theorem pass_llllllrlrrrrlllrrrlrrrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x6b4d68e5a72d0d99b26cce46cda6366cc0
  decide +kernel

theorem pass_llllllrlrrrrlllrrrlrrrrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1b359b0f2c36366c6ce1b38d9c1b3673866c35a6e638d81b3b0e743ad875b01ab35a6b435a6b4793c80f61ad1c72c6ce35c35c6b0d69d8cd86b4e6703a7474e1d6c3d80d6ad46b4d68f27403969cb46ccd98d99c86ce39c3671ae1b38d701b6ac1af459b0d74e8b360e5ad1ad6839b1d86b2e43a7474e8763b0c1ad3536669b33439c726b8d8d71c0db60f38e9d0cd87674e19b075a3ad0763b0d1d3a3a743a7440
  decide +kernel

theorem pass_llllllrlrrrrlllrrrlrrrrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1b3a63b1d86368db1cce4e67236678c6cce6078366c763cc3b1d81b61b6397272e473398e6720e0e9d16cd69ad06c6b4d68e5a6b4359b6c31acdb6186cd9c366e9d1380dad5a81d3a2d6b4d43635a6a6b4d686ce36d863666e30d9ba64e1b36c9c06dab00
  decide +kernel

theorem pass_llllllrlrrrrlllrrrlrrrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.r.r.r pass_llllllrlrrrrlllrrrlrrrrl pass_llllllrlrrrrlllrrrlrrrrr

theorem pass_llllllrlrrrrlllrrrlrrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.r.r pass_llllllrlrrrrlllrrrlrrrl pass_llllllrlrrrrlllrrrlrrrr

theorem pass_llllllrlrrrrlllrrrlrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.r pass_llllllrlrrrrlllrrrlrrl pass_llllllrlrrrrlllrrrlrrr

theorem pass_llllllrlrrrrlllrrrlr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.r pass_llllllrlrrrrlllrrrlrl pass_llllllrlrrrrlllrrrlrr

theorem pass_llllllrlrrrrlllrrrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l pass_llllllrlrrrrlllrrrll pass_llllllrlrrrrlllrrrlr

theorem pass_llllllrlrrrrlllrrrrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x6d68e36cd69ad071b6ad6831b66b4d6838db5a6b4187b44e3c9c36d368db341c6d69ad1d68380db6a0e6770cf18db619e30e9c74e1d9c38ec701b835a72d1ad399a1b66b4d6838db5a6b41c39b35a6b41c6dad35a0e0d6d368d9b1ccd81c6b5a6b46b4d720e1b3a8da6d1ccd8d99b0370d9ad35a36726ce41c06dab5a06cd8db619e31b6c337186d5a9b50e3cc70dad35a3572d071d9c380dd80
  decide +kernel

theorem pass_llllllrlrrrrlllrrrrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1b6397272e478ce63719cc0e39ad35a397272e41c36ad472e4e5a3719cc6e33981c78d69ad1cb939720e0
  decide +kernel

theorem pass_llllllrlrrrrlllrrrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.r pass_llllllrlrrrrlllrrrrl pass_llllllrlrrrrlllrrrrr

theorem pass_llllllrlrrrrlllrrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r pass_llllllrlrrrrlllrrrl pass_llllllrlrrrrlllrrrr

theorem pass_llllllrlrrrrlllrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r pass_llllllrlrrrrlllrrl pass_llllllrlrrrrlllrrr

theorem pass_llllllrlrrrrlllr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r pass_llllllrlrrrrlllrl pass_llllllrlrrrrlllrr

theorem pass_llllllrlrrrrlll : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l pass_llllllrlrrrrllll pass_llllllrlrrrrlllr

theorem pass_llllllrlrrrrllrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1e2e4e5c8dad5a866da31b68ce4359acd86e586c7533875338d987334e5a36d619b8c6e3390d71c731d3370d6c35b1ae039b560d669cb4d46b671c86e0d669ccd351ab5c71c86e1ad3a380db56a0e5c9a9cb93946ccd3535a7471a9a86e0
  decide +kernel

theorem pass_llllllrlrrrrllrrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1cb939723b619e26e2f10dad1d1c7331d338d61ad358f19c9cb90e5c9ad8dc35c70370d66ac6e586c3669cb4d46b99c86c6b4e380dd0
  decide +kernel

theorem pass_llllllrlrrrrllrrrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1cd5a9cb4e5a0
  decide +kernel

theorem pass_llllllrlrrrrllrrrrlll : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.r.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x6dac38dc63719cc39acd635a6b41c6d66b34386d66b4d60e36d6183a66d86b61ad8d7072e4f1e0db0e6ce98372c66da0d731c6da1ccd80da6ad4e5a6b40e5a6b46ec33663719c86e38e4e66c6b86b8e06da0
  decide +kernel

theorem pass_llllllrlrrrrllrrrrllr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.r.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x6d69ad35838db58636cd66871ba30e7935a3c9e41c6d66b1cb9396838735a6b47935c838db34e5a6b41c0d678e61d1cd674c1d336d06e58e36d58399b81d63c3b1d83c64d9b1d3a239c726b8d8d71c1ae9c721b3566b4d680f1ce1d63ae06cf1e06d8e99d3a072cd9c7383cb0e6b5600dab1cb4d68d97272d03719c9cce46d66b35838db618dad6866e8c1b3635c35b1c35cce471b6c1ccdc1d8cdc366c07366b4d40
  decide +kernel

theorem pass_llllllrlrrrrllrrrrll : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.r.r.r.r.l.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.r.r.r.r.l.l pass_llllllrlrrrrllrrrrlll pass_llllllrlrrrrllrrrrllr

theorem pass_llllllrlrrrrllrrrrlr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x7334e668dd19cc6cce60d6c71e387337435b0d6e1ae039b356a0d69cb4d61b39c721b8359ac6ccd399a1cb935b1c78e06da1ad668dca360
  decide +kernel

theorem pass_llllllrlrrrrllrrrrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.r.r.r.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.r.r.r.r.l pass_llllllrlrrrrllrrrrll pass_llllllrlrrrrllrrrrlr

theorem pass_llllllrlrrrrllrrrrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1db0cf13b19e236ad4d69ad071b5ab50c6d59ad35a0e36d5860
  decide +kernel

theorem pass_llllllrlrrrrllrrrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.r.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.r.r.r.r pass_llllllrlrrrrllrrrrl pass_llllllrlrrrrllrrrrr

theorem pass_llllllrlrrrrllrrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.r.r.r pass_llllllrlrrrrllrrrl pass_llllllrlrrrrllrrrr

theorem pass_llllllrlrrrrllrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.r.r pass_llllllrlrrrrllrrl pass_llllllrlrrrrllrrr

theorem pass_llllllrlrrrrllr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.r pass_llllllrlrrrrllrl pass_llllllrlrrrrllrr

theorem pass_llllllrlrrrrll : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l pass_llllllrlrrrrlll pass_llllllrlrrrrllr

theorem pass_llllllrlrrrrlr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1b66ad433b18db56a19d8c3672d3968d9b1cce606c6d9b50f06ce5a72d1d8ce63b19cc0de0e6cd5a8780
  decide +kernel

theorem pass_llllllrlrrrrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l pass_llllllrlrrrrll pass_llllllrlrrrrlr

theorem pass_llllllrlrrrrrllll : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x7636c3ce1b6703c7875a36b40e7474db073a3a6d6039b1ae71cc1b3659ce34c1b8dccd0e6b606b68ec371b436c761b381b2f878763a1e38e703671ce398d64e71b1a83978e398e71b06cd59b03669b361b91cccd61b3635a1b5a363666c39c6c06e58cd9ac6d0ec66ce0e99b31d3343a666c6cd1ad2cd8d61b3363668d69a1b34d3663669a680
  decide +kernel

theorem pass_llllllrlrrrrrlllrlll : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x7760ee963a0f3a1e983b3661d99a1d668ea0e9d1d38752c3669b4da369399d8c6b986b62366c35a6cd3706b4d6c1f18cf4c635a71b4da0e99d31ad81d6c33ad181b8d8d69b1ad2cd6c58d681b6b0d8d69d1a6c6c6b4d59acd435a743d4630e6b1b86b33a59a6073a36366c399b1ad836669e346ae61ab668e80f4e1e61d38753a3474b361b363635a59ad8b1ad0d99b4c399b31b0d669d2cd3586b51ad48d6cc71a74b03cc74749d2c6cd1b8d8d6cc35b135b1d18d6c59a1b34d63569ac0
  decide +kernel

theorem pass_llllllrlrrrrrlllrllr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x72cec7474e0e8d9af1e0d78c1af2c741aec7437306acec76163cb1d1b8e39c3671b386ce360ec71cc6cdb0d903678f0b1cce59b2c6ad01d8e8e9d0d66b5cc61acd7300d74e39871b98db0db13a672cd9635a1b3661b36623a59ae63340dce3919b98ec3b1366cb1ad986b588e95acb076335a740
  decide +kernel

theorem pass_llllllrlrrrrrlllrll : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l pass_llllllrlrrrrrlllrlll pass_llllllrlrrrrrlllrllr

theorem pass_llllllrlrrrrrlllrlrll : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1bb0de0e79b073b039c7a3d035cb371c7236c1ad69c1b3698d687965a8eac35a983b8770763c1d9b0ed83b1e0763b0e743cc7661d3a0738d8d93c6e86e1ad88d9ad2c35a6a6cce63666c1d8cd69ac6b20d72c6d1ad58d6835a6c6b535a1b360e71c726c6c9ce39c35939c723c646b34d669ac1accd69a3680dc6c738e7072e70798e8d668e9987334e71a365b34366731a99ab52c0
  decide +kernel

theorem pass_llllllrlrrrrrlllrlrlrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x72e70badcb07741d9d0ecc1f23d0f470365b26d1b37199b8e390d9ccd8d93c71b1b20dad1b5a0dc6b46e35a1cce60d6cb346ce9c6c726cb0758dad06cd366b0d680
  decide +kernel
