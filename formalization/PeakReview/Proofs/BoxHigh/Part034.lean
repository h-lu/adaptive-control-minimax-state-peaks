module

public import PeakReview.Proofs.BoxHigh.Part033

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7439 leaves, numbered 264186 through 271624 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrllllrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.l.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1af1b1cdc0e6e1bc1b34d9ac0e7871cd35a399b074d39a366c356b40ee31cce66c6cd81b66c730e6c71b2d035a6cd471c9ad68b1cd358d9b0da8d5a93659c6c836729ccd86c6d49ad359a3391b3639b0d66c8d69b270d99a6c6c86ad5a0dc6c7361acd8d986b36366361b34d4d8d987335635668d99b06cb35359a6b06cb356359a6b0da0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrllllrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.l.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1b8f0d66cd0d69b3470d9b1b3c686d61ad688f1c6cd8d9cd06cd8e6c36b078d8e6ec0d5a6ce58366a6d3561b03569b52ce5839669ab5a2d36961c39669ad365871b26b39668ce476364d668e9b1cd0d5ab435a6b346359ac6b361b51b521ab5a1ace59a30
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrllllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.l.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.l.l.r.r.l.l pass_llllrrrrrrllrlrlrrlrlrrrrrrllllrrlll pass_llllrrrrrrllrlrlrrlrlrrrrrrllllrrllr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrllllrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.l.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x6e6f8c1ce0e7a1e1de1e0f19b36367340d6ce68f1b06e398e70d5a6cd80e9b9b1ce079c70f19b33500f19d378d8dc0ee31e33669a837473b01bb8c3a6e69a0f1bb039c786cd8d9a1b363668d586cd34d6359a1ad58d668d99b00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrllllrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.l.l.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x73771c0e7a0d7a39c39bb01cde0e7a0d9cb1e3936581cdd0dc3b1b89cce364798d70da6b03b1ac6b68da473b0e9ac1ad3659a81e7a1e0dc6763539a8dc736035b8e6c3c6c1b8dc39c3669ac6cd803bd0dc1e38f1a6c6cf1b2078cde1d63646ec3a6c0dd87935c1e8dc1b2cd4d669ac0798d6ec3a6c39b80dcdc3c1cf0e39a6b1b3601b4d963b1a9ce436a36b44e59a6cb35871b237874d46e39c1ab4d66b072cd359ac386cd358d9b0d5a8d66b180
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrllllrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.l.l.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x7337c707c70e66cda39b01ec3a79bc1bd003d1d3cd8dc0737c701ccd9a6cd83669cd86c39b1cd86b35a1ad366a3835cd8e6c1cd8dc359b341bd0f0d9cb1e34da0d9b1b39a1b500
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrllllrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.l.l.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.l.l.r.r.l.r.r pass_llllrrrrrrllrlrlrrlrlrrrrrrllllrrlrrl pass_llllrrrrrrllrlrlrrlrlrrrrrrllllrrlrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrllllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.l.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.l.l.r.r.l.r pass_llllrrrrrrllrlrlrrlrlrrrrrrllllrrlrl pass_llllrrrrrrllrlrlrrlrlrrrrrrllllrrlrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrllllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.l.l.r.r.l pass_llllrrrrrrllrlrlrrlrlrrrrrrllllrrll pass_llllrrrrrrllrlrlrrlrlrrrrrrllllrrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrllllrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.l.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1cb771e07c635bb0e9ac3c6c07a379c700de61d3cdc3701cdd078ce67391b8e9a83678d478e706b3966837473873c1b2cd639a6b06b4d639a6b0da8378d8e70738f0d9b1b36078cd9b1b30d9b1cd1ab00e6e8786f1b86e0e7878734d6366c0f19b3636686cd8e68d99a0f26b669a1d6359a07c639738d8e6c0dcd8e61cd8e3669a839e661d8d6c0e69b1b361ad3646cd364e1b33536364734d358d668d99b00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrllllrrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.l.l.r.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1e38e99e3646ec3b87330378763647b0e9e06ad3659cb0379874eb6073760738ce4da58d6c6d26b33506b8d9366c6723ac6ccc6b4d4356b40d6f30e9d839b81cdd839e0d71c9b2c74d4d9a06e38e9ac6cd8738d83a6c7361b8d86b35359b00d69cb346726d62c6cb4d96369a9b3436a36b44d669acd871b20
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrllllrrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.l.l.r.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1bb8f03e3873375c1e70e66d41bcc3a7580379873cdc3c039bb06f41e3937163b86c9cce3641d8d9359c8e9e1da35c4356ad0798d6d0ed3986cdc3837670798d6c0d96729b4e4ce4d960db166cb1cce364d99a1b41e33cc6b61d635986ec3a6b03761d8d706e8e706d2ce58d99a6b03d1b873c1b34d4d9a39a6b06d358d9a39b1b0d69acd00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrllllrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.l.l.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.l.l.r.r.r.l.r.l pass_llllrrrrrrllrlrlrrlrlrrrrrrllllrrrlrll pass_llllrrrrrrllrlrlrrlrlrrrrrrllllrrrlrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrllllrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.l.l.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1b8f0f8e1ccd9b1cd81ad9d31cde039b1cdd81ab4d9cb01d3cd8e6f00f3760de81b8f0f1c9ab474cec6c803a79b1ce079f06e0dc786cd6399b406ee3c0f8e1ccd9d8d47a3a7801cd8e6c36b0d5ad1366a6d3561c6d239e1b86cd366ac1b34d9b0d874cf1c8de1d8d4356ad0d69cb35180
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrllllrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.l.l.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.l.l.r.r.r.l.r pass_llllrrrrrrllrlrlrrlrlrrrrrrllllrrrlrl pass_llllrrrrrrllrlrlrrlrlrrrrrrllllrrrlrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrllllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.l.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.l.l.r.r.r.l pass_llllrrrrrrllrlrlrrlrlrrrrrrllllrrrll pass_llllrrrrrrllrlrlrrlrlrrrrrrllllrrrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrllllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1be383cc6b79874dcdd9c0e7a01cdf1803d1bb8c0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrllllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.l.l.r.r.r pass_llllrrrrrrllrlrlrrlrlrrrrrrllllrrrl pass_llllrrrrrrllrlrlrrlrlrrrrrrllllrrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.l.l.r.r pass_llllrrrrrrllrlrlrrlrlrrrrrrllllrrl pass_llllrrrrrrllrlrlrrlrlrrrrrrllllrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.l.l.r pass_llllrrrrrrllrlrlrrlrlrrrrrrllllrl pass_llllrrrrrrllrlrlrrlrlrrrrrrllllrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.l.l pass_llllrrrrrrllrlrlrrlrlrrrrrrlllll pass_llllrrrrrrllrlrlrrlrlrrrrrrllllr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x798d7a3a79ba1b80e6e80dcdd0e6e073c3c3e31cce79e8781f18d6e39a39b01e8ddc601bd1bb8c1cf039ba1e1b9b1b839c71b34d4399b2c6cb4d83a6b61d358073cf0f0378f06e371ce1b8d800ec739b8737806ce6f07376037873707378f0378dc1e3c366c6cd03b1b71cd0739b1c8f1a6ac00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.l pass_llllrrrrrrllrlrlrrlrlrrrrrrllll pass_llllrrrrrrllrlrlrrlrlrrrrrrlllr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x6f1e0dc6e39bc780de1d8dbc39b0039e1bc3b1b6e1cd80dd8770d9cd8e6c01ce79e0371cde3c0378de078f0dc7361b8d81e3c39c6c73360dc7346cd86b3636681ce6c7360f1b86cd8d9a0dc7361b34d46cd3535600
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrllrlrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.r.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x79e1e0f1c74d6cd343cb1b360dd874d80e786ec3b1b0dc736078e70f1cd835a6b1b346cd3580
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrllrlrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.r.l.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x73743c378dc37073c38e6c6cd1ccd81cce66c6cd8366c7361b335074d6cd8e43ccc733603e31adc73473606e6c6e0e71e1b34d906f38e0e9ad6073639a366c359b1b34359b1b346ccd0d9a6c9ab1ab30e6c71ab1ab346cd3580
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrllrlrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.r.l.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x72e79e1e07c635bb0e9b43c6e01e8ddc603791cf3743c073741e33cc6b669cc1e698d99b06ec3a6c0e79c70798d6ac1e8dd0736398d8d93599a35a6b1b340f46e873c1ad8d98d66c39b1ac1b6366359b0e6c6d0d69ac6b360378dc37073c38e6c6b1b36073399b1b34366c7346cd3500
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrllrlrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.r.l.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.r.l.r.l.l.l.r pass_llllrrrrrrllrlrlrrlrlrrrrrrllrlrlllrl pass_llllrrrrrrllrlrlrrlrlrrrrrrllrlrlllrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrllrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.r.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.r.l.r.l.l.l pass_llllrrrrrrllrlrlrrlrlrrrrrrllrlrllll pass_llllrrrrrrllrlrlrrlrlrrrrrrllrlrlllr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrllrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1e8ddc60e6ec0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrllrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.r.l.r.l.l pass_llllrrrrrrllrlrlrrlrlrrrrrrllrlrlll pass_llllrrrrrrllrlrlrrlrlrrrrrrllrlrllr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrllrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x6e37c61d37a3771839e01b8e6f1e00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.r.l.r.l pass_llllrrrrrrllrlrlrrlrlrrrrrrllrlrll pass_llllrrrrrrllrlrlrrlrlrrrrrrllrlrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x771e0f19d3cde60de80f3d0f078e3cc6bd1bb41cde70079be381cf40e7a1e1d9e0e71c399ad686b3688f31ad5a1e668e666c01bcf43c0f8c6b75874d61e37000df1874de8ddc60e7800
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.r.l.r pass_llllrrrrrrllrlrlrrlrlrrrrrrllrlrl pass_llllrrrrrrllrlrlrrlrlrrrrrrllrlrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.r.l pass_llllrrrrrrllrlrlrrlrlrrrrrrllrll pass_llllrrrrrrllrlrlrrlrlrrrrrrllrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1b760e6ec0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.r pass_llllrrrrrrllrlrlrrlrlrrrrrrllrl pass_llllrrrrrrllrlrlrrlrlrrrrrrllrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.l pass_llllrrrrrrllrlrlrrlrlrrrrrrlll pass_llllrrrrrrllrlrlrrlrlrrrrrrllr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrlrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x6cdf1874dba39e71c0e7a01b8e6f1e00f46f3c381cdd81ccdf1c1e635b34e6c07a39e71e00f46f38dc07379073356b4369cd18e6c7361b51b5a23cd8e70738dc36a1e335a6a3669a700e6e8786e6c73839b1e1ad36683c66cd3646cd8e4d83cc6b561d6359a07718f19b34d9b035b36398736363560e7961d8d6835a6cd1c726acb472d36364d6680f3d0f06e38f8c6b561b636686e8e6c073c3747361b8e683d1b873986b36358d9a6c00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrlrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x7c78399bbd0f03b8f078e375b0767839c6c1bce0f31ad9cd0037c7074d7a379c7039e800
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.r.l.l.l pass_llllrrrrrrllrlrlrrlrlrrrrrrlrllll pass_llllrrrrrrllrlrlrrlrlrrrrrrlrlllr
