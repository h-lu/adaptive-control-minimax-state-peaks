module

public import PeakReview.Proofs.BoxHigh.Part105

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7611 leaves, numbered 820953 through 828563 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrrrrrlllrlllllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x6cd8d935b471c8e6e1b35a1b368e1b358e69ab0dac36b1835a72cd60d69cb3586c36a666cb1ad3966b0d8d9356b471c86ad686ad68e0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrlllllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.r.l.l pass_llllrrrrrrllrlrrrrrlllrlllllrlll pass_llllrrrrrrllrlrrrrrlllrlllllrllr

theorem pass_llllrrrrrrllrlrrrrrlllrlllllrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1df07d03f071b3963c726b340fa1c7636635b1b23761e6399c07634ec723d8763670359a6cb39603cc6b71d8d91e8de01af474db073740f46ec1cf41ae3936668eb1b31ad34035672c76364d71c86ad686b5a386b34d9672c36a3691bc3b1b23761d35b03966b1b334d960e59a6b336586d60e66c6c9ad38e4758d670d69a86b4e59ac1ad39668d80
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrlllllrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x6fe8780fc83e8e9d839bcc07a3760de83599b2c76364d9c7206f983c3b386b8e1ccdb0da61d35b60ecf06cf0d80ec6ce1ada3691bb43b38738d81cb3636c669b2c0771e0f1c74f0ee1b8c3761e635b00f19bce0f31ad9b40f46ec06f30e9ad683c6e8399b1b26cd8e391b668d99c366c6cc00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrlllllrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.r.l.r.l.l pass_llllrrrrrrllrlrrrrrlllrlllllrlrlll pass_llllrrrrrrllrlrrrrrlllrlllllrlrllr

theorem pass_llllrrrrrrllrlrrrrrlllrlllllrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1f9874d73c723c6e01be7b07803f3701fe1c06b6c7360e6e1b58378d1e386b4d66b06b4d9b0d83cd8de06e3e0d69b3581bd0f0e69ab1d33c720e66ac6cf1c86b35a00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrlllllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.r.l.r.l pass_llllrrrrrrllrlrrrrrlllrlllllrlrll pass_llllrrrrrrllrlrrrrrlllrlllllrlrlr

theorem pass_llllrrrrrrllrlrrrrrlllrlllllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1f8770d9b607b83cf81b8db1cd803f07dc07639371c7239b86e387370da8da603d8798ee376301e8fe1d8d706f7001ce369cd60e6d86d0e731ce3b1b21ad359a1ad359a360e67634d71c8f8763641ce68f87636435a72cd81ec3cc73383d1bae03659cb1ad8d935b1c720d9672c6b8e4dc6686b5a01dc366c39c6cd9a1b368e0ee3730738da6cd06f0fb03672c78e4d99a0e6c78cd961ad680da59cb1ad359a36364d6b471c80
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrlllllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.r.l.r pass_llllrrrrrrllrlrrrrrlllrlllllrlrl pass_llllrrrrrrllrlrrrrrlllrlllllrlrr

theorem pass_llllrrrrrrllrlrrrrrlllrlllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.r.l pass_llllrrrrrrllrlrrrrrlllrlllllrll pass_llllrrrrrrllrlrrrrrlllrlllllrlr

theorem pass_llllrrrrrrllrlrrrrrlllrlllllrrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.r.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x6b8e39369635b46d26ce36364359b34359ad1c39672c6b68e3936961b586d630f3873361ccd6d0d6d1c1d36cd83b8f06e3c36b01b2ce58d9b1c726d63341b2ce58d9b1c726d4b0dad0734dc36a36a4d69b361b1b23c66b4d9b06b4e6c361cd8d8d5a3567035a6cb3960d69b2ce586c0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrlllllrrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.r.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x1ccddc1e635b41e8dd9c03d874d6c1cde606ce34da58ed1b2738d8e40e6f8e073d06b69b0d9b1c371c6b5a1b5a30f31ccd6d06b9a7360e69ce1b407670d9c70f19b61b630f31adb41ae69b8366e1b03966b1ada38d369603cdd0dc1cf0f0f31ccd86b5b0d6c706eb83b8e1ce36a01b8ce9e66e0771c3719ad36681be30e9b9a60376781f18e66b4e681ba39e6606cf0da36935a6cd1b1c8e5ad39a1b4e6361cccd6359c00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrlllllrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.r.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.r.r.l.l.l.l pass_llllrrrrrrllrlrrrrrlllrlllllrrlllll pass_llllrrrrrrllrlrrrrrlllrlllllrrllllr

theorem pass_llllrrrrrrllrlrrrrrlllrlllllrrlllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.r.r.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x6b9be381cf40e6f306f076783671b0e66b3686b368e0f31ad9b41ae6c6e0e6c6e1b58039e878798e66cd8e6c0d73639e073639e0d69b3580e79c781f18e66cd8e6807635cd8e703736370738f0d69b3603771874d6cd8e6039b1cd86d61b58c6b4d9b0d8d91b8e35a6cd835a6cd86c366c7346b351acd4e00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrlllllrrlllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.r.r.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1e38dd6c1dc70e71b506f30e9ada6e00dd70798e66d07a3767806b8e39369635b61b631b4dc363640dd1d3ce3701cdf1c07335a7360da7361b0e6c6e1ab5a1ad68e0ee3c1b8f0d66b41e38d9b1b360d9b1cd86d601ada730da6c6c39c786b5a1ad68e0ee3878e356b41ccd9a7360e69cd86d40d9672c6ad68e3936a580
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrlllllrrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.r.r.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.r.r.l.l.l.r.l pass_llllrrrrrrllrlrrrrrlllrlllllrrlllrll pass_llllrrrrrrllrlrrrrrlllrlllllrrlllrlr

theorem pass_llllrrrrrrllrlrrrrrlllrlllllrrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.r.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x7e383cc6bd1bb8f01cde600f46ee380
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrlllllrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.r.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.r.r.l.l.l.r pass_llllrrrrrrllrlrrrrrlllrlllllrrlllrl pass_llllrrrrrrllrlrrrrrlllrlllllrrlllrr

theorem pass_llllrrrrrrllrlrrrrrlllrlllllrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.r.r.l.l.l pass_llllrrrrrrllrlrrrrrlllrlllllrrllll pass_llllrrrrrrllrlrrrrrlllrlllllrrlllr

theorem pass_llllrrrrrrllrlrrrrrlllrlllllrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x6ba79bc1cf4079e86e0de8787636635b1b23761e70e67007b8e0f31ccde61d3b607379800f7c1e07c783c674d4f1c8dd874d7007cc3a79bb073d0073e0dc3672c78e4d6683672c734e686b5a0e9a9d8d91bb0ec6ce06cd3659cb06cd3659cb0d83c71b8ec6c8f46f01b8ec6a3d1bc0d669ab39607a377039bb035c726e334770dc6399b1b20d71c9b8cc7636635b1b21ad359a00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrlllllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.r.r.l.l pass_llllrrrrrrllrlrrrrrlllrlllllrrlll pass_llllrrrrrrllrlrrrrrlllrlllllrrllr

theorem pass_llllrrrrrrllrlrrrrrlllrlllllrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1bb1a3d1ec0e59b1acd36583669b36586d60ec726b8e391d70dc70e66d1b486b4e59ac1ad3966c360fcc1e1d8d9399c723a6b8770dc6076364d71c8e9e1dc371835a72cd6074d6d83b3c1b38d8379874d6cd80db19a6cb1ce368d9366d1c720da666cb1ccd8d9366c71c86b35a036b19a6cb1ad3966b0d8d9359ad1c720
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrlllllrrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.r.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1d3c3b86e30f61d35b03966b1b334da583966b1b334d961b58399b1b26cd8e391d9b0d9c70dc71b5a1b6306b4e59ac1ad3966b0d839bb381bd0768da4d9c6c723cc73361ad6c35b1c076364e71c723cc6b61ad6c35b1c0d69b2ce581e6399ada0d734dc1cd370da0dd9e07c70e66b4e680d6d1c69b4b1ccf0da36935a6cd1b1b20db4669b2c6ce368da4d69cd1c721acd680
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrlllllrrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.r.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1d3f0ee1b30f61d3b00fcc3a6b66c0e6f8e01e8e9d6c0df30399b1b26b638e47670d9c70e66d86d8c03e7cc1e077a1e0f1c74d6d83b3706cf0d837670798e66b4e6800
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrlllllrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.r.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.r.r.l.r.l.r pass_llllrrrrrrllrlrrrrrlllrlllllrrlrlrl pass_llllrrrrrrllrlrrrrrlllrlllllrrlrlrr

theorem pass_llllrrrrrrllrlrrrrrlllrlllllrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.r.r.l.r.l pass_llllrrrrrrllrlrrrrrlllrlllllrrlrll pass_llllrrrrrrllrlrrrrrlllrlllllrrlrlr

theorem pass_llllrrrrrrllrlrrrrrlllrlllllrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x7e60e3b8fc0738da6cd607d0e39a6cb1d353c720e66b1cf1c86b35a07c70e673363c74d40d7b0ec6b83d1bb01f0e9ac39bb03659cb1e39365803b879c1db1cf1c839b86cd681d3b636c0f8dc37b01bc3e8359ac734d9601b36c36364d66b471c8e6c73a6a1acd9a1acd9a3872cd63c726cb0dac36b180
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrlllllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.r.r.l.r pass_llllrrrrrrllrlrrrrrlllrlllllrrlrl pass_llllrrrrrrllrlrrrrrlllrlllllrrlrr

theorem pass_llllrrrrrrllrlrrrrrlllrlllllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.r.r.l pass_llllrrrrrrllrlrrrrrlllrlllllrrll pass_llllrrrrrrllrlrrrrrlllrlllllrrlr

theorem pass_llllrrrrrrllrlrrrrrlllrlllllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1ff1f8077b81f40fc1c78e4dc668ec6ce1ada36407f4383cc6b761d9c39c6c1f30e9ad6c000fe8f9bcc1b80df8c00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrlllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.r.r pass_llllrrrrrrllrlrrrrrlllrlllllrrl pass_llllrrrrrrllrlrrrrrlllrlllllrrr

theorem pass_llllrrrrrrllrlrrrrrlllrlllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.r pass_llllrrrrrrllrlrrrrrlllrlllllrl pass_llllrrrrrrllrlrrrrrlllrlllllrr

theorem pass_llllrrrrrrllrlrrrrrlllrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.l pass_llllrrrrrrllrlrrrrrlllrllllll pass_llllrrrrrrllrlrrrrrlllrlllllr

theorem pass_llllrrrrrrllrlrrrrrlllrllllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x733963b1cc6e36364356b3435a6cd1c3956b68e393ac5a19d48f386e361cdc359ad0d6d1c1db1cf1c839b86cd68376361f0f386cd81cb358dc71a6cb06cd8e69b2c36b01b2ce58d69b346c726d68e341b2ce58d9b471c9b58cd0d6b41b363666cb0dac36b18d69cb3586c6c8d9b1b26b68e391ccd9b435b470e6c7361b5a1b58c1ad39672c1ad3966b0d86d6334d9635a6cd86c6c9acd68e390d69b34359ad1c0d666d2cd960d669b2ce58740d5ab5a2e4e50
  decide +kernel
