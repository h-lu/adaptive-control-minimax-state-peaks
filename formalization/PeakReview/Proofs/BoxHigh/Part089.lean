module

public import PeakReview.Proofs.BoxHigh.Part088

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7784 leaves, numbered 689978 through 697761 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x733c6c9b8b90cdac4f2a58d9b61b8e1cdc36a36c4738db1cd68371bc61b5839e391e3b0db86e381ad3966a1b34e59cb0e06acda59cb06cb358d6b46726d2c386b4d66b0e393a96366726d2c7370da369369b3471c86d61ab5a31cb34dad169b2c38da43a8d5cb34438
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x72adb17269cd8f1a7390ea356b44e596d8b39617217549ea9528
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrllrrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x752ae59a6ad68b4da5871b49e598b0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrllrrrlllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x74f3639e340f8f1a8f46f01f0e98dec0e59a6ce580fc6c73d8079ee07d03e87878d9366723b1ae1da36c40366c7368746d626ad9672c2e473a6a39bc0d69acd4359a6ce5870e726e2c76371399c6c86b5a1ab568c0dc6e61ad686cd9a31acd639c9b2c368da91be0fa0d9a9ce4d960d9cb1e3935686d43b1b26b8d91bc3ae1ae306b4e59a1ad3659cb0e06ad9672c0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrllrrrlllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x7d838f386e361cf0d6b4369cd1c1f1e0e71b4d9a0e66cd8d9b073639cd0da80ec73706b9b60e71b074ecdb03cd8e6c1b98dc359b3406d2ce58da7361c6c9ad68b40
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrllrrrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.l pass_llllrrrrrrllrlrrrrllrrrlllrll pass_llllrrrrrrllrlrrrrllrrrlllrlr

theorem pass_llllrrrrrrllrlrrrrllrrrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x73f039a76393671b20dcc7c36c6c86b59a0e6e4770d9b60d6b9b06cde343a81ed169a1cb339c71b26b5a2e430
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrllrrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r pass_llllrrrrrrllrlrrrrllrrrlllrl pass_llllrrrrrrllrlrrrrllrrrlllrr

theorem pass_llllrrrrrrllrlrrrrllrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l pass_llllrrrrrrllrlrrrrllrrrllll pass_llllrrrrrrllrlrrrrllrrrlllr

theorem pass_llllrrrrrrllrlrrrrllrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.r.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1cf878d0ea8d73393944d6e4e51723e61d3ae6c06f9b1b8073c38ec4f258e66b4d9a1cd39b0e1cd8e6c3a8d5ad1075b439b18db1ce1d1b588f3639b06e370da86e3c35a6cd43669b361c0d5b2ce5075cd8399b8750d9e1d1b6688ee3c1e3c366a7339c81e38d9a6f0f1c8371b91ec3a7a07716680d6adc9a8ba9394356cd45c9a9ccd8d9e36436b4356ad139666b3936c585d4860
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrllrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.r.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x7b3c7b803cfb8073ec0d9db0dc70dc67480fee3c07f1c01fe3c07e60399f1e0f1c6cd366c0e66cd366e41cdc8f874d60f2a0f8c6b678e47c3a607d874f07375c039bb073e606acd963c6c9ce339000
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrllrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.r.r.r.l.l.r pass_llllrrrrrrllrlrrrrllrrrllrl pass_llllrrrrrrllrlrrrrllrrrllrr

theorem pass_llllrrrrrrllrlrrrrllrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.r.r.r.l.l pass_llllrrrrrrllrlrrrrllrrrlll pass_llllrrrrrrllrlrrrrllrrrllr

theorem pass_llllrrrrrrllrlrrrrllrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1ec79b81dcf20e6e61d41e63b63e1d8d903f0ee1b8c3e7079e0f1c6d407c3b1b60f61d3b4e680e59cb1ce38d935b45a00f7079f0371b39b01f37c03bd83f3807c3ec0f19cce4770d9c371b46d8806e3a36d135b3585c8dc6f1b81ad3966a1cd369cb0e1ce4d963b46e27370e36436b0d5ab440
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.r.r.r.l pass_llllrrrrrrllrlrrrrllrrrll pass_llllrrrrrrllrlrrrrllrrrlr

theorem pass_llllrrrrrrllrlrrrrllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x778e839f0f1ce06e5a6839f0f1ce07591ae71b89e2d08
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.r.r.r pass_llllrrrrrrllrlrrrrllrrrl pass_llllrrrrrrllrlrrrrllrrrr

theorem pass_llllrrrrrrllrlrrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.r.r pass_llllrrrrrrllrlrrrrllrrl pass_llllrrrrrrllrlrrrrllrrr

theorem pass_llllrrrrrrllrlrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.r pass_llllrrrrrrllrlrrrrllrl pass_llllrrrrrrllrlrrrrllrr

theorem pass_llllrrrrrrllrlrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l pass_llllrrrrrrllrlrrrrlll pass_llllrrrrrrllrlrrrrllr

theorem pass_llllrrrrrrllrlrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1af26b0bca93a94
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.l pass_llllrrrrrrllrlrrrrll pass_llllrrrrrrllrlrrrrlr

theorem pass_llllrrrrrrllrlrrrrrllllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1e54
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllllllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1cb3536b19a6cb0ea36a4dcb35168d69b2ce586c6c9acd68e391acd68e393658d969b1b31b334359ab4359ab470d59ac6cd361b586d6306b4e59a86b4e59a8d86d6334d9635a6cc6c6c9accd0d6b4356b460f2a356cb3584
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllllllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1b2ce58d66b471c9b52c3a8
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllllllrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x6cb34d5ad19c9b4b0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllllllrlrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.l.r.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1b3638e4dac58e66d86d8c6d39c3636435a6b3435a6b3470d9672c6b35a38e4dac586d61b58c3b3706cf0d86e38d66b4359ad1c1f1c399ace683673639b073639b0dac06cb39635a6cd1c726d63341b2ce58d9cd1c726d633436b41b3639b0dac36b18d69b3586c6c8e6c6e1ad366c1ad366c361cd3639b0d66b0d66a70359a6cb3960d669b2ce586c0e59ac6d68cd36583966b1b5a334d961b50
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllllllrlrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.l.r.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x7a37839bb035672c78e4d99a0d59cb1e39359a1ad683b86cc733636474ec3b386ce381acd3659cb06b34d9672c360dc71d358ed1b23761e635c074e3b1b23761d35c0d669b2ce581bcc3a6b6c0e6ece039c71c9b68cd1ad6c35b18d9e1b1b20e671c9b6334770dc639c6c6c86b4d6680d6b4669b2c6b34d9672c368da4d69acd1c720d6b4669b2c6b34d9672c368da4d69acd1c721ab5a0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllllllrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.l.r.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.l.r.l.r.r.r.l pass_llllrrrrrrllrlrrrrrlllllllrlrrrll pass_llllrrrrrrllrlrrrrrlllllllrlrrrlr

theorem pass_llllrrrrrrllrlrrrrrlllllllrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.l.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1ad3672c36364d66b471c8e69b1b8ec6c86b4d6686b4d668e1b2ce58d71c9b2c36b436b460d69cb35835a72cd61b0dac669b2c6b4d9672c36364d66b471c86ad686ad68e0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllllllrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.l.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.l.r.l.r.r.r pass_llllrrrrrrllrlrrrrrlllllllrlrrrl pass_llllrrrrrrllrlrrrrrlllllllrlrrrr

theorem pass_llllrrrrrrllrlrrrrrlllllllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.l.r.l.r.r pass_llllrrrrrrllrlrrrrrlllllllrlrrl pass_llllrrrrrrllrlrrrrrlllllllrlrrr

theorem pass_llllrrrrrrllrlrrrrrlllllllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.l.r.l.r pass_llllrrrrrrllrlrrrrrlllllllrlrl pass_llllrrrrrrllrlrrrrrlllllllrlrr

theorem pass_llllrrrrrrllrlrrrrrlllllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.l.r.l pass_llllrrrrrrllrlrrrrrlllllllrll pass_llllrrrrrrllrlrrrrrlllllllrlr

theorem pass_llllrrrrrrllrlrrrrrlllllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x758b34e59b1b6334d961d46d626ae59a8b90e3aa4f2a58
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.l.r pass_llllrrrrrrllrlrrrrrlllllllrl pass_llllrrrrrrllrlrrrrrlllllllrr

theorem pass_llllrrrrrrllrlrrrrrlllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.l pass_llllrrrrrrllrlrrrrrllllllll pass_llllrrrrrrllrlrrrrrlllllllr

theorem pass_llllrrrrrrllrlrrrrrllllllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x6ad5758b34d5a6b361b1b26ad63390e3ac4f2b1617527528b4
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x6adad169ca2
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1e54
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrllrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.l.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1b58b353569b3961b1b26b3568e390ea36b44dd62cd45a3c69ab46e3b1b21acd686b359a386cb396399c726da2d0dac36b11bb0f31ae0f46ee03659cb1ae3936c5a0d9672c78e4d719a1b5835b61ad8c6cf0d8da4767839c6c399ad39a1b4e68e06b4d9672c1acd369672c36072cd36b166cb072cd4dad169b2c3686ad3659cb0d8d9359ab471c8d69b3471c9b5a2d1cd8e6c36b436b463669b361b1b21acd686b3568e1b2ce58d5a71c9ab436b0dac435cb3435a72cd1c0f2b0d56d2ce584
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrllrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x6d4b39635a72cd61c6c9ad68cd0eb0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrllrrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.l.l.r.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1cb34d69cb3471c9b5a2d0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrllrrrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.l.l.r.r.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x6ecf03e3878cd66cd0379874d73639c0369b86c6c9acd68e391ccd66d0d673470e6c7361b586d620d9c6c6d26b4e68e391ada734369cc70e6c6e1b5a1ad68c1ad39668399b3639b073639b0dac1cd8e7835a6cd60d9a6cd86c1e6c6e0dc786cd366c0dc71ccda371d8d906ce68dc74d4359ab406d62cd9635a6cd86c6c9acd68e3906d68cd3658d9a6cd86c6d26b4d668e390d6b40
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrllrrrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.l.l.r.r.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x7670d9c70f1c6d61b688f31adb41ada73839a6e1b039669b62cd960e59a9b6334d961b4369cd86c6c9acd68e391b8f0d66b435a6cd1c366c7361b586d621ab96686b4e59a8e0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrllrrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.l.l.r.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.l.l.r.r.r.l.r.r.r pass_llllrrrrrrllrlrrrrrllllllrllrrrlrrrl pass_llllrrrrrrllrlrrrrrllllllrllrrrlrrrr

theorem pass_llllrrrrrrllrlrrrrrllllllrllrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.l.l.r.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.l.l.r.r.r.l.r.r pass_llllrrrrrrllrlrrrrrllllllrllrrrlrrl pass_llllrrrrrrllrlrrrrrllllllrllrrrlrrr

theorem pass_llllrrrrrrllrlrrrrrllllllrllrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.l.l.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.l.l.r.r.r.l.r pass_llllrrrrrrllrlrrrrrllllllrllrrrlrl pass_llllrrrrrrllrlrrrrrllllllrllrrrlrr

theorem pass_llllrrrrrrllrlrrrrrllllllrllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.l.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.l.l.r.r.r.l pass_llllrrrrrrllrlrrrrrllllllrllrrrll pass_llllrrrrrrllrlrrrrrllllllrllrrrlr

theorem pass_llllrrrrrrllrlrrrrrllllllrllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1e598b337166cb1ccd8d9366c71c87586b5a26ab6b16728ba433aa4f2a58
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.l.l.r.r.r pass_llllrrrrrrllrlrrrrrllllllrllrrrl pass_llllrrrrrrllrlrrrrrllllllrllrrrr

theorem pass_llllrrrrrrllrlrrrrrllllllrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.l.l.r.r pass_llllrrrrrrllrlrrrrrllllllrllrrl pass_llllrrrrrrllrlrrrrrllllllrllrrr

theorem pass_llllrrrrrrllrlrrrrrllllllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.l.l.r pass_llllrrrrrrllrlrrrrrllllllrllrl pass_llllrrrrrrllrlrrrrrllllllrllrr

theorem pass_llllrrrrrrllrlrrrrrllllllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.l.l pass_llllrrrrrrllrlrrrrrllllllrlll pass_llllrrrrrrllrlrrrrrllllllrllr

theorem pass_llllrrrrrrllrlrrrrrllllllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1d52a
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.l pass_llllrrrrrrllrlrrrrrllllllrll pass_llllrrrrrrllrlrrrrrllllllrlr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1ea562cd35a6cb3961c6c9ab5a2e46b35a38e4dac58d66c6cd1b51b526acd8d90d66b4359ad1c3659ac6b34d61b51b5886e59a1ab9668c752ad69b3471b26b2e433a90
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x6cd36366c35a6cc35a6cc6c36669ac6cc3669a9ab1acd86cd3583659cb1b334d60d966b1acd3586d60d9a69b346cd8d61ab4d66c1ad366c360d9a6b1b361b363586cd358d66c1b34d6359b0d69b341acd8d9a3669a8d9a6a6b036b169ca6b4d9a36364d59c720
  decide +kernel
