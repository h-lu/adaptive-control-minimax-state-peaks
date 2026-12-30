module

public import PeakReview.Proofs.BoxHigh.Part057

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7979 leaves, numbered 449177 through 457155 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrlrrrrlllrrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x7e8f6c0dece00ef71c0fa07e60e3b3706cf0da1e38d66cd0d69b3470798e66b4e6835cd8e70736370dad003fa1c1e635bce3703b8e1e38d9a6cd80f9874d73637000
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.r.r.r pass_llllrrrrrrllrlrlrrrrlllrrlrrrrl pass_llllrrrrrrllrlrlrrrrlllrrlrrrrr

theorem pass_llllrrrrrrllrlrlrrrrlllrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.r.r pass_llllrrrrrrllrlrlrrrrlllrrlrrrl pass_llllrrrrrrllrlrlrrrrlllrrlrrrr

theorem pass_llllrrrrrrllrlrlrrrrlllrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.r pass_llllrrrrrrllrlrlrrrrlllrrlrrl pass_llllrrrrrrllrlrlrrrrlllrrlrrr

theorem pass_llllrrrrrrllrlrlrrrrlllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.r pass_llllrrrrrrllrlrlrrrrlllrrlrl pass_llllrrrrrrllrlrlrrrrlllrrlrr

theorem pass_llllrrrrrrllrlrlrrrrlllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.l pass_llllrrrrrrllrlrlrrrrlllrrll pass_llllrrrrrrllrlrlrrrrlllrrlr

theorem pass_llllrrrrrrllrlrlrrrrlllrrrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1ab4d9672c38d9356b45a359a9c726ac6ccd36686b5a1ab5a26b34d9a363690
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrrllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x73ce383cc6b669a0dd876366c0e6c6e1acd8d9a1b363668d66a1b34d356356686cd58d66c3669ac0dc66cd8d9a1b363668d66a1cd34d58d59a1cd6359a3669ac1acd4e393568d99b1b340e6b1acd86cd3586cd358d9a1b3363668d9a6c1b3363668d9a6c359b1b340
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrrllllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1bb0e9b0e6e0d669a9b346cd8d60d69a9b347363586b4d66c0e6c6b1b361acd8d9a1acd8d9a35a0dc66cd8d9a1b3639a3669a8734d3563566835a6b3471c9ad2d1b34d4d8d64d6683569acd871b26ad3346ccd4d6366359a1acd5a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrrllllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x76364d99c8ec6b876364359acd0d69cb3470da59cb1b334d9a1b51b588dd874d61e3706cb358d9a6b06cb358e69ac36b0736358d9b0d5a6cc359a6cc6c0e59a6d4b3960
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrrllllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1af46ee0737980e6ee073d078e4dc668ee1b31ad8da40e7a1e1e70e66c35acd1ad383a6d61d8d60798d6d0dac6b38375874d60d9672c6b334d603b8c78ce9b61d8d61b8e701add1b87383c6e1b86cd358d9b00d71c9b62c770dc4e66c6c86ad686b3568c6cb358d6669ac368da91e635b0db1b30dd1cd83659a9acd3583659ac6cd3586d4359a6b1b361ad36686b4d9a380
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrrllllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.l.l.r.r.r pass_llllrrrrrrllrlrlrrrrlllrrrllllrrrl pass_llllrrrrrrllrlrlrrrrlllrrrllllrrrr

theorem pass_llllrrrrrrllrlrlrrrrlllrrrllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.l.l.r.r pass_llllrrrrrrllrlrlrrrrlllrrrllllrrl pass_llllrrrrrrllrlrlrrrrlllrrrllllrrr

theorem pass_llllrrrrrrllrlrlrrrrlllrrrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.l.l.r pass_llllrrrrrrllrlrlrrrrlllrrrllllrl pass_llllrrrrrrllrlrlrrrrlllrrrllllrr

theorem pass_llllrrrrrrllrlrlrrrrlllrrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.l.l pass_llllrrrrrrllrlrlrrrrlllrrrlllll pass_llllrrrrrrllrlrlrrrrlllrrrllllr

theorem pass_llllrrrrrrllrlrlrrrrlllrrrlllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x7c6399ce39a39b03736370738f0d9a6a0ec739c721b399a39a6c0e6c7346cd86b3636686b363668da86cd3535635668736393563566c3669ac0dc7347361acd8d9a1acd8d9a359a86cd353563566878cd58d59b0d9a6b06ad4b4d58d99a6cd03c71b2c6cb361acd3586b34d636686ccd8d9a3669b06ccd8d9a3669b0d669b340
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrrlllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x6e6c70e666ac396c6cd0e9b47360d599c9ab1acd35835671c9ab46b34d61ab5a0d66c6cd1b34d86b34d9a1acd8d9a368371cc7386cd3636686cd363668d9a6a1b36364d58d59b035ad169b2c6cd3536364d99a0d66ad19c9b52c6cd3536364d99a1b5a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrrlllrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1ae2d3658e66c6c9b398e390dac35ad139669b2cd61b1b236cd1b3386cd8d91d35a39b06ad3566b072cd3566b0d86b34d63666c356b4359b3460d69cb350
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrrlllrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.l.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x6cb396367319c9b58b0da36a4d69cb351c723719b51b526ace3646d8d98d66c1ad359a1ad3566a386b34d63669b0dac35ad10
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrrlllrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.l.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1b8f0f31ada1ada730da6c706ecd83b8f078cdad00e9db0767839c6c1bce0f31ad5b406d2ce58d9e1c726b68b40df1c1e635b34e681e8dd81b8f0dac35ad13669cd1b1b235ad391b34e4d872cd8d981e3356b4359b4639b1cc6d1b523734d1cccd86cd8d983569b2cd6035be30e9b5839ba07a375839e0d6b46b4c6b36364763668d66c073c38ec6cd1b361ce39a0e9ad1cd86e3986b34d63669b00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrrlllrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.l.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.l.r.l.r.r.r pass_llllrrrrrrllrlrlrrrrlllrrrlllrlrrrl pass_llllrrrrrrllrlrlrrrrlllrrrlllrlrrrr

theorem pass_llllrrrrrrllrlrlrrrrlllrrrlllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.l.r.l.r.r pass_llllrrrrrrllrlrlrrrrlllrrrlllrlrrl pass_llllrrrrrrllrlrlrrrrlllrrrlllrlrrr

theorem pass_llllrrrrrrllrlrlrrrrlllrrrlllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.l.r.l.r pass_llllrrrrrrllrlrlrrrrlllrrrlllrlrl pass_llllrrrrrrllrlrlrrrrlllrrrlllrlrr

theorem pass_llllrrrrrrllrlrlrrrrlllrrrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.l.r.l pass_llllrrrrrrllrlrlrrrrlllrrrlllrll pass_llllrrrrrrllrlrlrrrrlllrrrlllrlr

theorem pass_llllrrrrrrllrlrlrrrrlllrrrlllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1b39b873703c6dc1d35b8d8e703ce3878cd9a6a0e6e61b6366c036e1cdc1cdce0dcc73360f1b61b4d606ec3b1b360e761b4d60dc6ac6b361b34d61b34d636680
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrrlllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x73743c373743c1cf0e3cc733561b6366873a39b01cb747361e360dd1ce1ce1acd8d9a39a6c074de363703b8e1e33669b203b8c78ce758763587a3701af1b873839b8786cd8d639a6c073ce383b1ad9a681d35ab0ec6cd0dd1cd83566c6c9acd1acd8d60d669a9b346b363586b4d668359b1ac734d86b3636686b363668da839b1e1cd36366873363668d9a6a1b34e4d58d59b00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrrlllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x7337c70798d6f30e9b9b1b039ba01e8df180de61d373790dc073741ccddc1e70e66d06ec3a769b00de61d35b41cdd9c06e339369635b46d26ce38e40f1bb8c1cf06b69cd0da731c39c71b51b523b31ccd86b63660766c367870f19ad46ad30e9ad58763660e59a6b2d3580dcdd0dc1cf0f0ecc73386b63661cda39b01cce747361e360dd1cd87361acd358d66c00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrrlllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.l.r.r.r pass_llllrrrrrrllrlrlrrrrlllrrrlllrrrl pass_llllrrrrrrllrlrlrrrrlllrrrlllrrrr

theorem pass_llllrrrrrrllrlrlrrrrlllrrrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.l.r.r pass_llllrrrrrrllrlrlrrrrlllrrrlllrrl pass_llllrrrrrrllrlrlrrrrlllrrrlllrrr

theorem pass_llllrrrrrrllrlrlrrrrlllrrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.l.r pass_llllrrrrrrllrlrlrrrrlllrrrlllrl pass_llllrrrrrrllrlrlrrrrlllrrrlllrr

theorem pass_llllrrrrrrllrlrlrrrrlllrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.l pass_llllrrrrrrllrlrlrrrrlllrrrllll pass_llllrrrrrrllrlrlrrrrlllrrrlllr

theorem pass_llllrrrrrrllrlrlrrrrlllrrrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1b34e6c36369359b3471c8e6c6e1acd9a1ad3668e1b36366d0da8dac4359ab435a72cd1c36a59cb1ad3659cb0e364d5ad1686d46d623c71b36366d06cd8d9cd0dac1b8e9a8e6f035a6acd60d669b3961c1b371d31cdc0e6c73706ad366b039ba1e1ce4d58e69b078e4d68e71b0d5ad01b52ce58d69acd471c9ad68b06b5a2d3658d9a6cd586c6c9acd5a3390da878e4d963b1a9b3435ad0d5ad18d66a6b361b1b48dc731cd86b34d9a1acd3668da1b34d4d58d59835a6cb350d5a6d2cd61c0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrrllrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1cdd0dc373760e7073d0f0f1c9ab474d8e681e33a6c7361b8d8371cd878d86b358d66c074d6e3639c0f38e1b8cd9a6a03b8e1e3399cd1b8e681adc7387383c6e1ce1acd6366c0737363c0f8c6b669a0763539a371cd0d66ad0d69acd1c359ac6cd86d46d623c6c6e1acd8d9a1acd8d9a3686cd34d58d5980
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrrllrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x7337c70798d78d8e6f007a3771c03d1cf3c3701cde6073366c7360e6c7361ab5a0e6c73d06cd366ac1b3539a6c3683cd8dc1cf0dc366a7336078ce9a7346e360d9cd1e361ad359a00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrrllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l pass_llllrrrrrrllrlrlrrrrlllrrrllrlrll pass_llllrrrrrrllrlrlrrrrlllrrrllrlrlr

theorem pass_llllrrrrrrllrlrlrrrrlllrrrllrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x6f8e0f8e1ccde1d351e37803761d3cdd83700dc786cd6399cd06cd8d9ce436b06e3b1b23761d3c0d5a6cb3960d669ab3961b073371d8d47a3780f1d31cde06b34d9cb039bb81cf41b8e4dc58ec6c9ae3641e3936668ec6b1b4d4356b403c71b36367341b3639b0d5ad078d8e6ec0e59a6cd960d9a9cd36586d06b9b1cdd80e6e1b86cd4e69ab039e1e1d8d9359c8e9e1d35074d4f1c8de1d350d69cb3406b5a2d3658d669b36586c6d26b359a38e40
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrrllrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1b8f0f31ad9b1cd81b9b1ce0e6c6e1ad36681bce3703b8f078e366c6ce6803a79b1b81dc78371e1ad366c06f8e0f31ccd9b1cd8073639c36a36b135a6cd1c72371e1ad36686b4d9b0e1b3639cc35ad0d5ad180
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrrllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.r pass_llllrrrrrrllrlrlrrrrlllrrrllrlrrl pass_llllrrrrrrllrlrlrrrrlllrrrllrlrrr

theorem pass_llllrrrrrrllrlrlrrrrlllrrrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r pass_llllrrrrrrllrlrlrrrrlllrrrllrlrl pass_llllrrrrrrllrlrlrrrrlllrrrllrlrr

theorem pass_llllrrrrrrllrlrlrrrrlllrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l pass_llllrrrrrrllrlrlrrrrlllrrrllrll pass_llllrrrrrrllrlrlrrrrlllrrrllrlr
