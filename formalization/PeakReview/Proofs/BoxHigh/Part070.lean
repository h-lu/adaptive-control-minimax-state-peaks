module

public import PeakReview.Proofs.BoxHigh.Part069

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7522 leaves, numbered 541854 through 549375 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrllrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x7337c70798e66ae6c07a3a79b86e00dd874f363780737c701ccd5cd839a7361d439a7361d4766a2373639e0738dc35a6cd81b8f0da6a6cf1b20e66d1b3b1b21ad6803c6ee3c073741ad7360e69b8750e69b8751b6688ef0f06e38e669bc3c6a0733669e360dc73473706b5a68079c6e0dc786ad9b903c71ab66d06cd8dc730f2a0f8c733761d8d70737601af46e1cf039b86e1e364d68e9ac73600db4d169a9bc3c72379874db035b2e4d439669ae39365870d669cd8d6871d5880
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrllrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.l.l.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.l.l.r.r.r.l.r pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrllrrrlrl pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrllrrrlrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.l.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.l.l.r.r.r.l pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrllrrrll pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrllrrrlr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrllrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.l.l.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1ccde61e635cd8e6e01e8df180f473cf43c073741ccd9b1cde039b1cdd81aae7272c0e6c73c1abc726b41b9394e9ae1ce43aa0f3743c1b8e3b1b26b8d91ce39b01cce71cd878d83747361cd86b34d63669b0039ba1e1b9b1e0e71c6ad9a0e5b1ab930e9ae6c7381d6399b01f18e6738da3c6c0d733987363c356c839e71c1e4d6cce680da69b8d8751b5a689b2d1cd8f0d65b3439a6c6cd86b50d5c99b300
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrllrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.l.l.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x6e3c3c6a6ae91bb3c0ecf078e3a80ddb0770e71c1be383cc6ce69cd8074ab71e1d46ad9a26ae68ba40ddc1dc399c1bb0e9b9a78072b399d1ab9b09ae4b90738e3b13b1635cd39b0736370ecd0738e3b2356cd183d2a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrllrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.l.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.l.l.r.r.r.r.l pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrllrrrrll pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrllrrrrlr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrllrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.l.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x6f8e0f8c73379874d6b9c0737c600dd1cf3c380
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.l.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.l.l.r.r.r.r pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrllrrrrl pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrllrrrrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.l.l.r.r.r pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrllrrrl pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrllrrrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.l.l.r.r pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrllrrl pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrllrrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.l.l.r pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrllrl pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrllrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.l.l pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrlll pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrllr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1e4d6cd8e6c0dac6ccd837c61d36b40d973471ab531b34738cda8d96c98e6683c6c7386b2da68734d8e6c6c35a86ad933986b669cd8366c7386cb643971c6ad4c1cb4d4da99b1ac0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrlrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x6bd1bcc1cf039ba1e1b9b1e0e7871cd358e71b0399b2e46cd39b0da83a6b9b1cc1e66399ab00f19d370e6c3747381cf2e0e9ac3c6e0d66731ad1ae36635a03cc6b761cda1cdc06e6e1e0e71c7363668d9b00d6cd39a1e3639c356c872ccda987c6399b339a0d6d1cb3072b356c99b26b41ad34e69a38eb24d6366c7346ad46ccd4e1b3360ea86b4d399a6c3a8d5ac91cf2c3a6b43d1b839671b31b346b363668366c6cd1acd86cd8d9a1b34d6359b0366c6b1cd361b2d91ad34d9a3680
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrlrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x6e8e79e1c0e78399ceb0e6b0f46e06f30e9b60e6e83666c6ae4c6cd1b5a399c6c3666c07370f0d69a734d839cc6b4738e686ad641e7870f19d35ad0e6cc3761d36035b8d8e6c1e3639c35a69cd3600
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrlrllrl pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrlrllrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.l.r.l.l pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrlrlll pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrlrllr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x6e38d5b34369a6e368750d97266d2373639c1cd8f0d65b4d073368d5c98356ad92e4d436b4d169a9cd3639c6c35b23596b4d1c3666870
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrlrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x73639e83578e4e58372729d8d743d1b621d43726a74f439b21d46dc5a6a2371c7635e683d86bc30ddc70798d6cb901bb3c0ee3878cd5b340de61d37363c035b867527529e33669b368366d1e8dc1d50e69ce1d46ad9206ec39b0e6e8366726a6e3598d9a0d6ae472e6386ccd1d8e66ad0d9b306b969a80d5d2ae69e1d46d9a26d2d0bca93aa50
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrlrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x798d73639bc035cd8e6e0736370d5e34d60379e8781f18e673c39b0f46e00d9a7361c752758b1cde0e78369a9d8e670d6720f1b26cba474d6b9c0ec6ce07c966839a6d1b8e6875986ab669ac20
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.l.r.l.r.r pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrlrlrrl pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrlrlrrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.l.r.l.r pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrlrlrl pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrlrlrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.l.r.l pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrlrll pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrlrlr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x771e0f19cf3c3703b8f078e399b91bce0e9ae8037c61d35e8dd839e0035be30e9b9a7380f1bc81ba39e71c0e78399b8e68f1b06e8e6c39b83959b34d607363c356c8da69b361d079c70f19cd8da371cc0d6cd39878d8e70d5b200e9bc6f306e07718f19cdcdc3c0f8c6b667340dd1bb8c00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.l.r pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrlrl pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrlrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.l pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrll pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrlr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x6cb394d66ad19c9b58b0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrlllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x1ccd69cd0da7361c39b1cd86b5a1ab5a30f363706e370d6b41b8f0d9a6cd8366c6cd86d039669b5a2cd960d966b1ab5a33936a586d0d9a9ccd86d1b526b4d668e391b39a39b0d69b3435a6cd1c3669b31b1acc1ad396686b4e59a8e0f8c733669b3606b66c73839b1b86b4d41cf38e0f31ad81b34d9b0d8d935a6a71c8e6c6c6ac6ace1b34d41b3639b0da36a4d69a9c723719ab1ab386cd35835a72cd06e3365a365a6c359a6b0db1b31acd83659ac6cd35836669ac6cd3586d680
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.l.l.l.l.l pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrllllll pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrlllllr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1cd8dc36b435ad1366a6cd86c6d23c71b34d9b06cd366c361b3c68f1b0d69acd0d69b351c0d66cb3960d5a6d4b3961c35a72cd471c9d68b1ad358e69b0dad0d6b44d9a6cc6c6c8751ab5688d6ce639b073639c35a6cd0738f0d9ac6cd839a6c6cd86d41dc63c66cd8d9a0d6cd34734d3581acd5a33936a58d9b1b346c6c9accd41ad366c38e4d6a5a366c731b1ab31acd350d5ad06cd8e68d99a36669b0d59a6b0d66c6cc6b360d966a6cd3583659ac6cd3586d40
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrllllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.l.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1af46ee3073c0e6e86e1e6c6e0dc786b4d9b03c6734d8d9b06cd8e6c356a0e9ad9b1cc1e663666b00f19d35b363983ccc733560dd874da073ce383cc6b583d1ba0e6c6c6cb46cb4d86acd3586b6366359b00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrllllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.l.l.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1bb0e9e6e86e039ba0e66cf1b2371d381b3a639b835a6acd6078dd839e0d6726cb1d34d9a0f1c9b2d1cd39a1ab5a06e6e1b839e1c734d6399b0399ccd8e6c1b3639b0d9b1b300d73639ba07370dc3669b356073c38f1b26b34738e683a6a7346e39a1ad359a07718f19cce68d9b035cd8e707363c366c6cc06ad366b0e364d66ad19c8e69b46cd86ad686b35a31b36366363640
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrllllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.l.l.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1e38ddc6e0771e0f1c6cd8d9b01bce0f31ae6c7370037c70798d9cd8e6c07a39e71b806e3c356b435a6cd1c366c7361b51b588e66cd8e6c1cd8e6c36b073639e0d69b3583669b361b00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrllllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.l.l.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.l.l.l.l.r.r.r pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrllllrrrl pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrllllrrrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.l.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.l.l.l.l.r.r pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrllllrrl pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrllllrrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.l.l.l.l.r pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrllllrl pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrllllrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.l.l.l.l pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrlllll pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrllllr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrlllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1ad39668e3936b1637166cb1cce364d9b46721b586d689cb34da9672c38d90
  decide +kernel
