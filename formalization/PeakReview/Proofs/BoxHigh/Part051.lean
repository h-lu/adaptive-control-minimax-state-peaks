module

public import PeakReview.Proofs.BoxHigh.Part050

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7999 leaves, numbered 395149 through 403147 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrlrrrrllllrrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x6ce6e1cde0371cdc1e635b3639b03738e1ce33669a839b986d8d9b00db8737073730db1b360f1b61cd3581bb0ec6cd839b61b4d60d9ab1ab346ccd86cd358d9a0371cdd8371ce07370e6e0ec6d8734d61d358d9a07370e6e0e9ac6cd1b3635839b1b34734d61b34d8d6680
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrllllrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.r.l pass_llllrrrrrrllrlrlrrrrllllrrlrrll pass_llllrrrrrrllrlrlrrrrllllrrlrrlr

theorem pass_llllrrrrrrllrlrlrrrrllllrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1ec3b86ce6e1cdd8039e781f1e0dc78e70dc73600e786e8e6dc780dc7378c078dd839cee037a370e707370f0d9ac6d36078ce69b1b34366c7346b4d41bc78371b34d4399ab1acd80739d8371cdb0378f06e3669a8738d963966c1b9a399b0d9a6b03b1ce69c86ce58d9b076366c3669ac1cd3935635668d99b0d9a6b1b34078f0dd87639ac1cec3a6b0371cdb06e39b06d68d9b0d9a6b0d9a6b1b340dc78d86e39b06cd358d9a3669ac1b4d63668d9b1ac3669b1acd00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrllllrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.r pass_llllrrrrrrllrlrlrrrrllllrrlrrl pass_llllrrrrrrllrlrlrrrrllllrrlrrr

theorem pass_llllrrrrrrllrlrlrrrrllllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r pass_llllrrrrrrllrlrlrrrrllllrrlrl pass_llllrrrrrrllrlrlrrrrllllrrlrr

theorem pass_llllrrrrrrllrlrlrrrrllllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l pass_llllrrrrrrllrlrlrrrrllllrrll pass_llllrrrrrrllrlrlrrrrllllrrlr

theorem pass_llllrrrrrrllrlrlrrrrllllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1d8fc3b1bc6e03d876367370e6e00367b0ec6ce6e1cdc03dc1e783673639b0078e7c780f1e36e39a039b8e6e078f0de1d361ce39a078db839c7361cd8d60dc7346cd86cd36359b01b39b87360db87361cd8d6366c0e6c7346cd8d91b36364d9600f3e07dc1e783673639a07e383cc6cd5806cfc70798e66ac1ce8e6c0f61d8dac1e8e61b8e69a8e69a6cb0d669ac35a6b1b00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r pass_llllrrrrrrllrlrlrrrrllllrrl pass_llllrrrrrrllrlrlrrrrllllrrr

theorem pass_llllrrrrrrllrlrlrrrrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r pass_llllrrrrrrllrlrlrrrrllllrl pass_llllrrrrrrllrlrlrrrrllllrr

theorem pass_llllrrrrrrllrlrlrrrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l pass_llllrrrrrrllrlrlrrrrlllll pass_llllrrrrrrllrlrlrrrrllllr

theorem pass_llllrrrrrrllrlrlrrrrlllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x6b4e59a3393a94da966cb1ab334d686d1b526ad359a3390
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1b34d8d9a3669a8d9a6a6ac3566c6cd0d59b1b346b360d59b1b31acd1acd8d60d59a6b1acd1acd8d86b34d660
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x6acd8d6359b0d66c6b0d9a6b1acd83669ac6b361ad60d66c6cd1b34d46ccd4d8359b1b346cd351b34d4d586acd8d60d6b45a6cb1ab34d4d9a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1cf0e6e0f38c78cd961ad636687368d9b03cc6b561b636686e8e6c1ab363668d66c359b1b303747361cd8d9a1acd8d9a3669b06b363663666c359b1b340e6e1cd87363668e69b07363668e69b0d9a6c6cd0734d8d9a3669a8d9a6a6ac0d969b1b346b361acd8d9a1ab358d9a6c1ab358d66c36b06cd363668d69a8d9a6a6c1b34d8d9a3669a8d9a6a6ac3566c6cc0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.l.r.l.r pass_llllrrrrrrllrlrlrrrrlllrllrlrl pass_llllrrrrrrllrlrlrrrrlllrllrlrr

theorem pass_llllrrrrrrllrlrlrrrrlllrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.l.r.l pass_llllrrrrrrllrlrlrrrrlllrllrll pass_llllrrrrrrllrlrlrrrrlllrllrlr

theorem pass_llllrrrrrrllrlrlrrrrlllrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1b34d8d9a366c6b0d66c6b360d66c6cd86d60d66c6cd1acd46b34d8366c6cd1b34d46ccd4d61ab36366836b169b2c6acd8d9359a0da99a6cb1acd3536686b5a0d66c6b1acd1acd8d61acd359b06b34d66c368359b1b346b361acd8d9a1acd8d98d9a6c1acd8d6359b0d669b341b3363668d9a6a3669a9ab035ad19a6cb1acd3668d8d935671c835ad19a6d2c6b34d9a363693566686b5a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x72cd635ad19a6d2c36a36a4d69cb351c6c8d669acd86d1b49ad364e391b36366359a3569c359a6b06b4e59a86b4e59a8e1b334d63669ac35ad0d6b460d69cb350
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrllrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x72cd4dad19a6cb0da36935a72cd1c72359a6acd61b1b26b3668e391b34d8d9b0d66a35a6a70d59b1b21ad396686b4e59a386cb356359a6b0dac35ad10
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrllrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.l.r.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1adc6c7383c6c6e1acd8d9a0dc66cd351b34d3560f26b561b63668359b1b346cd351b34d4d86acd8d9a1b2cd8d9a359b0359b1b346ccd46ccd361ab363586acd8d98d66c1b2d358d669ac0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrllrrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.l.r.r.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x7374370dac6b386cd351d358e6c0eb1acc6b3473639a1cb34d66b039c73478d86cd358d66c1b34d8d66c35a6cc0d6e3639c1e3639c359b1b341ce33669a8d9a6a6ac0e59a6b3586d1b49ad3668e391acd8d9a35a6a359a9c3566c6cc0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrllrrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.l.r.r.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x74d7a3760e703ce31e33a6c7361b8d80dd1cdce380dd1ceb073c1ccd5a3569c359b1b23b1b346b3606b5a359c359a6a3b1ac6cd839669acd6074d6366c371cd0d669ac6ccd83669ac6b361ad36681e339c7347360dc731cd86b36366839b1e1b34d91b34d4d580
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrllrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.l.r.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.l.r.r.r.r.r.l.r pass_llllrrrrrrllrlrlrrrrlllrllrrrrrlrl pass_llllrrrrrrllrlrlrrrrlllrllrrrrrlrr

theorem pass_llllrrrrrrllrlrlrrrrlllrllrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.l.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.l.r.r.r.r.r.l pass_llllrrrrrrllrlrlrrrrlllrllrrrrrll pass_llllrrrrrrllrlrlrrrrlllrllrrrrrlr

theorem pass_llllrrrrrrllrlrlrrrrlllrllrrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.l.r.r.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x6b34d966b0d8d935a6b3471c8d669b346cd361ad36686b4d9a386cd8d98da3660d69cb350
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrllrrrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.l.r.r.r.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x6b34d9672c36364d66b3471c8d99a6cd1b363586b359a1ad359a386b363668da8da90
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrllrrrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.l.r.r.r.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1d37363703b8e1b8cd9a6cd80de61d3734c0e6c7386d686d68c6cd366c3636478cd9a6cd0d9a7346d0e69a6ac6ace039c6e1b5a1b5a31ad366c363646b669cd0d9a731b0e666b1b306b34d9672c0d6cd8e61b36398d668733356359b07635b0da6b06b3538e4d99a3669ac6cd06ace39359a3666c6cd0d69acd039ba1e1b58d66c35a6b0e9b1cd81d8d9b0d69ac39c7360d99a6cd1b363581b8e6c3c6c366c6b1acd83669ac6cd86b3636680
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrllrrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.l.r.r.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.l.r.r.r.r.r.r.l.r pass_llllrrrrrrllrlrlrrrrlllrllrrrrrrlrl pass_llllrrrrrrllrlrlrrrrlllrllrrrrrrlrr

theorem pass_llllrrrrrrllrlrlrrrrlllrllrrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.l.r.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.l.r.r.r.r.r.r.l pass_llllrrrrrrllrlrlrrrrlllrllrrrrrrll pass_llllrrrrrrllrlrlrrrrlllrllrrrrrrlr

theorem pass_llllrrrrrrllrlrlrrrrlllrllrrrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.l.r.r.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1e3936668ec6b86b68da435a72cd0d69cb3470da59cb1b38e3935b46686b5a1ad68c3761e70e71c1bcc3a6b5a06d2cd96399b1b26b4e3906cb396366c6c9ace390d6b41ccd6c35a63999b1b23ac6cd86b4d8359a6cb358359a6acd61b40e59ac6b5a334d960
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrllrrrrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.l.r.r.r.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x6b8e4d6c668eb86e3873368da435a72cd0d69cb3470da59cb1b4e68e3935ad19a1b5a1ad68c3cc6b686b69b0da6c706ecf03e31e335ac06d2ce58d9b86c6c9ad63341b4b3963671b1b26ad3390d6b41b8f0d6b435ad18d9a726c6c8d733472d361b36358359a6cb358359a6cb3586c0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrllrrrrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.l.r.r.r.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1af46eb81cde6039bb81cf41d8d935c668ee1b386cda369039bb06e1e70e71b4399ad39a1b4e68e0e9ada73079b1b8371e1ad680798e66d0d6d3986d363839d9b0771e0f1c6b5a0369672c6d3638e4d6b46680ee3c1b8f0e9b687670d9c6c1bce0f31ad680733771c1d35b34d078dd80de61d373341cdd078cd6b435b4639a69b1b236b1acd86b4d600
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrllrrrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.l.r.r.r.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.l.r.r.r.r.r.r.r.r pass_llllrrrrrrllrlrlrrrrlllrllrrrrrrrrl pass_llllrrrrrrllrlrlrrrrlllrllrrrrrrrrr

theorem pass_llllrrrrrrllrlrlrrrrlllrllrrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.l.r.r.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.l.r.r.r.r.r.r.r pass_llllrrrrrrllrlrlrrrrlllrllrrrrrrrl pass_llllrrrrrrllrlrlrrrrlllrllrrrrrrrr

theorem pass_llllrrrrrrllrlrlrrrrlllrllrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.l.r.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.l.r.r.r.r.r.r pass_llllrrrrrrllrlrlrrrrlllrllrrrrrrl pass_llllrrrrrrllrlrlrrrrlllrllrrrrrrr

theorem pass_llllrrrrrrllrlrlrrrrlllrllrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.l.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.l.r.r.r.r.r pass_llllrrrrrrllrlrlrrrrlllrllrrrrrl pass_llllrrrrrrllrlrlrrrrlllrllrrrrrr

theorem pass_llllrrrrrrllrlrlrrrrlllrllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.l.r.r.r.r pass_llllrrrrrrllrlrlrrrrlllrllrrrrl pass_llllrrrrrrllrlrlrrrrlllrllrrrrr

theorem pass_llllrrrrrrllrlrlrrrrlllrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.l.r.r.r pass_llllrrrrrrllrlrlrrrrlllrllrrrl pass_llllrrrrrrllrlrlrrrrlllrllrrrr

theorem pass_llllrrrrrrllrlrlrrrrlllrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.l.r.r pass_llllrrrrrrllrlrlrrrrlllrllrrl pass_llllrrrrrrllrlrlrrrrlllrllrrr

theorem pass_llllrrrrrrllrlrlrrrrlllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.l.r pass_llllrrrrrrllrlrlrrrrlllrllrl pass_llllrrrrrrllrlrlrrrrlllrllrr

theorem pass_llllrrrrrrllrlrlrrrrlllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.l pass_llllrrrrrrllrlrlrrrrlllrlll pass_llllrrrrrrllrlrlrrrrlllrllr

theorem pass_llllrrrrrrllrlrlrrrrlllrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1b36358d66c359b1b30d66c6c9ab0d99a6b1b343669a9ac6b346b360d59b1b26b46b363583566c6c9acd1acd8d61ab59a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrlrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1b34d4d58d668d99b0d9a6b1b343566b1b34d83566b1b34d86d43669b1b346b4d46b4d4e0d9a6c6b361b34d46cd353561b2cd8d983659cb1ab334d60
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrlrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x6cd35356356636668d9a6b1b34359a6b360d66a6b4d86c3669b1b361ab51ad3530d9a6b1acd86cd351b34d4d586cb363660
  decide +kernel
