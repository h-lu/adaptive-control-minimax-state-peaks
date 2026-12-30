module

public import PeakReview.Proofs.BoxHigh.Part051

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7902 leaves, numbered 403148 through 411049 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrlrrrrlllrlrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1bb8c3b1ad9b1cc0dd876366b039c71cd36366c1cd36366c3669a86cd8e63563566c1b8e668e5a6c359a6b03c6734d8d9a1b3639a3669a873634d58d59b07396359b0d9a6b06cd3535635668d99b0d9a6b1b340e733473361acd3586cd358d66c1b34d63668d9a6b06cd358d9a3669ac3669b1b36039d86d8d61cd8d9b06cd358d9b0d66c6b06cd358d9a366c6b0d9a6b1acd81acd8d6359b0d66c6cc359b1b31b2c0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrlrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.l.l.r.r pass_llllrrrrrrllrlrlrrrrlllrlrllrrl pass_llllrrrrrrllrlrlrrrrlllrlrllrrr

theorem pass_llllrrrrrrllrlrlrrrrlllrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.l.l.r pass_llllrrrrrrllrlrlrrrrlllrlrllrl pass_llllrrrrrrllrlrlrrrrlllrlrllrr

theorem pass_llllrrrrrrllrlrlrrrrlllrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.l.l pass_llllrrrrrrllrlrlrrrrlllrlrlll pass_llllrrrrrrllrlrlrrrrlllrlrllr

theorem pass_llllrrrrrrllrlrlrrrrlllrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x6cd8d9a3568d5a70d669a8d59b1b31acd839669acd60e59a6b35870d9a6b1acd87646ad9a2359b1b31b34d86b3636686b363668d69a86cd353563566c0e55acd4ce4d960da59ca6b3538e4d968750d6a5c9a9b3358d687546d6688d9b1b26ac6acd86cd3586b34d6366c1b34d4d9a3669ac1b334d9a3669b0d69b341b34d6359b0d96c8d9b1b2703ab668b9350dac596ad3668e364d59684
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrlrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1cb34da9672c36364d66ad1c7235a72cd61c726b5a3346cd358d66c35ac356b18d99a9b1b21ab5a1acd668e1b4b358d669ad0da8dac4356ad0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrlrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x6b4d966a38e4eb458d5ad19a6d4b1ab358d66c368da935a6a71c86d61ad689cb35365a6b0e3690
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrlrlrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.l.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x6e8e7439e0d9b1b346b361cd8d9a0d6c6cd1acd873636686b36358d66c0e6c6cd1b361b34d8d9b06ccd8d9a3669a83c6733639b06cd8e6c3669a873638d968d966c0d66c6b1b34d86b4d9a1ab4d9a361b34d4d58d5986cd364d58d59b0d9a6b0366c6b1acd86b34d9a1acd3668d86cd3535635986cd353563566c3669ac1b2cd636669ac0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrlrlrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.l.r.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x6e6c6e0e78786cd4da6c0f19ccd8e6c1b3639b0d69b20e9ad9b1cc1e663666b03669b361b1b49ad36638e46cd8e68d66a3569c35669a8366c6cd86d1b526b4d938e4736363568d59c359a6b06b4e59a839b1c6ccd46cb4d86acd3586b6366359b06cb358d9a6b06ccd358d9a6b0d6b40dd8736873706cd8d98d66c39b1b306b6358d66c39b1ac35a6b1acd81cd8d98d9b0d66c6cd0d66c6cd1b34d40d69cb3471c9b58b1acd6359b0dac36b13669a9b1b20
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrlrlrrrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.l.r.r.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x78cd9cd1b8e703674d478dc1ad359ac0f1b87386cd358d9b06cd358d9b0d5ad03738f0738e366c6cd06b669c8d9a69ab035a6b351c726b5a2d1b363668da8d6a63566c6c83569b35871b26ad68ce46cd8d9a356a359a98d59b1a86b3568366c6cd1b34d46cd35361ab363661cb363668d66c1b2cd6359a6b06cb358d669ac36a0e9b58758d9a1ba39c1b2cd8d9a359b0d66c6cd06b36366359b0d66c6cd0d59ac6b3606b363668e69b0d99b1b34359b1b346b4d40
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrlrlrrrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.l.r.r.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1ade61d37370f01cdd03d1bb8c1cf06b71d31cdc0e6c73c1acd366b039e1c734d6366c1cd36366c359ac0f8c73366c7341ae69a39a66ac039e1c7c6396cd8e683734d1cccd58375874d681d35cd8e60f331ccd5837473a0d9b1cc6cd351b335361ab363661b363668d66c03e31cce75874d6878dc06f1b86e0e78787363668e69b00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrlrlrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.l.r.r.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.l.r.r.r.r.l.r.r pass_llllrrrrrrllrlrlrrrrlllrlrlrrrrlrrl pass_llllrrrrrrllrlrlrrrrlllrlrlrrrrlrrr

theorem pass_llllrrrrrrllrlrlrrrrlllrlrlrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.l.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.l.r.r.r.r.l.r pass_llllrrrrrrllrlrlrrrrlllrlrlrrrrlrl pass_llllrrrrrrllrlrlrrrrlllrlrlrrrrlrr

theorem pass_llllrrrrrrllrlrlrrrrlllrlrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.l.r.r.r.r.l pass_llllrrrrrrllrlrlrrrrlllrlrlrrrrll pass_llllrrrrrrllrlrlrrrrlllrlrlrrrrlr

theorem pass_llllrrrrrrllrlrlrrrrlllrlrlrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.l.r.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x6b4e59a8e3935ad19a36a5a6cb1b34d4d9a1b5a1ad68c6b34d66c363690d5ad0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrlrlrrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.l.r.r.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1acd668e3936b16369672c6ace34d6686d46d626ad359b0d8d90
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrlrlrrrrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.l.r.r.r.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x6e6e1e0e7871d358d9a371b0396e3639b06e3639c359b1b340e9ae6c6c1d98e66ac0e9ac6cd8736361acd6359b06b358d66c36a1acd8d9a359a8d66a706cd8e63669a8d9a6a6ac3566c6cc0e9b1cd1b361acd8d66c1acd8d9b0da86b363668d668d969b073638d9a6a3666a6b0d59b1b306d62cd96359a6a6cd039c71b34d46cd353561ab3636686b63668d66c1ab36366359a359b1b306b34d63668d66c6b0d669acd80
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrlrlrrrrrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.l.r.r.r.r.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1e33669b343669cc6c39a69ac6b30dac6b361ad3583659ac6ccd3583659ac6ccd36686d60d99b1b346cd3586b4d9b06ad366c360e9b1cd86e361b34d6359b06cd358d66c35a6cc1acd8d9a3669a8d99a9b036a59b2c6b4d9a38d93599a0dac59b2c6cd36636364d99a1b5a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrlrlrrrrrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.l.r.r.r.r.r.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x6b34da59cb0d8d935a6b3471c8e671c9ad3346d6366366686b359a1ad359a386acd63669b0dac36b4435a72cd0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrlrlrrrrrlrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.l.r.r.r.r.r.l.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1ad3659cb0d8d9356b4672366c71c9b52c7336364d9a6a1ab5a1acd68e1b2cd63669ac36a36b10
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrlrlrrrrrlrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.l.r.r.r.r.r.l.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x7379837a0ee1b89ce36364798e66c35b39a1b4d8e03b86cc73368da474db43b361b38e06ad369672c0f31ada7341b9b1b839c6e1b5a06ee383cc6b66681ad39a38e4dac58e71e1b586d626cd34d8d906d3638e4d6b4668f19ad61ad4c7334d8d90d66ad03719d3b360ee3878cda83791cdb01bce0f31ad683d1bb03671c726d3346b63598d9a681e8dd839c35ab1acd86cd35874d6366c0dac6b346cd361d358e686cb358d9a6b00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrlrlrrrrrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.l.r.r.r.r.r.l.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.l.r.r.r.r.r.l.r.r.r.r.r pass_llllrrrrrrllrlrlrrrrlllrlrlrrrrrlrrrrrl pass_llllrrrrrrllrlrlrrrrlllrlrlrrrrrlrrrrrr

theorem pass_llllrrrrrrllrlrlrrrrlllrlrlrrrrrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.l.r.r.r.r.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.l.r.r.r.r.r.l.r.r.r.r pass_llllrrrrrrllrlrlrrrrlllrlrlrrrrrlrrrrl pass_llllrrrrrrllrlrlrrrrlllrlrlrrrrrlrrrrr

theorem pass_llllrrrrrrllrlrlrrrrlllrlrlrrrrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.l.r.r.r.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.l.r.r.r.r.r.l.r.r.r pass_llllrrrrrrllrlrlrrrrlllrlrlrrrrrlrrrl pass_llllrrrrrrllrlrlrrrrlllrlrlrrrrrlrrrr

theorem pass_llllrrrrrrllrlrlrrrrlllrlrlrrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.l.r.r.r.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.l.r.r.r.r.r.l.r.r pass_llllrrrrrrllrlrlrrrrlllrlrlrrrrrlrrl pass_llllrrrrrrllrlrlrrrrlllrlrlrrrrrlrrr

theorem pass_llllrrrrrrllrlrlrrrrlllrlrlrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.l.r.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.l.r.r.r.r.r.l.r pass_llllrrrrrrllrlrlrrrrlllrlrlrrrrrlrl pass_llllrrrrrrllrlrlrrrrlllrlrlrrrrrlrr

theorem pass_llllrrrrrrllrlrlrrrrlllrlrlrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.l.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.l.r.r.r.r.r.l pass_llllrrrrrrllrlrlrrrrlllrlrlrrrrrll pass_llllrrrrrrllrlrlrrrrlllrlrlrrrrrlr

theorem pass_llllrrrrrrllrlrlrrrrlllrlrlrrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.l.r.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x6b5a334da58e69cd86d1b526b4d9a38e435ad0d5ad18e59a9ad68cd36961b46d48dc786b4d9a1ad366c386cd8d9cd0d6b435ad1873366c7360e6c7361ad6839b1cf06b34d9ac1b3539a6b0da072cd4d6b45a6cb072cd6356b4669b4b0da1cb34d9ab0d8da4d69acd1c7239a7346cd86b4d9a1ad3668e1b3636636359835a72cd0d69cb351c0d5a6cb3960
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrlrlrrrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.l.r.r.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x6d4b3658d69b361c6c9ab5a3390dac36b44d669b52ce586c6c8d9b1cd86ad686b35a31b3963c726cb0da8da91cde0dc366b1cd3560d9ac73361b50e9a78d91bb0e9ac1ad3966a1ad3659ac381ab4da59cb072cd36b166cb0d86b4d966b0e39356b4668d99a6b1cd3586b5a1ab5a31acd3668da3690d66ad0d69acd1c0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrlrlrrrrrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.l.r.l.r.r.r.r.r.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x78cdc763646ec3a6e037876351e3741cb34d59ab03d1bb073c1ae3936668e9ac6cd076364d668e6c73435a6b340dcdc3c1cf0e39a6cd1ccd81cce71b1cd8366c7361b363660359a6cb3961b1b26b3568e391b34d9a39b1b0d66b4359b3470d66c6cd1b46d20
  decide +kernel
