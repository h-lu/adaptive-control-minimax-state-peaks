module

public import PeakReview.Proofs.BoxHigh.Part107

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7609 leaves, numbered 836398 through 844006 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrrrrrlllrllllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x79c366da0e7c1cd3672c1b36c3683b8de3b01ce39a6ce581bc760f1d8f380dc726e3346cdb0dc70d9b61b46d20e6cd1d8d8d9b1b21ad359a035b471c9d2c6cd8e666cb0dac36a635a72cd871b20
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x738db1ce71c83c6e61ad683c6e391e3b0d9cd86e381ab659ca1b34e59cb0e83f07dc076370d9b46c8f386cdb073e0da6cd60d9b61b01e3b1c8f1d879e0dc6c0e59b1b8cd36581dc367360e71b6399ccd078dcc35ad03ce1ccdb1cf1c81ccec6e1da3647b43b38738d80f1d8e47b0f31b381acd3659b2c0369cd1b1b26b5a38e46ce58ec726b8e4359ad0d5ad1c3966c6d8ccd961b586d630371b1c9ada38e47370d6b435b470d9a72ce586d46d21ad3966b00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x7dc6ec6e00fec3ce1b36d03dc1dc6e780e71b4d9cb000
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.r.r.r pass_llllrrrrrrllrlrrrrrlllrllllrrrl pass_llllrrrrrrllrlrrrrrlllrllllrrrr

theorem pass_llllrrrrrrllrlrrrrrlllrllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.r.r pass_llllrrrrrrllrlrrrrrlllrllllrrl pass_llllrrrrrrllrlrrrrrlllrllllrrr

theorem pass_llllrrrrrrllrlrrrrrlllrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.r pass_llllrrrrrrllrlrrrrrlllrllllrl pass_llllrrrrrrllrlrrrrrlllrllllrr

theorem pass_llllrrrrrrllrlrrrrrlllrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.l pass_llllrrrrrrllrlrrrrrlllrlllll pass_llllrrrrrrllrlrrrrrlllrllllr

theorem pass_llllrrrrrrllrlrrrrrlllrlllrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x7e18f4fb83cc6b60f46ec03e3760dc1e3d0f0dac6b386cd35874d639b00f787074d6e398e70037b8c3a6b71b1ce03c6f207cc3a6e6c6e037a0f19d3639b0dc6c1cd8e6c3c6c3669ac6b36078d8e70d99b1b360d66c6cd1b34d41b9c70e719b363660d6ccd1ab3600
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrlllrllllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.r.l.l.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1d8e6c35b368736383a766c1e6c78371e1b5a036999b2c6d39a36364d6b471c83659cb1ce38e4dac71a1acd6836c7386d686d631ad366368d91ccd9a68d669b0d66c6cd072cd63699a6cb06b34d966b0dac0fc61d35ac1e3d06e3359ad0d6c70e669b1b30dac6b361ad3581e335a369c359b1b23b1b346b360e59ac6ccd3581d8d9b0d69b0e71cd83669a9b346cd8d60d669b346cd361ad359b00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrlllrllllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.r.l.l.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1e63f0ee1ce0f61e70d9b403f3c0f8c7335a6a0f473ac07b0e9ad60f1ec0e71b46d31b34d8d91ad58d66c366c6b00fd1cec1f4077a1e0f867635a366c371cd00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrlllrllllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.r.l.l.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.r.l.l.l.l.r.l.l pass_llllrrrrrrllrlrrrrrlllrlllrllllrlll pass_llllrrrrrrllrlrrrrrlllrlllrllllrllr

theorem pass_llllrrrrrrllrlrrrrrlllrlllrllllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.r.l.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1f433bf1c0fa07e60e3b3c1ce36878e35a6cd835a7346c1e635ad39b035cd8dc1cd8dc359ad007c33e31ccd9b1cd81ae6e1b839b1e1b36366c06ee30e9ae69a03a6b9b1cd81e71e0e71c6cd36681f8c3a6b5a06cd8e6c359ad0d6b470d9a6cd86d61b4c3c66cd8d9a1b34e636a1ccd356359b0074d7b8c3a6b669a0f1bb00f8dd0dc1cf43c36b1acd86b635874d8e6c00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrlllrllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.r.l.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.r.l.l.l.l.r.l pass_llllrrrrrrllrlrrrrrlllrlllrllllrll pass_llllrrrrrrllrlrrrrrlllrlllrllllrlr

theorem pass_llllrrrrrrllrlrrrrrlllrlllrllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.r.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x7ef703f8e007fa180f9be0371b639b03e1f41e33671c8ee1b387336c36981b9a3c7636435a72cd80fd83873399b8e474f0ed86cc0733a6b6c1da6e0d9b1b07b383c9ad6680f61e70e71c1f30e9ad606d333658e66c6c9ad38e400
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrlllrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.r.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.r.l.l.l.l.r pass_llllrrrrrrllrlrrrrrlllrlllrllllrl pass_llllrrrrrrllrlrrrrrlllrlllrllllrr

theorem pass_llllrrrrrrllrlrrrrrlllrlllrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.r.l.l.l.l pass_llllrrrrrrllrlrrrrrlllrlllrlllll pass_llllrrrrrrllrlrrrrrlllrlllrllllr

theorem pass_llllrrrrrrllrlrrrrrlllrlllrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrlllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.r.l.l.l pass_llllrrrrrrllrlrrrrrlllrlllrllll pass_llllrrrrrrllrlrrrrrlllrlllrlllr

theorem pass_llllrrrrrrllrlrrrrrlllrlllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1ffe8703e01f40
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrlllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.r.l.l pass_llllrrrrrrllrlrrrrrlllrlllrlll pass_llllrrrrrrllrlrrrrrlllrlllrllr

theorem pass_llllrrrrrrllrlrrrrrlllrlllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1ffb07e7c003fe60e00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.r.l pass_llllrrrrrrllrlrrrrrlllrlllrll pass_llllrrrrrrllrlrrrrrlllrlllrlr

theorem pass_llllrrrrrrllrlrrrrrlllrlllrrllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.r.r.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x763ce0ed8de341cf0d9ad03ce1dc6f181e787370d9c1d8db83b36c1ce3680dce1e3b1cd81b358d9c69b2c039b61b46d26b4d9a363647398f1c73636435a6b360d69acd1b0d9672c7368e3936b19a1acd686b5a380
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrlllrrlllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.r.r.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x7e7e00ff60fa00ee378f01ce369b39606f1d83c763ce0371c9b8e346cdb0dc70d9b61b46c839b31d8d8d9b1b21ad359b01f8770d9b607a3a769ce00fc1f701e34dc71a3b86ce1cdc368da40dee3701fc606b69cd839b61b439cc7386b4d9b06b4d9a360f363706e3c35a6cd81e38d9b1b39a0d9b1b39a1acd680770d9b0e71b35a1ada383e3c1ce366d073366c739839b1cd86d680d966cb1ad3668d8d935ad1c7200
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrlllrrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.r.r.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.r.r.l.l.l.l.l pass_llllrrrrrrllrlrrrrrlllrlllrrllllll pass_llllrrrrrrllrlrrrrrlllrlllrrlllllr

theorem pass_llllrrrrrrllrlrrrrrlllrlllrrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.r.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x7ee07e6e76003e3b0d9b61b8e0ee1cdc1b8da735839b86d00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrlllrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.r.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.r.r.l.l.l.l pass_llllrrrrrrllrlrrrrrlllrlllrrlllll pass_llllrrrrrrllrlrrrrrlllrlllrrllllr

theorem pass_llllrrrrrrllrlrrrrrlllrlllrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x79f80ed8e78e40fc1f701d8dc36746e23ce1b36d073e0e69b3960d9b61b406ec730e761e70d9b03966a6e38d36580
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrlllrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.r.r.l.l.l pass_llllrrrrrrllrlrrrrrlllrlllrrllll pass_llllrrrrrrllrlrrrrrlllrlllrrlllr

theorem pass_llllrrrrrrllrlrrrrrlllrlllrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrlllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.r.r.l.l pass_llllrrrrrrllrlrrrrrlllrlllrrlll pass_llllrrrrrrllrlrrrrrlllrlllrrllr

theorem pass_llllrrrrrrllrlrrrrrlllrlllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1ff703ee6376370007fec3ce1b36d03e707c7839c734d9b001fe61d8d739a39b01be71e0000
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrlllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.r.r.l pass_llllrrrrrrllrlrrrrrlllrlllrrll pass_llllrrrrrrllrlrrrrrlllrlllrrlr

theorem pass_llllrrrrrrllrlrrrrrlllrlllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x7f703f3f000
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.r.r pass_llllrrrrrrllrlrrrrrlllrlllrrl pass_llllrrrrrrllrlrrrrrlllrlllrrr

theorem pass_llllrrrrrrllrlrrrrrlllrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.r pass_llllrrrrrrllrlrrrrrlllrlllrl pass_llllrrrrrrllrlrrrrrlllrlllrr

theorem pass_llllrrrrrrllrlrrrrrlllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l pass_llllrrrrrrllrlrrrrrlllrllll pass_llllrrrrrrllrlrrrrrlllrlllr

theorem pass_llllrrrrrrllrlrrrrrlllrllrlllllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1be30e9ae6c6e03c6e83719cd8e68d9b073636366c359b1b36073639c366c6cc3669b31ab41b9c70e71c6ccd0e5ab1acd80e66e3639b06cd8e6c366c6cd073638d9a6a3669a9ab0766399ab0d6c6cd06b363668d69a8d69a9b0d59b1b30d5a6c6cd1acd80ee31ccd586b58d9a1cec3a6b06ccd358d9a3669b0d9a6b1b3606acd8d9a359b0d66c6cd0d669b346cd3603719d35b0e9ac371ce07368e9b0f1b0d9a6c6cd1b363581e370dc366c6b1b360d9a6c6cd86b3636680
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllrllllllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x7935ba39b9c7039e80dcf43c1cf0e3cc6b586d8d9a1ba39b00df1874dcd8f00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllrllllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.l.l.l pass_llllrrrrrrllrlrrrrrlllrllrlllllllll pass_llllrrrrrrllrlrrrrrlllrllrllllllllr

theorem pass_llllrrrrrrllrlrrrrrlllrllrlllllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x6f0f0ee31e339e78707935b3639c07a379806bc6f3073839ba1b86e71c39c71b34d435ab1ab360e9b61d358073ce30e9adc6e1ce00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllrlllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.l.l pass_llllrrrrrrllrlrrrrrlllrllrllllllll pass_llllrrrrrrllrlrrrrrlllrllrlllllllr

theorem pass_llllrrrrrrllrlrrrrrlllrllrllllllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1dc63c67373c3c0f31ad9b1cd80dd1bcc035e8de60e7078dd0dc373638738e365a1ccd6366874d6c3a6b00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllrllllllrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1cf43c3b8c78cdd8798d9b06e8dd01add1ba1cf03c6e1b86d8d6366c39b1cd01cdcf0e0f31ad9b1cd803cc6b761d36873701b9b87839e1c7363668e66c06f8c3a6b9b1b01bb0e9ad83c6e0d99a6cb1ad3536683659b2c6d34d9a1ab5a0e9ac6cd8736361acd6359b06b36359b0da83719cd8e6366c1cd8d8d9b0d66c6cd06cd8e70d9a6cc3669a9ab00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllrllllllrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1cbd1bbc3c073740e6f8e073d06e6e1b839c6e1b36399b0371e1d34f1c8de1d8d981b3c7237874d60d69cb3580f8c733678d1e3701add1ce1cf03c6e1ce1acd358e69ac00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllrllllllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.l.r.l.l.r pass_llllrrrrrrllrlrrrrrlllrllrllllllrllrl pass_llllrrrrrrllrlrrrrrlllrllrllllllrllrr

theorem pass_llllrrrrrrllrlrrrrrlllrllrllllllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.l.r.l.l pass_llllrrrrrrllrlrrrrrlllrllrllllllrlll pass_llllrrrrrrllrlrrrrrlllrllrllllllrllr

theorem pass_llllrrrrrrllrlrrrrrlllrllrllllllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x7a39e787037a0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllrllllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.l.r.l pass_llllrrrrrrllrlrrrrrlllrllrllllllrll pass_llllrrrrrrllrlrrrrrlllrllrllllllrlr

theorem pass_llllrrrrrrllrlrrrrrlllrllrllllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x6f9874dcdd0dc073740
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllrllllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.l.r pass_llllrrrrrrllrlrrrrrlllrllrllllllrl pass_llllrrrrrrllrlrrrrrlllrllrllllllrr

theorem pass_llllrrrrrrllrlrrrrrlllrllrllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.l pass_llllrrrrrrllrlrrrrrlllrllrlllllll pass_llllrrrrrrllrlrrrrrlllrllrllllllr

theorem pass_llllrrrrrrllrlrrrrrlllrllrlllllrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.l.l.l.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1e8dd839e0d6b1b361b34d874d6366c0db1b346b361cd8e686b34d9a3669ac0e9b1cd1b8d86cd8d6359b06cd36366c366c6cd0399b8d8e6c1b8d8e70d66c6cd0738f0d9a6c8d9a6a6ac0d9a69b346cd8d61ad359b06b4d66c361acd8d9a35a8d5a9c1acd8d9b0d9a6cc3669a9ab0d5a6c6cd0359a6cc6cd361ad36686b4d9a361b3636635a359c1b363668d9a6a36669ac359b1b341b2ce58d59c726ac0
  decide +kernel
