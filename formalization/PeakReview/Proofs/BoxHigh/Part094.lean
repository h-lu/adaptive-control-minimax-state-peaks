module

public import PeakReview.Proofs.BoxHigh.Part093

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7591 leaves, numbered 728658 through 736248 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrllrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1cf43c3b8c78ce9b587636686e8dc06b746e1ce0f1b86e1b363668e69b01cdce383cc6b66c73403cc6b747361cdc06e6e1e0e7871cd8d6366c06f8c3a6e69b01bb0e9ac3c6e0d66c6b1acd86b363660d9a6b1b361cd8d61b34d6359b039b1b31cd361acd8d9a1acd8d9a3669a83719cd36366c1ccd8d9b0d9a6a1b36398d968d59b00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrllrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1cb7c61d35e37983701e3740dd1cf3c381cf41ccddc61d35b3639c078df180de61d37363c073741e3366c6cd8366c7361b583c6c6e1ab4d9a1b34d9a360dce3c1ce33669a86b563566c039ba1e1e71c3719b34d435b3346ad360e9b587636607c6399b34d0d6b1acd839d874d60d9a6a6ac6ace1b34d61b34d6366c03ce31e33a6d8763586e39c06b747387383c6e1b86b36358e66c00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.r.r.l pass_llllrrrrrrllrlrrrrrllllllrrllrllrrrll pass_llllrrrrrrllrlrrrrrllllllrrllrllrrrlr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrllrrrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.r.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x6b71ce1ce0f1b1ce1b34d6366c0e71c6cd8d9a1b363668d9a6a0f8c72d9a686e5a359b03669ac6cd86ad686b35a386cb538d91b34d93563566c3669ac0d9a6c6cd86b3661ad366386ccd4d8d986cd34d58d66c3669ac1cb35365a6b03669a6ac6ace1b3361b34d6366c1ad34d9b1ac1b334d68d9a6b0eb340
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrllrrrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.r.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x6cd8e6f03ab0d5e393961357393585d48e6e8787c364d5c8e9b61d3581d8d935c6c8e747360d5ab3581ce39a3c6e0d59b34d8359a6b1b34d875036d966a2e4e50ea566ad3566b0e364d5b345c870ea566cb668e36a4d6871e548
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrllrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.r.r.r.l.l.l pass_llllrrrrrrllrlrrrrrllllllrrllrllrrrrllll pass_llllrrrrrrllrlrrrrrllllllrrllrllrrrrlllr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrllrrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.r.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x6bd1be3073c0f1ba1b86e6c6e0e71e1cd36366c0f19b3639a1b36398d9683a6b99a1d6359b00dc674d734d0eb1b360dd1cd81cdccc3b1ad83d1b839a66b1acd86cd361ad358d9b00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrllrrrrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.r.r.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1be30e9b9a6e039ba0dc66d34d9b0734d8dc6c36b306cb98e35a986e6c7839c71b4d366c0e66ae46cb9a380e66e39a3c6e06e8e6c39b83969a9cd8d607363c365b34369a6cd86d41dc63c66cd8d9b035b36398734d8d581aad9a6c33aa4e58e69b1b361b2d986cd35386ad33980
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrllrrrrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.r.r.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1bc3c3cc6cf1b1cdd806b9b1cf039b86e1b4d4e9ae1cd01cef0f03cc6b747361cd803a6e6f06e079e878371c74d63c6c8dd874d601be30e9af1b86e01cde0e6e8366a78e4d99a0d9cb1e34d66875a0f1b26ae474ec3b1ac1e59a86ab659ac30dc674d8ec6c8dd1cd81b8e9a8dc738359a6acd606e8e70e70d669b31cd360d9a6b1ccd86b4d9a00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrllrrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.r.r.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.r.r.r.l.l.r.r pass_llllrrrrrrllrlrrrrrllllllrrllrllrrrrllrrl pass_llllrrrrrrllrlrrrrrllllllrrllrllrrrrllrrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrllrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.r.r.r.l.l.r pass_llllrrrrrrllrlrrrrrllllllrrllrllrrrrllrl pass_llllrrrrrrllrlrrrrrllllllrrllrllrrrrllrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrllrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.r.r.r.l.l pass_llllrrrrrrllrlrrrrrllllllrrllrllrrrrlll pass_llllrrrrrrllrlrrrrrllllllrrllrllrrrrllr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrllrrrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.r.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1ccddc61d35cd8e701e37980de473738f01cdd078ce6c7346e360dc7361e361b34d63666c0e6c6e1acb6686cd366c36a0f38e1b8cd9b1b306b669a399a6b00e6e878758d66c359b0e6d61cd607c635b2e60db46b30dd61d35a0d5c99cc6b46b3636636680
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrllrrrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.r.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x737c60e783adc1b3c3a8733a8d6cd11e635b368e6e03734dc1ce3c356cc03e3878e3669e3981ccd9a7360e6c737075a074d737839c0f38c78ce69b1b8e601ad9a2e4e53c6c73c1aae726b41b9353b1ae1b343aa1b4d366c3a8dacc40e9ae5b078d986e8e6d81b4b9353671ae4c6cd0734f0ea356cc4e668d6cb9873639c35a86b33660dcb4d40
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrllrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.r.r.r.l.r.l pass_llllrrrrrrllrlrrrrrllllllrrllrllrrrrlrll pass_llllrrrrrrllrlrrrrrllllllrrllrllrrrrlrlr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrllrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1d3cdd0dc0ee31e339e71c1d8d6b907a37600dd1cf3c380
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrllrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.r.r.r.l.r pass_llllrrrrrrllrlrrrrrllllllrrllrllrrrrlrl pass_llllrrrrrrllrlrrrrrllllllrrllrllrrrrlrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrllrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.r.r.r.l pass_llllrrrrrrllrlrrrrrllllllrrllrllrrrrll pass_llllrrrrrrllrlrrrrrllllllrrllrllrrrrlr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrllrrrrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.r.r.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x74f370dc0ee386e33a674d1b8e6c0379873738f00e6f073d06ce58f1c9ab06ce58e69b0dac1d8d4da6a371cd835a6b35835a6b3586c1e3399cd1b8d83673478d86b4d66c0f1b1b86b3636686cd8d9a359a80dc786cd6367341b363673436b06e39a3c6c3569acd8359a6b361b06b71cd1cd83c6c7386b34d9b039c71b3636686cd8d9a359a06d62cd963569b361b1b26b3538e40
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrllrrrrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.r.r.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x7374370f8e1ccd69cd81ccd9b1cd839b1cd86b35a074d7363703cdc3706e3c366b1b3600f31ada73606b9b1ce0e6c6e1acd681bb8f03b8e1e3366c6ce6806b4e6c36364d66b471c8e71b86b35a1acd68e1b363673436b0dac40
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrllrrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.r.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.r.r.r.r.l.l.l pass_llllrrrrrrllrlrrrrrllllllrrllrllrrrrrllll pass_llllrrrrrrllrlrrrrrllllllrrllrllrrrrrlllr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrllrrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.r.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x6ec3a79b1b80e6f8e0399ab686cda38734e70ea36b11e6c6e0dc786d60dc786b4d9b06b4d9b0d80d6cd86cd8e1b8dc36b0dac4771e0f1c6d60e66b4e6c1ad39b0d81cb34dac59b2c0ee3706e3c359b36078e359b368366c73a61d60798e66cd8e6c0d9e37839bb01cde0e7a0d9cb1e3935601b668b9394d9b1ce61ab5a1acd68e1ab394f1c9b2c3a8dac41ad366c38d9356b45c8e6c7361acd686b35a386ce58f1a6cd0dac36b460dcb340
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrllrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.r.r.r.r.l.l pass_llllrrrrrrllrlrrrrrllllllrrllrllrrrrrlll pass_llllrrrrrrllrlrrrrrllllllrrllrllrrrrrllr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrllrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x798d73771e039bcc035cdf1c0e7a073760dc3e3878e35a736073366c7360e6c7361acd681d35cd8e703cde0dc1bc3c366b1cce6800ddc781dc63c66ee3c0f8c6b71cd1cd80dd1bb8c00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrllrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.r.r.r.r.l pass_llllrrrrrrllrlrrrrrllllllrrllrllrrrrrll pass_llllrrrrrrllrlrrrrrllllllrrllrllrrrrrlr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrllrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1cdd0dc3e3873379c1e6366b9b01e8ddc7801ccdd874dadc0737c700f1bb8f01cde606b5ce0e69b8750e66e1d46d9a23b8f078e366c6cf1a81ccd9b47a39e80de1cd1cdd81aadc7272c0074d7379839e80f3743c1b8e3cc6b9bc1cdd01b9ba1b839e87876364d69a8e6c73601bb8c3a6b71b1ce000
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrllrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.r.r.r.r pass_llllrrrrrrllrlrrrrrllllllrrllrllrrrrrl pass_llllrrrrrrllrlrrrrrllllllrrllrllrrrrrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.r.r.r pass_llllrrrrrrllrlrrrrrllllllrrllrllrrrrl pass_llllrrrrrrllrlrrrrrllllllrrllrllrrrrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.r.r pass_llllrrrrrrllrlrrrrrllllllrrllrllrrrl pass_llllrrrrrrllrlrrrrrllllllrrllrllrrrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.r pass_llllrrrrrrllrlrrrrrllllllrrllrllrrl pass_llllrrrrrrllrlrrrrrllllllrrllrllrrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r pass_llllrrrrrrllrlrrrrrllllllrrllrllrl pass_llllrrrrrrllrlrrrrrllllllrrllrllrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l pass_llllrrrrrrllrlrrrrrllllllrrllrlll pass_llllrrrrrrllrlrrrrrllllllrrllrllr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x7952cd3669cd87546dc9a89b69a2e473c3c39c9ad1ce39a0e9ae1b346ec39b06ab99a6b0366c7361ab646b2da68e06eb345a6a1cab6969a9ae35a63668751b969a89b64b90c6ab6a669ac33aa438f54b344
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1ea54b34dc9ca74f0f1e21d46e59a26f166a2d1bb83cc73360f473b360371672c6cd8d9366c71c8365a6cb1b6364d9c71c86b5a0d6da1b363873370e3ac4771e0f1c6d60f1c6b4d9b06b4e6c3606adac5a72c1cb34dad19a6cb0e81ea59a1aad6b471c9d4b0c72aecd169a9ce639b0db34359b3470d9a78e4d66871d621d4796689bcb3459a8b433aa438
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1ad5abc69ad0cea93ca9617527528
  decide +kernel
