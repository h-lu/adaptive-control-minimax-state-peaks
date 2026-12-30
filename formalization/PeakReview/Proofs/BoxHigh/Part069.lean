module

public import PeakReview.Proofs.BoxHigh.Part068

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7273 leaves, numbered 534581 through 541853 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrllrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.l.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x6b9be381cf039ba1b87670e71c399b686b688f26b5a1b58d66c03719d35b34e43ccc6ccd83761d36073ccc3b1ad83746e0e69a6c6c9b3346b4d636680f8c6b761d361e3701b9b86e0e7871cd8d6366c036b61b3631b8f0da8dac4771c3c66d435ab46b4e06ad369672c1cb34da59b2c361ad3938d936668d669ac6cd0d5ad0d66b3461cdb0ec6b0dc6e0d99a6b46cd3583666a6cd1b363586b3568366c6b1b361acd8d9a1acd8d9a3680
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrllrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.l.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1ba39e787039e8399be383cc6b69cd80f473ce3807a3a79a6e039bc8399b61ada2734e6c3636479a738399e1b0f19ab46ad3807374370dcd8e70738f0d5ac1e33666a36669b07935ac3b1b303b8c78cd69b21ad99a399a6c1ceb0ec6b06b4d98e393658d669a9b34079e1e0dc67935b0db1b30dc736035ba39b0e6c1ba370e70d66c6b1b3600
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrllrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.l.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.l.r.l.l.r.r pass_llllrrrrrrllrlrlrrrrlrlrlllrrrllrllrrl pass_llllrrrrrrllrlrlrrrrlrlrlllrrrllrllrrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.l.r.l.l.r pass_llllrrrrrrllrlrlrrrrlrlrlllrrrllrllrl pass_llllrrrrrrllrlrlrrrrlrlrlllrrrllrllrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.l.r.l.l pass_llllrrrrrrllrlrlrrrrlrlrlllrrrllrlll pass_llllrrrrrrllrlrlrrrrlrlrlllrrrllrllr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x74dcdf183703b8c78ce9b9b8781f18e6738d8e6c06e8e79c600dd1cf3c380
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.l.r.l pass_llllrrrrrrllrlrlrrrrlrlrlllrrrllrll pass_llllrrrrrrllrlrlrrrrlrlrlllrrrllrlr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x6e38f8c6b7c61d35ba3771839e01e37c601bc6f306e0e7a1e1e7870dc674d6ac3b1b34374736035ba39b0e6c1e8dc39c359b1b34734d80e9b9b1e07c6396cd8e6006ee30e9add1ceb073c00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.l.r pass_llllrrrrrrllrlrlrrrrlrlrlllrrrllrl pass_llllrrrrrrllrlrlrrrrlrlrlllrrrllrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.l pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlll pass_llllrrrrrrllrlrlrrrrlrlrlllrrrllr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x6b2d69a38d6a4d68d9a6cc6c6acc73343ad343956ccd3584
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x6b52d3658d9a6a6cd0eb435ad1355acd85d2366c6b1acd86b34d9a1acd3668d86cd35358d660ecb350
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrllllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.l.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1ab599a6a2e93a5359a6b1acd86ad9a1ab4d9a386ad4cd90
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrllllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.l.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x7c6399ce39a39b035e3639c1cd8f0d669b340e79c707935ab039ac7346e361aad6686b34d66c3a86cb64cda473638d9a6a3669a9b0d59b1b30371cd1cd86b36366c1ad36366c36a1b363668d968d59c1e33666a36669b0d66c6cc1b52cd4d99a9b340f19ad46cb4e1ccd86d8d9a359b06b4d3669b06b334d6359b1ac3ac83d1ba1ce1ad8d98d66c39b1b341b6366359b0e6c734366c6b1acd81cd8e68d9b0d9a6c6cd0d66c6cd1b34d40
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.l.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.l.l.l.l.r.r pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrllllrrl pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrllllrrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.l.l.l.l.r pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrllllrl pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrllllrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.l.l.l.l pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrlllll pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrllllr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1b6c5a6a2d353c71ad9a1b34dc730e1b34e6c38ecd11af1cc737039bc1cf06b9353ac6cc6b340e7871b4d399b0734da371cd0dac81ad57393585d49d4a1d668b34f1b26cb91d358e686d6686ad66a31aad9a6c33a90e1d92cd365cd1c6b531b3438f2b10e3e562cd13d4b3458
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.l.l.l pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrllll pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrlllr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1be30e9bc6c6e03c6e839c71cd635a371cd074da39b0dc730d9a6c6cd3606cd8e70d5b23596cd1c1b9b1b839c786cd8d983c66cb51b334d80e5ba39b0f1b06e8e70e70d66c6b1b360738f0e69b1b360e69b1b361b2d41dc63c66cd36435b33472d3606b36358d9a6c3596cc359b1b346b4356a6730d9a6c9ab1ab361b33580
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1e635bcc3a6e69839ba0373743c1cf0e3cc73361b6358738e6c037c61d35e3639c039e71c1e635b363981e8dd81cd8f0d9a6c6cd839a6c6cd86ad4366c731ab1ab360d6ccd1ccd361acd3581b8cd9b1b34366c7346b4d439b1cc6ac6acd8372c72cd86b4d60d66a71c9b2c6cd3536681b9a63999b0d6c6cc3a6d1cd8359a6b1b346b363583669ac6cd1b363586b34d66c073c38ec6b1b361ce39a0e9ac7361b8e61b36358d66c0dc731ce1acd8d9a1acd8d9a3669a80
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1cf43c3cf0e1e33a6bc6c7381e71c3c66cd8d9a06f30e9b5806b791cdac1cdd03d1bb07386b669a39a69ac359c6cc3b1ad1b3601d373743c0f8c72dc73473600
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.l.l.r.l.r pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrllrlrl pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrllrlrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.l.l.r.l pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrllrll pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrllrlr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x7c6399ab9b035ad1cb8e0e79c7074d6b40db25a6a734f0da8d96c98e668366c7361d51ab69a26d4b91e3369a6cd839c6c78d86ad6439731c6d4c1ea59a0e669ac6ce635a1d646ab669a23d1bb073c1ad97239a7386d4366730f31cb586e36606e6c7839c71b34d4396d1ab4e0e9ad8763660d96c99b31ad1acd358d9a073639a371ce0d699ad34399a6b1acd8d61ab640e956b4d3666c6b0ea36b4d1365a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x6bd1bc1cf039ba1e1d63671d4366723a6b9721e36603c673636371b0738e68f1b835a69b34d80f31ade47370737406e6c7839c71cd8d6371b40359d26b1d8d636687546ada669a89ab592e473b0e6c3c6e0d9a6c6b363583666d31ad1b6396636686ab5a68369a734d1b1ab64c0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.l.l.r.r.l pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrllrrll pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrllrrlr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrllrrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x6ec39b0e6e0d669b34d60d669ad1cd8d987543666cd1c6ad923c6734d8d9b0733639b0d9a6a1cd8e63568d969c0e55b2d4e39358356b345c9ca6cd353635936668750
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrllrrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1e6f06f037a1b86cd58e67390371c76358e748dd8763581bc3b1b23761d360e569b2cd603e31ccde1d8d47a3701af46e1ce0e6e1e1b34d639a6c036729e393568751b589b659a8b91d33b1b23747360d69ab3583569ab35870d669ac734d86ad686b35a30369b1b3c721b5a1ad68c72cd4d5a6b0e3691bc3a68e6e0e59a6b358359a9cd3586c39a6b1ccd86b4d9a1ad3668e06ad9672c0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrllrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.l.l.r.r.r.l.l.l pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrllrrrllll pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrllrrrlllr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrllrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.l.l.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x6cf0e3a93a58e66cd3c6c1cd8e6c3b341cd8e783b343578d4d5c860f4a8d5ab66a2e4ea51356ae66d0cf2a4ea51748
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrllrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.l.l.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.l.l.r.r.r.l.l pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrllrrrlll pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrllrrrllr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrllrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.l.l.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x6b9be3073c0e6e86e1dc783c71b363678d40e66f0ec6b0f46e07a3a7839b83659cb1cd3580e9ae6e1cf01e7870dc6734d8d9b003c674d7a370e780f38e1e339a6c6cd80de61d373638073cf0e0f31adc6c73603d1be3039b8786d353668e6c6c1d353668e71b0d69acd81ce398e6c3599b34359b1b346d41ad9b1cd839b1ce1b34d439c71ab1ab3600
  decide +kernel
