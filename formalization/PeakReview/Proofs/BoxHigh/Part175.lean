module

public import PeakReview.Proofs.BoxHigh.Part174

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7954 leaves, numbered 1355533 through 1363486 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrllrrrrrlllrrrlllrllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.r.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1bc66e4770eb50e6cc0f1cf07b83b1d681e2ae73466ad49ad03c6c78e61aad691cd358e6cc6b0ea0d9e70eac366b30ec6c6cd81f8c3b1d83d874e0e69a66cc6b46b34d607c398f1cd0d696b48e6b1ad1b34d61ab503aa55ad34d69a2ec9350f9a1cf09b2ea479a7343c786ad0dc66acc1d51d9a2ad9a6a66c9ad09aad69a2ea475639a68d666b0e6b1b3435a69acd0d669ac6b4d8750d69a6b3466ad484
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrrrlllrllllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.r.l.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x6f19b91dc33b51ce20f1cc78f1da06ae5683c73e681ec3b1e6c73601b8abc6e19b526ad9a2e41e37139e17523b4e6878f0e1e3c36a35a6cd10ea0df1e0ed43ad366c1b8e6c383e3c1d9a6a1d9639a69a07b0ec769cd03de07c70f2c0e6e1726d62c73639a38d593565a07b83ce1e69a83e61d8e839b1cd1b1b34d49ab3351cb34d636683cd8e478e3561e33635661d58d98d99b072b4d66c039572b4d5a966a2d36a50
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrrrlllrllllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.r.l.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x7f60fcf003f83f3c01bc66f11f1e0eb4d9a0ecd366c1b8e6c3a803fe3c07f1c01fe3c07d80e7c783b3636683b34d473639360f31d586d359803c731ee0f3c1ea07951b34dc9ae68b09abd4734e6c2734e68ba90bd4a91f8f03e3c1b5a6cd80fc781f1c36ccd40da7345a6d4b1cd8e68e36a4d59683b51b4e689cd8e6c38dad11b669b239b1cd1c39a7269ab21b50db36366873639b0d8734e68cd9661cd58e5a68d666b072ad6686b4d4b9354d669ac20
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrrrlllrllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.r.l.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.r.l.l.l.l.r.r pass_llllrrrrrrllrrllrrrrrlllrrrlllrllllrrl pass_llllrrrrrrllrrllrrrrrlllrrrlllrllllrrr

theorem pass_llllrrrrrrllrrllrrrrrlllrrrlllrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.r.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.r.l.l.l.l.r pass_llllrrrrrrllrrllrrrrrlllrrrlllrllllrl pass_llllrrrrrrllrrllrrrrrlllrrrlllrllllrr

theorem pass_llllrrrrrrllrrllrrrrrlllrrrlllrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.r.l.l.l.l pass_llllrrrrrrllrrllrrrrrlllrrrlllrlllll pass_llllrrrrrrllrrllrrrrrlllrrrlllrllllr

theorem pass_llllrrrrrrllrrllrrrrrlllrrrlllrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1bfc7c03fe0fb000ff1f00dfc3e006cfc3f01e79a7360797343c7875073cd8e683cd3478e35601b761cd1e3b0e6c0e6e1e39e06ccd935a3666cc6b407ec1f40dd8eb0e9b30ec71cd80dd8e8e6c39c6d07c3a70f1cc359a6b1acd800ddfc3e01cdf1b801e6f8dc07379b1c80e787e1e0e738da366c0d9ccd8d9a1cd8e6c3669a83b8e686e3669a8738d58e69a9a00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrrrlllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.r.l.l.l pass_llllrrrrrrllrrllrrrrrlllrrrlllrllll pass_llllrrrrrrllrrllrrrrrlllrrrlllrlllr

theorem pass_llllrrrrrrllrrllrrrrrlllrrrlllrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x79be39d0f1ce01e39f1cc73600f1e1e6eb078e740f1e1e69a3c71ab0e669b30e9b31acd03c78763663666c39b1ad06ec3a6cc371cd0d669ac6b3603e39c3c73078f0e69ac6d3607c3c369b1b34399b1b361b2d403c7c1f1ce1e3983c7c1cd635a39a6b03c786cb646cd8e66c360f3639b078f0d9a6a1e3c3658d9a6a681bcdc39b03cd8e6c1e3c39a6b1b340de6c736079b1cd0f1c6cb0371cd8738da1ad34d9a1acd358d66c3561acb64cd5986cd8d9a3563659a35666b00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrrrlllrllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.r.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x6f0f8f06d9733606d5b239b1cd870771cd83787398d68e6cc6b40de1b2d91cd8d9b0d80fe1f601f1e0dccd8e66c06fd837a03e39c1b8e71b1cd8d601cd8f61ce0ea8d5cd6935a1356c97523d87361bac39b306b4d35a686cd698d68d99ac6b4356a1acb593356a40
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrrrlllrllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.r.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x77e3f007379bb41cdd6800de1f1bf00e6cd3e1a6bb440e6cd3e1a6ba41e363e781e70f503e68a83cdf1cd80e6f3639a01b8f8f0736a1b356cd0e6c7361c1e6c7360dc6b4d90e786cd351cd8e4d8073c3ce6c1b8d5b21ccd69879b1c8f1c6ac3999ab303f1e079c36cb506f30ed1b341cd8e6c38d5a935a39a6a69b31b3400
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrrrlllrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.r.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.r.l.l.r.l.r pass_llllrrrrrrllrrllrrrrrlllrrrlllrllrlrl pass_llllrrrrrrllrrllrrrrrlllrrrlllrllrlrr

theorem pass_llllrrrrrrllrrllrrrrrlllrrrlllrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.r.l.l.r.l pass_llllrrrrrrllrrllrrrrrlllrrrlllrllrll pass_llllrrrrrrllrrllrrrrrlllrrrlllrllrlr

theorem pass_llllrrrrrrllrrllrrrrrlllrrrlllrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x78f0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrrrlllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.r.l.l.r pass_llllrrrrrrllrrllrrrrrlllrrrlllrllrl pass_llllrrrrrrllrrllrrrrrlllrrrlllrllrr

theorem pass_llllrrrrrrllrrllrrrrrlllrrrlllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.r.l.l pass_llllrrrrrrllrrllrrrrrlllrrrlllrlll pass_llllrrrrrrllrrllrrrrrlllrrrlllrllr

theorem pass_llllrrrrrrllrrllrrrrrlllrrrlllrlrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.r.l.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1fe780fcc03fc60fb01cf8e1d5a875639a69a1d8da366b00dfa1b701db87360dc74d8d9a39a6b00f7079e0dc1f383cc6d581cad35c966a86b935b458db1ad272cb50e1b56a39a724e69a66c8e69acc6b3436ad0e569ad35846ec3a6cc371cd836669ad1ad360d9a6b1acd1acd3586ad4359a6b1ad361b34d46b34d9380
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrrrlllrlrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.r.l.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x78f0f376736039bcd3901b8eda1b26ce35b4479a734371c39c6ac72d2073c3cd8e6c1b8d5a873c3658e69a987968e668d9a6b03f1e07c70dab06ec3b1b30734e68b9359635666a6b4079cec1e39c0f1e1d6399a3666b0e6b1b340f1f074d6359a39a6b06e8e6b0dc7343669b1acd00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrrrlllrlrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.r.l.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.r.l.r.l.l.l.l pass_llllrrrrrrllrrllrrrrrlllrrrlllrlrlllll pass_llllrrrrrrllrrllrrrrrlllrrrlllrlrllllr

theorem pass_llllrrrrrrllrrllrrrrrlllrrrlllrlrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.r.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x79bb7839bada007379bcd341ce7400e787c6d8366ad9ca0d9b4e58f1b26cb9073c63e1dc3436a0f37a0e6eb01cf0dc9b8b1da39c4e666c81e3c3ae687389e3363591d63663666c0f98798e6c1bb0e9b306d2b53569ac00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrrrlllrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.r.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.r.l.r.l.l.l pass_llllrrrrrrllrrllrrrrrlllrrrlllrlrllll pass_llllrrrrrrllrrllrrrrrlllrrrlllrlrlllr

theorem pass_llllrrrrrrllrrllrrrrrlllrrrlllrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x7f381b7c780367634dc6d88f3c1b87356b439a73610371f1e0db5a0e6b4d9ac1cd8e78c383e37b01b366a6d35a06cf1a6b691e6c39c366d686d39b083e1e70c7cf03e3c1b6b406ada59ca01f8f03e3f01d9a6cd80fc7dc01fce07f1e00dd8ce6c8f3c1e1d6b436736100da7361726d68b1cd8e7630e356b944d9b4a78db44da73617216d480
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrrrlllrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.r.l.r.l.l pass_llllrrrrrrllrrllrrrrrlllrrrlllrlrlll pass_llllrrrrrrllrrllrrrrrlllrrrlllrlrllr

theorem pass_llllrrrrrrllrrllrrrrrlllrrrlllrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x78f0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrrrlllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.r.l.r.l pass_llllrrrrrrllrrllrrrrrlllrrrlllrlrll pass_llllrrrrrrllrrllrrrrrlllrrrlllrlrlr

theorem pass_llllrrrrrrllrrllrrrrrlllrrrlllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x79bbf1f8039bbdc0e6ee39b0001cde6f379b1cd039bac01cdf1ce1e39c000
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrrrlllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.r.l.r pass_llllrrrrrrllrrllrrrrrlllrrrlllrlrl pass_llllrrrrrrllrrllrrrrrlllrrrlllrlrr

theorem pass_llllrrrrrrllrrllrrrrrlllrrrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.r.l pass_llllrrrrrrllrrllrrrrrlllrrrlllrll pass_llllrrrrrrllrrllrrrrrlllrrrlllrlr

theorem pass_llllrrrrrrllrrllrrrrrlllrrrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1deb606fc7dc003675cd0e66365ae688ee3f01b66a6cd81cda69dc34d6e6883e1e31f383cf07a81da5403675b0d4d6b9a23e3ee01cd9a770cde6881b669dc3379a20f878c7cf03cf07b3407cd1501f3c0f3c1db340fec1f9e007e87de00dd3c39b88ef079a6f0e72079a6e3683c73c1e5400d73455f0f18f9e079e0f6680f9a2a3749d29ecd0e69cd84e6736177272884dd274a7b3436736139cd85da6a217b93945480
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.r pass_llllrrrrrrllrrllrrrrrlllrrrlllrl pass_llllrrrrrrllrrllrrrrrlllrrrlllrr

theorem pass_llllrrrrrrllrrllrrrrrlllrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.l pass_llllrrrrrrllrrllrrrrrlllrrrllll pass_llllrrrrrrllrrllrrrrrlllrrrlllr

theorem pass_llllrrrrrrllrrllrrrrrlllrrrllrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1ea952ad69a6cd345d649a9b34d359a3365a98d685d969a27528
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrrrllrllllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x78f3639b03cb91cf0c3bc1e6c6cd81e5b23c6c60d96c99b31ad1b2d93356a635a0f1e1b4b691ce3639c6c356a1b2d933661e3c3596c8d9b1b346ac365b266cc1ad34d69a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrrrllrllllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1f83ee03ed0e6c37968736607d83ec0e672e4c6b4738cd6635a07c3e0d69a6b4d0e71b47398d686ad41dd1cd61ce39a0db873706ccd8d68d69b039b87361ad34d66873635a369b0d5a80f1fc781e70ecb507cc3b1d01f61ce1ec39c0fb07d073598d68e6b1ad01d8fa39c3c7340f8e68e6c1f0f0d9a6b1acd01f1e0ecb6439cb930f31b61b3660d969a6b34d60e6c7346c6cb531b346b3358d9a1d6435a69ad3466cb648e9cc6b34734d61acd8d91b34d6359a3561acd364cd5980
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrrrllrllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.r.l.l.l.l.r.l pass_llllrrrrrrllrrllrrrrrlllrrrllrllllrll pass_llllrrrrrrllrrllrrrrrlllrrrllrllllrlr
