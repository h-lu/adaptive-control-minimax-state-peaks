module

public import PeakReview.Proofs.BoxHigh.Part124

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7923 leaves, numbered 968468 through 976390 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrllrlrrrlrlrrrllrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.l.r.l.r.r.r.l.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x73cd8e6f00f377039bcf0078f0f1a6b91dc39366d1ada203b1e6f381e39e6806e6f3078e7603e1f81f1c366d4371ab1cb30ec6cd1b3358039b1b8ec686d46ad66a26b394dc6d26d39a2d0e36a46ee0f3c1ce0de707c6366ac0e569b39a2d365835c9b4b1b38d693965a1c39ab51b4e49cd34cd91b34d66359a1ad5a1cad3566a20
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrlrlrrrllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.l.r.l.r.r.r.l.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.l.r.l.r.r.r.l.l.r.r.l.r pass_llllrrrrrrllrrllrlrrrlrlrrrllrrlrl pass_llllrrrrrrllrrllrlrrrlrlrrrllrrlrr

theorem pass_llllrrrrrrllrrllrlrrrlrlrrrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.l.r.l.r.r.r.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.l.r.l.r.r.r.l.l.r.r.l pass_llllrrrrrrllrrllrlrrrlrlrrrllrrll pass_llllrrrrrrllrrllrlrrrlrlrrrllrrlr

theorem pass_llllrrrrrrllrrllrlrrrlrlrrrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.l.r.l.r.r.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1bb360ee3c1ccda839f1b81f1be039e1ad366b00da59ca734e6c2e4d5ad160e719b26ada2c73c36b4369b344e6c6cda1c6d486c39c6b4d9a1cd39b0e1ce63e1d8d0da8d69b394478f0e66c7634dc6d20d9e346ec3b8686b568377079e0dc1bcf03e3c1b35a6cd01b2cd4d9cd1726d4b06b936d1639b51ada2734e68cd90e06ae5686d4b353569ace51726d68b08
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrlrlrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.l.r.l.r.r.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.l.r.l.r.r.r.l.l.r.r pass_llllrrrrrrllrrllrlrrrlrlrrrllrrl pass_llllrrrrrrllrrllrlrrrlrlrrrllrrr

theorem pass_llllrrrrrrllrrllrlrrrlrlrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.l.r.l.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.l.r.l.r.r.r.l.l.r pass_llllrrrrrrllrrllrlrrrlrlrrrllrl pass_llllrrrrrrllrrllrlrrrlrlrrrllrr

theorem pass_llllrrrrrrllrrllrlrrrlrlrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.l.r.l.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.l.r.l.r.r.r.l.l pass_llllrrrrrrllrrllrlrrrlrlrrrlll pass_llllrrrrrrllrrllrlrrrlrlrrrllr

theorem pass_llllrrrrrrllrrllrlrrrlrlrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.l.r.l.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x6cd8e99e36438d6ad139669ce2d369617239e1d6d0e711ceb9a0f34e6c1e3c36a06b36a59a86e2ce539e1726ad68b0c78f0e36b44d69b361723c7c1ab66a1b34d9b0c6cdc8e6763710da8d5cad10da8d5cad10da8
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrlrlrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.l.r.l.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x7e1b1cde03ec1e1b353726e2c0f1f078d939c5c8eb87326ce35b441d38ed1b88dda1d9c39c703572b40dcddc0f1cee39b007c3f03b1b26e3391e7343c7870f1e1b51ad366881f0fc0f3c1b8da86f0d69b3439a73618771cdc0f1e1ad366a0f1e1b4d63b1a6cda41b3c68de1dc36436b4039d9cd81dc7360f1e1ab5a078f3639b03cdc39bb01e3e0d9ca78d93716806b68b3696366c6cdc871b526ad396728b900d5cad166d4b1b2d3696371c6da26d39b0b90e36a4e569ad5a2ce51720
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrlrlrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.l.r.l.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.l.r.l.r.r.r.l.r pass_llllrrrrrrllrrllrlrrrlrlrrrlrl pass_llllrrrrrrllrrllrlrrrlrlrrrlrr

theorem pass_llllrrrrrrllrrllrlrrrlrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.l.r.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.l.r.l.r.r.r.l pass_llllrrrrrrllrrllrlrrrlrlrrrll pass_llllrrrrrrllrrllrlrrrlrlrrrlr

theorem pass_llllrrrrrrllrrllrlrrrlrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.l.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x6b56cd0e69cd8639b1cd86d46ad688f3639b073639c36b06f83ec0d69b3658369ab1e33721c0d5cad0d966a6b4d9a8b936a584d9ca734d871b526b36966a2d1dc33c6d23a7875b439e10dad0e569b8b3944d9c5c9b58b1e38d8d5ad13669cd86721c6d621c6ae5688
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrlrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.l.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.l.r.l.r.r.r pass_llllrrrrrrllrrllrlrrrlrlrrrl pass_llllrrrrrrllrrllrlrrrlrlrrrr

theorem pass_llllrrrrrrllrrllrlrrrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.l.r.l.r.r pass_llllrrrrrrllrrllrlrrrlrlrrl pass_llllrrrrrrllrrllrlrrrlrlrrr

theorem pass_llllrrrrrrllrrllrlrrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.l.r.l.r pass_llllrrrrrrllrrllrlrrrlrlrl pass_llllrrrrrrllrrllrlrrrlrlrr

theorem pass_llllrrrrrrllrrllrlrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.l.r.l pass_llllrrrrrrllrrllrlrrrlrll pass_llllrrrrrrllrrllrlrrrlrlr

theorem pass_llllrrrrrrllrrllrlrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x79668b2dc5a6d4b1e38e36d1369cd85c871b589cab5ad16728b90ba93ca94
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.l.r pass_llllrrrrrrllrrllrlrrrlrl pass_llllrrrrrrllrrllrlrrrlrr

theorem pass_llllrrrrrrllrrllrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.l pass_llllrrrrrrllrrllrlrrrll pass_llllrrrrrrllrrllrlrrrlr

theorem pass_llllrrrrrrllrrllrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1e55ab4dcad16728b3a9454
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x7956ad5a2ce51727528
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x6e365a8e69a6c359a6b0d9a6b1acd0d669ac6b360d599ac6cd1b34d86b34d90d9a6b1acd86cb46cd35360d669ac6b361b34d46b34d4d86cb34d60d69a969ab1acd358359b1b346c6ac9ab3346accd636686d435669ac6cd1b34d61aad91acd8d9a383659a6b1acd1acd3586b363646cd363668d586b34d4d8d5983956acb350
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlllrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1acd358d66c356a3569b24d96a66c8d9a6a69b31acd0ea8e569acd61355ac9752359a6b1acd86cd351acd35386cb3350
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlllrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1f1e0e78d8d9b0366cd8d9a1cd8e68d99a0f8e1b3669a86cd58d668399b1b346cb46cd35346acd3586cb34d6366839b1cd86b363646d363668d586cd3534d598734d363566359b06accd635a3669b039b1c9ab1ab346ccd86ccd8d686cd358d6686b34d6359b0d9a6a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlllrllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x6f60e6e0ec6cc6b361cd8d683c74735874d8d9a1acd358d66c0e9b1b34734d61acd8d9a1b34d8d9a365839b1cd86b4d8d9a1cd358d9a36586cd8d9356356683669b1b346cb1b34d4c6accd1ab34d636683666c6b46b4d86b34d46b36364d586cd3534d986cd3534d66359a1b334d635a6c0
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlllrllrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x7c3e0f8f06cd9a6a1b3658e69a6876366c3669ac0df1c1e639c6ac1cec3b1b307363935635668d99b0d666b1b340e761d6366878e8e6c1acd358d9a3669ac1ccd366359a359b1ac35a6c6cd03e86dc1d358d668e69ac1e38e6c39b1ac3669b1b341cd8d68e69b0d669b2359b1b346ac0d9a6a69b31acd1acd3586b4d8d9a1b34d6359a361acd8d935635661acd8d9a3563659a3666c0
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlllrllrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x763cdf1c0e73b00dce760f1ce81f0fa0f31b3586cd3661d366359a03b86f1ce1e39c06f1ce1e36836e1cd8734d6359b00df1e07c70e6cd3506f30ec6cd06e39b0d9a6a3669a9b0d9669ac399a69b31acd06e6c6cd0e6c7346ac39a726c6acc366ac6b346ccd835666b1b346cd3581b3563969a3599ac3666b1b34359a6b1acd8359b1ad1ad361b34d41ce8e9ac39c734359a6b1acd83666c6b46cd361acd350d9a6b1acd1b2c6cd35340
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlllrllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.r.r.r pass_llllrrrrrrllrrllrlrrrrrlllrllrrrrl pass_llllrrrrrrllrrllrlrrrrrlllrllrrrrr

theorem pass_llllrrrrrrllrrllrlrrrrrlllrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.r.r pass_llllrrrrrrllrrllrlrrrrrlllrllrrrl pass_llllrrrrrrllrrllrlrrrrrlllrllrrrr

theorem pass_llllrrrrrrllrrllrlrrrrrlllrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.r pass_llllrrrrrrllrrllrlrrrrrlllrllrrl pass_llllrrrrrrllrrllrlrrrrrlllrllrrr

theorem pass_llllrrrrrrllrrllrlrrrrrlllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r pass_llllrrrrrrllrrllrlrrrrrlllrllrl pass_llllrrrrrrllrrllrlrrrrrlllrllrr

theorem pass_llllrrrrrrllrrllrlrrrrrlllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l pass_llllrrrrrrllrrllrlrrrrrlllrlll pass_llllrrrrrrllrrllrlrrrrrlllrllr

theorem pass_llllrrrrrrllrrllrlrrrrrlllrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x6ad36b16728b4da96359a6cd1726acb1ab335366871b5a26ad3668b90
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlllrlrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1bc39b839ac6b4734d839c734734d61acd8d9a0e69ac6cd86cd351acd364d60e6c7361b34d46cd8d93561b2d34d60d669a9b1ab31acd86b363583669b1acd1b2c6cd35346accd61ab34d636686ad358d66c0
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlllrlrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x7c3e0f31b3561b34d9874d98d66839da1d8d9a1ce8e6c1acd358d9a3669ac0e747358738d9a1acd358d66c1b33635a35a6c359a6a0de1cd8736358d66c1cd8d9a39a6c359a6c8734d63668d963669a9a0d99a6b46b4d86d46ad3649b34d4cd91b34d4d366359a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlllrlrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1d8dcdd83c73a0378e743c7381f0de0ec6cc6b361cd8d680ee1bc73878da06f1cd1b360e6c7361b4d8d9a037c61e6366c1bb0e9ac1cd34d8d598d66c359b1ac1cd58e669a3599ac3666b1b343569ac6b3606cd358d9a359a6b0d66c6cc3669b1b346ac1ce39a399b0d69b1b343669ac6b346cb0d66c6c9ab1ab340
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlllrlrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.l.r.l.r pass_llllrrrrrrllrrllrlrrrrrlllrlrlrlrl pass_llllrrrrrrllrrllrlrrrrrlllrlrlrlrr

theorem pass_llllrrrrrrllrrllrlrrrrrlllrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.l.r.l pass_llllrrrrrrllrrllrlrrrrrlllrlrlrll pass_llllrrrrrrllrrllrlrrrrrlllrlrlrlr

theorem pass_llllrrrrrrllrrllrlrrrrrlllrlrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1b9b1cd8371cd86ad6839b1cd86cd3646d363668e0e6cd8d9a1cd8e68d961cd8e4d58d59a0da59a9ab2d35835a6cd85c9b4b1b34d4d364d66870d9a6a6c6ac9acd1b33635a1ab5686ad359b08dc6ac6b346ccd86ccd636686cd358d6686b36358d66c356a1ad363668d58d969a0d69b4b350
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlllrlrlrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1b36399b0e36b13569b3172366c6cd1ab1b2c9ab3350da8d5ab44d966a6cd361c6d48d599ac6cd1b34d61ab4d91ad363668e1b34d4d8d590
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlllrlrlrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.l.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1f0f83e386cd961b358d668763668d99b0379876399a1cec3a6b0734d34d98d668d66c6b039d874d98738e686ccd8d68d69b06cd358d9a3669ac359b1b20
  decide +kernel
