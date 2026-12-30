module

public import PeakReview.Proofs.BoxHigh.Part120

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7537 leaves, numbered 937872 through 945408 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrllrlrlrrrrrllrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x6e4dc58ed1cd89e39a38da90e36ad13695a6acb4d617236cb4734d31acd351cd358d9a1ab59a1b2cd4d69b09b34d6359a36356a438
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrrrllrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1b8f1c768e711d8eda0ed39a1e370e03e1d8ed07b83b8769cd01b2b539c5c9b52c0f61d8f3639a07ce0f31b581e3c38da935a6c9723c6d1ab1ab26b3341d9cd0e784f1e1b51ab523734d46e39361ad34d60d5ab40f1e1f1c3734d436ac72d343b1b46cd606f8e0f31b560dd874e60e6c7271ab26ad1b33635a06ec3b1b0dc7360d666b1ad1b34d8369b31acd1acd3586b34d903572b459ca6acb35359a6b0cda935a6a5a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrrrllrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.r.r.r.r.l pass_llllrrrrrrllrrllrlrlrrrrrllrrrrrll pass_llllrrrrrrllrrllrlrlrrrrrllrrrrrlr

theorem pass_llllrrrrrrllrrllrlrlrrrrrllrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x6f8fc03f83ec06cd9b1d8cf1b2037ee06de7801df3c0737980e7879e0dc36b5a1b39a23e386d586d58d6600e6c73c61c6b5a26cd4dc9b8b0b91f0ee18f9c1f1e0db50356d2ce50d9ca6cda4da7345a13d1b689b39b0b91b5a6a39a7270e5a69a86d46ad966a20d9ad366c1cd8e730e1cf18f61dc38372b435a6cda58473c3c66e4770d36d46b6883e1dc346ee0f3c1b81ab95a0f9e07c7836d41be30f31cd81ada2ce539a699b26ac1b8db1369cd17236ac734d26b3350e06ada95a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrrrllrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.r.r.r.r pass_llllrrrrrrllrrllrlrlrrrrrllrrrrrl pass_llllrrrrrrllrrllrlrlrrrrrllrrrrrr

theorem pass_llllrrrrrrllrrllrlrlrrrrrllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.r.r.r pass_llllrrrrrrllrrllrlrlrrrrrllrrrrl pass_llllrrrrrrllrrllrlrlrrrrrllrrrrr

theorem pass_llllrrrrrrllrrllrlrlrrrrrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.r.r pass_llllrrrrrrllrrllrlrlrrrrrllrrrl pass_llllrrrrrrllrrllrlrlrrrrrllrrrr

theorem pass_llllrrrrrrllrrllrlrlrrrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.r pass_llllrrrrrrllrrllrlrlrrrrrllrrl pass_llllrrrrrrllrrllrlrlrrrrrllrrr

theorem pass_llllrrrrrrllrrllrlrlrrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r pass_llllrrrrrrllrrllrlrlrrrrrllrl pass_llllrrrrrrllrrllrlrlrrrrrllrr

theorem pass_llllrrrrrrllrrllrlrlrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l pass_llllrrrrrrllrrllrlrlrrrrrlll pass_llllrrrrrrllrrllrlrlrrrrrllr

theorem pass_llllrrrrrrllrrllrlrlrrrrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1be3e03f0f06e371b46c837c61d8d9a0e6e1cd86cd635a35a6874d98d668e69ac35a6c6a1cd8d6364d5359668734d34d56358366e8e6c39c6c1e39c3c730d66c6b1ac878e639a35a698e69a6a6a8733658e6668d6686cd358d64d94d9668d668d590
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1e3c3cf06f781e70dcd3506f30ec6d01be61d8da1ba39b039bb073706d639668d666c366c6b407c7836e8e6c371b039b8da36473639a35a6603f1f01f1f0366ec3b1b30e7473601bf0f03f0e1cf0e71b1a81cdf1c0e6ec0dcd8e686e39a3658736393635661b563598d66c0f8f06d9b1b21cd9639a69a1d8d9a3666b06cd3534d598d668d669ac0f31cd58734d61d358d9a1acd8d6359a1accd63668d9a6c359a6a0e6e1e361acd8d63591d358d9a369a359a61cd34d4d535580
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.r.l pass_llllrrrrrrllrrllrlrlrrrrrlrll pass_llllrrrrrrllrrllrlrlrrrrrlrlr

theorem pass_llllrrrrrrllrrllrlrlrrrrrlrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1b8e6c3669a8d9a6a6c3659a6b0e59a6b1b34359a6b1acd835666b1ad1b34d86b34d43669ac6b346cb1b34d4d0
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrrrlrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1e3c3e31b561b6359876366359b037987636686e8e9ac1cb4d35359a359a6b03761d358738e686b36358d66c1b3358d9a3669b0d669b20f87873635a369b0738e68e66c359b1b21ccd8d9b0d99a8d669a9a0d5969ac6cd361c6d49ad352e46cd3534d59359a0e6ac6b346ccd86ccd8d686ad359a1ab35359b0c6b4d8d9a3635646cd363668d58d96a68d599ac1ab568359a6b1acd1b2c6cd35346acd3586cb34d636686acd4d66c1ab334d68d69b0e0
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrrrlrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.r.r.l.l.l pass_llllrrrrrrllrrllrlrlrrrrrlrrllll pass_llllrrrrrrllrrllrlrlrrrrrlrrlllr

theorem pass_llllrrrrrrllrrllrlrlrrrrrlrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1cdf1e07c70e6cd3506f30ec6cd039be381e39d81b66c6cc39b1cd1b2c39a69b1ab30d9ab1acc6b36039bb078e70735639668d666c3666c6b41e6366c3669ac3a6b1b34359b1ac6b340
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrrrlrrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.r.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1cdf1e039be380de39c3c7307c370e6c6b1b4d81f0db0da6c6cd0e66c6cd86cb41b9b1b3439b1cd86cd350e6c726ac6cb340f3c1bc7346e36073c6c6cd839b1cd86b363641f1e0d9b36364366cd351cd34d81ce39a399ac359b1b235a6c6cd1ab0d9a6a69ab30d9a6a6c6acc6b340
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrrrlrrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.r.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1be1d8f39c3c73807b83b86f1b1cd8039bbc0737c78079bb078e703e1f0798d9b0d9a6b0e9ac6b340f87c1d366359a39a6b073a39b0e71cd0d9a6b1acd0378e70f1b06f0e6c39a6b1b3606e39b0d9b1b239a6c6cd1ab00
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrrrlrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.r.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.r.r.l.l.r.r pass_llllrrrrrrllrrllrlrlrrrrrlrrllrrl pass_llllrrrrrrllrrllrlrlrrrrrlrrllrrr

theorem pass_llllrrrrrrllrrllrlrlrrrrrlrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.r.r.l.l.r pass_llllrrrrrrllrrllrlrlrrrrrlrrllrl pass_llllrrrrrrllrrllrlrlrrrrrlrrllrr

theorem pass_llllrrrrrrllrrllrlrlrrrrrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.r.r.l.l pass_llllrrrrrrllrrllrlrlrrrrrlrrlll pass_llllrrrrrrllrrllrlrlrrrrrlrrllr

theorem pass_llllrrrrrrllrrllrlrlrrrrrlrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1bdc0e6ec0f3639b078f0d9a6a1e38d963669a9a1b963669a3599ac0ee1b9b1cd06e69a371cc6ac1e636ac369acc1b36364d58d9668d99b0d99b1ad03ce1b961b58d661d8e6366c1ab3358d68d69b0734d34d98d668d669ac359b1b20
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrrrlrrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.r.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1e3cdc39cc0f370f1b07c3c39a6b1b3603b1e6c73606e6c723c6d1b2c0dd1cd61b8e686cd358d6686cd8d6359b0d9a6a1ad363668d58d966873363668d58d9a6a68d599ac0f1f07358d9a39a6b06e39a39c6c35a6c6cd0738da366c3669a8d66c6c9ab078dc3669a8d9b1b26ac3669a9a6cc1acd8d9363566359a359b1ac0
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrrrlrrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.r.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1f0fb03be60e6ec078f0ee1b9a686d635a6876368d9ac078f0f31b46d35874d8d9a0dd876361b8e6c1accd635a3669b01e6e1cd83c7c1cd63668e69ac0f1e1cd358d9a1b8da366c3669a80e79bcc1cdd01e6e873703c7c1d8e68d99b0e6b1ad01e3ce70f1cc0f8e639b07c3c39a6c6cd01bce0f31b560dd874e60dc726c6ac9acd1b33635a0dcb46d34d1acd358734d636686ad359b0369b31acd1acd3586b3636686cd358d668d8371cd1ce361ad3636686b34d6359a36586b36364d58d5980
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrrrlrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.r.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.r.r.l.r.l.r pass_llllrrrrrrllrrllrlrlrrrrrlrrlrlrl pass_llllrrrrrrllrrllrlrlrrrrrlrrlrlrr

theorem pass_llllrrrrrrllrrllrlrlrrrrrlrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.r.r.l.r.l pass_llllrrrrrrllrrllrlrlrrrrrlrrlrll pass_llllrrrrrrllrrllrlrlrrrrrlrrlrlr

theorem pass_llllrrrrrrllrrllrlrlrrrrrlrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1ee0f3c1bd8770de398e6c06f3c0f8f06e69a803f1e07c78366f30ec6cd0dd1cd600
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrrrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.r.r.l.r pass_llllrrrrrrllrrllrlrlrrrrrlrrlrl pass_llllrrrrrrllrrllrlrlrrrrrlrrlrr

theorem pass_llllrrrrrrllrrllrlrlrrrrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.r.r.l pass_llllrrrrrrllrrllrlrlrrrrrlrrll pass_llllrrrrrrllrrllrlrlrrrrrlrrlr

theorem pass_llllrrrrrrllrrllrlrlrrrrrlrrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.r.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x763e39c3c6c0de3639b078dc366c6c83cf06e6c6cd06e69a8e6c726b039c73473361acd8d91b34d8d9a3561acd3534d5986cd35363566359a0f86e1cd358d9b0738da39a6c359a6a1ccd8d9a3658d9a6a6873639a3658d9a6a68d599ac1b2d4d353568d669ac0
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrrrlrrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.r.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1f60df3c03cdd83c7381e3e0f31b386cd351d366359a07c3e0e9b31acd1cd8d60dd1cd61ce39a1acd358d6681f1ce1e360f878734d6366c0f1e1b3636473363668d9603b1f1cec1e39c07c73878e60f87c1d358d9a39a6b01dc378e639b0378d8d9b073639b0d9a6a06ed0ec6cd0e747360d659a9b34d60d99b26ad1acd3586d43666c6b46b4d86ad46b34d9239c6d1ccd86b34d46b36364d586cd3534d980
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrrrlrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.r.r.r.l.l.l pass_llllrrrrrrllrrllrlrlrrrrrlrrrllll pass_llllrrrrrrllrrllrlrlrrrrrlrrrlllr
