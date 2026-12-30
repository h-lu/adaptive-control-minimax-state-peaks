module

public import PeakReview.Proofs.BoxHigh.Part153

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7751 leaves, numbered 1193481 through 1201231 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrllrrrlrllrrrlrrrrrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1e39e69cd80f1cf3c63d87638039e1726ad68b1b8e6c3a8d69b3944dc9b8b1e3713996c85b520eb6873c278f0ea359b34479b1cd83c7e06d43ec1f606b4da6cb06cd8ec67364381b50
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrlrrrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.r.r.l.r.l pass_llllrrrrrrllrrllrrrlrllrrrlrrrrrrlrll pass_llllrrrrrrllrrllrrrlrllrrrlrrrrrrlrlr

theorem pass_llllrrrrrrllrrllrrrlrllrrrlrrrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x73639bb680d5b2b94366ca78dc4e785c84ed1ce278f0cdad11da7360f1e1c3c7e06ad686cd366d08751ab4d5ad167288
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrlrrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.r.r.l.r pass_llllrrrrrrllrrllrrrlrllrrrlrrrrrrlrl pass_llllrrrrrrllrrllrrrlrllrrrlrrrrrrlrr

theorem pass_llllrrrrrrllrrllrrrlrllrrrlrrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.r.r.l pass_llllrrrrrrllrrllrrrlrllrrrlrrrrrrll pass_llllrrrrrrllrrllrrrlrllrrrlrrrrrrlr

theorem pass_llllrrrrrrllrrllrrrlrllrrrlrrrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x6ce53726b9a2c2e4d5b52b458ed46d39a273639e30cdad11d729b937160e6c73b1870f8770c7ce0f8e1d81aba5686ce94db49b4d2e421d472b4d5ad459ca26b53726b68b0b93572b458f51b4e689cd8e4b6475639663666871ab566a26ad358d69b0b6a42da90
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrlrrrrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1fc3f01e66e478cf46e2079e1d6d0e784763ae683cd391e38d80fae681b79a7206e2ce53c785b526ad4b407ee07d80f63b43b4d1e3383cc75874d980f63ac3a6cc3b1c7360737439b8399a6c9acd1acd35803c73ec3ce1e0f9c1e63ab007c3c7d874e1e39b0078ded03572b4366a6d9365c84f1c9cb691da734371c371b1ad21c6ada59a88e6f34d073741ce2e4d963666a6b41da39c4e671ac8eb1b31b33436a1d6399a3666b0e6b1b343569acd0d5a6b1ad36180
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrlrrrrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1fe3e01fec1f9c003f1e0ed683ad366c1e3c383e3ee01d9a7337207b19b6479e0f0ec7320dbc1cdd606adc59ca00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrlrrrrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.r.r.r.r.l pass_llllrrrrrrllrrllrrrlrllrrrlrrrrrrrrll pass_llllrrrrrrllrrllrrrlrllrrrlrrrrrrrrlr

theorem pass_llllrrrrrrllrrllrrrlrllrrrlrrrrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1fb81fc7803e33723b8676a39c40f9e0f0eb5a1cf08f8f075a6cd0766c7336e20f1f81b568073769cd039bcd8e78c037166d4a78f0cdad135a6d3585c80
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrlrrrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.r.r.r.r pass_llllrrrrrrllrrllrrrlrllrrrlrrrrrrrrl pass_llllrrrrrrllrrllrrrlrllrrrlrrrrrrrrr

theorem pass_llllrrrrrrllrrllrrrlrllrrrlrrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.r.r.r pass_llllrrrrrrllrrllrrrlrllrrrlrrrrrrrl pass_llllrrrrrrllrrllrrrlrllrrrlrrrrrrrr

theorem pass_llllrrrrrrllrrllrrrlrllrrrlrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.r.r pass_llllrrrrrrllrrllrrrlrllrrrlrrrrrrl pass_llllrrrrrrllrrllrrrlrllrrrlrrrrrrr

theorem pass_llllrrrrrrllrrllrrrlrllrrrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.r pass_llllrrrrrrllrrllrrrlrllrrrlrrrrrl pass_llllrrrrrrllrrllrrrlrllrrrlrrrrrr

theorem pass_llllrrrrrrllrrllrrrlrllrrrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r pass_llllrrrrrrllrrllrrrlrllrrrlrrrrl pass_llllrrrrrrllrrllrrrlrllrrrlrrrrr

theorem pass_llllrrrrrrllrrllrrrlrllrrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.r pass_llllrrrrrrllrrllrrrlrllrrrlrrrl pass_llllrrrrrrllrrllrrrlrllrrrlrrrr

theorem pass_llllrrrrrrllrrllrrrlrllrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r pass_llllrrrrrrllrrllrrrlrllrrrlrrl pass_llllrrrrrrllrrllrrrlrllrrrlrrr

theorem pass_llllrrrrrrllrrllrrrlrllrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r pass_llllrrrrrrllrrllrrrlrllrrrlrl pass_llllrrrrrrllrrllrrrlrllrrrlrr

theorem pass_llllrrrrrrllrrllrrrlrllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l pass_llllrrrrrrllrrllrrrlrllrrrll pass_llllrrrrrrllrrllrrrlrllrrrlr

theorem pass_llllrrrrrrllrrllrrrlrllrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1e39f474e1c83c730fb078754e59a355a3691e63ab0e9acc3a71b4359a691d38d352d5a546ad548fcc3b1d0f47381f60f83ac6cc6b361cd8d607c3c39ac6b46a3a71cd1cc9aca1e53c66a8d51cb34d63668d693594d69b1a935548
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x78e7d8770f2c1ec3b1c03c73e398e40fe3c07f181e9c73473360e6e1e361ad36366839cc7361acd351b4d8d93560ecd351cd8e68d58734d34d6607c783b8e68d9b03b36366878dc359a6a0f8e1d9a6a1d58e69a6839a6b1b361b2c6b34d4d1b2ccd61b2ccd636681f1e0ecd8d90ecd351b4d343cc7474d60d9a6a69b31acd1acd358371cd1ab1b34d4d1ab33586b3358d686cd363641f43e0e9ab1acd1ad23b1d1cd61ce361b34d8d43a71b46a6a9ad2a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1e7f8781f8783ccd8d9b01f8f03e31d9601fc781f1c3b34d41f30e9d03f8e07d81d9b1b239b1cd1ab0e6c7269ab30e9acc6b34073ec3a70f1b40f8d27c336940
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.l.r pass_llllrrrrrrllrrllrrrlrllrrrrlrl pass_llllrrrrrrllrrllrrrlrllrrrrlrr

theorem pass_llllrrrrrrllrrllrrrlrllrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.l pass_llllrrrrrrllrrllrrrlrllrrrrll pass_llllrrrrrrllrrllrrrlrllrrrrlr

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1f0f0d9b1ad1ad360e9c734733586b36364399ac6cd86cb46b34d4d0f1b86cd351b34d4d1b2cd3583669a9a6b1acd1acd3583669b1b346ac6ccd4d1ab33586accd635a1ad3636683659a6b1b346cd346b29ad36364d50
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x78f0d9a6a366c6c9b0d9a6a69b30d9a69acc6b34359a6b1acd835666b1b346cd3586b34d4359a6b1acd86ac6b34d4c359a6b1acd86cb1acd35346cb34d60d5966a6b34d60d69b1b346c6ac9ab2d1ab3358d68750
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrlllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x7d83e0ec6b31b33473635a0ec761d35874e39a1ab35359b03a71cd1ce3686b4d8d9a1acd358d66c3560f8786d3636687336366c365a86cd8d9a3563659a0d5ad16729ab2d4d683666a6b46cd35871ab5a26cd352e46b34d4d3564d66870d66c6cd1ab1ab31b3346accd8d686ad9a1ab35359b08f1c6ac6cb5346accd61accd635a1b34d8d6686b34d6359b0d69a86b4d8d9a3563659a0d5b2b50
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrlllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.l.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1b2cb4d6359a6b0e36b44d5a6a5c8d66c6c9b1ab26b3438d5ab44d59a9acd85c8d99b1ad1ad361ab51acd8d926ccd4d350
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrlllrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.l.l.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x7f1c0fb03b3636473639a3561cd8e4d35661d8d66359b03e3c1e6c6c8765a8e69a1e63a3a6b06cd3534d6359a359a6b03cc7561d359874e39a1acd358d66c1acd358d9a359a6b0d669b20
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrlllrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.l.l.l.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1d8f8e63c6d03e368e6c1e3c359b1b340f3c1e6c6cd07669a8f1b1ab039b1b34734d61acd351ad363668d586cd3534d5986cd3534d598d6683e1e1cd358d66c1ce368e66c3669a873363668d58d9a6a6878f0d963669a9a36599ac1b2ccd4d68d669ac0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrlllrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.l.l.l.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1f60fbc03bcd343cb1ccd0dd1d3581f60de0dc6ac72c9accd1b3358d681f439b83666b1b346cd3583b1b1b361cd8d686b4d8d9a079c73473360e6e1cd86cd36359a0e6c7361acd3646d363668d580f1f98763a1e8e701f61d3878e60fa1f07358d9a39a6b01dc3e39a39b03cd8e6c1e3c359a6a0798dab0da6cc3a6c6cd0d56a6b360d666a6b46cd35870d669ac6b361ab1acd35239a6b1b4d86cd351acd364d1b2d4d3580
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrlllrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.l.l.l.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.l.l.l.r.r.r.r.r pass_llllrrrrrrllrrllrrrlrllrrrrrlllrrrrrl pass_llllrrrrrrllrrllrrrlrllrrrrrlllrrrrrr

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrlllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.l.l.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.l.l.l.r.r.r.r pass_llllrrrrrrllrrllrrrlrllrrrrrlllrrrrl pass_llllrrrrrrllrrllrrrlrllrrrrrlllrrrrr

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrlllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.l.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.l.l.l.r.r.r pass_llllrrrrrrllrrllrrrlrllrrrrrlllrrrl pass_llllrrrrrrllrrllrrrlrllrrrrrlllrrrr

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.l.l.l.r.r pass_llllrrrrrrllrrllrrrlrllrrrrrlllrrl pass_llllrrrrrrllrrllrrrlrllrrrrrlllrrr

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.l.l.l.r pass_llllrrrrrrllrrllrrrlrllrrrrrlllrl pass_llllrrrrrrllrrllrrrlrllrrrrrlllrr

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.l.l.l pass_llllrrrrrrllrrllrrrlrllrrrrrllll pass_llllrrrrrrllrrllrrrlrllrrrrrlllr

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x7c78f8e639b01ec3b879a680f87e07d1ce1e360f878734d6366c0f8786d3636687336366c36583cd8e6878f0d961e3356365980fc1f6079b1cd0f1e1b34d43c71ab1b34d4d0f2c73346ccd6073cd8e683cd8e478e3560ec75874d98366c6c9ab1b2cc6ccd86b363580
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1bcde69a0e6e80f3760f1ce078f0f2c73346ccd61cd636680e7c73878e607c731cd83e1e1cd358d9a0379b1cd079a68f1c6ac1ceb0e9b306cd8d9363566359b0d99b1ad078f0d99a8d9a6a68d9669ac3669ac6b34359a6b1acd81ccd3566359a359a6b0d66c6cc3669ac6b346cb0738e68e71b0d69b1b34359a6b1acd1b2c359b1b26ac6acc0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1e3e0f8f1e6c720f61d8ec07c3e0f3639a1e3c3669a878e3563666a68758e668d99ac07c3e83ccd1ccd1b34d61d358d66839e58758d9a1e3a39b06accd635a35a6c07d874e1e3983e87c1cd63668e69ac0f878734d63668738da366c3669a80
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.l.l.r.r.l pass_llllrrrrrrllrrllrrrlrllrrrrrllrrll pass_llllrrrrrrllrrllrrrlrllrrrrrllrrlr

theorem pass_llllrrrrrrllrrllrrrlrllrrrrrllrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.l.l.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1f8763cb07b0ec740f87e079a68f1c6ac399a6acc3a6cc6b340f87c1d63663666c39b1ad073ac3a6cc39c734359a6b1acd80
  decide +kernel
