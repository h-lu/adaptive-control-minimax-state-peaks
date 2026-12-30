module

public import PeakReview.Proofs.BoxHigh.Part187

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7950 leaves, numbered 1456515 through 1464464 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrrlrllrllllrrlrrrrrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.r.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x7c7836738d8dc6d039b2d91cd8e6c360f8f073c366c6cd81e3c365b30e6c6cd1ab03699b3466d49ac6d34d9a36365a98d9a0f1cc7361ad34d6686cd8d639a6c3b21b2d933691cd8e6c3669a8d9a6c9ac365a66cc1ab65a6a0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllllrrlrrrrrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.r.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1e8de6ec1e039cf8f00f19e34dd23a768758d981bb0ee1ac3e61d3b03956b2ce506ec39c39b8355acd350d6749a9d3663668741b761d361e39839b873706b34d68e69ac0e6e1cd8734d6359b0736358d9b0d96a03cddc0e6ec06f43c3c6c9ce2d1d8d4d9a81e33b31cb86cd91d38e6c0dd61d8d687a39c1b2cd4d669ac07c783674e39b0dc6c0dc6e368d9b073639b0d66c6cd01b2ce53c6d26b2d0e36a4dacd458e9a9b34733586ad686ad359a26b36364e35640
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllllrrlrrrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.r.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.r.r.r.l.r.r pass_llllrrrrrrllrrrlrllrllllrrlrrrrrrlrrl pass_llllrrrrrrllrrrlrllrllllrrlrrrrrrlrrr

theorem pass_llllrrrrrrllrrrlrllrllllrrlrrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.r.r.r.l.r pass_llllrrrrrrllrrrlrllrllllrrlrrrrrrlrl pass_llllrrrrrrllrrrlrllrllllrrlrrrrrrlrr

theorem pass_llllrrrrrrllrrrlrllrllllrrlrrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.r.r.r.l pass_llllrrrrrrllrrrlrllrllllrrlrrrrrrll pass_llllrrrrrrllrrrlrllrllllrrlrrrrrrlr

theorem pass_llllrrrrrrllrrrlrllrllllrrlrrrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x770de398e6c0e736366c1cd8e6c3669b20f8f06cd9b1b306e3669a8e69a6c0dc6d1ccd86b2d91acd8d9a361ab53361b34d4d635668d99b0371cd86d3636687336366c3669a86cd8d9a35635661cd8e68d58d969a35666b06cb335358d669ac0e6c7346c6cb531b3472cd358d9a1acb5a46ccd358d9a6b0ea0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllllrrlrrrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x7c78366cd366d035b34e6c1cd8e70ea0ec6f473873701b9c7360f1b86cb6903b4d1573368dc6d0ea8d56cd344d6a5a0e6c73707951abd1b89ab426ae69b0baa473c3e0e6c9ad1cd8d683b1b47361b8e686ab59a0d9b1ccd86ad46b2d9a307aa5439719ab526b473638d96c98d687546ab6669a88
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllllrrlrrrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.r.r.r.r.l pass_llllrrrrrrllrrrlrllrllllrrlrrrrrrrll pass_llllrrrrrrllrrrlrllrllllrrlrrrrrrrlr

theorem pass_llllrrrrrrllrrrlrllrllllrrlrrrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1f1e0d9bbe0de03bc386b99b46e39a0379c1e7839e398dc6c00dc6f30e9b60dde07639ad40737780f1cf8db00db2e68736370d5a86b33661b39a6cd0e6c7361b2d90e5c99ab5300fc3e073c37c781f1e0dc6cd8d9a073e383e3478e35601e3c39f1e079b43c71ab41e3b4d0dac6cd0378763734d06ec3b1b6073c3669a8e6c731ab0e69a99b30e66c6acc6b3600
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllllrrlrrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.r.r.r.r pass_llllrrrrrrllrrrlrllrllllrrlrrrrrrrl pass_llllrrrrrrllrrrlrllrllllrrlrrrrrrrr

theorem pass_llllrrrrrrllrrrlrllrllllrrlrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.r.r.r pass_llllrrrrrrllrrrlrllrllllrrlrrrrrrl pass_llllrrrrrrllrrrlrllrllllrrlrrrrrrr

theorem pass_llllrrrrrrllrrrlrllrllllrrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.r.r pass_llllrrrrrrllrrrlrllrllllrrlrrrrrl pass_llllrrrrrrllrrrlrllrllllrrlrrrrrr

theorem pass_llllrrrrrrllrrrlrllrllllrrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.r pass_llllrrrrrrllrrrlrllrllllrrlrrrrl pass_llllrrrrrrllrrrlrllrllllrrlrrrrr

theorem pass_llllrrrrrrllrrrlrllrllllrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r pass_llllrrrrrrllrrrlrllrllllrrlrrrl pass_llllrrrrrrllrrrlrllrllllrrlrrrr

theorem pass_llllrrrrrrllrrrlrllrllllrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r pass_llllrrrrrrllrrrlrllrllllrrlrrl pass_llllrrrrrrllrrrlrllrllllrrlrrr

theorem pass_llllrrrrrrllrrrlrllrllllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r pass_llllrrrrrrllrrrlrllrllllrrlrl pass_llllrrrrrrllrrrlrllrllllrrlrr

theorem pass_llllrrrrrrllrrrlrllrllllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l pass_llllrrrrrrllrrrlrllrllllrrll pass_llllrrrrrrllrrrlrllrllllrrlr

theorem pass_llllrrrrrrllrrrlrllrllllrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x6de1cdc0f1e1cec369ac39b1b340f1e1cd8d9a39a6c1b8e6c399b0d9a6c6c8373639a1e3639a69a86d34d5356683b1b346ccd61cd636686b36358d6686b36358d668d669a86cd36353658d9661b4d3353558d583761d361b8e686ccd63668d9a6c1b4d63668d9a6c359b1b21acd358d64d963666686cd35354d59a359a1acd8d4d58d59a359a3569a0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllllrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1f1f039e1bb83ce1b396837987636680f1e1bcc3b1b3439d1cd6078f1b60dd874d8366b1acd1acd86b363580df0db81e3c39d1cd87363581e3c39b1b346cd0dc7346cd1acd35039b71cd06e6c723c71ab07636b0db1acc1cd8e68d963666a68d59a6b0d669ac6cd078f0d9a6a3669a9ac3659a6b0d9a6b1acd0d99b1ad1ad360734d8d98d66c359b1ac3669b1b34359a6b1acd1b34d41d8e6359b0e6c6b0d9a6c6c8d669ac6b346cd30d669a6a9aac0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllllrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1e39f87c03c78db70e6c039e39f1c0f1ceb01cdd839bb03e3c1b8d9b1b3073c3669a8e69a6b079a399ab0d9a6b01cdd839ba0f3478cd587334d986d366359b03b1b961cd6359a1d8e68d66c1b2cd358d668d669ac06cde1d361b8e6839ba1ce706d358d668d9a6b039ce1e361b34d63591cd8d6364d66980
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllllrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.l.r pass_llllrrrrrrllrrrlrllrllllrrrlrl pass_llllrrrrrrllrrrlrllrllllrrrlrr

theorem pass_llllrrrrrrllrrrlrllrllllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.l pass_llllrrrrrrllrrrlrllrllllrrrll pass_llllrrrrrrllrrrlrllrllllrrrlr

theorem pass_llllrrrrrrllrrrlrllrllllrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1d8e6399a3a6b1acd0d696b4d0d99b1ac6cd361ab50d96b26730e69ac6b361b34d46b34d93561b2d33660d69a6cd3435a5b3466ad31ad1ab3358d686d643596b266c8d99a69b31acd86b363586cd34d9a1b34d6359a365a86b2d933660
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllllrrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1e39f1b0371d8dac0e73639a1b639b0d9a6a1cd8e4d58d59a1b35639668d99ac0f8f06e3669b21e38d96399a9b06d8e66c3669ac1b34d4d635668d66c359b1ac0db4d1ccd586cd3586d358d6686ccd63668d9a6c1ab34d63668d9a6c359b1b340
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllllrrrrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x79e0d9e368dc6c0dc73366873639b0d5a83e3c1cf0d9b1b3078f0d9a6a3669a9ac0d9b1ccd86b51acb64c6cd1b36364d58d598d9a0e6e1cd8734d6359b0734d6366c365a86ccd9a335661cd8e68d9636669b0d599ac1ad4cd358d669ac0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllllrrrrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1cde780e73e3c037c36e078f0e761cd98738d9b01e3e0e71b473635a0dd1cd86e39a1ad34d6681b9b87360f1e1cd8d6366c0dc7361cd36366873363668d9a6a03b1b9ba1ce701b39ce1e39836e1cd87363668e69b01e783678e6366c0dc6cd8d9b073639b0d9a6a06e3c6d0dd1cd83669ac6cd1acd3583a6cc6b346cd8d61b34d8d9a0d9b1ac6b4d86cb646b34d98d8371cd1ccd86b363646b363668d586cd3536356680
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllllrrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.r.l.l.r.r pass_llllrrrrrrllrrrlrllrllllrrrrllrrl pass_llllrrrrrrllrrrlrllrllllrrrrllrrr

theorem pass_llllrrrrrrllrrrlrllrllllrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.r.l.l.r pass_llllrrrrrrllrrrlrllrllllrrrrllrl pass_llllrrrrrrllrrrlrllrllllrrrrllrr

theorem pass_llllrrrrrrllrrrlrllrllllrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.r.l.l pass_llllrrrrrrllrrrlrllrllllrrrrlll pass_llllrrrrrrllrrrlrllrllllrrrrllr

theorem pass_llllrrrrrrllrrrlrllrllllrrrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x78dcd8e6c0dcd8e6878dc3669a83b1b9a687358e59a0f1b1cd86cd351b36364d586cb533661b34d4d366359b03c786cd8d9a1b363668d961b34d4d635668734d58d59a359b06accd635a3669ac0db1cc6ac6cb31b346b3358d9a1acb591acd358d66c360
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllllrrrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1bbc0ef06ce69b340e7e1bc06f1cd83c787334da680f1e1b2da46cd8e71b0d5a86cb64cd873639cc369a6b4d0e6c6b1cd3586ad4365b266cc0dc78e6371cd07370e73839b1ac6cd8d607363c6c365ac8da69cd347078f0dc734738d83c7361b8da1b34d6359b0371b46cd86b2d91acd3668d81ad2d698cd5a98d68d69a6cd19ab531ad039b51cb931ad1e3c356a365b2636686b2d646d4cd36356a669ac360
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllllrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.r.l.r.l pass_llllrrrrrrllrrrlrllrllllrrrrlrll pass_llllrrrrrrllrrrlrllrllllrrrrlrlr

theorem pass_llllrrrrrrllrrrlrllrllllrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x7c78366e3c6de1cdc03761dc39cd8e6c00de1bc39b6837781dc366b501e39e780f1cde3680de39b078dc365b21b8cd5a986ce6c7360e6c7361b2d439a73466ad4c03e3e073c37707c78367363641be30f31ccd8078f0e7c70798e66ac1cec369ac0de1d8dac1bb0ec7306e3658e69a6c3599ac3669ac6cd00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllllrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.r.l.r pass_llllrrrrrrllrrrlrllrllllrrrrlrl pass_llllrrrrrrllrrrlrllrllllrrrrlrr

theorem pass_llllrrrrrrllrrrlrllrllllrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.r.l pass_llllrrrrrrllrrrlrllrllllrrrrll pass_llllrrrrrrllrrrlrllrllllrrrrlr

theorem pass_llllrrrrrrllrrrlrllrllllrrrrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.r.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x73c371cd1ccd83c731b361ad363668371b1b361b34d46b36364d583c786cd3646cd8d93561b34d4d8d98359b1b346ac6cb346b33586accd6366839a6c6cd1b3351b34d4d86acd3586acd358d9a1acd8d635a6c0
  decide +kernel
