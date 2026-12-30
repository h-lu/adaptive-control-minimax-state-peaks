module

public import PeakReview.Proofs.BoxHigh.Part208

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7359 leaves, numbered 1618547 through 1625905 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrrlrllrrllllrlrlrrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.r.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x6b771e07c78399ab6681f8e0f38766c7398039bce3701cdf1e01ccda8d5b44e69cd871b5235ad39b073639b0e1cd8e78356b435a6cd1039bb8f01cfc606b56cd0e69cd870e69cd867726a23f0f18f46ed01cdd837a0d9ca6e4d9606f43c3726a758d98d683b871ce473b0e9ac1e540771e0f1c6cd366c0e66cd371bc41cd8f46f03ca83e386b678d91bc3b181ddc1e635c1e8e7039bac1cf41b2d3658e6c9acd00db394599b4d58ec678d90e36b44e55b2d3585c80
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrlrlrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.r.r.r.l.r.l pass_llllrrrrrrllrrrlrllrrllllrlrlrrrlrll pass_llllrrrrrrllrrrlrllrrllllrlrlrrrlrlr

theorem pass_llllrrrrrrllrrrlrllrrllllrlrlrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x737c780e73e3e00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrlrlrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.r.r.r.l.r pass_llllrrrrrrllrrrlrllrrllllrlrlrrrlrl pass_llllrrrrrrllrrrlrllrrllllrlrlrrrlrr

theorem pass_llllrrrrrrllrrrlrllrrllllrlrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.r.r.r.l pass_llllrrrrrrllrrrlrllrrllllrlrlrrrll pass_llllrrrrrrllrrrlrllrrllllrlrlrrrlr

theorem pass_llllrrrrrrllrrrlrllrrllllrlrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1b37c781f1e0d6ec3ad8738c379c1f1e0d6d6006f383cc6fc70798f34e6c07a39e6c7380039bbe60f80737c78073399b91b3b1b8839d8c7a3781ab95a0f474ed81cdd9e01b8b396399c6c9b39a2d078d935c5a3b61ce278e38db10da836ec3ce1ae0f98763ada01cdd7039f8e0365a6d2c78da4d9b85c81cdf1c0df303b686d3989cd8dc38dac479a7360dc786c3c786b366a1b34d9b0c0f3c1ccd86b59b3439a73618798eb4e683cd8e6c1ce370dac072b4dad1672c00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrlrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.r.r.r pass_llllrrrrrrllrrrlrllrrllllrlrlrrrl pass_llllrrrrrrllrrrlrllrrllllrlrlrrrr

theorem pass_llllrrrrrrllrrrlrllrrllllrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.r.r pass_llllrrrrrrllrrrlrllrrllllrlrlrrl pass_llllrrrrrrllrrrlrllrrllllrlrlrrr

theorem pass_llllrrrrrrllrrrlrllrrllllrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.r pass_llllrrrrrrllrrrlrllrrllllrlrlrl pass_llllrrrrrrllrrrlrllrrllllrlrlrr

theorem pass_llllrrrrrrllrrrlrllrrllllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l pass_llllrrrrrrllrrrlrllrrllllrlrll pass_llllrrrrrrllrrrlrllrrllllrlrlr

theorem pass_llllrrrrrrllrrrlrllrrllllrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x72cd369cd169b52c3393572b458e6c6e1c6d689ad366c2e478f0d69b350d9a6cd86366e46cec6e21b51ab95a21b51ab96689ab568b3963659ca73c33935ad161c6d49ad36a59a8b438da90
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrlrrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1f1e0d9b363678d90366f0ee1cc8ddc1e636c0737839bce03659a9ab936c580f8f06cde1dc346f383e3c1b36a01b8dde079e0e6d36681be3c0f8e1b8d96039cf8f01e39e681cda35b44e69cd8672366b4d4734e4e1ccd34d900d9ca78d36871b526b4da59ca2e4763371b23b1b86d6d0e6d84356ad0d5a6e2ce5139c5c9b5a2c6d8e68d8d5a935666a1b1b5a20
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrlrrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x737c780e73e3e00dcf18f874c1cdc37b03569b3941cf9c0dbb03726e2c768dc4e7871b20ec6a78d91d8f0db686ce21b5a073c73b41f0f1b69cd8036f0737701ce4dc5a3b687389e3c38da9039bb07379e01d9cd0e7870f1e1b5a1ad36688dcd8e6c1e3c356a1e363563666a681d8dada0dcd39b078dc360ef06e69cd0739a6a39a726b036a59ca6b4d92e4d9600
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrlrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.r.l.r.l.l pass_llllrrrrrrllrrrlrllrrllllrlrrlrlll pass_llllrrrrrrllrrrlrllrrllllrlrrlrllr

theorem pass_llllrrrrrrllrrrlrllrrllllrlrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x6cdf1e07c70db3639b01bcc3b86e74c78e7800e6ee3c0737c7806b5a6cd0e69cd870e6c7361b51ab5a2373639cc1cd8dc36b41be0e6ec0d69b4d960da6c78d35c8700
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrlrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.r.l.r.l pass_llllrrrrrrllrrrlrllrrllllrlrrlrll pass_llllrrrrrrllrrrlrllrrllllrlrrlrlr

theorem pass_llllrrrrrrllrrrlrllrrllllrlrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x6ce9db41da7383c78706f33703b8f073356b403e70798eb681e8de6c73806ce2e4da963c71b1b689ad39b0ce40f46f3639c07377c1e01e38d5ad0d69b344d9b1ce61b1b5a2366cd366c1cd8e6c36a1e3639bb035a6ace50d9ca6e4d961c079a7360dc786d43c786b4d9a86cd366c383ce37078e35a6cd078e366c6cf1c8367347c3a61b5a0395a6ad68b36580
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.r.l.r pass_llllrrrrrrllrrrlrllrrllllrlrrlrl pass_llllrrrrrrllrrrlrllrrllllrlrrlrr

theorem pass_llllrrrrrrllrrrlrllrrllllrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.r.l pass_llllrrrrrrllrrrlrllrrllllrlrrll pass_llllrrrrrrllrrrlrllrrllllrlrrlr

theorem pass_llllrrrrrrllrrrlrllrrllllrlrrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x6f43c36729ce4d960e66c6cf1b21b439e1db0e711bae0ecf073381ad36966a1b2ce539c5c9b68b0c3e1f0770d939c6d23cf06ce1b8d5ad0da736106f0ee1b88e79c1f1b60f1e1b503569b62ce5073cf03e37073c35a6cd039db1cd81e6c7343c786cd350369cd1726d68b1cd8e6c368d5a9365a6720de1b51ada2734d9b0cd91e3c35a6cd0d9a6cd1c3669b26c6ac86d680e569ad5a2ce50
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrlrrrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.r.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1b3c6c8de1dc350dad0d69b2ce51399726d8b1b636d139a73619c871b588ddc1e70db41be3c0f8f06cd69b3406cb394e6d85c9ab5a2c1ae4d6d1639b51ae689cd8e6c38da90d87369b3439a7361c39b1cd86d46b36688d9b36366c1cd8e6c36a1cd8e6c3669a8d9a6a703572b43659a9ad3668b9365860
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrlrrrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.r.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x74f8d8e6ec03cdd9c0e6f8f0078f0ed1b89ccce479c35c366d61b4e6880ec6e6f3c0739f1e006e6f8f8078e7c6d803e1be07c78366b5a0dc6cd366c1cd8e6c383e3c1cf0d9a6cd078f0d9b1b239b1b346ac00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrlrrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.r.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.r.r.l.l.l.r pass_llllrrrrrrllrrrlrllrrllllrlrrrlllrl pass_llllrrrrrrllrrrlrllrrllllrlrrrlllrr

theorem pass_llllrrrrrrllrrrlrllrrllllrlrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.r.r.l.l.l pass_llllrrrrrrllrrrlrllrrllllrlrrrllll pass_llllrrrrrrllrrrlrllrrllllrlrrrlllr

theorem pass_llllrrrrrrllrrrlrllrrllllrlrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1f437c0f3639b06e3c36a1e3c35a6cd4366c6cdc87079c6f80f1e1ad366c0f1e1e3368ec69b8db106cf1a3761e70d83572b403cc79a736079b1cd8371bc1ab5a078f3639b03737839bb8078f8366cb1e364d97201ab668b4da96366c6cda1c6d626ad359b2c2e40
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrlrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.r.r.l.l pass_llllrrrrrrllrrrlrllrrllllrlrrrlll pass_llllrrrrrrllrrrlrllrrllllrlrrrllr

theorem pass_llllrrrrrrllrrrlrllrrllllrlrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x73771e037e380d71b49b4e68b91d5b439a6e139c6e1b51ab5a20eb61ce31ccda8d5b447c7835b5836b4e6c1cd8e6c381ab95a0f8f06cd69b341ad9b1b39a0e6c7361b581e63b3639e303f0ec63d1bc073e0dec0d9a9b9371601b5a2ce53669b361c6c9acd966a2d0734e6c38da935a6cd45a39b1ce1ad686b4d9a26e4d58ec67390e36b4436a0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.r.r.l pass_llllrrrrrrllrrrlrllrrllllrlrrrll pass_llllrrrrrrllrrrlrllrrllllrlrrrlr

theorem pass_llllrrrrrrllrrrlrllrrllllrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x6f8f03e3c1b379c6e0771e0e71b34d9b01be3c0f8e1ad9ce46f0ee1a0037c781f1e0d9bcc3b1bd874ec1e39da6c00de781e7839e3c79b1cd80dd8763736398000
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.r.r pass_llllrrrrrrllrrrlrllrrllllrlrrrl pass_llllrrrrrrllrrrlrllrrllllrlrrrr

theorem pass_llllrrrrrrllrrrlrllrrllllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.r pass_llllrrrrrrllrrrlrllrrllllrlrrl pass_llllrrrrrrllrrrlrllrrllllrlrrr

theorem pass_llllrrrrrrllrrrlrllrrllllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.r pass_llllrrrrrrllrrrlrllrrllllrlrl pass_llllrrrrrrllrrrlrllrrllllrlrr

theorem pass_llllrrrrrrllrrrlrllrrllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l pass_llllrrrrrrllrrrlrllrrllllrll pass_llllrrrrrrllrrrlrllrrllllrlr

theorem pass_llllrrrrrrllrrrlrllrrllllrrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x73c73e3078e76039bb0737607c70dc6cd350e71ab1cb343b1b346ccd6039bb0737076399b0d9a6b0da6b1b341d8dac369ac3a6c6b343599ac6cd1b34d80
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x6e6ee0737c7803e1bc1d8dcdc3c7380e78e70f1cc1b70e6c39b1ac6d3603e3c1b3c6d1b3606cd9b1b3439b1cd86cd3500de1cde079e0d9e398d9b0366cd8d9b073639b0d669a83e3c1b8d9a6c8738d9639a69a073e3c0f8dc1e3c366c6cd039b71cd06e69a399ab039b1cd8734d8d9a1cd358d9a3666a1b36364d58d59a1cd8e4d58d9668d99b00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.r.l.l.l.l pass_llllrrrrrrllrrrlrllrrllllrrlllll pass_llllrrrrrrllrrrlrllrrllllrrllllr

theorem pass_llllrrrrrrllrrrlrllrrllllrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1ce7c780f1cfc3e00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.r.l.l.l pass_llllrrrrrrllrrrlrllrrllllrrllll pass_llllrrrrrrllrrrlrllrrllllrrlllr

theorem pass_llllrrrrrrllrrrlrllrrllllrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x73d8763737c780f1cf8e006ee0f3c1b3c73ac1bc3a6c00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.r.l.l pass_llllrrrrrrllrrrlrllrrllllrrlll pass_llllrrrrrrllrrrlrllrrllllrrllr

theorem pass_llllrrrrrrllrrrlrllrrllllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x770df0f1b9bb07379e003d8763737c780f1cf3000
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.r.l pass_llllrrrrrrllrrrlrllrrllllrrll pass_llllrrrrrrllrrrlrllrrllllrrlr
