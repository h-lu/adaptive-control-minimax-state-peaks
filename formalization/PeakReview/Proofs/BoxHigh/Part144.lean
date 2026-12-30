module

public import PeakReview.Proofs.BoxHigh.Part143

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7294 leaves, numbered 1116392 through 1123685 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrlrrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.l.r.r.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1fe69cd079a723ab07ac3a700fe39c3c6c03dc1f1e0ed41f8f03e38765a81cad369cd166ca1b7139e1723b51ce278ccd5909d69b343c7870f1c6c6cb23ab1ccd1b335836ad0da966a6ad35847cc3b1d0f47383599a9ad1b34d60ec6cc6ccd1cd8d686ad6839ac6b4734d61b34d46b4d8d9a380
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrlrrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.l.r.r.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x7f69cd80fcd8e6807b68678d6d11e69cd83d43ab1cd3481f3639b0756b41d9a6a39b1cd1c1e69a3ab0e9acc0fc781f1e0ecd3507cc3b1d0734e6c2ea4d59639666a6cd01fac1f03e69a3a3a6b0e9b1b340f4d8d9a39b1ad07b0e9c3c730d669ac6b3600
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrlrrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.l.r.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.l.r.r.r.r.r.r.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrlrrrrrrll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrlrrrrrrlr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrlrrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.l.r.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1fe3eb6801ff363907d800fc783ab6683b363c66da41cf18f61e783c0da83fa0fb4d01d9b91da33c6b207b4e6867639a691d63a366b03e707c63ab07b0ec706d2cd4d969ac00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrlrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.l.r.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.l.r.r.r.r.r.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrlrrrrrrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrlrrrrrrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.l.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.l.r.r.r.r.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrlrrrrrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrlrrrrrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.l.r.r.r.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrlrrrrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrlrrrrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.l.r.r.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrlrrrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrlrrrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.l.r.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrlrrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrlrrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.l.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrlrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrlrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrlr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1e66c6cd83c786cd350f1e1ab1b34d4d0ecb1ccd1b3350d599ac6b1ac8d9b1b346c6cb31ab3361ab334d61ad34c36599a9ac6b269aca8e6a6c6a66b2b1ac2d669ac6b25ab4d49aaa6ad344d6594
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1ce3933564d5a36669ad0e356b344d669b345c8d69b1b346ac6cb26accd0b56ab51355ac94d599a9ac6b25acd326a8a
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x6ea568b394d95a6b4d85c9b52c6cd353364d5a16d49ab4d668a2
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrlrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1d63a39ac39c73435a6c6b3436669ad1ad361b2d435a6b1acd1ab1b34d4d0e66c6cd1ab1b34d4d1ab3350d5966a6b48d66c6c9a6ac9acd1b334d684
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrlrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x7c6c7360ecd8d90ecd351cd8e68d83cd347561d359835a6a5a6ac6b34d60e6c7361ab1b34d49ab3351cb3358d9a1b50e69a69b31acd1acd3586ad3646b4d6359a23a71cd1ccd86b363646b34d6359a3561acd8d934d598356ab50
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrlrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x7f0f0799b1b36079c730f1e1b2d41f1c3b34d43ac73340fcd8e681f96078f0d669b2399b1b346c366c6c9a6ac8f1c6c6acc6ccd03f34d07d078e358d9a6a68d666b0d99ac6b41e6c723ab0e9acc3ac71cd8359a6b1ad3603d8e8e6b0e71cd07c3e0d99b1ad1ad3607c3c3669ac6b3439c6d1b361b34d40e9c731c6ac9acb46b33535a1c6ad5a26b34d9a2e46b4d6359a3563669a935666a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrlrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.l.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrlrrrrlrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrlrrrrlrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrlrrrrll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrlrrrrlr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrlrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x6ba95a2ce53565a6b1acd3585b526ad352e42
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrlrrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x6e568
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrlrrrrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1f1e1e383cd358d9b03d38e61cd8e6c36583ce398765a8758e69a6839c731c6ac9acb46b334d683c731cd86b34d46d363668d86cd3534d5987363934d598d6686ad5a0e71cc6b1b2cc6b3361accd635a1acd36686b34d6359b0e0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrlrrrrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1e71e383ad366ca0f938f389d9073b863d87638372b40f8f60f61e07c6c9b2d1d364d6681ecc7474e0f474e1e3986acd4d66c0395a6ce9c2e4da5839b1cf185b5a26b94dd26b2c2e47c3b18f4738356ad0da6ca734d684e6a6b4734d61c6ad3668870f9c1ec1ec3c1b3a7078d693965a39a9acd0e1d663a3a70da359a9acd11e38f1c39c730e69ac6cd86ac39c731b1b2cc1b95a1ab568b3a94d9a6a5b26ad08
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrlrrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.r.l.r.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrlrrrrrlrrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrlrrrrrlrrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrlrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.r.l.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrlrrrrrlrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrlrrrrrlrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrlrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.r.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrlrrrrrll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrlrrrrrlr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrlrrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x6cd8ed19cdb442dcad13695ca734e6c2e4d5b35161723cd39b078756b50e6c73611e731e3983ad366a0ed358da6c1ce639b0da81ba95a1ae68b36a539b1ce616d689b353668b909ce63c730ea35a6d351369ac6cd85b5239b1cd86ad46cd8d931b34d4d350e355ab2cd442
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrlrrrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1cad395a6ce62cdb1459b95a28
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrlrrrrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1f8f0756cd079c73b20f1f81b507ec1f03b3723a67340f8e8f1d07c3c3566a6b3600fcd8e76301fd1ce1e398078f0b6b44d69b361723c7c1b5686cd366d09ccda399b0e356cd103fb0e9c3c7301f9b1cd807d83e0d9d38366e474ce6870f1d1e3a1b61ab35359b08f87874e3987336366c3561ce398d6365981f87631e8e703b36539a6b40f3535a39a6b078e70f1b0d5a6cd03e398e6c1da6c6cd07669b239b1cd1ab036ad16729acd352d935680
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrlrrrrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x7c66dc479e0f0ed873c20fc1f69cd01ab71675283f34e6c07e731f0ec70073c2e4d6c58f1e1c6b4d9a2738e7642da9075cd0cf51b4e6c23cd8e78c1dad075ca6e4d960e6c73b187036a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrlrrrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.r.r.r.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrlrrrrrrrrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrlrrrrrrrrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrlrrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.r.r.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrlrrrrrrrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrlrrrrrrrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrlrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.r.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrlrrrrrrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrlrrrrrrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrlrrrrrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrlrrrrrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrlrrrrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrlrrrrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.l.r.r.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrlrrrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrlrrrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.l.r.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrlrrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrlrrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.l.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrlrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrlrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrlr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1fc703e83e1e1b536351d3a36a3668d651b34d4cd951cccd54d60fc3c1e9c734733607669a8dc731aca1e63b28e6a86b34d6364d35958d63590
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x7f9b1cd81e6c7343b2c1f2d0eb1d01f9a687963a1e8d83ec1f41d58e598d6668e6a6b01fa398e683cd3478e36503fd0f807f1c07c3ec0ecd351cd8e68d58734d34d59874d66359a0e79b1c87968f19a1d8e8e9b306cb53358d9a359a6b03c75874d9874e39a1acd358d647334d6359a359a6b0d66983e1e1cd358d91d38e68e66c35961ccd8d4cd6540
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.r.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrlr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1e3c3669a8d9b1b346c3669a9a6acc399a6acc6b34359a6b1ac8d9666b1b346cd3586b34d4359a6b1ac9aa6b2c8
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.r.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x6ccd358d69b0d96a359b1b268d9a6a66b0d9a6a69b31acd0d56b343565a9ad1ad3584
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.r.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x7f1c0fb03c786cd3646cd8d9a3561b36364d35661e334d598d99a0f8f0766c6c87669a8dc7268798ec3a6b306cd353353568d669ac0f8c7561d35987638e6c1acd358d69b0734d34d98d668d669ac359a6c83e1f06ccd8d68d69b074e39a399b0d66c6c8738da366c3669a8d66c6c9a0d56a6b361726acb1b34d4cd4d5a0f1b46ac6cd35346accd61cb3358d9a1ab59a1b2d358d69b09ad358d668e35a6a46cd358d668d58d9a6a68d599ac1b50
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.r.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.r.r.l.l.l.r pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrlllrl pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrlllrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.r.r.l.r.l.l.r.r.r.r.r.l.l.l pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrllll pass_llllrrrrrrllrrllrrllrrrrrrrrrrrlrllrrrrrlllr
