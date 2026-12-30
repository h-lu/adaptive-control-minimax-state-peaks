module

public import PeakReview.Proofs.BoxHigh.Part189

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7618 leaves, numbered 1472446 through 1480063 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1d52ada9669acd3585d49d4a6cd363668d5a35a6a63566685e592754a2
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrlrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x7aa54
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrlrllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1b4d35a68e356c98d68d9a69b34d86c6b2d931ad0eb23969a6ccd344
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrlrllrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x6b9c6d1b8d83747387361ad34d9a6c0e71e1ab51b2d9a30f38f078e3669b21e38d968e69a9b0356b25c9a9b2d4cd598d68366c6b4734d61ab646b34d9a386ad4cd1b363935635668d99ac1d69a0e669ac6ccd8d61d46b2d69236cd1ccd86cd3586d366359b06ccd8d9a3669b06b34d63668d9a6b0d66c6cd06b34d6359b0d5a8d669b260e55acb64b9350
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrlrllrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x78f0e9b669ce0758d986f8e0ec7380df1874db2e6078e6e6c07363c365b2369a73361c35699a366cb9873639b0d5a86b9336603c6e1b8e6c1b34d6399b1ac1e3663668db46cc73343596b483c7873e383b1ccd83c6d86d8d981bc3b1b583761d8e68371b2c7334d86b33586cd358d9a06ec3b1b30e7473583666c6b1acd8d60e6c6cc6b346b3635a1ad34d6680d96c99b26b472e3356a635a1d51aad69a26b52d1b3938d598d68d669ac6cd0d65ac8d669ac6b4d86d4356c99a0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrlrllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.l.r.r.l.r pass_llllrrrrrrllrrrlrllrlllrrlrllrrlrl pass_llllrrrrrrllrrrlrllrlllrrlrllrrlrr

theorem pass_llllrrrrrrllrrrlrllrlllrrlrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.l.r.r.l pass_llllrrrrrrllrrrlrllrlllrrlrllrrll pass_llllrrrrrrllrrrlrllrlllrrlrllrrlr

theorem pass_llllrrrrrrllrrrlrllrlllrrlrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x6cda3d1bd03ca8d57a35c4dc5a1357a364d685d5239bcc1cf06ba35ce13597523cd8f078cd5b341ad8d5c981d9e0f1c6d9a0e5b661cd39b0c3a6dc731cd81e69c3c66cb640ea55b34dc6c38eb4d1396074dc39b0dd87360d56cd343599c9a9acd698d687503ea54a8ea956cd3c730ceb13ac539b86e1ab4d39a6b078d935a3a71cd0ea86cd366c38d5ac90ea372ad6669ac2ea93944dad345a13a956b2d9336a4d45c8
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrlrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.l.r.r pass_llllrrrrrrllrrrlrllrlllrrlrllrrl pass_llllrrrrrrllrrrlrllrlllrrlrllrrr

theorem pass_llllrrrrrrllrrrlrllrlllrrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.l.r pass_llllrrrrrrllrrrlrllrlllrrlrllrl pass_llllrrrrrrllrrrlrllrlllrrlrllrr

theorem pass_llllrrrrrrllrrrlrllrlllrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.l pass_llllrrrrrrllrrrlrllrlllrrlrlll pass_llllrrrrrrllrrrlrllrlllrrlrllr

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1e54
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x6cb3535a6b351726d4b0c
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrlrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x6ada96728
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrlrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.l.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x72e9c7346e360dc7387361acd4d66c0e6c786b3636686cd8d9a3560f363878e3666a1ccd58d66835a6cd19c9b2c6cb34d9359a0d66b1b361b1b526ad3391b34d4d8d98d6686b5a0d9a69ac6acd1b3361b33636686acd4d66c1ab358d66c360
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrlrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.l.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x78d8e6f035a6cd435a6cd961c3c6c9b2d1dc3536c6d21b586ae5688dec1b86e4d963b1b26b341e34dc8dc74d90dad074ec3b1b30dd1ce0e59a6b3583659ac6b34d61c0d69b4b3943966a6b395a2d36a5870da59ca6b3393561c6d49ad359a2e46b34d6369b0d5a8d5a6cd18d9a6a6c6c875a1ace5688
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrlrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.l.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.l.r.l.l.r.r pass_llllrrrrrrllrrrlrllrlllrrlrlrlrllrrl pass_llllrrrrrrllrrrlrllrlllrrlrlrlrllrrr

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.l.r.l.l.r pass_llllrrrrrrllrrrlrllrlllrrlrlrlrllrl pass_llllrrrrrrllrrrlrllrlllrrlrlrlrllrr

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.l.r.l.l pass_llllrrrrrrllrrrlrllrlllrrlrlrlrlll pass_llllrrrrrrllrrrlrllrlllrrlrlrlrllr

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1ab4da59cb0ce4d6b458da6e1c726ad68b46e3c36b4356b44d9b1b361c6d486d46ad5a26d2ce535a6cd1726cb0e3690da8
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrlrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x6d62ce58e59a6ad68b4da961c6c9ab95a2d0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrlrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.l.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1bd8370f3637078f0da878e35a6cd0d9a7361c1f1e0e66b4d9b035b3639cc1cd8e6c35ad00f31b69cd079b1cd839c6e1b506f363703b8dc1e38d69b3601ad68b3658e69cd871b49ad3668b903a79b1cf01e6ec1b83c71cd3563a673406ee383a6d9b1cd806cd8f1b0dad0d5ad13672c734d6871b5239b86e1acd4da6c1b358e66c361ccd8d9b0d5a8d69a981b8f0d69b360d9a6cd870d9cd1b8e61ad686b4d66a23973368d9b06ce639b0d5ad07363c359a6c8d9b1b31b03569b52ce580
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrlrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.l.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1cdd9b80e6f8e0399c6d26d39a2e475b4369b1371e1b46d6883b61ae278e38da91e78399b0d9ab5a1b4e6c306ae5683b8f078e356b41ccd9a6cd839b1cd86d079c35b3639b03ce639b073637835a6ce501b52ce58d69b361c726ad5a2d06b4e68ce4dad1639b1cd86d46b5a26cd4d9b0e36436a0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrlrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.l.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.l.r.l.r.r.r pass_llllrrrrrrllrrrlrllrlllrrlrlrlrlrrrl pass_llllrrrrrrllrrrlrllrlllrrlrlrlrlrrrr

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.l.r.l.r.r pass_llllrrrrrrllrrrlrllrlllrrlrlrlrlrrl pass_llllrrrrrrllrrrlrllrlllrrlrlrlrlrrr

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.l.r.l.r pass_llllrrrrrrllrrrlrllrlllrrlrlrlrlrl pass_llllrrrrrrllrrrlrllrlllrrlrlrlrlrr

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.l.r.l pass_llllrrrrrrllrrrlrllrlllrrlrlrlrll pass_llllrrrrrrllrrrlrllrlllrrlrlrlrlr

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x734d8d9e3643a8d5ab44e55ce2e4db4585d23761dc3661f30e9da072b4dc59b2c1b2ce58dc726b62d0e1ada35b44e69b871b23b4e706cf0e1e3c35ad0d69b344356ad0d69b4b39460f2a355b52ce513ca956b35a2d3a94d9b1b361b1b589ab4d9cb0e390e8dad135ab568b3a51685d48
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.l.r pass_llllrrrrrrllrrrlrllrlllrrlrlrlrl pass_llllrrrrrrllrrrlrllrlllrrlrlrlrr

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.l pass_llllrrrrrrllrrrlrllrlllrrlrlrll pass_llllrrrrrrllrrrlrllrlllrrlrlrlr

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x7cad152ad966b1b34d61c6d49aad92e46b363668d58d598d666a1d46ad5a26ab669a2e90baa4
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x72ad6b459b2c2
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1e54
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrrllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x79c6e0f1c6ad683c71b34d9b06cd8e730da83e386cd9b1b3606b678d47c3a7039b1cdd81ab4d9a80da96729ad366c3393572b45835a6cd19c9ad68b1cd8e6c36a356b44d9ca6e4d5871b486d43e1d31cde06b4d967286cd4da6cb0e1e364e71723ac7331ad350dac3572b4473760dc3726cb1cd4d9a0ec6c9acd1d38e686d683a71cd1b8d86b34d9a1acd6359b0e06b4da59ca1b2cd4d69acd1726d4b0e0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrrllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x6b68d6d139a73871b23b4e6c1b370e1b8f0d5ad0d69b34436ad0d69b52ce51356cd172729b36367343636b44e569ab365867217588
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.l.l.r.r.r pass_llllrrrrrrllrrrlrllrlllrrlrlrrllrrrl pass_llllrrrrrrllrrrlrllrlllrrlrlrrllrrrr

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.l.l.r.r pass_llllrrrrrrllrrrlrllrlllrrlrlrrllrrl pass_llllrrrrrrllrrrlrllrlllrrlrlrrllrrr

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.l.l.r pass_llllrrrrrrllrrrlrllrlllrrlrlrrllrl pass_llllrrrrrrllrrrlrllrlllrrlrlrrllrr

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.l.l pass_llllrrrrrrllrrrlrllrlllrrlrlrrlll pass_llllrrrrrrllrrrlrllrlllrrlrlrrllr

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x75738b93a51726a2a
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.l pass_llllrrrrrrllrrrlrllrlllrrlrlrrll pass_llllrrrrrrllrrrlrllrlllrrlrlrrlr

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x72b4d9b2c38e4d5cad168f1b2738b91dc358d6c6c86d686ae5689b4b39636669ad0e36a43a8d5ab44d56ad3668b93945c8e9d1cd61b8e61acd4d66c1b2cd63669b0d86cd358d9b0d5a8d69a987363c3669a8d9a6c9ab0d969a6cc1cad3659ac1b52ce58d599a6b0e1ab34d4d668d66c6b0dad0d69acd10
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrrrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1e3c3a6dd1ce1cd81e6e1e0f19cd358d9b01be383ce1b39a6a03771874db8d8e701e39e607370f0d66a6b4734d60e9a9b3473361ab5a0e71b1b361b34d91acd8d9360d9b363986cd8e68d58734d36359a03c73e381bc3b1b581b366c73439b1cd1b2d0e69c9ab1ab34371ab1acd1b33581e71c3c71b34d439c6ac72cd0db1ccd86cd3583669a9b1b31acd1acd8d680
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrlllrrlrlrrrlllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.l.r.l.r.r.r.l.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x73798370eb686ce26e38d8da91d98e66c35b1b303ce1b386b568da7261d3ac3b1b341cad3659ac0e9e5a1d636686e8e706acce4d68d669ac1cccd8d9359a359b1ad0d5ab40d738e6c371cc1ba39c39b0d669ac6b3607363c35a6c6cd0e69b1b346ccd40d672cd1727529ad358d66c3636a4d5a6720
  decide +kernel
