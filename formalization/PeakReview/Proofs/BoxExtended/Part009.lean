module

public import PeakReview.Proofs.BoxExtended.Part008

/-! Appendix B, extended tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7787 leaves, numbered 68943 through 76729 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.ExtendedProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllllrlrrrrlllrrrllrlrllrlrrrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l.l.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x6cce63666c3666c6cc35a71ad3878c366ad4e983659b1b3473668365a72c72cd87366c1b34da0f195b29acd366c1b2b6535b036574ca6ad69ac1aad94ec1ea383969cb46b3935c86b366359b30eb1d60359b1c749d8b474b361ad353969a8d99a6c9b2e40
  decide +kernel

theorem pass_llllllrlrrrrlllrrrllrlrllrlrrrrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l.l.r.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1ab53658e59ac36d83669b435a6b1b61ad83669ac6cd61ad86ad68e83669a6cd8d9a1b586ad9b0e86b59a3a3a435a6b472d39686ccd98d99a8da66cc6ccd80
  decide +kernel

theorem pass_llllllrlrrrrlllrrrllrlrllrlrrrrrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l.l.r.l.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x72e4e5c8d6726b390d66e31acdc61d63ac0
  decide +kernel

theorem pass_llllllrlrrrrlllrrrllrlrllrlrrrrrrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l.l.r.l.r.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1d9b0ecd82bc9e45399b1d1b63874ce91d8b4d86b4d68d69a8d99b1acc78c0eb61ec15e4e8a72cd358d5a9ab1b2cd80ecae994756ca0
  decide +kernel

theorem pass_llllllrlrrrrlllrrrllrlrllrlrrrrrrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l.l.r.l.r.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x6db0cdc63719b8c3671b66c31b38db1835a6cd58d9b0d86b4d69b46c1d95a3aad0366b4d68e9d0399cc73398763398d99b06cd8e3670d9c6c35a6c6c6b6381cd9ad35a03719b8c6e33986ce3698d99b306b4e66c35a6cd83ad1e81b35a6a74e81ccd8d936672359c7272c39b35603ce1d9c15b29ccd8d9c3671c8d69c726c36c6b4d4d81d9c3b0ad94e59b1b346d8d59b00
  decide +kernel

theorem pass_llllllrlrrrrlllrrrllrlrllrlrrrrrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l.l.r.l.r.r.r.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l.l.r.l.r.r.r.r.r.r pass_llllllrlrrrrlllrrrllrlrllrlrrrrrrl pass_llllllrlrrrrlllrrrllrlrllrlrrrrrrr

theorem pass_llllllrlrrrrlllrrrllrlrllrlrrrrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l.l.r.l.r.r.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l.l.r.l.r.r.r.r.r pass_llllllrlrrrrlllrrrllrlrllrlrrrrrl pass_llllllrlrrrrlllrrrllrlrllrlrrrrrr

theorem pass_llllllrlrrrrlllrrrllrlrllrlrrrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l.l.r.l.r.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l.l.r.l.r.r.r.r pass_llllllrlrrrrlllrrrllrlrllrlrrrrl pass_llllllrlrrrrlllrrrllrlrllrlrrrrr

theorem pass_llllllrlrrrrlllrrrllrlrllrlrrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l.l.r.l.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l.l.r.l.r.r.r pass_llllllrlrrrrlllrrrllrlrllrlrrrl pass_llllllrlrrrrlllrrrllrlrllrlrrrr

theorem pass_llllllrlrrrrlllrrrllrlrllrlrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l.l.r.l.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l.l.r.l.r.r pass_llllllrlrrrrlllrrrllrlrllrlrrl pass_llllllrlrrrrlllrrrllrlrllrlrrr

theorem pass_llllllrlrrrrlllrrrllrlrllrlr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l.l.r.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l.l.r.l.r pass_llllllrlrrrrlllrrrllrlrllrlrl pass_llllllrlrrrrlllrrrllrlrllrlrr

theorem pass_llllllrlrrrrlllrrrllrlrllrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l.l.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l.l.r.l pass_llllllrlrrrrlllrrrllrlrllrll pass_llllllrlrrrrlllrrrllrlrllrlr

theorem pass_llllllrlrrrrlllrrrllrlrllrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1f58eb0ad947ac75856a8574e8a3eb1d615a8f58ec2b50ae9d14334eb1d61a6b0
  decide +kernel

theorem pass_llllllrlrrrrlllrrrllrlrllr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l.l.r pass_llllllrlrrrrlllrrrllrlrllrl pass_llllllrlrrrrlllrrrllrlrllrr

theorem pass_llllllrlrrrrlllrrrllrlrll : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l.l pass_llllllrlrrrrlllrrrllrlrlll pass_llllllrlrrrrlllrrrllrlrllr

theorem pass_llllllrlrrrrlllrrrllrlrlrll : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1b2d353666c6b23599c9b3638e439b60d69ad1b83672c6b61ba1b360e671ac6ce386d36370d6c366c706b638e935cc747621b35a6b435a6a72d39681b39635a36c6b6072ce58d68dab1b3560d99ce03969d8b1d1ab356a3566cb06ccd9b06b335a6d0ec1d2ce9635a36669a9acd8d646cb93c60d99ad3683666b58d6876035a6b46cb9365c86ccd93667239b61c6e31b68cd980
  decide +kernel

theorem pass_llllllrlrrrrlllrrrllrlrlrlr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x758eb0ec760cdb18dc66cc6ccd987338db46399c6cc1b38d9c3671ae0d69b4cd86b4d9b01d366b4d680eb1d61d8ec19b631b33536668d99b31b3360d9c6c6b26b4d635a7039ad5a80d69b3636ac6cd86c366c6cd8e0d69ab36364d86b4d69a9b03ab361d9b075a3ad035a6a6b4d6874e8eb1d601ad366c6ce1b36361ad399b0d69ad81ec3c3d1c1ab35a6b43a74753a00d9e8f43ad1e8353a7474e8763a21b3c678c674ce98e641d68eb40e5c9cb91acd98d66cc1b366366cc3ac7580
  decide +kernel

theorem pass_llllllrlrrrrlllrrrllrlrlrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l.r.l pass_llllllrlrrrrlllrrrllrlrlrll pass_llllllrlrrrrlllrrrllrlrlrlr

theorem pass_llllllrlrrrrlllrrrllrlrlrrll : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1cb4d68d99c9b3390dc66cc6e33661b635674e838e6d5a8639b3a741c6db0c0
  decide +kernel

theorem pass_llllllrlrrrrlllrrrllrlrlrrlrll : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1e8f0f1e0ce9d1d3a18e59b1c6acd58d9cb0366c66ce98c6ccda6c0d69b3636365a9ace3646cd81ad3666b635a0366b66c61b3b3075a3d03666cc6ccd986b39b61c359b68c1b36c670d9cce0eb475a035b38747626b69b0e8ec474b3a586ccd365a36c66cc6ccd83671b1b331b38d8d6c366c700d699ad8c761ad98e86b4ecc35a741b339361b33663666a359b31acd98366ce1b361d68eb406cd8d63566b2e472ce580
  decide +kernel

theorem pass_llllllrlrrrrlllrrrllrlrlrrlrlr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1ae63b0db1d0de319ad8d7381d336c76076336c6d835ce03a59d3a3a740d69ad1b2e4e5c86ccd63666a359b8c6b36603a71c9ad8e3b11e961ad353969a8d66a6ccd8d903b1d1d3873369d0d6c35b1c1ba747486b4d68e5c9cb4359a6b1acd98d66c072cd63a366ac6cd580
  decide +kernel

theorem pass_llllllrlrrrrlllrrrllrlrlrrlrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l.r.r.l.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l.r.r.l.r.l pass_llllllrlrrrrlllrrrllrlrlrrlrll pass_llllllrlrrrrlllrrrllrlrlrrlrlr

theorem pass_llllllrlrrrrlllrrrllrlrlrrlrrll : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1b56a3566ad438da6c70da6b471b3835a6a72d35a1accd936671b21b86b635a3706cd58d9ac370d9c6c0d59b2c6cd8736c1b3361b4d8db0d6c1cb93972366c366ad46cd83666d360d69b1b4d686b60366b4d686b4d68d99c9b2e40d9c71b26cd8e35a61d2e4ec5c86d5a8d5a9cb4d40
  decide +kernel

theorem pass_llllllrlrrrrlllrrrllrlrlrrlrrlrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x74d68e3670e71c6cc366ac6cd61b1b38d86d3636366c0da6c6e1ad86cd8e1ad8d8db1ad0d6c366738740d6b4d46b4d68e5c9cb40
  decide +kernel

theorem pass_llllllrlrrrrlllrrrllrlrlrrlrrlrrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1ab535a6b43969cb46ccd9366720
  decide +kernel

theorem pass_llllllrlrrrrlllrrrllrlrlrrlrrlrrrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1b33663666cc3666cc6ccd98359b386b361d9b0eb6039b3a740d5a9accd91cb39721b6c0d99a6c9b33636661ace393c61cd6c1ad8d68db40d69b36386b4d9c1b35a66c367336075a3ad0ec7606acd69ad0e9d1d3a06ce38d9366c71ad383a5c9d8b90d6b4d46ad4e5a6a06b358d670d9ad86ce0f19e30d9ad35a1d3a3a740d672c6b46d58d9ab00
  decide +kernel

theorem pass_llllllrlrrrrlllrrrllrlrlrrlrrlrrrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x6cd69ad0d69ad1b2e4e5c83636c6ad4e5a6a1c366b4d46b4d4e5a72d06c6d8d9b0e0e5a6b47339399c86ccd98d99b30e99c736c387338e6c606db06b4d68e5c9cb436669acd1b3358d99b03706b4d68e67272e43666cc6ccd87338d98e671b303743566b4d46cb365a1b80
  decide +kernel

theorem pass_llllllrlrrrrlllrrrllrlrlrrlrrlrrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.r.r pass_llllllrlrrrrlllrrrllrlrlrrlrrlrrrl pass_llllllrlrrrrlllrrrllrlrlrrlrrlrrrr

theorem pass_llllllrlrrrrlllrrrllrlrlrrlrrlrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.r pass_llllllrlrrrrlllrrrllrlrlrrlrrlrrl pass_llllllrlrrrrlllrrrllrlrlrrlrrlrrr

theorem pass_llllllrlrrrrlllrrrllrlrlrrlrrlr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r pass_llllllrlrrrrlllrrrllrlrlrrlrrlrl pass_llllllrlrrrrlllrrrllrlrlrrlrrlrr

theorem pass_llllllrlrrrrlllrrrllrlrlrrlrrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l pass_llllllrlrrrrlllrrrllrlrlrrlrrll pass_llllllrlrrrrlllrrrllrlrlrrlrrlr

theorem pass_llllllrlrrrrlllrrrllrlrlrrlrrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x6e33663666cc39b35a6a1c6db0c736ac336d1836b1c71cce1d8ce36706b4d68e5c9cb4399c9acd6359b0370d9ab1ae586c3569cb4d46cd9721b1b4e8d80e6cd69ad0365a72d1b8cd98d99b06ccd8d663671b1ac6ce381b6c0d99b26cce46db0cdc636c66cc1cce3663671b0d6c6d1b1b361b38d8d60735ab506acd996c8d9672c36d80
  decide +kernel

theorem pass_llllllrlrrrrlllrrrllrlrlrrlrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l.r.r.l.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l.r.r.l.r.r pass_llllllrlrrrrlllrrrllrlrlrrlrrl pass_llllllrlrrrrlllrrrllrlrlrrlrrr

theorem pass_llllllrlrrrrlllrrrllrlrlrrlr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l.r.r.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l.r.r.l.r pass_llllllrlrrrrlllrrrllrlrlrrlrl pass_llllllrlrrrrlllrrrllrlrlrrlrr

theorem pass_llllllrlrrrrlllrrrllrlrlrrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l.r.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l.r.r.l pass_llllllrlrrrrlllrrrllrlrlrrll pass_llllllrlrrrrlllrrrllrlrlrrlr

theorem pass_llllllrlrrrrlllrrrllrlrlrrrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x6cce4d972359b8c6b3718366d31b369875a3ac0
  decide +kernel

theorem pass_llllllrlrrrrlllrrrllrlrlrrrrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1b3ad875b075a3ad078f09e4f23ac7583b1d843675b0f60eb475a0d93a74753a1d8ec20eb475a0
  decide +kernel

theorem pass_llllllrlrrrrlllrrrllrlrlrrrrrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1ad366c6ad4d69ad0d726b91d98ecc0d86cd8d59ad35a1ad35a3b31d906c1ad35c9ae4798f30758eb09cd0d69ae4d723cc7983ac7584da07b1d6166b0f58eb0b3583ad1d681ad35a35c9ad0f2791d63ac035a6cd8d9ad35a1ad35a3c9d06c366c6cd69a8d69a9d30d835a6b4d68f31e60eb1d613686b4d69ad1e4e876389b40f58ec2cd87659b075a3ad035a6b46b4d68793c8eb1d600
  decide +kernel

theorem pass_llllllrlrrrrlllrrrllrlrlrrrrrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1d63ac3b1d833674e8636d866e31b6c337186d8ce369ab535a6b41c36c671cd9ad35a0e06cd8d9acd61d86c3966c6b668e8d83674d68e9e43c784da1ad35a6b4793c878f09b01b635a6b46b4d680eb1d61d8ec19b3a631b68cdc63719b30db19c7366b4d68387338e6d5a8703659b1d63386b363a6706b4d69a9d3a1b26c35a6b363536036c6ad4d69ad00
  decide +kernel

theorem pass_llllllrlrrrrlllrrrllrlrlrrrrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l.r.r.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l.r.r.r.r.r pass_llllllrlrrrrlllrrrllrlrlrrrrrl pass_llllllrlrrrrlllrrrllrlrlrrrrrr

theorem pass_llllllrlrrrrlllrrrllrlrlrrrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l.r.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l.r.r.r.r pass_llllllrlrrrrlllrrrllrlrlrrrrl pass_llllllrlrrrrlllrrrllrlrlrrrrr

theorem pass_llllllrlrrrrlllrrrllrlrlrrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l.r.r.r pass_llllllrlrrrrlllrrrllrlrlrrrl pass_llllllrlrrrrlllrrrllrlrlrrrr

theorem pass_llllllrlrrrrlllrrrllrlrlrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l.r.r pass_llllllrlrrrrlllrrrllrlrlrrl pass_llllllrlrrrrlllrrrllrlrlrrr

theorem pass_llllllrlrrrrlllrrrllrlrlr : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l.r pass_llllllrlrrrrlllrrrllrlrlrl pass_llllllrlrrrrlllrrrllrlrlrr

theorem pass_llllllrlrrrrlllrrrllrlrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l pass_llllllrlrrrrlllrrrllrlrll pass_llllllrlrrrrlllrrrllrlrlr
