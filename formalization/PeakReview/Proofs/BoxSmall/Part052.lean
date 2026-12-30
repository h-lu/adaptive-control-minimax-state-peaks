module

public import PeakReview.Proofs.BoxSmall.Part051

/-! Appendix B, small tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7790 leaves, numbered 403390 through 411179 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.SmallProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x738d9c76386ce39c1cd8e9e0d9b1ce036b4d68d69ad039ce38d9c39c71e381b66b4d680d9b646ce370d71c35b1ad86b4f01b5a6b46b4d681b39672c36cd5a80d9b91b639c36c7360d9cd86d36c06da8e6731cce61b366366cc06cde1e1e386ec3c3c43672e4e5a399cc73398072d93973835b1d874f074ec3a740dab51cce6367236731b3980dc72ce5873969a9ccd8d9c00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.l.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrllrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrllrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrllrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrlll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1cb4e5a399cc7339836c6b4d68d69ad071cd9ad35a0e1b635a6a6b4d6838e6cd5a8706b4d68e5a72d0d99c9b3391b8cdc63719b8c0dc366b4d6872d3968d99b31b33606c35a6b46b4d686cce4e6723719b31b336606e1b35a6a35a6a6ccd8d90d80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrlrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x6ecd0f0f44f61c788ecc59d4b0dab365b21c76386d6c38e706d9c6c9b8e39c0db60eb61e0e72ce586db06d8dc06cb935b1c72397274b0dab51ad3535a6a0d69b1b4d683672c6b46d58d9ab06b9b03b1c727638e91b31ad35a3969cb4366c6cd86cd8e701ad34d9ab1b39606cd34d59ab51cb360d6d368035a6c738d8dc70e71e1b8e0d6c7876279c3a3b103a59cb1ac6d8e3670d9c6c366b46da1ad86cdc3c0d99b4da1d86b70ec1acd6c6b0ec3b347406b97272e472cd80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrlrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x73b43c3b61c3766c1e1db0e0eb4d874749d662e90e6731cce61b5b0e3c636d1c7306cd8d9b0d8e71b0d9b1b1b383566cb1cb39721b6c1b363706b4d68db60d9b00e59b1ac7334d9399b1b383671c726b638ec700ec59d2c6b47336399b0d9c731b38d8366c6b86b6386cd36c3b0d6c701b335672c72ce580
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrlrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.l.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.l.r.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrlrlrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrlrlrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrlrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x763b8370ecd875b0763b03b1e6c1bb079c36d4d96c839d80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.l.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrlrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrlrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrlrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrlrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x73398e6723719e31b8cf18374e866c6b56a35a6b46b935c8361ba7433636ad46b4d68d726b906c1d3a3a7433635a6b47339399c86b366359b30ecc76606e0e9d1d3a19b1ad35a399c9cb90d9b31b3661d98d9b303700
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrlrrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.l.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1d68f43d1e833ac75875a3ad063572e4e718d1da6c1ad9a63ac1af1998ecd0eb1d07a331b63a5d88d8e9ab36587836c6c6c735a383a7474e878a6c6cd8d972738e436cd69a81ae934d8da6cd86db00d69b34cda61ad356cc1d5d2e930e6b6600
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrlrrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.l.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x768eb43b476833ac75875a3ad0639b3b1e1e3c076378e3c70f1c7206cd9c78b0db39672c07378a3a6e67272e40d6cc6d9b34074d6b30e9d0f47a06ce9d1d8ec0d8e72e4e5a399cc733981e0db1d3a3b1d81b1b3969a9b3636703c0d9d8ec26d1b399cc73398738e70dc7380db35a6b406cf43b1d84d8e71b363670d9b86ce06d9ad35a00d69acd98d9ac359ad8735a0f14dd3a1d286b4e71ce1ce3c19ba743607ad1e87a3d0674e8e9d0c3e8f0f133a7474e8600
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrlrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.l.r.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.l.r.r.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrlrrrlll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrlrrrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrlrrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.l.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1d99b30ead983ad9875b033b31d987670ece0636699b3639678c1ae6d06ad9ac3b06ccd9b2e478cf10ecd6835ad8d1d81d3b30e93a75186e33c63719e30dd33a741c6d6c386d8e36c70359b1ad34d86cd8d99b06b4d9b19b0d69b33600
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrlrrrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.l.r.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1b9c7278c366ce636730d9cc6ce603ad1b65b26ce3640d9ac6e366c6cd86cd8e701cdb396036c6cd9b86cd8763b01d8db8e3670dc71e3806ccd9b1cd8e70f1e039b397272c035d8f0f1e0c6ccd69c7274e391ac1af1663cb396306b4d74e3a4e9c630e9d9980db1c6e31b8cdc61ba7474e838dab535a6b41c374e8e9d071b66ad4381d2e9d0cd8d5a9ad35a1d33b1d81b0d99b1ab356a36360d69ad35a359b31b360ec78788e706b4d69a9b36391b1ce00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrlrrrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.l.r.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x766c3b33660ecd8766cc0cecc7661d9c3b3818
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrlrrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.l.r.r.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.l.r.r.r.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrlrrrlrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrlrrrlrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrlrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.l.r.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.l.r.r.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrlrrrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrlrrrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrlrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.l.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.l.r.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrlrrrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrlrrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrlrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x73671b8dc1cf0dc780dad35a35c9ad03cb93721b56a6ad40d9ce39c39c738371ce1ce39c06d69ad1ad35a06e71b8e1e38dc7036ad4d69ad00d738e7839c7381b36731b3986ce6367301dc9b90dab968e671ccd806cd9b86e39c1cdc366e0371b398e6730d9cc6ce60378b71c3c5ec381b969cb91ccd8f19cc00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.l.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrlrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrlrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrlrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrlrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x7638e70d9c7383ad1c7386d8e37035b1ac6d8d9ab06b706ccd9b0ec1ad363566ac6cb39720d6cd835ad35b0760366b4d687339399c8dc66e31b8cd980
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x6b4d68d69ad0d99b31b33661b8e36d870dc71b6c380
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1b38d9c3671b383671b386b8d9c0eb47a1e8f40d5a9ad35a1d3a3b1d80e71c726b8e39c1d8e393b17486cd69ad0d69ad1b334e6680d66e1b386b370d9c1e8b1ab535a6b43a74763b01cb39635a35ab1ab365a80d69b361ad35b06b4d6c3a6b607a2c6b935c8d9cc6ce60eb1d61d63b01ad8e3c4ee1c7623a5d274b0d69ad1cce4e6686ccd98d99b0d9c6ce1acd8074ec39e0e9d1ce0cd726b91b398d9b0763c3c780e59cb1ad1ab5399a6c8d9c6c9ace3900
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1cd69ad1cb9396838dab356a1c39ad353969a871b5b0e0d9cce6399cc39c7386ce3981b6c1b669b27338d90dc1cd8e66c73361b38d8e71c0db60e6ce58780
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.r.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrrlrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrrlrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1e38e70ec71ce0ec78738770e39c0e66c6ce1ce36371c1ad8e3b1c35b1d87621b5635a6b472e4e5a06ce58d9a39ab35606cb397239672c36c6ad4d69a8369a73681cf0f0dc70e761e1b8f03b361d1d89da6c3a3cc435a6b472e4e5c86ccd98d99b0e6d1c6cc738e366039672c6b46acd5a8d5a9b38d903c71c9e2e474b361ad353969ad0d99b1b26ce36366701accd6c6cd80366b4d686cce63667236d866e31ba337180
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1ad35a3969cb43666cc6ccd986ce36d5a870dc71b6ad4380
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrllllrrlrrrrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.l.l.l.l.r.r.l.r.r.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x6b4d9b1b1b835a6ccd835a6cd33686b4d99b03ad1e87a3d035c9ae46ce636730758eb0eb1d60366b46db06cd86cdb0f06cd639b3560d6d8399b687606b663ce0ec7435b31d9874e81cb4e5a399cc73390d99b8c6ccd987338e6c70d9c6ce00
  decide +kernel
