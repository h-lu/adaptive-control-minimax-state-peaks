module

public import PeakReview.Proofs.BoxExtended.Part022

/-! Appendix B, extended tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7605 leaves, numbered 178426 through 186030 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.ExtendedProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrllllllrrllrrrlrrrl : extended.l.l.r.l.l.l.l.l.l.r.r.l.l.r.r.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1ae5c9ae38f1c1ae5c838d6b963874399ae35c35c78366c6b35839c738471ad9c726cd8e70688e9749b360daa6b4d4d69ad071b1cd6ac38d61ab535a635a6b44d8d366b4a71a1cce4e6c6c34d6a335a66c4d9b1b03b1c749ad3b0e9d06d1b3393968d66c9ace43671b1b31b670eb00
  decide +kernel

theorem pass_llrllllllrrllrrrlrrrr : extended.l.l.r.l.l.l.l.l.l.r.r.l.l.r.r.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x6cd9ad1b8f07b07c238d9b8e3c70d66b61ae3c0d9e70135b1d86ceb35a163b03a5d89b360d69ad1e87a26c69ab35a6a35c9ad1d6836346cd393ad166c721ad358f3859ac6c366cc6b366036761d8e874d6b0d9e6072cdd1b06cdc63666c8d6cc6cdc60d9ccd86cd8d9c1acd9b0d9b3600
  decide +kernel

theorem pass_llrllllllrrllrrrlrrr : extended.l.l.r.l.l.l.l.l.l.r.r.l.l.r.r.r.l.r.r.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.l.r.r.l.l.r.r.r.l.r.r.r pass_llrllllllrrllrrrlrrrl pass_llrllllllrrllrrrlrrrr

theorem pass_llrllllllrrllrrrlrr : extended.l.l.r.l.l.l.l.l.l.r.r.l.l.r.r.r.l.r.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.l.r.r.l.l.r.r.r.l.r.r pass_llrllllllrrllrrrlrrl pass_llrllllllrrllrrrlrrr

theorem pass_llrllllllrrllrrrlr : extended.l.l.r.l.l.l.l.l.l.r.r.l.l.r.r.r.l.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.l.r.r.l.l.r.r.r.l.r pass_llrllllllrrllrrrlrl pass_llrllllllrrllrrrlrr

theorem pass_llrllllllrrllrrrl : extended.l.l.r.l.l.l.l.l.l.r.r.l.l.r.r.r.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.l.r.r.l.l.r.r.r.l pass_llrllllllrrllrrrll pass_llrllllllrrllrrrlr

theorem pass_llrllllllrrllrrrr : extended.l.l.r.l.l.l.l.l.l.r.r.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1eb475f0b07b07c275a3acd83d83d843b3678e70ec760d835f0a6b9c72738e7060ebd851d78f0a0f47a136733a747a0d86ad359ad33a46c1d5a3ab07e15a3ab420b3d3a3d0f61361d69ad1d274e89b058
  decide +kernel

theorem pass_llrllllllrrllrrr : extended.l.l.r.l.l.l.l.l.l.r.r.l.l.r.r.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.l.r.r.l.l.r.r.r pass_llrllllllrrllrrrl pass_llrllllllrrllrrrr

theorem pass_llrllllllrrllrr : extended.l.l.r.l.l.l.l.l.l.r.r.l.l.r.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.l.r.r.l.l.r.r pass_llrllllllrrllrrl pass_llrllllllrrllrrr

theorem pass_llrllllllrrllr : extended.l.l.r.l.l.l.l.l.l.r.r.l.l.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.l.r.r.l.l.r pass_llrllllllrrllrl pass_llrllllllrrllrr

theorem pass_llrllllllrrll : extended.l.l.r.l.l.l.l.l.l.r.r.l.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.l.r.r.l.l pass_llrllllllrrlll pass_llrllllllrrllr

theorem pass_llrllllllrrlr : extended.l.l.r.l.l.l.l.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1aed987ac163666db18f30f31d0d6cd8e70c6b59b36186b5e2635b58c0d9e20d7a3d0b1b3a74749d8f30e9d060eb5a6b9c7386d35a35a6b6061ad35ce39c39ad873b0307575b0eb60a3aeb61d6c141e8a1d5ad35cb3a7474e830e9ae983aeb61e851fa2a0c0fb1d84dd8ec21f63b09bb1d104
  decide +kernel

theorem pass_llrllllllrrl : extended.l.l.r.l.l.l.l.l.l.r.r.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.l.r.r.l pass_llrllllllrrll pass_llrllllllrrlr

theorem pass_llrllllllrrr : extended.l.l.r.l.l.l.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x6b4
  decide +kernel

theorem pass_llrllllllrr : extended.l.l.r.l.l.l.l.l.l.r.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.l.r.r pass_llrllllllrrl pass_llrllllllrrr

theorem pass_llrllllllr : extended.l.l.r.l.l.l.l.l.l.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.l.r pass_llrllllllrl pass_llrllllllrr

theorem pass_llrllllll : extended.l.l.r.l.l.l.l.l.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.l pass_llrlllllll pass_llrllllllr

theorem pass_llrlllllrlllll : extended.l.l.r.l.l.l.l.l.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1e9d15a6ccd9c9b361e237074e8ad3666a6c1da27c55a8a6b4d723ac760eb1d846cd59b2c370ec70d9a6c636c6e1d239656cb46ad61d2635a6b46cce63591b33663593ac41ab4d68ab5a653599acd075762a275d68a8a6d38e6e91c3671cd383d2ad13d2ad143aad42
  decide +kernel

theorem pass_llrlllllrllllr : extended.l.l.r.l.l.l.l.l.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x1b8d8d933569b2f3879c135d3a21ab535e70ec26ba744135a6a69b398d66cc2366c6ba71b1d38d872c36d4d69ad03b31da0dd38d8e71361b56a6ac1d63b037474e86ce9d01b397273391ce3a70e71d3803666d4d69ae94326b359b3146ce9d1a668dccad03b34d9d8a1d666c0
  decide +kernel

theorem pass_llrlllllrllll : extended.l.l.r.l.l.l.l.l.r.l.l.l.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.l.l.l.l pass_llrlllllrlllll pass_llrlllllrllllr

theorem pass_llrlllllrlllr : extended.l.l.r.l.l.l.l.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1d39726736bc7843d6823f09b38dadc5e8986ecc1b378b30db31b581ce39ba00d5d3334738e70bc7a18d699b1ada369c368ec603e876cf8303e2ad7c785356cce9ba1d3843e2a7666a0cd1e3334da9ae59a1ba1ad49b2c754b21d5356a8668756a84
  decide +kernel

theorem pass_llrlllllrlll : extended.l.l.r.l.l.l.l.l.r.l.l.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.l.l.l pass_llrlllllrllll pass_llrlllllrlllr

theorem pass_llrlllllrllr : extended.l.l.r.l.l.l.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x7a8f42bd8ec2ba7451f15762a14
  decide +kernel

theorem pass_llrlllllrll : extended.l.l.r.l.l.l.l.l.r.l.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.l.l pass_llrlllllrlll pass_llrlllllrllr

theorem pass_llrlllllrlrllll : extended.l.l.r.l.l.l.l.l.r.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llrlllllrlrlllrlll : extended.l.l.r.l.l.l.l.l.r.l.r.l.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1b33718d99b7a0c3ac75683d3a2b47a745684
  decide +kernel

theorem pass_llrlllllrlrlllrllrll : extended.l.l.r.l.l.l.l.l.r.l.r.l.l.l.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llrlllllrlrlllrllrlrl : extended.l.l.r.l.l.l.l.l.r.l.r.l.l.l.r.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x7ab53b0cad66cc6b361e278a1d5aa15d9d29b0ead828
  decide +kernel

theorem pass_llrlllllrlrlllrllrlrr : extended.l.l.r.l.l.l.l.l.r.l.r.l.l.l.r.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1eb366359b30ec7583ad1d684d9d3a2399b1ccd873398d99b306b636c35b1b60eb61d681b635a6b474e80d66cc6b3661d63b075a3ad09b3a7446ccd8d99b0d99b31acd835b1b61ad8db07a236c6b4d68e9d00f63b0af451f1574a83e3c2bb31d9851f15758ec284d99cc6ccd98758eb07568ead08759b31acd61e278a6ce946ccd8d9365c8d69c64db1ad353073632b58d669b4d41e89f8a8a6ccd98d99b30eb1d83ab475a1057674e89c3b3a744d828
  decide +kernel

theorem pass_llrlllllrlrlllrllrlr : extended.l.l.r.l.l.l.l.l.r.l.r.l.l.l.r.l.l.r.l.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.l.r.l.l.l.r.l.l.r.l.r pass_llrlllllrlrlllrllrlrl pass_llrlllllrlrlllrllrlrr

theorem pass_llrlllllrlrlllrllrl : extended.l.l.r.l.l.l.l.l.r.l.r.l.l.l.r.l.l.r.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.l.r.l.l.l.r.l.l.r.l pass_llrlllllrlrlllrllrll pass_llrlllllrlrlllrllrlr

theorem pass_llrlllllrlrlllrllrrl : extended.l.l.r.l.l.l.l.l.r.l.r.l.l.l.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x7e15d8ec28f8ec2bb1d850
  decide +kernel

theorem pass_llrlllllrlrlllrllrrrl : extended.l.l.r.l.l.l.l.l.r.l.r.l.l.l.r.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x6ad35ad35c8ec7606c374569b335c9ae4763b0360ec760f58eb0ad47ac75856a135a6b474ec1d63ac236b4d68d96c86c7670e1b35a72d1b36366c0dc3b361c1d368e9d83c9b91d8ec06ccdc63666e30d9b4e1acd703569b33a5361ad355b04dd3a1ad35a2366731b3361d38e70d9c706d358d8d9c366c70d69d861b635a6b46b935a03666cc6ccd87358c735a32735a7435a7446cb394e5636ac6acd03b38cad69a99a1d5aa06b4d68e5c9cce4366731b33661d98eb00
  decide +kernel

theorem pass_llrlllllrlrlllrllrrrrll : extended.l.l.r.l.l.l.l.l.r.l.r.l.l.l.r.l.l.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1b535a6b4399cc6cce61d98ecc0
  decide +kernel

theorem pass_llrlllllrlrlllrllrrrrlr : extended.l.l.r.l.l.l.l.l.r.l.r.l.l.l.r.l.l.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x738e70f531c793839c6e370366c6cd879c1acdd3a26c359ae9d13609b35a6b446b4d9a3ce0dad35a36b41c6d5a9b5a0e1ad69ad1ad35a0e36b4d68d69ad070738f270dd3a26c6d9a6cd8636039ad35a35a6b4073398d99cc366c6ce60d6733a744d86ad3674e874e89b04d9ad35a2399c9cce61b3639c7306d8d69ad1ae4d683639ad353561c36d46b4d4e986c735a3835a6c6b6593686ab63669b4078d69ad1ad35c807e3b09cba7443ce366c2f4535a6b46763b080
  decide +kernel

theorem pass_llrlllllrlrlllrllrrrrl : extended.l.l.r.l.l.l.l.l.r.l.r.l.l.l.r.l.l.r.r.r.r.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.l.r.l.l.l.r.l.l.r.r.r.r.l pass_llrlllllrlrlllrllrrrrll pass_llrlllllrlrlllrllrrrrlr

theorem pass_llrlllllrlrlllrllrrrrr : extended.l.l.r.l.l.l.l.l.r.l.r.l.l.l.r.l.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x6ce70d69bad1360f1d83d8ec2b47b1d615a135a6b474e8763b08
  decide +kernel

theorem pass_llrlllllrlrlllrllrrrr : extended.l.l.r.l.l.l.l.l.r.l.r.l.l.l.r.l.l.r.r.r.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.l.r.l.l.l.r.l.l.r.r.r.r pass_llrlllllrlrlllrllrrrrl pass_llrlllllrlrlllrllrrrrr

theorem pass_llrlllllrlrlllrllrrr : extended.l.l.r.l.l.l.l.l.r.l.r.l.l.l.r.l.l.r.r.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.l.r.l.l.l.r.l.l.r.r.r pass_llrlllllrlrlllrllrrrl pass_llrlllllrlrlllrllrrrr

theorem pass_llrlllllrlrlllrllrr : extended.l.l.r.l.l.l.l.l.r.l.r.l.l.l.r.l.l.r.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.l.r.l.l.l.r.l.l.r.r pass_llrlllllrlrlllrllrrl pass_llrlllllrlrlllrllrrr

theorem pass_llrlllllrlrlllrllr : extended.l.l.r.l.l.l.l.l.r.l.r.l.l.l.r.l.l.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.l.r.l.l.l.r.l.l.r pass_llrlllllrlrlllrllrl pass_llrlllllrlrlllrllrr

theorem pass_llrlllllrlrlllrll : extended.l.l.r.l.l.l.l.l.r.l.r.l.l.l.r.l.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.l.r.l.l.l.r.l.l pass_llrlllllrlrlllrlll pass_llrlllllrlrlllrllr

theorem pass_llrlllllrlrlllrlr : extended.l.l.r.l.l.l.l.l.r.l.r.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llrlllllrlrlllrl : extended.l.l.r.l.l.l.l.l.r.l.r.l.l.l.r.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.l.r.l.l.l.r.l pass_llrlllllrlrlllrll pass_llrlllllrlrlllrlr

theorem pass_llrlllllrlrlllrrll : extended.l.l.r.l.l.l.l.l.r.l.r.l.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1cce6366730ec7583d3a2b47a745684
  decide +kernel

theorem pass_llrlllllrlrlllrrlrll : extended.l.l.r.l.l.l.l.l.r.l.r.l.l.l.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llrlllllrlrlllrrlrlrl : extended.l.l.r.l.l.l.l.l.r.l.r.l.l.l.r.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1eec761374e88db8dc371b83c7606d69ad1d3a03c6cd85d8eb09ba7446d9a335c6e1ae370770f380e6b4d68e9d00ec7683e3c2bcc766147c7857663b30a1399cc73398763b0758eac21d9b1b39878ec1d63ac26e9d11b34e66c39c6cd835b1b86b6370766c3b36039ad35a3a7406ce6366cc3b1d83ac7584d74e88e66c73361b398e67306b6370d6c6d83b361d9b01cd69ad1d3a01d5a8f8ec2b507c7857663b30a3e3c2bb31d98509cce6399cc3ac7583ab1d5a105774e89c3ae9d13828
  decide +kernel

theorem pass_llrlllllrlrlllrrlrlrr : extended.l.l.r.l.l.l.l.l.r.l.r.l.l.l.r.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1f38dc6e0bba7451f1e15d8f30a135a6b91e8758eb087a74793c87c761368f38d9b09b56b47a01e3c1f1e15e63cc28f8f0af31e61426b9399c8e9d83ac758415dd3a270ee9d13828
  decide +kernel

theorem pass_llrlllllrlrlllrrlrlr : extended.l.l.r.l.l.l.l.l.r.l.r.l.l.l.r.r.l.r.l.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.l.r.l.l.l.r.r.l.r.l.r pass_llrlllllrlrlllrrlrlrl pass_llrlllllrlrlllrrlrlrr

theorem pass_llrlllllrlrlllrrlrl : extended.l.l.r.l.l.l.l.l.r.l.r.l.l.l.r.r.l.r.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.l.r.l.l.l.r.r.l.r.l pass_llrlllllrlrlllrrlrll pass_llrlllllrlrlllrrlrlr

theorem pass_llrlllllrlrlllrrlrr : extended.l.l.r.l.l.l.l.l.r.l.r.l.l.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x7b1d84dd3a23b8dc3f09d1e4e83e06d69ad1d3b00e71b361f0768ead09cf43a7611ce366c3ce0f38d9b09bd11e71b361e7036ceb4072d9ce1b3e89c1374d688d738e70f5a271e4e0e71b8dc06d5a9ad35a01dc3f84dd3a20375a1cb9399c8f31d9803b1da0
  decide +kernel

theorem pass_llrlllllrlrlllrrlr : extended.l.l.r.l.l.l.l.l.r.l.r.l.l.l.r.r.l.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.l.r.l.l.l.r.r.l.r pass_llrlllllrlrlllrrlrl pass_llrlllllrlrlllrrlrr

theorem pass_llrlllllrlrlllrrl : extended.l.l.r.l.l.l.l.l.r.l.r.l.l.l.r.r.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.l.r.l.l.l.r.r.l pass_llrlllllrlrlllrrll pass_llrlllllrlrlllrrlr

theorem pass_llrlllllrlrlllrrr : extended.l.l.r.l.l.l.l.l.r.l.r.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llrlllllrlrlllrr : extended.l.l.r.l.l.l.l.l.r.l.r.l.l.l.r.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.l.r.l.l.l.r.r pass_llrlllllrlrlllrrl pass_llrlllllrlrlllrrr

theorem pass_llrlllllrlrlllr : extended.l.l.r.l.l.l.l.l.r.l.r.l.l.l.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.l.r.l.l.l.r pass_llrlllllrlrlllrl pass_llrlllllrlrlllrr

theorem pass_llrlllllrlrlll : extended.l.l.r.l.l.l.l.l.r.l.r.l.l.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.l.r.l.l.l pass_llrlllllrlrllll pass_llrlllllrlrlllr

theorem pass_llrlllllrlrllr : extended.l.l.r.l.l.l.l.l.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1e71b3704dd688f38dc6e0f381ba9d680e71b8d87c1b3f09b0d5a72ec7984da09cf435a6b911b38f9c278793c1b366c738d8738e7039b5a6b40ecd87b01b8dc37474e80dc6b4e5a399c9b339803bec21f8a6bb1d840
  decide +kernel

theorem pass_llrlllllrlrll : extended.l.l.r.l.l.l.l.l.r.l.r.l.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.l.r.l.l pass_llrlllllrlrlll pass_llrlllllrlrllr

theorem pass_llrlllllrlrlrll : extended.l.l.r.l.l.l.l.l.r.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llrlllllrlrlrlrllll : extended.l.l.r.l.l.l.l.l.r.l.r.l.r.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1d5e71d3856cda6d86d36c1d8ed063672e4dc6e1b63b03e8835b4db0da6d83d131cce5c9d4e8e9183d44f450eab5d36c3d0a6b9669875250a3af54542
  decide +kernel

theorem pass_llrlllllrlrlrlrlllrl : extended.l.l.r.l.l.l.l.l.r.l.r.l.r.l.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1e3b0
  decide +kernel
