module

public import PeakReview.Proofs.BoxExtended.Part002

/-! Appendix B, extended tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7555 leaves, numbered 23338 through 30892 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.ExtendedProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllllrllrrrrlrr : extended.l.l.l.l.l.l.r.l.l.r.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x6e7473b38e701d3a3a79c7380779c43ce80dcceb67070e67730c3e713a1e9c03731b9874e86b36e8d5d0dc6e03666cdd90d6ea0e9d0ece31d9875a63a1e718ea3b31d00d966dad1b1b8d81b335b1ac74e1b34d9a039dc6e1b8dc06cde3a3c7439c738073b8d8dc6c0d9b669b3401d38d8f5336c6d07874e8cd95d29aa6b34d699a3560d1d6cd0ce65d461db1b46d8db03b4d8db1b03ccd59a366399cc6cc1d669b34d80ecd8d9c1d730756a3d400
  decide +kernel

theorem pass_llllllrllrrrrlr : extended.l.l.l.l.l.l.r.l.l.r.r.r.r.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.l.r.r.r.r.l.r pass_llllllrllrrrrlrl pass_llllllrllrrrrlrr

theorem pass_llllllrllrrrrl : extended.l.l.l.l.l.l.r.l.l.r.r.r.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.l.r.r.r.r.l pass_llllllrllrrrrll pass_llllllrllrrrrlr

theorem pass_llllllrllrrrrrll : extended.l.l.l.l.l.l.r.l.l.r.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x6ce335b998c6ba61b98e87335cc761e6269a399b34c35aa6b41af10dc71ce1ad1ad35a39a366a6cd1ab50d9cc0
  decide +kernel

theorem pass_llllllrllrrrrrlr : extended.l.l.l.l.l.l.r.l.l.r.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x73335ba374369d1b3a0f2c1ad6798e8e9d0706b9678e8e741c35ba668c1cad9d8c6cd873398d6c1ab4db19b0d5a6b339a074e8e9d0f44359af4658d6ba74748c35b2c6bb18399b86b6586adc3ab03a71d274e8e903666b635b0d6c6b60d69ab9a1d4ea0f4647335b1e61d8c798cc6b4074e8e98e9d1e80e71b86ce1add2c635d30d74c6b60d5ae98e8ec63a99a35b06ad66c6c1ccd669c399ac0e671d3a3a700
  decide +kernel

theorem pass_llllllrllrrrrrl : extended.l.l.l.l.l.l.r.l.l.r.r.r.r.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.l.r.r.r.r.r.l pass_llllllrllrrrrrll pass_llllllrllrrrrrlr

theorem pass_llllllrllrrrrrr : extended.l.l.l.l.l.l.r.l.l.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1b4ce9d1d31adb18ec3cc741ad839c738738d86ce3a7474e0d9b03666ce9d1c8e1ce39c39c6c366cc6b40
  decide +kernel

theorem pass_llllllrllrrrrr : extended.l.l.l.l.l.l.r.l.l.r.r.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.l.r.r.r.r.r pass_llllllrllrrrrrl pass_llllllrllrrrrrr

theorem pass_llllllrllrrrr : extended.l.l.l.l.l.l.r.l.l.r.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.l.r.r.r.r pass_llllllrllrrrrl pass_llllllrllrrrrr

theorem pass_llllllrllrrr : extended.l.l.l.l.l.l.r.l.l.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.l.r.r.r pass_llllllrllrrrl pass_llllllrllrrrr

theorem pass_llllllrllrr : extended.l.l.l.l.l.l.r.l.l.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.l.r.r pass_llllllrllrrl pass_llllllrllrrr

theorem pass_llllllrllr : extended.l.l.l.l.l.l.r.l.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.l.r pass_llllllrllrl pass_llllllrllrr

theorem pass_llllllrll : extended.l.l.l.l.l.l.r.l.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.l pass_llllllrlll pass_llllllrllr

theorem pass_llllllrlrlll : extended.l.l.l.l.l.l.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x7ce13b8d3a668e5b20e9d0d78ac755aa13d16c8f47a1b5cc36b5079c1b58d9b3360db31ad359b039e1d36c06b58d8d6b13596a39b1cc72d0d5b326a6ad93541e8ace9b34ce668669e28e956a9aab6541cd68cb94d6996d28e626e5b25b4d8d68e50dd0d69ac43b1574a9aab559d5150
  decide +kernel

theorem pass_llllllrlrllrl : extended.l.l.l.l.l.l.r.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1b63b1c731d38d1ce398e66836acd58366ad4d69a870d9ad1723666cd8d9b0e71b3701b36699ae4d681dc69cb472d90ec1aace96cd88e3c436569ac6ab54d686ad19aad53531ad52a6e8cad56c5355b151aab56a4d689aa9ab4d5b266d8dc36686e91d54c356a0
  decide +kernel

theorem pass_llllllrlrllrr : extended.l.l.l.l.l.l.r.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x7ce13671bb0dd0ec761d8e839c6e3700f9c26ccdc6e1d38e9c1ce371b8039c7385e8dd0da6d83ce06b4e8ec6b43666cc6b51b363a072e4b746e86d636c1e703559b3364b99a6a03f3847e7086e5b26738e8f380dae5a980e71d4eb07c1b89b334d9669a8d669acc3569ab436a6d1d0d6478f0eb46d683ce0e7473a1e3c0d9a6cc6b4d86b2d646d39b0d66cd06ad4ce981d3a38d8d4d69a36b1b586cd61ce36c1b8e398752e93581b54dce366c2d9e3c035a72d4d69729b00
  decide +kernel

theorem pass_llllllrlrllr : extended.l.l.l.l.l.l.r.l.r.l.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.l.l.r pass_llllllrlrllrl pass_llllllrlrllrr

theorem pass_llllllrlrll : extended.l.l.l.l.l.l.r.l.r.l.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.l.l pass_llllllrlrlll pass_llllllrlrllr

theorem pass_llllllrlrlrll : extended.l.l.l.l.l.l.r.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x798f0d3b3a85365d28e9c727638e46e363a71ce06cd34d98d998d96a3566cc6b346cd3641ad5a8d55b2a1cb4e5365a8e65a9aa6ccd936509b2e4d5399c9b2d0d56ad4c336a991ce3c70b6b1b61cd8e6c1ce3c780e669cb472d91b4cd35354e6b1c9b34e40d6e34e668e51371b1ccd1cb91ad364d5a36c6c738d06ab54eca86b5520
  decide +kernel

theorem pass_llllllrlrlrlrl : extended.l.l.l.l.l.l.r.l.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x7c7384e71bc8dd05cd9c6b0e9b33660e5c9b3346cb663666c0f1e1b58db00f38f1f209ce3746e0bc9b3366c1de1374674cd81bc2e6c70d9c6d0f1ce16d8db43781d2cd681e3d0db46da00f385cdc36c6d683ce07936cc3c9b583b31ad876635c0e71b8dc0d99a6cc6e33663661accd3666c6873639b0d9a6cd8079c2de46ee4874dc5b8c36b96981e703c9d474e1d4d8d1cb646e368d8e71b0da6399a99b4d366868da66c6cd85aacd88e9ac7386d34d00fce11f9c21bce366e08de5b240
  decide +kernel

theorem pass_llllllrlrlrlrr : extended.l.l.l.l.l.l.r.l.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1ce379c73846e83c8
  decide +kernel

theorem pass_llllllrlrlrlr : extended.l.l.l.l.l.l.r.l.r.l.r.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.l.r.l.r pass_llllllrlrlrlrl pass_llllllrlrlrlrr

theorem pass_llllllrlrlrl : extended.l.l.l.l.l.l.r.l.r.l.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.l.r.l pass_llllllrlrlrll pass_llllllrlrlrlr

theorem pass_llllllrlrlrrlll : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x738e7f082b67386b4dd3b09b0539c7c8f416e71ce14dcb2d436a9b43c781ce39c36ad4e1b8763c0f1e1b8dd0366c6ce61e278a7d0e9d11b2e4e71c8d6593d46ad4c1b38cae58d5cc1dd2a3ad00e6d61da856b4d7629b0d5a6ad0a6da36c369cd839c78f03ad19da3b40da9c6c9aa73639c3669c874aea40
  decide +kernel

theorem pass_llllllrlrlrrllrll : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1b3659a36ab436c70d99a6c8dac6d686d361acd36683599ad346a66b53530e566da334c73638ad9a6c50
  decide +kernel

theorem pass_llllllrlrlrrllrlrl : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x78ce4dc6723c6d68e9d071ce6b4d4386d5a8d69a98d8e6b470356a6b4d686b4d68eb1d81b1b5a6a35a6a6ccd3590e1ab535a6a35a6a4d8da6c6c1d8ec2b4e669b27627629cd0d5a6ab40
  decide +kernel

theorem pass_llllllrlrlrrllrlrrll : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1eb454d56ad8e3a4a3d0
  decide +kernel

theorem pass_llllllrlrlrrllrlrrlrl : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x6b34d96729ca8e8cd353a6ac9c6ce1b389ad35b0c6b4e8c8d56b4d0
  decide +kernel

theorem pass_llllllrlrlrrllrlrrlrrl : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.l.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x6b4cd59a72b435a3a4d6b3458eb31668db471b31b389b4d68d8d70d6c46b4d68dc3a3b1355ac71d20
  decide +kernel

theorem pass_llllllrlrlrrllrlrrlrrrl : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.l.r.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x735a6b46b4d6838dab535a6a1c3c6b4d68d69d071cd59aa383a74569b35a63669b26361d2ad359a9b035b31ad98569cb4e5359b1b2359b1b2636c1ad63b0ad355a6a6c1d5a88
  decide +kernel

theorem pass_llllllrlrlrrllrlrrlrrrrl : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.l.r.r.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1e8abc55a738e4ccd9a1ad355ac14d573398ec3b13a58e950fa2a7542
  decide +kernel

theorem pass_llllllrlrlrrllrlrrlrrrrrl : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.l.r.r.l.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x7a8ab59b386cd614d56ce38e4e58e590f8a9d50
  decide +kernel

theorem pass_llllllrlrlrrllrlrrlrrrrrrl : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.l.r.r.l.r.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1ad3539ad0d6c3b13a963aa59399c9ccd1b3366359c1ad363670d6c70f44359a6acd395a0
  decide +kernel

theorem pass_llllllrlrlrrllrlrrlrrrrrrr : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.l.r.r.l.r.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1cce6399cc6ccd839726cd8d6c3b1c0e6b4d68d69cb40ecb1e586d9ab0399c9b2c72e4e58735a6a6ac1ccdac0e71b1b2789a9b35a635b1b611b34d4da6cd072cad599a8d6b40e99b338d99c359b387360e9d1d3a11cce5c9b2c7941ad99c6c9a738a3acc1f2a88e67273391b33718d99b306d8d69ad1d23639acd4d96c870da6b4c9b1cd68e0d5a6acb4d86b4d5b00d9b86d86b626ad68e31e62cd1cb4e5a399b1b239ac71b386ce386b4d8e3c40
  decide +kernel

theorem pass_llllllrlrlrrllrlrrlrrrrrr : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.l.r.r.l.r.r.r.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.l.r.r.l.r.r.r.r.r.r pass_llllllrlrlrrllrlrrlrrrrrrl pass_llllllrlrlrrllrlrrlrrrrrrr

theorem pass_llllllrlrlrrllrlrrlrrrrr : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.l.r.r.l.r.r.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.l.r.r.l.r.r.r.r.r pass_llllllrlrlrrllrlrrlrrrrrl pass_llllllrlrlrrllrlrrlrrrrrr

theorem pass_llllllrlrlrrllrlrrlrrrr : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.l.r.r.l.r.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.l.r.r.l.r.r.r.r pass_llllllrlrlrrllrlrrlrrrrl pass_llllllrlrlrrllrlrrlrrrrr

theorem pass_llllllrlrlrrllrlrrlrrr : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.l.r.r.l.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.l.r.r.l.r.r.r pass_llllllrlrlrrllrlrrlrrrl pass_llllllrlrlrrllrlrrlrrrr

theorem pass_llllllrlrlrrllrlrrlrr : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.l.r.r.l.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.l.r.r.l.r.r pass_llllllrlrlrrllrlrrlrrl pass_llllllrlrlrrllrlrrlrrr

theorem pass_llllllrlrlrrllrlrrlr : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.l.r.r.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.l.r.r.l.r pass_llllllrlrlrrllrlrrlrl pass_llllllrlrlrrllrlrrlrr

theorem pass_llllllrlrlrrllrlrrl : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.l.r.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.l.r.r.l pass_llllllrlrlrrllrlrrll pass_llllllrlrlrrllrlrrlr

theorem pass_llllllrlrlrrllrlrrrl : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x792d9bcb21d4da84d5b26c6b37270d66d383b10d6e8e3386cec71cc6b89b8e390397266a732e64d8d69ad191b34d9ac0
  decide +kernel

theorem pass_llllllrlrlrrllrlrrrrl : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1d8e363b1c730e71c73a383566cb1cb3473566a86b34da1ab989acd35a6a3a3a4366b4e5a1cb9394da71b31b388366c72b46d355a0
  decide +kernel
