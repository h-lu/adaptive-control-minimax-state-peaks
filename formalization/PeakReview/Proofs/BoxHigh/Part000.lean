module

public import PeakReview.Proofs.FastHigh

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7760 leaves, numbered 1 through 7760 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_lllll : high.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrll : high.l.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrlrl : high.l.l.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1b6363668e668d59a6c8d669b26c3659a6a355a93554d99a5aa4ab55552
  decide +kernel

theorem pass_llllrlrrl : high.l.l.l.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrlrrrl : high.l.l.l.l.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1aadac99a6a3a8ea6358d9a6b1b26ac6ad5386b46ccd689ad29ccd353669b31344d54
  decide +kernel

theorem pass_llllrlrrrrl : high.l.l.l.l.r.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1aab4a
  decide +kernel

theorem pass_llllrlrrrrrl : high.l.l.l.l.r.l.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1d8d9b0db1b0ec6cd86cd8d8366c6cc6b46ccd8d60d9b1b346cd1b3363586cd36359a0d9a6b1b3361ab51b2d98e0ec6b61b3346d8d8d99a1b334d636669b06cd36359a365a86b36359a356a3569a0d65b319ab25ab53352359ac6c6b4d86b2d91acd63636635a586acce46ccd4d8d59a365a1cb4b543a956ad4a968
  decide +kernel

theorem pass_llllrlrrrrrr : high.l.l.l.l.r.l.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1b8e70d9cc3b1b35c86cd983669ac6b93636a70da0e66c6b46d8db0d9c3671cc1b2e669a8396c99ab64c3b1b361b6366c1d8d9b0db1b341b363966b0e5a366c6cd1ab41b3658d99ad0d9c6cc366c6cd86cd835669b4c5b3358d06b4b6693356a90d5b3499cc5ad2d64cd5588d65ccd3586d46d531ccd1b6363670d99cc366c6cd86b439696b3988d9a6a6ce3635a1b5435a1aad9a43968
  decide +kernel

theorem pass_llllrlrrrrr : high.l.l.l.l.r.l.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.l.r.r.r.r.r pass_llllrlrrrrrl pass_llllrlrrrrrr

theorem pass_llllrlrrrr : high.l.l.l.l.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.l.r.r.r.r pass_llllrlrrrrl pass_llllrlrrrrr

theorem pass_llllrlrrr : high.l.l.l.l.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.l.r.r.r pass_llllrlrrrl pass_llllrlrrrr

theorem pass_llllrlrr : high.l.l.l.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.l.r.r pass_llllrlrrl pass_llllrlrrr

theorem pass_llllrlr : high.l.l.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.l.r pass_llllrlrl pass_llllrlrr

theorem pass_llllrl : high.l.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.l pass_llllrll pass_llllrlr

theorem pass_llllrrl : high.l.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrll : high.l.l.l.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrlrl : high.l.l.l.l.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x7f0c3cc79d1cc683d13ec1f0733a6b46cd1cc39d1cc6c6b34d8d43666a9ab34369ac47c6636736363435ac6cd0e9b46d0d9b1b1b26b2c6b2cd1ab46ad21d368d4cd55359a546d48f4ecc3a6d0f1c1e8e7436366cb1acd1acd86cd341b33669a68d9a69b2874d6a31ce33658d966a8d668d669356694d669a9a935548d6a6a55aaaa34d669a6a6a9b2a55aaa9554
  decide +kernel

theorem pass_llllrrrlrr : high.l.l.l.l.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1fa13fe8e70c3b31b39983d183e8c9e3335a9a943435ca7a32d550cf31f433e8c9ec3d0cd74a7332946ad5186b4d519ab54ab5555529fa18f635ccc369ad0f10f4a78ccd5434f8cc6ccd946ad469aaaa6cccd3558a94f61d3686c6b354d668d5a3591ad63668d668e69a359a691cd2ad546aa6b2aa8d555294
  decide +kernel

theorem pass_llllrrrlr : high.l.l.l.l.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.l.r pass_llllrrrlrl pass_llllrrrlrr

theorem pass_llllrrrl : high.l.l.l.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.l pass_llllrrrll pass_llllrrrlr

theorem pass_llllrrrrl : high.l.l.l.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1f1b1e30e66d358b64354eb1b351a8d9a6a5ac9aa6aa5aac8e6c5a6aa6aa96ccd26a8bb1b31a9d3526aa6ccd2d524d54d555aa4
  decide +kernel

theorem pass_llllrrrrrllll : high.l.l.l.l.r.r.r.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrlllrl : high.l.l.l.l.r.r.r.r.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x6ab552
  decide +kernel

theorem pass_llllrrrrrlllrrl : high.l.l.l.l.r.r.r.r.r.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrlllrrrll : high.l.l.l.l.r.r.r.r.r.l.l.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1aad52ad54a
  decide +kernel

theorem pass_llllrrrrrlllrrrlrl : high.l.l.l.l.r.r.r.r.r.l.l.l.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1b2cd4d966a2
  decide +kernel

theorem pass_llllrrrrrlllrrrlrrl : high.l.l.l.l.r.r.r.r.r.l.l.l.r.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x6ab54
  decide +kernel

theorem pass_llllrrrrrlllrrrlrrrl : high.l.l.l.l.r.r.r.r.r.l.l.l.r.r.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x7636c366d1b30ec6cdb06b58d9b03659ac6b68cd36583659a9b334e586d4399c726ac6cd358d61acd5a1ab5a383a6d86d358738e1acd35366359a1b34d4d63598d69a86b33354d56836a59ac6b4d4e393560da9672c6b3538e4d586d4359a6a6c6c9acd1b34d1acd46b3530d9a9ac6b1ac9b34d346cd34d4d51aad3583659a9aab4d0da966b1ab334d61b0d9669a9ac6c9aa6ac8
  decide +kernel

theorem pass_llllrrrrrlllrrrlrrrr : high.l.l.l.l.r.r.r.r.r.l.l.l.r.r.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x6cb358dc71c9b2c35a8d6b18d69acd1c6c8d9b86d46d26ad68e391cd8e71b8e4359acd0d66b3470d669b2cd61b46d21ad396686b4e59a361b2cd6356b4669b2c36a36a435a72cd0d669b2cd1c36a5a72c6b4d5a38e4d961c6d48
  decide +kernel

theorem pass_llllrrrrrlllrrrlrrr : high.l.l.l.l.r.r.r.r.r.l.l.l.r.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.l.l.l.r.r.r.l.r.r.r pass_llllrrrrrlllrrrlrrrl pass_llllrrrrrlllrrrlrrrr

theorem pass_llllrrrrrlllrrrlrr : high.l.l.l.l.r.r.r.r.r.l.l.l.r.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.l.l.l.r.r.r.l.r.r pass_llllrrrrrlllrrrlrrl pass_llllrrrrrlllrrrlrrr

theorem pass_llllrrrrrlllrrrlr : high.l.l.l.l.r.r.r.r.r.l.l.l.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.l.l.l.r.r.r.l.r pass_llllrrrrrlllrrrlrl pass_llllrrrrrlllrrrlrr

theorem pass_llllrrrrrlllrrrl : high.l.l.l.l.r.r.r.r.r.l.l.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.l.l.l.r.r.r.l pass_llllrrrrrlllrrrll pass_llllrrrrrlllrrrlr

theorem pass_llllrrrrrlllrrrr : high.l.l.l.l.r.r.r.r.r.l.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x6ad966a2ea4d4da99a6cb1ad359a36364da99a1ab51acd68c6ab659a8b42dcb24d4
  decide +kernel

theorem pass_llllrrrrrlllrrr : high.l.l.l.l.r.r.r.r.r.l.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.l.l.l.r.r.r pass_llllrrrrrlllrrrl pass_llllrrrrrlllrrrr

theorem pass_llllrrrrrlllrr : high.l.l.l.l.r.r.r.r.r.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.l.l.l.r.r pass_llllrrrrrlllrrl pass_llllrrrrrlllrrr

theorem pass_llllrrrrrlllr : high.l.l.l.l.r.r.r.r.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.l.l.l.r pass_llllrrrrrlllrl pass_llllrrrrrlllrr

theorem pass_llllrrrrrlll : high.l.l.l.l.r.r.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.l.l.l pass_llllrrrrrllll pass_llllrrrrrlllr

theorem pass_llllrrrrrllr : high.l.l.l.l.r.r.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1ad2dac9692d6952
  decide +kernel

theorem pass_llllrrrrrll : high.l.l.l.l.r.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.l.l pass_llllrrrrrlll pass_llllrrrrrllr

theorem pass_llllrrrrrlrlll : high.l.l.l.l.r.r.r.r.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1ce35b4371c356c99c8d9b36398733686b35635983a956ad63392365a5b38d3518d4d6c6b46b35873346cd358b546b4d35a364d544c
  decide +kernel

theorem pass_llllrrrrrlrllrl : high.l.l.l.l.r.r.r.r.r.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x738e4d4d9e386ad9a46d39b1a3a86b438f52a4d4e6732d91cd34d5a1ad1ad8d68d686b4b5a46cb33592d66b131a8ea8ed52a4b99a6c6ab51b2cc6a6aa6aa6aad2a4
  decide +kernel

theorem pass_llllrrrrrlrllrr : high.l.l.l.l.r.r.r.r.r.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1fc66c0fcc0fc3b1cc3e61d8d9ad01f1e0f4ec0dc72729b366d839c6d6836672078bc6355ad236696cd261f61d8db078e703e1c6d8d9ac359ac3a6c7303671ad2d91ccb9303cf81dcc6e607339b1738c371b86ab6690763b8e0d9cd3873365a078e3968ec761ad8d9836cce48d5acd463aa539d1cd87361b3635c353671a1b3366366c356c86ad4cd03b1b317636626ab546b4b56930fa1c798d9cd34366ac6b30e9b46a874ec36c6b60f1cc399b331acd61ab46b4d21d358b4cd6950
  decide +kernel

theorem pass_llllrrrrrlrllr : high.l.l.l.l.r.r.r.r.r.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.l.r.l.l.r pass_llllrrrrrlrllrl pass_llllrrrrrlrllrr

theorem pass_llllrrrrrlrll : high.l.l.l.l.r.r.r.r.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.l.r.l.l pass_llllrrrrrlrlll pass_llllrrrrrlrllr

theorem pass_llllrrrrrlrlrll : high.l.l.l.l.r.r.r.r.r.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x6e370d66b0d5ac6c359ac6c6cc39b1cd86cd36686b3668d86b4d9a363660d9696ccd350d99b26b1b334d61b50e55ad38d9394675239b1ce39a1acd359a1b34d9a361b34d668d6a3661e38dc68e9b473439669accd60d669acd1ad0d66c6c9ab46b4c1b334d635a99a6a1b334d636669ac3561ab58d8d9365a359a6a6a354d5a90
  decide +kernel

theorem pass_llllrrrrrlrlrlrl : high.l.l.l.l.r.r.r.r.r.l.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1ee1d9b81dc6e60e71ad36681e63b8dc0f8e31ccd9a7203d87636c1ec3b1b606cd9b0d69b0d69b1b30dc6b4d9a1ad361b34d8d980f61d8d6b07a39c1b38d9a6cd8366c6c36666b31b360d9ac6b346b4d81b6366c366c6cc369ad1b360d99a6b1acd3580
  decide +kernel

theorem pass_llllrrrrrlrlrlrr : high.l.l.l.l.r.r.r.r.r.l.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x7b1e7079c366b41d8f383b3706cd9b00f1cec1e3b1d81b35a366c366c6cc366b61b361b4d8d980f61dc366c1ec3ce1b366c06e366b0da6c366d1d1b239c6b4d9a1ad8d86b4d9a366b0d9c076366c366c6c36c6cd86cd8d9836669a9b334d580
  decide +kernel

theorem pass_llllrrrrrlrlrlr : high.l.l.l.l.r.r.r.r.r.l.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.l.r.l.r.l.r pass_llllrrrrrlrlrlrl pass_llllrrrrrlrlrlrr

theorem pass_llllrrrrrlrlrl : high.l.l.l.l.r.r.r.r.r.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.l.r.l.r.l pass_llllrrrrrlrlrll pass_llllrrrrrlrlrlr

theorem pass_llllrrrrrlrlrrllll : high.l.l.l.l.r.r.r.r.r.l.r.l.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1e6366c35ac6b43a6d1cc36a6c69b331ad3535836666b1b34d86b4d68366c6c6cc6b34d46cd34d839a66cb1b2cd61ad350d69acd1c6c9a9ab34d48
  decide +kernel

theorem pass_llllrrrrrlrlrrlllrl : high.l.l.l.l.r.r.r.r.r.l.r.l.r.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1d8dcc36c6b439d1cc39a69b51b31b34d46b4d6358366c726b346cd8d86b34d66c0d9b1b1b26ccd8d46cd34d660d99b331b2cd586b4d60e59ac6b3361b51b4c6b4ce3646acd358d9a0d69b346c6c9acd8e46b34d63586ab59a0d66c6b1a9acd1aa9accb530d66c6c6c9accc6cccd51aa8
  decide +kernel

theorem pass_llllrrrrrlrlrrlllrr : high.l.l.l.l.r.r.r.r.r.l.r.l.r.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1f31f1ce1b07c718d9b36341d3b0e9b40f61d36c1e3c1b3399ac6cd836c6c6b3583999b331ab360d6b1b346b3603d1ce86e1b356366c35a6c3669b06d35a366c366c35a6b46cc6cd03e38c7339a6c686cd96359a0
  decide +kernel

theorem pass_llllrrrrrlrlrrlllr : high.l.l.l.l.r.r.r.r.r.l.r.l.r.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.l.r.l.r.r.l.l.l.r pass_llllrrrrrlrlrrlllrl pass_llllrrrrrlrlrrlllrr

theorem pass_llllrrrrrlrlrrlll : high.l.l.l.l.r.r.r.r.r.l.r.l.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.l.r.l.r.r.l.l.l pass_llllrrrrrlrlrrllll pass_llllrrrrrlrlrrlllr

theorem pass_llllrrrrrlrlrrllrll : high.l.l.l.l.r.r.r.r.r.l.r.l.r.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1b8d6a3698d6c6c7239b1acd9a1ada361b4d9a368d98359a6cb350d669b2cd1b0d999ac6b5334d961ab51ab530dc78e706b34d999ac1b34d9a3686cd8d98d5a8d6a61b3359a68d99a6ac35a6b06d4cd358d599a6b06cccd6356669ac35a86b34d4d6364d58d5a60
  decide +kernel
