module

public import PeakReview.Proofs.BoxHigh.Part000

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7867 leaves, numbered 7761 through 15627 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrlrlrrllrlr : high.l.l.l.l.r.r.r.r.r.l.r.l.r.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1f61d8db07b0f386cd9b00f87e06d8d98d99a39b1b386cd8e40f1e3b07c3a7606cd9b0d9b0e6c6d1b30d9b4e6c1ce361b335636701e38dc68ec6e1ad8d83966c6cccd603f383b31b369a0f61d3681f60f8366cd86cd873368d986b66366c359b01e3c335ac6cd1acd8734d83a6d1cc731acd363640
  decide +kernel

theorem pass_llllrrrrrlrlrrllrl : high.l.l.l.l.r.r.r.r.r.l.r.l.r.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.l.r.l.r.r.l.l.r.l pass_llllrrrrrlrlrrllrll pass_llllrrrrrlrlrrllrlr

theorem pass_llllrrrrrlrlrrllrrlll : high.l.l.l.l.r.r.r.r.r.l.r.l.r.r.l.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1d8d78e30d6c6cd0e74730e9b1b1c9b334d46b34d3561ab4d61acd8d83666ccc6cb3561ad3586cd361ab34d4d63590
  decide +kernel

theorem pass_llllrrrrrlrlrrllrrllrl : high.l.l.l.l.r.r.r.r.r.l.r.l.r.r.l.l.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1fb07c0f8f0db1c8ec6d86d3580e674d6c3a6c3c7078e70d8d99a6b1acc0ec79c7186d8d6a0f361b361ccd6a36987718e66b435a6b41b4b358d5a9c69ab06cb358d6669ac35a86b334d6359a359a8d5a9c1d3636393669a6a3669a6a6ac3569ac0
  decide +kernel

theorem pass_llllrrrrrlrlrrllrrllrr : high.l.l.l.l.r.r.r.r.r.l.r.l.r.r.l.l.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x7f860fa0fe1f03e3c639d8763700f3b0e9b439c7381b9c36371a6ac6cd3580f31e747386c1d98d9b2c07b83cc771b80f61d3b0366f06cd3669ac1b4e6c36a1ccd8e69b0d5ad0d5ac61e3c3369a6b1b30e66c726b350d66a9ab407b0e9b60f1e0d99b36363647363634d669a1acd4d686b4d635835ce31b3561ad35874d8d86b336364d668d99a079d1cd86c3c7866b4d6358d98366cb1cb3540
  decide +kernel

theorem pass_llllrrrrrlrlrrllrrllr : high.l.l.l.l.r.r.r.r.r.l.r.l.r.r.l.l.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.l.r.l.r.r.l.l.r.r.l.l.r pass_llllrrrrrlrlrrllrrllrl pass_llllrrrrrlrlrrllrrllrr

theorem pass_llllrrrrrlrlrrllrrll : high.l.l.l.l.r.r.r.r.r.l.r.l.r.r.l.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.l.r.l.r.r.l.l.r.r.l.l pass_llllrrrrrlrlrrllrrlll pass_llllrrrrrlrlrrllrrllr

theorem pass_llllrrrrrlrlrrllrrlrll : high.l.l.l.l.r.r.r.r.r.l.r.l.r.r.l.l.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1b8de30d9a72cd8369b346c366c6ccd61ab5a1ad4e0f1d8d873a3986ccce58d69a6b06cd8d9a6c356b06cd36364d9a6a35a69b03699a72c6b35a38e4d960
  decide +kernel

theorem pass_llllrrrrrlrlrrllrrlrlrl : high.l.l.l.l.r.r.r.r.r.l.r.l.r.r.l.l.r.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x7370d9c39c6c6c8d9b36c1b8d86cdb0d5ad0d6c703966b1b4cd3960d669b2cd61b50dac71a6ccc6b4d9a368d935671c86b4d6686b35a360e6736399cc1b370d66b41ce3359a6c8d69a6c1ae66366cb0d69ac1ad359a36393699a3659ac6cc6cd06b638d3658d669a9b30d66ad06b34d6366359a35669b2359a6a6c0
  decide +kernel

theorem pass_llllrrrrrlrlrrllrrlrlrr : high.l.l.l.l.r.r.r.r.r.l.r.l.r.r.l.l.r.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1fb07dc039c738dc723b1b61b368d980fb07d079c366d0e71b4d686d8d83b386cd9cc1b3666359b01cf0ec730e761b635a0d999cb1b4d8e4d99a03f983e07c38ee1cda1ada68d9b074dac39b01cce9ad1b361cd839d1cc6c6b4d6358d980
  decide +kernel

theorem pass_llllrrrrrlrlrrllrrlrlr : high.l.l.l.l.r.r.r.r.r.l.r.l.r.r.l.l.r.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.l.r.l.r.r.l.l.r.r.l.r.l.r pass_llllrrrrrlrlrrllrrlrlrl pass_llllrrrrrlrlrrllrrlrlrr

theorem pass_llllrrrrrlrlrrllrrlrl : high.l.l.l.l.r.r.r.r.r.l.r.l.r.r.l.l.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.l.r.l.r.r.l.l.r.r.l.r.l pass_llllrrrrrlrlrrllrrlrll pass_llllrrrrrlrlrrllrrlrlr

theorem pass_llllrrrrrlrlrrllrrlrrl : high.l.l.l.l.r.r.r.r.r.l.r.l.r.r.l.l.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x770ecdc0dc6d8e730736359ad03cf81db1e3c681ce39c6d8e47636c36d1b30371b986b34e59ac039b1ccd86ad61ad631ad3668d8d91d8d399a3b8731b36390d69cb3435a6b346c39669b4cce586d46d4c0
  decide +kernel

theorem pass_llllrrrrrlrlrrllrrlrrrl : high.l.l.l.l.r.r.r.r.r.l.r.l.r.r.l.l.r.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x7c76361cec3b86cd80de1b9e06cd6371a6cb0378ec1f0ec73701cd8e4d99a366d86cc6cda3639078cd63b1cc6ce3435a6b340f63b83cdc1b8d6d03ce1d9b81dcc7c3b1b039bc1b34d9ac01e3c760f61dc3ce0366d1b26d8cd1b8d9b436c70d9cd1b1b207b0f386cd9b603e70798d9cd8e6039b1b4d9a1b368d8736399ac35ac36a61b9e0f1ce0d99cb1ad8e4d66839b1e33586ad60e9a6cd1cd361ad359a1ad36636039ce1b386e368d986cdc6d8371b50d99acd46b4e06cb358d6b19a6cb00
  decide +kernel

theorem pass_llllrrrrrlrlrrllrrlrrrr : high.l.l.l.l.r.r.r.r.r.l.r.l.r.r.l.l.r.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x7e7c03fd83ec00
  decide +kernel

theorem pass_llllrrrrrlrlrrllrrlrrr : high.l.l.l.l.r.r.r.r.r.l.r.l.r.r.l.l.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.l.r.l.r.r.l.l.r.r.l.r.r.r pass_llllrrrrrlrlrrllrrlrrrl pass_llllrrrrrlrlrrllrrlrrrr

theorem pass_llllrrrrrlrlrrllrrlrr : high.l.l.l.l.r.r.r.r.r.l.r.l.r.r.l.l.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.l.r.l.r.r.l.l.r.r.l.r.r pass_llllrrrrrlrlrrllrrlrrl pass_llllrrrrrlrlrrllrrlrrr

theorem pass_llllrrrrrlrlrrllrrlr : high.l.l.l.l.r.r.r.r.r.l.r.l.r.r.l.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.l.r.l.r.r.l.l.r.r.l.r pass_llllrrrrrlrlrrllrrlrl pass_llllrrrrrlrlrrllrrlrr

theorem pass_llllrrrrrlrlrrllrrl : high.l.l.l.l.r.r.r.r.r.l.r.l.r.r.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.l.r.l.r.r.l.l.r.r.l pass_llllrrrrrlrlrrllrrll pass_llllrrrrrlrlrrllrrlr

theorem pass_llllrrrrrlrlrrllrrr : high.l.l.l.l.r.r.r.r.r.l.r.l.r.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x7f9c1dc6e70371b4e6c07b360ecc6ce66c6803fb0e9b43c700
  decide +kernel

theorem pass_llllrrrrrlrlrrllrr : high.l.l.l.l.r.r.r.r.r.l.r.l.r.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.l.r.l.r.r.l.l.r.r pass_llllrrrrrlrlrrllrrl pass_llllrrrrrlrlrrllrrr

theorem pass_llllrrrrrlrlrrllr : high.l.l.l.l.r.r.r.r.r.l.r.l.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.l.r.l.r.r.l.l.r pass_llllrrrrrlrlrrllrl pass_llllrrrrrlrlrrllrr

theorem pass_llllrrrrrlrlrrll : high.l.l.l.l.r.r.r.r.r.l.r.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.l.r.l.r.r.l.l pass_llllrrrrrlrlrrlll pass_llllrrrrrlrlrrllr

theorem pass_llllrrrrrlrlrrlrll : high.l.l.l.l.r.r.r.r.r.l.r.l.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x7363c67330d5acd0d5b3463573335168ec6c6cd8d1dc39b0d9b1b3072cd636669b2c1b36359b0d5ac1b38d3666366c726b4d0d5ac8d5ad1836d4b48
  decide +kernel

theorem pass_llllrrrrrlrlrrlrlrl : high.l.l.l.l.r.r.r.r.r.l.r.l.r.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x72cce6e1d46d89d4b433ca9394dcc78ec721b34d66c1ad3668da1cb358d9c69b330eb435ad11e3c39b86ce0ec6d86cd9b0e66c0d999cb1ada3639369c68359ac6ccce586b35a0e71b1b31ad36391b3563670d69b06b358d999ac1b34d66b0da0752ad69b3471b275286ccd394d6b1b1c9b3343a86ad96728b4b6669b346cd86ad91ab526b433ca90
  decide +kernel

theorem pass_llllrrrrrlrlrrlrlrrll : high.l.l.l.l.r.r.r.r.r.l.r.l.r.r.l.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1f8de03e39d0dc1cce9a6cd1ccd80f987635ac0f1d8e6c1ec3b1b606ce3936668e66d1b386cd8d981b3963c69acd0d5acd81b358d9c359a369b1cc3956b348d66a6ccd1c1e39c38d6c6b46cd873360e6c6c731acd8d983669a6cb46cccd580d9b639b0738db06d8d8d69b34366b1b06b9b1a399ad34366b1b3606b35a38d93a94d9a6a6cd46d386b3340
  decide +kernel

theorem pass_llllrrrrrlrlrrlrlrrlr : high.l.l.l.l.r.r.r.r.r.l.r.l.r.r.l.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1ee1e781dd8d1f0db86ce039b86cd8d9ac079f03b98dd8e03e3b0dcc6cd839d874d81b9c370dc69b331b4d366803c7636e07b0f31b39b806cd9b4371b0da6d1b61b3839c734d9b06cda368736399b0d69ad0d6b1b00
  decide +kernel

theorem pass_llllrrrrrlrlrrlrlrrl : high.l.l.l.l.r.r.r.r.r.l.r.l.r.r.l.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.l.r.l.r.r.l.r.l.r.r.l pass_llllrrrrrlrlrrlrlrrll pass_llllrrrrrlrlrrlrlrrlr

theorem pass_llllrrrrrlrlrrlrlrrr : high.l.l.l.l.r.r.r.r.r.l.r.l.r.r.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1f878e4763b83cdcc1b8d6d00dcf06ec7606cd3539b1b31b638e40f1e361ee0f3c73701cf835cce58072cd39bc61b59a1ad9a31ae5a6a2e41b39394d9b686e386cdb0ea3643d2a0
  decide +kernel

theorem pass_llllrrrrrlrlrrlrlrr : high.l.l.l.l.r.r.r.r.r.l.r.l.r.r.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.l.r.l.r.r.l.r.l.r.r pass_llllrrrrrlrlrrlrlrrl pass_llllrrrrrlrlrrlrlrrr

theorem pass_llllrrrrrlrlrrlrlr : high.l.l.l.l.r.r.r.r.r.l.r.l.r.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.l.r.l.r.r.l.r.l.r pass_llllrrrrrlrlrrlrlrl pass_llllrrrrrlrlrrlrlrr

theorem pass_llllrrrrrlrlrrlrl : high.l.l.l.l.r.r.r.r.r.l.r.l.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.l.r.l.r.r.l.r.l pass_llllrrrrrlrlrrlrll pass_llllrrrrrlrlrrlrlr

theorem pass_llllrrrrrlrlrrlrrl : high.l.l.l.l.r.r.r.r.r.l.r.l.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1f1bc0dc736366c0e71b3639a72c1b639b0d66cd03b9c3c78ec0738e66b1e34e6606f0dcec0ec726ccd1b6366366c720e6c733986cd359a0366c6ccd61ab586b358e1ab668b91ce34e58d9b1b31b33435a6b343669b346c359a72cd871b4c0
  decide +kernel

theorem pass_llllrrrrrlrlrrlrrrll : high.l.l.l.l.r.r.r.r.r.l.r.l.r.r.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x7d83ee03ce1b3686e36734366c6c1dc6e60e71b4d9a0e6f06cd8e672c1b4e6c36a03c761b70d9b0763ce0d9cdc1b8da06ce393658d9b46c6c9b53340ee1b39b06e36c7360e6e1ad681e7c0dc6d8e6c0e7c1cce71a3b1b86cda36606e6378c3669acd806d39b0da3698d66b471b2399ac7634d99a1ad36686b35a361acd3659ac36a36981b8d8d98db1b1c8e71ab5a1ad8d86d3668d8d98359a6cb3580
  decide +kernel

theorem pass_llllrrrrrlrlrrlrrrlr : high.l.l.l.l.r.r.r.r.r.l.r.l.r.r.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x73e0f1c6ce47639b0d9b46cc0f1e31f0ec6c1acd365a6b039e1b8e47636e0d9cd86e3606b2db1c7274b06ccd4d9c726ccd0ea0
  decide +kernel

theorem pass_llllrrrrrlrlrrlrrrl : high.l.l.l.l.r.r.r.r.r.l.r.l.r.r.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.l.r.l.r.r.l.r.r.r.l pass_llllrrrrrlrlrrlrrrll pass_llllrrrrrlrlrrlrrrlr

theorem pass_llllrrrrrlrlrrlrrrr : high.l.l.l.l.r.r.r.r.r.l.r.l.r.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1f73878ec7600ff0ec7360f61e70d9b36800
  decide +kernel

theorem pass_llllrrrrrlrlrrlrrr : high.l.l.l.l.r.r.r.r.r.l.r.l.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.l.r.l.r.r.l.r.r.r pass_llllrrrrrlrlrrlrrrl pass_llllrrrrrlrlrrlrrrr

theorem pass_llllrrrrrlrlrrlrr : high.l.l.l.l.r.r.r.r.r.l.r.l.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.l.r.l.r.r.l.r.r pass_llllrrrrrlrlrrlrrl pass_llllrrrrrlrlrrlrrr

theorem pass_llllrrrrrlrlrrlr : high.l.l.l.l.r.r.r.r.r.l.r.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.l.r.l.r.r.l.r pass_llllrrrrrlrlrrlrl pass_llllrrrrrlrlrrlrr

theorem pass_llllrrrrrlrlrrl : high.l.l.l.l.r.r.r.r.r.l.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.l.r.l.r.r.l pass_llllrrrrrlrlrrll pass_llllrrrrrlrlrrlr

theorem pass_llllrrrrrlrlrrr : high.l.l.l.l.r.r.r.r.r.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1fd83ee00fdcf06ec77003fc3b1e60f1ce801f386cdc6d81ce39ac78e366c730371b61ab6681e7e0366d8e7303e1c763c366c6ce0ec6d86d3681b98dcc359ac6ccd6003fce07d807ecc1f40fe1c36738e9a3c6c0d9ce36361b8ce66c6a0ec6e61b635a00
  decide +kernel

theorem pass_llllrrrrrlrlrr : high.l.l.l.l.r.r.r.r.r.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.l.r.l.r.r pass_llllrrrrrlrlrrl pass_llllrrrrrlrlrrr

theorem pass_llllrrrrrlrlr : high.l.l.l.l.r.r.r.r.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.l.r.l.r pass_llllrrrrrlrlrl pass_llllrrrrrlrlrr

theorem pass_llllrrrrrlrl : high.l.l.l.l.r.r.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.l.r.l pass_llllrrrrrlrll pass_llllrrrrrlrlr

theorem pass_llllrrrrrlrrl : high.l.l.l.l.r.r.r.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x736c371c35cd4668f87da073968ee1b8da1cd36a8d6906e68f1dc1b368da4356d8b4876364d3a6b1356a356a90d56ada54b2369696cb671c9a8ce498
  decide +kernel
