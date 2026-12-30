module

public import PeakReview.Proofs.BoxHigh.Part092

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7572 leaves, numbered 721086 through 728657 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrllrlrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.l.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x73c370d9ac7339a0d9b1b39a1b5a0dc763646ec39b06b34d966b06b34d59ac360e66e3a6a3c6e06e39a39b0d669acd607370f0e69ac6cd839a6b1b361ad36680dad19a72c6b34d66b0d8d935a6cd1c720dad19a6cb1acd366c368da4d69b31c721ad68359a6cd1cd3586d6686b3668e1ab6638e91b3639a3669a8d9a6a6b0d59b1b306ad99a6a1cb34d6669ac3a0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrllrlrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.l.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.l.r.r.l.r.r pass_llllrrrrrrllrlrrrrrllllllrrllrllrlrrlrrl pass_llllrrrrrrllrlrrrrrllllllrrllrllrlrrlrrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrllrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.l.r.r.l.r pass_llllrrrrrrllrlrrrrrllllllrrllrllrlrrlrl pass_llllrrrrrrllrlrrrrrllllllrrllrllrlrrlrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrllrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.l.r.r.l pass_llllrrrrrrllrlrrrrrllllllrrllrllrlrrll pass_llllrrrrrrllrlrrrrrllllllrrllrllrlrrlr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrllrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x72cd636c669b4b0da8da935a72cd61b1b239c6d1b49ad39a38e46b69cd0da6c70e6c6e1ad686b5a306b4e59ac1ad3966b0d86b5a334da58d9a7346d1b49ace34356b4356b47035a6cb3960
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrllrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1cb34db169b2c368da4d5cb351c7239a7386c6c9ad3668e391b8e35a6cd0d69b3470d9b1cd86d686d68c1ad3966a1ad3966b0e1b5a334d96359a6cd86c6c9ab4e390d6b4356b460
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrllrlrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.l.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x6e3c3a79a6e0771e0dc786b4d9a06f8e0f31cb9b1cd80376781f1c399ad39a06f30e9ae6c6e01b3c3636935a6cd1c72399ad39a1ad39a3873639c36b435ad180de61d35cd8e701e379078e366c6ce68366c7361b5a0dc731ce1acd366c1acd366c360dcd8dc1ce3c3669b341e3366c730d9a726ac073366c7360e6c7361ad6839b1e1b34d9b06cd366c3683ce386e33669b341ad9a68e69a6ac0dad19a6d2c6cd3668da36935671c80
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrllrlrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.l.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x737c7039e83b361b38e1e38dac36d18798e66da0d6d39b0734e70d80f38738e1ccdb436d187635b60dcd3706cdc36072cd636d19a6cb03cc6ce69cd81ae6c7360e6c6e1ad36681bb8f03b8f078e366c6ce6806b4e6c36364d66cd1c7239b1b86b4d9a1ad3668e1b363673436b436b460734e6c36364d69b3471c8dc786b4d9a1ad3668e1b3639cc36b436b460d69cb3580
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrllrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.l.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.l.r.r.r.r.r pass_llllrrrrrrllrlrrrrrllllllrrllrllrlrrrrrl pass_llllrrrrrrllrlrrrrrllllllrrllrllrlrrrrrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrllrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.l.r.r.r.r pass_llllrrrrrrllrlrrrrrllllllrrllrllrlrrrrl pass_llllrrrrrrllrlrrrrrllllllrrllrllrlrrrrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrllrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.l.r.r.r pass_llllrrrrrrllrlrrrrrllllllrrllrllrlrrrl pass_llllrrrrrrllrlrrrrrllllllrrllrllrlrrrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.l.r.r pass_llllrrrrrrllrlrrrrrllllllrrllrllrlrrl pass_llllrrrrrrllrlrrrrrllllllrrllrllrlrrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.l.r pass_llllrrrrrrllrlrrrrrllllllrrllrllrlrl pass_llllrrrrrrllrlrrrrrllllllrrllrllrlrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.l pass_llllrrrrrrllrlrrrrrllllllrrllrllrll pass_llllrrrrrrllrlrrrrrllllllrrllrllrlr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrllrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x74d6ac3b1b3437474d83566c6cc6b361b3363668359b1b31acd86b3636686b34d63669b0359b1ad1cd3586b2d9a1b336366c356a0e6e1e1b34d6366c1cd36366c366c6cc1b3639a3669a8d99a9ac0d69a6cd361d46d989cb46cd8d9a365a3569b0d666c0d9a6b1acd86ad9a1ad3668e1b2d4e3591b34d98d58d59b0d9a6b06ab6669ac0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrllrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1b8f0d9ac6cd8366c6cd86d60d9cd1cd86b4d9b06b4d9a360d73639c1cd8dc35a6cc1b8cd99a8d969b036b166cb1ad36636364d666836b166cb1ad3536364d99a1ad68366c6cc6ac6ace1b34d46b36358d66c1cb34d66b072cd359ac3683cc6b586d8d9a1ba39b06acd8d98d668d66c6cd06b34d63668d66c6b0d669acd81acd8d9a39a6c359b1b34359b1b346b4d40dad19a6cb1acd359b0d8da4d69a9c720
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrllrrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x6e3a639b839669b358359a9cd3586d0e9a9b34736361ad359a1ad359a383719cd36366c1cd36366c35a6cd06cd8e70d9a6c8d9a6a6b0369672c6b4d9a38e4d6668369672c6b4d9a38e4d66721b5a0d66c6cd1ad46b531ab38d91ab4d8d9a359b06ab566b06b34d59ac38373638738e3561ccd6366874d6c3a6b06cb4d8d98d668d99b1b341ab36366359a359b1b34359a6b3606ccd8d9a3669ac3669b1b360d9a6c6cd86b4d40
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrllrrllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.r.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x6e6e86e0e7878766399ab0d6c6cd0e7473603c673b0e9ac3c6e06e8e6c39b0d66c6cd1b34d80
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrllrrllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.r.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x6e33c9ae6e1cf01b9e1e0e71c74d4d9a371b01be30e9b9b1b00e9e786e07c6399cce68e6c06e8e79c701cdc378366b1cd358366b1cd361b50e69cd1b361ad359b06b4d9b0d8396cd8e6c1b3639b0d69b341ce38d9a6a3669a9ac037473ce3073c1adc6c7360dc6c7386b36366839c786cd351b34d4d583b8c733561ad636681ae6c73839b1e1b363660f19b34d46ccd3583c9ad586d8d9a0d66c6cd1ab51ab4e1acd8d46acd8d9a359b00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrllrrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.r.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.r.l.l.r.r.r pass_llllrrrrrrllrlrrrrrllllllrrllrllrrllrrrl pass_llllrrrrrrllrlrrrrrllllllrrllrllrrllrrrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrllrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.r.l.l.r.r pass_llllrrrrrrllrlrrrrrllllllrrllrllrrllrrl pass_llllrrrrrrllrlrrrrrllllllrrllrllrrllrrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrllrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.r.l.l.r pass_llllrrrrrrllrlrrrrrllllllrrllrllrrllrl pass_llllrrrrrrllrlrrrrrllllllrrllrllrrllrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.r.l.l pass_llllrrrrrrllrlrrrrrllllllrrllrllrrlll pass_llllrrrrrrllrlrrrrrllllllrrllrllrrllr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrllrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x72ad9a78d8751d6689d4b433aa4ea94e71c6d34d9b073636371cd0d6b306cb9a38d6a61af1b1b839b1e1b34d9a0f19ab51b2d381d4b34d65b3471b531b341acd3669b0e3a9396366c6cd1b2d1ab4d86b3360f2b06cd363666c6b0ea356b4d10f2a35ab659ac2e93a944
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrllrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1aada9672c33a4ea94d69b361b1b26b35a38e473639b0d66b4359ad1c3672c734d86d61b5886b396686b4e59a386d62ce58d69acd86c6c9acd4e390eb0d6b443ca8
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrllrrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1d2ad5b345c9d4a6cd8d9e390d6b435ad18e59a6acd961d1b487546d6689b56b345c9d28b90
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrllrrlrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.r.l.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x7c70e66f0f1b23d1bb00d6e39a39b81e37839e0d5d26a7636636680e9b9ba1e07c6399ce39a3c6c0366e46ec3a6b81bc5a6a1cab59a6cb0c72ae726b433aa473760e70d6c6c9b33474d6366c0ec6c9acd1d3639a1ad359ac0e9b1cd1b8d86b34d66c1b34d8d66c3a80de1d387376072cd4e69b2c1ace58f1c9b2c36a1da364d99c8e9ac7360d6b350d69acd61c1cf0e3b1b26b34738e683a6a7346e39a1ad359b0371cd1cd86cd36366c1b336366c359a81d4b34d69acd871b26ad62e40
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrllrrlrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.r.l.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1cddc780e6f3035cd8e70736370d69b341bc3c366a6cf1c839a6c6cf1c875a0771e0f1c6cd8d9cd0399bc3b1ac3d1bb01b8e9c39bb03966a734d9600ee3c1b8f0d69b36078e366c6ce68366c7361ab5a0798e66cd8e6c0d7370e6e81cde0de0d9ac73935601ad366c38d9356b4672366c7361ad686ad68e1acd639a6ac36a36a40
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrllrrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.r.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.r.l.r.r.r.r.l pass_llllrrrrrrllrlrrrrrllllllrrllrllrrlrrrrll pass_llllrrrrrrllrlrrrrrllllllrrllrllrrlrrrrlr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrllrrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.r.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1baf03b8738e8379874d734e700ec59a733734357361c35cd871d4839c747689e68b46b9a7360e6c7386d439b1b86b66a1ad366c381e9668399d1e689b98b479b1b8371e1ab99a0dc786ad9b06cd37878d0e81ea59a1aad9a6cf1c87475a279668b430
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrllrrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.r.l.r.r.r.r pass_llllrrrrrrllrlrrrrrllllllrrllrllrrlrrrrl pass_llllrrrrrrllrlrrrrrllllllrrllrllrrlrrrrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrllrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.r.l.r.r.r pass_llllrrrrrrllrlrrrrrllllllrrllrllrrlrrrl pass_llllrrrrrrllrlrrrrrllllllrrllrllrrlrrrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrllrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.r.l.r.r pass_llllrrrrrrllrlrrrrrllllllrrllrllrrlrrl pass_llllrrrrrrllrlrrrrrllllllrrllrllrrlrrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.r.l.r pass_llllrrrrrrllrlrrrrrllllllrrllrllrrlrl pass_llllrrrrrrllrlrrrrrllllllrrllrllrrlrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrllrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.r.l.l.r.r.l pass_llllrrrrrrllrlrrrrrllllllrrllrllrrll pass_llllrrrrrrllrlrrrrrllllllrrllrllrrlr
