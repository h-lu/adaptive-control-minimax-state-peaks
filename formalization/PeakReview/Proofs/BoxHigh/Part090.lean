module

public import PeakReview.Proofs.BoxHigh.Part089

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7987 leaves, numbered 697762 through 705748 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x6b34d9a3669b0d69b360d69b361b0d9b1b31ab46ace0d66c6cd1b34d46ccd3586acd8d983659a9ace393560d9672c6ccd3586d60d666a6b46b363661b59a1aad66c30d59b1b346b361acd8d9a1acd3668d9a6c1acd358d99b0d69b341b34d8d9b0d9a6c8d9a6a6ac0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x73c3c3b31ccd586b6366873a39b03c9ad86d8d61ba39b06b36358d66c359b1b303747361cd86b363668e69b06b36358e66c359b1b340
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1ae6c73839b1e1b34d983c66ccd46ad360e9ad61b63668366c6cc6ccd1ab4d86b363586acd8d9a359b03669a9ab1ab361b34d61b34d6366c1b34d63668d9b1ac0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x74dcdc3703b8c78ce71cc736037473ce303d1ba1ce1ad8d9a359b0e6c6cd06d8d6359b0e6c734359a6b1b34d81cd8e68d9b0d9a6c6cd83666c6cd86cd3641cb66c7360d9b1ce1b363660e71c6cd351b334d6039e1e1d358d9b0e6c6c1d363668dc6c3669ac6b3606e3639b0d66c6cd0d66c6cd1b34d41ae6c73839b1b1b34d43666ad1ab3606cd358d66c35a6cd0d69b346c3669a9ab1ab383669b31ab46acd86cd3580
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.l.l.r.r.r pass_llllrrrrrrllrlrrrrrllllllrrlllrllrrrl pass_llllrrrrrrllrlrrrrrllllllrrlllrllrrrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.l.l.r.r pass_llllrrrrrrllrlrrrrrllllllrrlllrllrrl pass_llllrrrrrrllrlrrrrrllllllrrlllrllrrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.l.l.r pass_llllrrrrrrllrlrrrrrllllllrrlllrllrl pass_llllrrrrrrllrlrrrrrllllllrrlllrllrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.l.l pass_llllrrrrrrllrlrrrrrllllllrrlllrlll pass_llllrrrrrrllrlrrrrrllllllrrlllrllr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x6b4d9672c36364d66b471c8d66b471c9b52c6cd366363663669a86b35a1acd5a386cb358d9a6b0dac36b10
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1d35e370e703b8c78ce69b1b36037473733037473873c1acd358e69ac1acd358e69ac359ad073636366c359b1b34359b1b346d41cce66c7360d9b1cd1b34d439b1c6cb46acd80e6e1e1cd358e69b0734d6399b0d66b41ccd8e6c366c6cd0d9b1b31b41ad9b1cc39b1cc6ccd43666ac6b3606b35a38e4da963669a9b1b31b34d40d6cd8e61cd8d8d9a6a1b33563566c1d8d6c369ac1b34d4d58d59b0d9a6b0d9a6b1b3606ccd4d63668d9a6c3669ac6cd83659ac6cd3580
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrlrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x74ed83b31b3360dd1cda0db19a6cb1b36364d6683719a6cb1ad8d9359a1acd6835b1b31acd873636686b358d9a6c1acd63669b0dac0e6e1e1d363668e6c6c1cd8d9a366c359b1b3606cd8e6c359b1b34366c6cc6b340d66b471c9b58b1acd6359b0dac36b135a6a6c6c8356b471c9b58b1acd8d9b0dac36a4d5a6c6c86b35a0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrlrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x6b9b87376039b873d06cd639a6ac0e6e86e1d8d9399c723a6b876c366076364d71c8de1d8d9835a72cd603b8f06e38e678e46f0e9ac0733761d35b078dc0dd874da1cdc1b334d58d9a6cd00d66b1cd36586d61b589ad3966b0d8d91d353c72378763660d69cb3960d69cb3586c3599a6cb1ad3536686b35a1acd68e0366b1cd361b586d49ad3966b0d8d91b3c7237874d835a72cd60d69acd61b0d669ab1cd36686b35a1acd68e06b4d9672c0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.l.r.l.r.r pass_llllrrrrrrllrlrrrrrllllllrrlllrlrlrrl pass_llllrrrrrrllrlrrrrrllllllrrlllrlrlrrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.l.r.l.r pass_llllrrrrrrllrlrrrrrllllllrrlllrlrlrl pass_llllrrrrrrllrlrrrrrllllllrrlllrlrlrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.l.r.l pass_llllrrrrrrllrlrrrrrllllllrrlllrlrll pass_llllrrrrrrllrlrrrrrllllllrrlllrlrlr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrlrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1b8ce6c6c6cd839a6c6cd86b36366839b1cc6cd351b34d4d5837331cccd586b63668359b1b346b4d46b35361ab363661ab363668d66c0d9b1b31acd1ab361acd8d61ab36366359b06cb358d669ac0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrlrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.l.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x6eb0e9ad0f1b8359c726ac6b34d9a0d9c726ac6cd36686b35a0e6c6cd1cd361acd8d9b06b36366c36a0dc6734d8d9b0734d8d9b0d9b1b306cd8e63669a8d99a6b0359ad1c726d62c6b363668da8da4d59b1b20
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrlrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.l.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1dc63c674eb0ec6cd0dd1b80d6e8dc39e078dc370da6c6cd1cd8d80e6e7870798d6cd8e680e9ad68758d66c1bb0e9b06b4e393658d9a6a6cd06b4e393658d69a9b34359ad06b4d6366c39b1ac359ac6b360d66c6b361b581cdc3c366c6b1cd360e6c6b1b361acd8d9a0d9b1cd86cd351b34d4d580
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrlrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.l.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.l.r.r.l.l.r pass_llllrrrrrrllrlrrrrrllllllrrlllrlrrllrl pass_llllrrrrrrllrlrrrrrllllllrrlllrlrrllrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.l.r.r.l.l pass_llllrrrrrrllrlrrrrrllllllrrlllrlrrlll pass_llllrrrrrrllrlrrrrrllllllrrlllrlrrllr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrlrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1e6c6e0dc786b5a0dc66cd366c1b34d9b0da0f31ad9a7341b9a63999ab035ad19a6d2c6cd39b0da36935671c835ad19a6d2c734e6368da4d59c721acd68366c731ad351acd4e1ab363661b363668d66c1cb358d669ac1cb358d669ac36b03761d35a1e370733358d98d99b0da6b1b341b36366359b0e6c6cd0d66b1b34d81d363668e6c6c3669b1acd83669b1b361ad3660359ad1c726d62c72cd63669ac36b0dac4d69b346c6c8359ad1c726d62c6b358d9a6c36b0dac4d69b26c6c86b35a0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrlrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.l.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1cb358d669b2c36b0dac4d69cb3586c6c8ec6c9cce391d8d6c36b46b381ad3659cb06b4d9672c361ad8cd3658d9b1b26b34359ad0d66b47035a6cb3960
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrlrrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.l.r.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1cb358dc669b4b0dac36b135a72cd61b1b235b46d26cd8e391d9c39c70e66b686b6306b4e59ac1ad39672c361ad68cd369639a69b1b26ccd0d66b4359ad1c0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrlrrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.l.r.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1e38de1dc37186ec3b1ada0378763661ba3a7681cb358d99a6d2c0de61d35b4e6073771c073368da4da73471c8d6d361b36386e3c35ad0d6b4606b68da4da6c71c8ece1b38e1e335ad0d6d1835a72cd603678dd9c0e6f207379c0e7a0ed1b2738e391e6399b0d6b46b4e01cf43c3e3878cd6d06b669cc39a726c1cdccc3b1ad80f31ad6d06e69a3999b06eb0e9ad06b68cd3658d66c6c9acd00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrlrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.l.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.l.r.r.l.r.r.r pass_llllrrrrrrllrlrrrrrllllllrrlllrlrrlrrrl pass_llllrrrrrrllrlrrrrrllllllrrlllrlrrlrrrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrlrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.l.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.l.r.r.l.r.r pass_llllrrrrrrllrlrrrrrllllllrrlllrlrrlrrl pass_llllrrrrrrllrlrrrrrllllllrrlllrlrrlrrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.l.r.r.l.r pass_llllrrrrrrllrlrrrrrllllllrrlllrlrrlrl pass_llllrrrrrrllrlrrrrrllllllrrlllrlrrlrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.l.r.r.l pass_llllrrrrrrllrlrrrrrllllllrrlllrlrrll pass_llllrrrrrrllrlrrrrrllllllrrlllrlrrlr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1b9e87839e1c798d6ec3a6c39b80dcdc3c1cf0e39b1b31b36037c61d35cd8d80396f8c3a6e6c6c0e6e81ba39e71c0e78399b3639b06cd8e6c3669b30738e36668d5a6c1d98e66b0d6c6cd00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrlrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.l.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x79e878371c7635b683734e1cccd837661d35b00e5bcc3a6b60f1b81ba39b439e0e66b1b31b34d874d6366c03a6bc6e1b81dc63c673636366c03e31ccdb41ae69cc39a6c6d0737330ec6b606b68cd369639a71b1b26ccd06da334da58d99b1b26ccd0d66b41b3356359c3669ac369ac6cd83966b1b34d60e59ac6cd3586d606e8dc39e0d6c6b1acd87363668369ac6cd8736361acd6359b039b1cc6cd86ccd8d9b06b363668d69a80
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrlrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.l.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x78df1839c35cdf1839e07374370ee3c1e38d6b41ccd9a7360d9a7361b41d35cd3983b31ccd601b8ce9ae6c6c1d98e66ac1ba39d039b998798d6c1e8dd073638d668d59c359b1ac35b1b346b3601e4d6e8e6d0e780dcf0f073c38e6c6cd1b3600
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.l.r.r.r.r.l pass_llllrrrrrrllrlrrrrrllllllrrlllrlrrrrll pass_llllrrrrrrllrlrrrrrllllllrrlllrlrrrrlr
