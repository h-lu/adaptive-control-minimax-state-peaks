module

public import PeakReview.Proofs.BoxHigh.Part086

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7921 leaves, numbered 674130 through 682050 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrrlrrlrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x7a6f61cd873c07c6c78371c6d2e6907378e6f00de39b078dc365cd203dec1f01f86399cd63668f1cd01fc3ec03f0f81f0fc0e6e1b3478d9b4399a01e8e783e83671b4c6cd1d63670d9b036b91b38da86cce61e635b2e4371b307334d63699cc6b40e6c6b1b8d86cb546b4b66930f1be073ac39cc3c736873366073730db1cc3c73c7360737237346c0d9c6d31ad1cd8d8d6c98d681b8d8f1cc6a355aa36696b34980
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1fc87c0f98fb8f47d803b9a37c06f83ec0d69e35e18d99c80ff8c1f01f870f19d35cb9836c6b30de61d36c003f8d8f03b3c1ccd5b20fc61d3734dc01fc30f31ae66c78d80f1ee380de1e1acd39b1ac1cd358e6c73436b341b339b0da8d5b2706b71cd1cdc0f473873c1b34d639cc6b40e71e1b2d91b4d366c36a00e7d1cf3743c07d8077a1be03e1f81f18f19ce39a3c6e035cd3707363c365b20f1cdc7360739ce0f1cd86ccd9a000
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.r.r.l pass_llllrrrrrrllrlrrlrrlrrrll pass_llllrrrrrrllrlrrlrrlrrrlr

theorem pass_llllrrrrrrllrlrrlrrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x7e1f9f003f0f1c8efc07678f0f1e301d9e37836c6ce0367b83b1b37301af1c749d2c00f8e70e761b630f3e07339b47370e6c06b99cd83c71e3686ad6601f83b86e3b03dcd878e6d80771e3c0f87c1cd3639b1ac03c5c9d29b9a3d87360d5b33935a0d9a9cd8d98e6687543669b34d8751ad6480
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.r.r pass_llllrrrrrrllrlrrlrrlrrrl pass_llllrrrrrrllrlrrlrrlrrrr

theorem pass_llllrrrrrrllrlrrlrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.r pass_llllrrrrrrllrlrrlrrlrrl pass_llllrrrrrrllrlrrlrrlrrr

theorem pass_llllrrrrrrllrlrrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r pass_llllrrrrrrllrlrrlrrlrl pass_llllrrrrrrllrlrrlrrlrr

theorem pass_llllrrrrrrllrlrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l pass_llllrrrrrrllrlrrlrrll pass_llllrrrrrrllrlrrlrrlr

theorem pass_llllrrrrrrllrlrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x6e3c77076c36c740de2cd0d9b8e8db13b16863569cdb343a8db35135ac9685e548
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r pass_llllrrrrrrllrlrrlrrl pass_llllrrrrrrllrlrrlrrr

theorem pass_llllrrrrrrllrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r pass_llllrrrrrrllrlrrlrl pass_llllrrrrrrllrlrrlrr

theorem pass_llllrrrrrrllrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l pass_llllrrrrrrllrlrrll pass_llllrrrrrrllrlrrlr

theorem pass_llllrrrrrrllrlrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1ab55b52cd45a4
  decide +kernel

theorem pass_llllrrrrrrllrlrrrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x6b34d9672c3a36a4ec96371c726d2c6cdb0da8da6359b346c721ad359a1ad359a3872cd636b19a6cb0ea36a43ca8
  decide +kernel

theorem pass_llllrrrrrrllrlrrrlrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x7964b4b5ad19c9b4b1cb34da9672c368da4d69acd1c721d46ad689ab6b169ca2d0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrlrllrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.l.r.l.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1cce58ec69b38e4359b34359ad1c3966c6d3336586d61b58c39ce1b38738dac36986cdc6d839c6d60dcc6ec686b4e59b06d3668d81cb358d6b471a6cb072cd63699a6cb0dac1ad3668d8d935ad1c7239672c6ce39359a1ab5a1ad68e1acd359b0da8da60d69cb35835a72cd1b03966a6d6334d960
  decide +kernel

theorem pass_llllrrrrrrllrlrrrlrllrrllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.l.r.l.l.r.r.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1acd3659cb0da36935a6b346c6c8d66cd1c726d63346b358d9a6c35ad0dad18d9a6c9b46c86b4e59a1ad359a361b2ce58d9c69b3435ad0d6b47035a6cb3960d69b2cd61b0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrlrllrrllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.l.r.l.l.r.r.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1ce68f1e1b368d90d69cb360d69acd1b0d9672c7368e3936b19a1ab5a1ad68e0ee1cda1b8da73439b1b079e0dc6d39b0399b3639e341b639cd0d6b406d8cd3658d69b3586c6c9ab5a38e41b2ce58e6c6c6c9ad68e390d5ad0736399cc35ad0dad1c35a6cb3961b46c8f1d8d47a3781acd35672c1b34d9cb0da1ae3936663b1ac6cd0d69acd0d69b346c0e59a6d4ccd960d669b4b3961b503659cb1acd68e3936a583659cb1ab5a38e4da586d60
  decide +kernel

theorem pass_llllrrrrrrllrlrrrlrllrrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.l.r.l.l.r.r.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.l.r.l.l.r.r.l.l.r.l.l pass_llllrrrrrrllrlrrrlrllrrllrlll pass_llllrrrrrrllrlrrrlrllrrllrllr

theorem pass_llllrrrrrrllrlrrrlrllrrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.l.r.l.l.r.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1b8e393696366d86d46d31ad359a36364356b3435a6cd1c39669ad68e3936961c7588
  decide +kernel

theorem pass_llllrrrrrrllrlrrrlrllrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.l.r.l.l.r.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.l.r.l.l.r.r.l.l.r.l pass_llllrrrrrrllrlrrrlrllrrllrll pass_llllrrrrrrllrlrrrlrllrrllrlr

theorem pass_llllrrrrrrllrlrrrlrllrrllrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.l.r.l.l.r.r.l.l.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1ad3966b0da364d66b471c8dac71a6cb1ad3668da364d59b1c86b4d6686b35a3872cd6359a6b0dad0dac60
  decide +kernel

theorem pass_llllrrrrrrllrlrrrlrllrrllrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.l.r.l.l.r.r.l.l.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1cfb03c6738d1dc39c371b46d303731e3b1c86b4e59b03b1b61b366d0dc70798d9cda0d9cd8e61b33681b33396369cd1b1b26b538e41b2ce58dc71c9b334359ad03ec1f41e6e0dc6d0e71ad366c1b4e68d83b8e1b369cc1b36668d66b01e3b0d7386ce0ec6e61b6366c0d999b2c6cd36364d99a07635b30dac6cd83a6d874d60e69a6ad1ace1b363586cd8d68d9b0366c6cc6cd346cd36366c1cb363666b00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrlrllrrllrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.l.r.l.l.r.r.l.l.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.l.r.l.l.r.r.l.l.r.r.l.l.l pass_llllrrrrrrllrlrrrlrllrrllrrllll pass_llllrrrrrrllrlrrrlrllrrllrrlllr

theorem pass_llllrrrrrrllrlrrrlrllrrllrrllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.l.r.l.l.r.r.l.l.r.r.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1adc7347360f1b1cd86ccd8d9b039b1e1b363661b34d4d9683b8c78cd99a1ad6366c0d9a6c6cd86b4d9a1ad366361b335356359c1b34d4d58d59b0d9a6b0359b1b346b4d46b35361ab363661ab358d9a35a6c1b2ce58d99a6cc0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrlrllrrllrrllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.l.r.l.l.r.r.l.l.r.r.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1ef83e80fd0e1f0cec6b1b34738e603e474dcd8dc03d874d6c1bd06ccd3658ec6c9b3341ace58ec726b34359ad076366359a39b1cd0e59ac6cd358359a6b361b581e33a6b1cd86e3983a6c73478d86b358d66c0f1b1ce1acd8d9a1b363668d69a80e7c1b3963c69b341b639b0d6b41cce68f1b0d9a6b360d69b361b41ae71cc7360e6c7386b34d9b039c71b363661b34d4d581ad68e3936998d66c6cd86d61b531acd363640
  decide +kernel

theorem pass_llllrrrrrrllrlrrrlrllrrllrrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.l.r.l.l.r.r.l.l.r.r.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.l.r.l.l.r.r.l.l.r.r.l.l.r.l.l pass_llllrrrrrrllrlrrrlrllrrllrrllrlll pass_llllrrrrrrllrlrrrlrllrrllrrllrllr

theorem pass_llllrrrrrrllrlrrrlrllrrllrrllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.l.r.l.l.r.r.l.l.r.r.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x6f0dcec0d9ac738d36660db1cce586d6836c6c9b38e4763670d9a6c1b34d966b06b4d66b0da0dec1f06b63663669a8ec6b1b3607634d668e9b1b360d9a6b3581d36366c3c6c3669ac6ccd83669b1acd86b4d9a035ad1c726d331acd3566b0dac3698d69b361b1b20dac669b2c6b4d66c368d9359ad1b1c86b4d9a0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrlrllrrllrrllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.l.r.l.l.r.r.l.l.r.r.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1ee0f37306e367340f9b81dd8dc1e8f603e1bd06ce58f1c9b3300e6e1b586d31ad3668d8d91b98f1d8e435a72cd60da6cd1b0e59cb1b36393671a1acd686b5a380e6c6c9cd8e391b8da6d0e71c36c73586b5a1b58c1b34d9672c0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrlrllrrllrrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.l.r.l.l.r.r.l.l.r.r.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.l.r.l.l.r.r.l.l.r.r.l.l.r.l.r pass_llllrrrrrrllrlrrrlrllrrllrrllrlrl pass_llllrrrrrrllrlrrrlrllrrllrrllrlrr

theorem pass_llllrrrrrrllrlrrrlrllrrllrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.l.r.l.l.r.r.l.l.r.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.l.r.l.l.r.r.l.l.r.r.l.l.r.l pass_llllrrrrrrllrlrrrlrllrrllrrllrll pass_llllrrrrrrllrlrrrlrllrrllrrllrlr

theorem pass_llllrrrrrrllrlrrrlrllrrllrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.l.r.l.l.r.r.l.l.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1eec7703e1e70f37003f383e760f81ce39b8d1cd8d9a03f870798d738e68e6c01f9c0fcc0d9cdb0738da1b63730d69acd0da6cd1b06ce73478e68371b86b4d66c0f1c6e1acd8d9b06cd8d9a35ac00fd874ee63701e3dc7007c7b8e07d03ec1c79b1b8399b363660e66ccd46b4d60f31ad586d8d9a00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrlrllrrllrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.l.r.l.l.r.r.l.l.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.l.r.l.l.r.r.l.l.r.r.l.l.r pass_llllrrrrrrllrlrrrlrllrrllrrllrl pass_llllrrrrrrllrlrrrlrllrrllrrllrr

theorem pass_llllrrrrrrllrlrrrlrllrrllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.l.r.l.l.r.r.l.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.l.r.l.l.r.r.l.l.r.r.l.l pass_llllrrrrrrllrlrrrlrllrrllrrlll pass_llllrrrrrrllrlrrrlrllrrllrrllr

theorem pass_llllrrrrrrllrlrrrlrllrrllrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.l.r.l.l.r.r.l.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1ec3cf81b8db1b603e707e3b07a79c039f81cce71c8ec6e1b36c36600e71b4d9a1b368d87358f1a6cb0d6b436b1c1b9e0dd8db03672c738e4db19a0e6c78cd9986b5a0db1b2738d8e46cd9b439c6c371b61ad686d6381acd3659cb06b4e59ac3680
  decide +kernel

theorem pass_llllrrrrrrllrlrrrlrllrrllrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.l.r.l.l.r.r.l.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x7cf81dc6f181e761cdc3670763b8371b8db0738dac0378e1e3b1cd81ace58d9c726d3301fb07d03f0ee1b383b1dc1e6d8371b600f98ee36c0d73c723e1d3581b98dd30d69cb3580f9cd1be01e6ec1f037a1e1cd3658e9a9cd007b0f386e366d03e707e1c399cd6399cc039c6d61b4c6d366c363646e3e0d69b358369b361b0e66ac734e686b35a1ab5a3800
  decide +kernel

theorem pass_llllrrrrrrllrlrrrlrllrrllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.l.r.l.l.r.r.l.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.l.r.l.l.r.r.l.l.r.r.l.r pass_llllrrrrrrllrlrrrlrllrrllrrlrl pass_llllrrrrrrllrlrrrlrllrrllrrlrr

theorem pass_llllrrrrrrllrlrrrlrllrrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.l.r.l.l.r.r.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.l.r.l.l.r.r.l.l.r.r.l pass_llllrrrrrrllrlrrrlrllrrllrrll pass_llllrrrrrrllrlrrrlrllrrllrrlr
