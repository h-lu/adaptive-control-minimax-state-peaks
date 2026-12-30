module

public import PeakReview.Proofs.BoxHigh.Part074

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7817 leaves, numbered 580359 through 588175 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrlrrrrrlllllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x736c369ac3a6c6cd0d99b1b346cd360d99b1b346cd361acd8d9a0d9a6c6cd1b34d46cd353560d9a6c6b346cd351b34d4d586acd358359a6cd1b1b49ab3346acd358d9a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrrllllllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x1ce371cec1b8e6c0e6f0737076366c3669ac369ac6cd039b86e39c1d358d9a3669ac1d363668e69b0d9a6c6cd03c786e39a371b06e39a371b0d9a6c6b341b8d8d9a359b1b2359b1b26ac0db1b361b34d61b4d636686ccd8d9a3669b06ccd8d9a3669b0d669b341b34d8d9a3669a8d9a6a6b06cd36359a3669a8d9a6a6ac35669ac0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrrllllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l.l.l.l.l pass_llllrrrrrrllrlrlrrrrrlllllllll pass_llllrrrrrrllrlrlrrrrrllllllllr

theorem pass_llllrrrrrrllrlrlrrrrrlllllllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1b66c367870f19b586ada2378e1ce356a1ccd58d66839669b52cd60d966a6b5334d586c39a69c6c9ab46ccd8d9a1ab5a1ab568c39ac6cd1b33586cd358d9a1acd358d9a6c1b334d9a3669b0d5ac1b34d8d9a3669a8d9a6a6c0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrrlllllllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1b8e6f306e39d80e6e873781e70e66c366b686ce630ee1b36686cd6359a039b8737607639cd3439ac6cd0db1b361b34d60736cc36c6cd0ec6d8734d60e669b1b26b346ccd8d9a03c786e39b60de1d3606e39d8371cd836c6cd86cd3586d358d9a06e39c371cd0da6b1b346cd360e9ac6cd1b34d86cd3636680
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrrlllllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l.l.l.l.r.l pass_llllrrrrrrllrlrlrrrrrlllllllrll pass_llllrrrrrrllrlrlrrrrrlllllllrlr

theorem pass_llllrrrrrrllrlrlrrrrrlllllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1cf3c0f3c1b8e6ec1b8e6d8039f1b81bc6e0f1e1b8e6c371cd00f1e1bcc3b1b9a736039d8770d9cd3406e39b71e0371e37340d6b686d398c738f0da36a46ce6c734371cd1b50d9a6ac6acc06e39b9837878db039b8e6878e356a1cd356356686cd6359a3666c0dce1b8d69a86cd6359a1b6366c3669ac1ad35339356359a6b406e39b839b986d8d9b078db0da6b03761d8e6c1cec3a6b06cd6359a3666c3669ac6cd03761d35873636686cd358d9a3669b06cd358d9a3669b0d9a6c6cd00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrrlllllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l.l.l.l.r pass_llllrrrrrrllrlrlrrrrrlllllllrl pass_llllrrrrrrllrlrlrrrrrlllllllrr

theorem pass_llllrrrrrrllrlrlrrrrrlllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l.l.l.l pass_llllrrrrrrllrlrlrrrrrllllllll pass_llllrrrrrrllrlrlrrrrrlllllllr

theorem pass_llllrrrrrrllrlrlrrrrrllllllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x6da730da6c70dc786d61ad688ee3878e35ad07335a7360e69cd86c0e59a6d62ce583966a6ada334d961b0d69cd871b26ad68cd1cd8dc356b0d5ac636669b1b21ab5686b359a30e9ae69ce079c70dc66ad41cdcc36c6cd06cd39b0e364d5a968d99ab1ab31acd0734dc36369359a99c8d9ab1ab31acd0d66ad06cd58d668d66c3666c6cd0d59a9b34d83566b1b34d86d40d966a6ad68b4d960
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrrllllllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x78e35ad0d5ad18d9a7361b1b235cd39b0734e70d8738dc356b4359b3460d69b2cd43569b52ce5870d5ad19a6d2c6cd8d9b0da36a4d69a9c721b586ad688f38f06e38d66cd073366c734366c731b50770d9cd34366b1acd06ad68cd36963669a9b1b26b341ad3668e3936a58e69a6c6b26b3435ad07334d58d598d668d99b1b343569acd8359a6b4d86c0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrrllllllrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1b39ba1cdd80e6e1cdc1f18e66b4e6835cd8e61cd8e35a83c6e6686d636680e6e1cdc1cdb30db1b343b1cd86cd3581cec36c6cd0e6d86d358399ab1ab346b361b33636680
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrrllllllrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x7337987635cd39b01e8ddc7803d1bce3701cde6073356d0d9cd1c39b1b86d1b523cd8dc1b8f0da878e35a6cd0d69b34700e6f8c1ce1e6c6e0dc786b36683c66cd8d9b06cd8d9b0da83e31cb66c73606e6c6c39c71ad3501dc70f1c6b4d9a0e5b3639b073639b0d6b40e9ae6c7381dc63c66cd35035a6cd1c726d62c6cd8e70dac35ac4d69a9c6c80
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrrllllllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.l.r.r pass_llllrrrrrrllrlrlrrrrrllllllrlrrl pass_llllrrrrrrllrlrlrrrrrllllllrlrrr

theorem pass_llllrrrrrrllrlrlrrrrrllllllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.l.r pass_llllrrrrrrllrlrlrrrrrllllllrlrl pass_llllrrrrrrllrlrlrrrrrllllllrlrr

theorem pass_llllrrrrrrllrlrlrrrrrllllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.l pass_llllrrrrrrllrlrlrrrrrllllllrll pass_llllrrrrrrllrlrlrrrrrllllllrlr

theorem pass_llllrrrrrrllrlrlrrrrrllllllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x6ad36966b0e3935ad168e719c9b4b1ada36c4d9b1c721ad61ab5a272cd36b1672c38d90
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrrllllllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1b8f0ec6cc6b63691bb43b38738e03a6b8768d91bb83cc6ce072cd3659cb037670798d9b41e8dd9b806ce3393696399b46d26d3638e41cce3936c58d6d86b631b3c38d90d5ad0399bce0ec6b6c0f46ecf007a39d6c0e6f30399c6c9ad8b475b0d6c63671b1b207379839b83b4d86cf0e1e38dac35ad11f1c399ab6835cd398734e63603b38738d873356d0d6d187635b3683734e1b8e36a06cb35356d19a6cb00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrrllllllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l pass_llllrrrrrrllrlrlrrrrrllllllrrll pass_llllrrrrrrllrlrlrrrrrllllllrrlr

theorem pass_llllrrrrrrllrlrlrrrrrllllllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1cde60de0ec6d26ce3391e70e670d6d1b620ee1ae27338d91d8d6c3ad86b8c1ad396683a6b6c1da6c3678706ecf03e3873356d01b4b396366c71c9ad68b06b62d3658e71b1b49ab68ce436a0f1e1d36d83b361b3c38376781f1c399ab6806eb83ce1ccda0de61d36d3980d6c5a6cb1ce3636935b46681bcc3a6e69ce0371cee380f1c6d61ab689cd39b0e3646b9a7360e69b86c371e1ab5a1acd9a3035ada1b4e638738dc368da91e71b8371e1b50f19ad36686b4e68e06ad36967280
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrrllllllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x7cf43703b8e1e38dd6c1d9c39c6d06f30ec6b69cd003f1c1e70d9e8ddc780e6ec00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrrllllllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.r pass_llllrrrrrrllrlrlrrrrrllllllrrrl pass_llllrrrrrrllrlrlrrrrrllllllrrrr

theorem pass_llllrrrrrrllrlrlrrrrrllllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r pass_llllrrrrrrllrlrlrrrrrllllllrrl pass_llllrrrrrrllrlrlrrrrrllllllrrr

theorem pass_llllrrrrrrllrlrlrrrrrllllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r pass_llllrrrrrrllrlrlrrrrrllllllrl pass_llllrrrrrrllrlrlrrrrrllllllrr

theorem pass_llllrrrrrrllrlrlrrrrrllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l.l.l pass_llllrrrrrrllrlrlrrrrrlllllll pass_llllrrrrrrllrlrlrrrrrllllllr

theorem pass_llllrrrrrrllrlrlrrrrrlllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1d8fb0ec739b873700f9e079e0d9cdc371cc00fb0ee1b39b873603e781f1e0d9cd8d9a01e39f1b80f1e373639a039cdc39b81b8e6e0e761b4d61cd8d9a06d8e6c39b1b34734d8371cd1cd361b34d8d9a06ce6c6e360e6c7361cd36366839b1cd1b34d46cd3535600
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrrlllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x763f8e0f31ade61d36b607379c00f61e373d0dc00fa39b9ba1e03d87636e39b801bdc703c73e3c03737c7039e81cde60dc3b3c1b3c361e335ad0d5b461e6366ada0d734e70734dc36806e3c3cc733669cd81ae6c73839b1b86ad681cf38e0f26b66680e9ae69ce079c78371c6b35a06f8c3a6e6681cd39b0d8d9356b46723719acd61acd98e1b334d8d901b71b83c7873ccdc0f8c72d6683761d8e680f1b86ec3c6d0e761d3581b8e6d0dc7360dac6b346b361b336366800
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrrlllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l.l.r pass_llllrrrrrrllrlrlrrrrrlllllrl pass_llllrrrrrrllrlrlrrrrrlllllrr

theorem pass_llllrrrrrrllrlrlrrrrrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l.l pass_llllrrrrrrllrlrlrrrrrllllll pass_llllrrrrrrllrlrlrrrrrlllllr

theorem pass_llllrrrrrrllrlrlrrrrrllllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1f0fc0ec737873701ce6e1cdc0f1bc1cec3a6b0e6c6cd01dc367370e6e0367370e6c1cdc39b0e6c6b1b34039f1e07c7839e1b8e6c371cd807378dc0db8e6c1e3c371b1b34078dc3761d8d9b0736c369ac0dc736c1bb0e9b07358d9a3669ac3669ac6cd037874d86e39a1b34d63668d9a6c1b4d63668d9a6b0d9a6c6cd039b873707363668e69ac1ce39a39b1ac3669b1b341ce358d9a359a6a359a6c9ab00
  decide +kernel
