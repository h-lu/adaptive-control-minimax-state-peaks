module

public import PeakReview.Proofs.BoxHigh.Part045

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7582 leaves, numbered 356274 through 363855 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrlrrlrrrrllrlrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r.l.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1cdc3c730d9b1b346cd360e6c6cd1cd3586b34d9a0e69ac6cd86cd351b34d4d58371b1b361b34d46b36364d586cb4d3660d5a6cc6726cb1ab34d4d9a0d66c6cd1b1b526accd1ab34d636686b5a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrllrlrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r.l.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x1f1e0d9b8ec6a3761d360371ba39b4371cd81cdd0e6e0d9c9ab1b34d680de3c1cf0dc7361b8e681e3c371cd1ccd83c731b361b34d8d9a03a67391bc3b1b21ad686b4e59a26cb358d669ac3636a473a39b0e6c6b4359a9acd83569ac6b361b0d66c6cd1ab1ab4c0f46e1cdd072b4d9ac1b394e726ac3876364d668e6c6cd0d5ad0d69acd11ce70dc730d9a6b1ad360e69b34734d86ad60e69b1acd1b34d46cd3536072b4da9672c0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrllrlrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r.l.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r.l.r.l.l.l.l pass_llllrrrrrrllrlrlrrlrrrrllrlrlllll pass_llllrrrrrrllrlrlrrlrrrrllrlrllllr

theorem pass_llllrrrrrrllrlrlrrlrrrrllrlrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r.l.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1b8ec6e23761e635c0d69b2cd439669b2cd961c399c726b68b476d0d6c4d99c6c86d61ab5688f473ad073760732e4da58db1b26b341e3693665c8eb1b31b3436b41d635a366b0e9b1b34359a6b360d59ac6cd361c0d5a6d4b3943659a9acd5a2d36a5870
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrllrlrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r.l.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1e6c7360e6c6f06b366837a1e1b3963c69b06cd8d9e390da83cf0dc1e38d9b1b3720738e99e3646ec3b1b3037876351e8dd81ab4d967280dad1672c6cd4da6ac38d93572b45a0d69b3619c9ad68b1b363678d0da8d5ab44d59a9b9365871b21b50
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrllrlrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r.l.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r.l.r.l.l.l.r pass_llllrrrrrrllrlrlrrlrrrrllrlrlllrl pass_llllrrrrrrllrlrlrrlrrrrllrlrlllrr

theorem pass_llllrrrrrrllrlrlrrlrrrrllrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r.l.r.l.l.l pass_llllrrrrrrllrlrlrrlrrrrllrlrllll pass_llllrrrrrrllrlrlrrlrrrrllrlrlllr

theorem pass_llllrrrrrrllrlrlrrlrrrrllrlrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x739bc1cdd80de1cdc1e373783780dbc39b81e3c3a71cd4738d9a03b1b9b87360739b87360de1b61cd358d9b0036e1cdc1d8dcdc39b80e7370e6c1e370e69ac6cd80ee1b39b1cd81b39b1cd0e6c7346cd3501cf3c0f8f06e371b1b36039bc781bc6c3c786cd3503c78738e68e69ac1b8e68dc6c3669b1b341b8d8d9b0d669b2359b1b26ac1b639b0d9b1b30d9b1b346ac3669a9b1acd00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrllrlrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r.l.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1e3c3cc6b761d38737601f46ecd81cde6039bcc1b8768dc4e71c723ce1cce1ad8d64074dcde60de036e36e078f0e9d874d61ce39a00de7a1b81dc783c66ec3ae1ce30de7074d6c01be30ee1b3c6e1ce70073760e7cc0d59cb1e3937160dc9b2c763535c721b50ee1b31ada36c474ed0eb1cce06b4d966a1cb34d659b2c38371e1dc364d71b23a7474d6074f0ec6c8dd874d83569b2cd41bb0e9b0dc7360d969ac6cd360d66a6b46cd3586b5a00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrllrlrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r.l.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1b9be381cdd037a1e1dc7839c6cd366c0e66cdc8f1d3073639b8359acd03cc6b9cc73606e6f07376039ec1b86cd963c6c9ab400
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrllrlrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r.l.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r.l.r.l.l.r.r pass_llllrrrrrrllrlrlrrlrrrrllrlrllrrl pass_llllrrrrrrllrlrlrrlrrrrllrlrllrrr

theorem pass_llllrrrrrrllrlrlrrlrrrrllrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r.l.r.l.l.r pass_llllrrrrrrllrlrlrrlrrrrllrlrllrl pass_llllrrrrrrllrlrlrrlrrrrllrlrllrr

theorem pass_llllrrrrrrllrlrlrrlrrrrllrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r.l.r.l.l pass_llllrrrrrrllrlrlrrlrrrrllrlrlll pass_llllrrrrrrllrlrlrrlrrrrllrlrllr

theorem pass_llllrrrrrrllrlrlrrlrrrrllrlrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r.l.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1b8e6f1f00de1d8db639b00e737439ce06f0e6e0ec6d1b361cd8d681cdc39b839b1b34734d839c6cd1cd3586b3636681b371cd1b360e6c7361cd36366839b1cd86b34d46cd8d935603e3c1b8dc7361b8e681cf0dc7346cd83c7386e361b34d8d6681be1b60f1e1b36366c0f1e1b363661b363668d96073a39b0e6c6cd0d669ac6b360d669ac6b4d86ad43669b1b346cb46cd35360e69b1b346cd351b34d4d86acd3580
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrllrlrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r.l.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1cf0dd87639cdd839ba01bb83cf06cf1ce1b8e6803c73e3c06e39bc6e01b9bb07376037a1f07393658ec6a6cd40f1b70798d70da6c8ec731acd81bb0ec6cc39d1cd839669ab4d603673743c7381b70e6e0e9cc6b347363581cdc39b0e6c6b1b4d839b1b34734d86b3636600
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrllrlrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r.l.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r.l.r.l.r.l.l pass_llllrrrrrrllrlrlrrlrrrrllrlrlrlll pass_llllrrrrrrllrlrlrrlrrrrllrlrlrllr

theorem pass_llllrrrrrrllrlrlrrlrrrrllrlrlrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r.l.r.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x79f306e0f1e1d8d4dc723a7876c37103c674ed0ed3706cf0e0dd9e07c635ab406f383cc6b6c0f473cd3035c5a6d2c7338da4da699c80f8f073375c1e6396c1ba39d01b3d1ce86e39b039bb073706d63598d99a366c6cd00f1c9b8b1dc364d9c6d21b51ab5689b2cd4da731726d2c38da4798db0eb46ce30dd61d8d9a0e569acb3583696729ccce4d5870e66c6c9acd1acd8d686ad5a1ad359a20
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrllrlrlrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r.l.r.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1cdde1e039cf8f00d6ec3ce1ae0f61d3ad8078dda0e6f380d966cb1e3693671720737c7039e836da1ad89b370e36a479a6e0f1e1b0f19ab51ad39303b3873387336b4366d11e635ada0f34e61ce38d81ab4da967281b9bb3c07376037a1e1d6c39c6399b46d23cc6b61b636603c6f07c635ab0db1acd0ec6d1ccd81bccc3b1b3439d1cd60d66726ac6b34d600
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrllrlrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r.l.r.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r.l.r.l.r.l.r.l pass_llllrrrrrrllrlrlrrlrrrrllrlrlrlrll pass_llllrrrrrrllrlrlrrlrrrrllrlrlrlrlr

theorem pass_llllrrrrrrllrlrlrrlrrrrllrlrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r.l.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1ccddc781f1e0e66ce72378763501bce0f31bd1d3c1cdd7000f474f370e7b0073771e01e38d9a6cd8366c73986d43c74c73781ad3966a1ab4d9b2c3835b3c6a3c6c1cd8e6f03569b3941cddc0de8369b2c76364e66720f1b26ae47638ed1b21b5a00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrllrlrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r.l.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r.l.r.l.r.l.r pass_llllrrrrrrllrlrlrrlrrrrllrlrlrlrl pass_llllrrrrrrllrlrlrrlrrrrllrlrlrlrr

theorem pass_llllrrrrrrllrlrlrrlrrrrllrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r.l.r.l.r.l pass_llllrrrrrrllrlrlrrlrrrrllrlrlrll pass_llllrrrrrrllrlrlrrlrrrrllrlrlrlr

theorem pass_llllrrrrrrllrlrlrrlrrrrllrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x7c3b1b9bb0737803761dc3673760e73cf000
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrllrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r.l.r.l.r pass_llllrrrrrrllrlrlrrlrrrrllrlrlrl pass_llllrrrrrrllrlrlrrlrrrrllrlrlrr

theorem pass_llllrrrrrrllrlrlrrlrrrrllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r.l.r.l pass_llllrrrrrrllrlrlrrlrrrrllrlrll pass_llllrrrrrrllrlrlrrlrrrrllrlrlr

theorem pass_llllrrrrrrllrlrlrrlrrrrllrlrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1b8ddc781f1c399ad36681bcc3b1b9b1cd803d1bcd8dc078e7c78078e36a356d139a7361c6c8d6b4e6c1cd39c38738dc356b435a6cd1039be3c078e7c7806b66c7360e6c7386d6839b86e1ad3672c1b35399b0e0dcd8e6f01b8de0d9a6d39606f0e6e0f1a9ad1d35359a0e67364738d9a1ab5680771e0f1c6b4d9a0e66cd8d9cd06cd8f1b0dad03e3c1b8d9b1b3c681b8de1d8d1ba39b039b878e706b34d69ac0356b45a6d4b1b36399b43636a4d69ab3519c80
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrllrlrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1e38f31ae1d6d0da6c61ceb983ccdc1e3c36a0375b076783c71b06f383cc6b673406d2ce536786726b5a2c0df1c1e635b34e6c07a39e6c6e01b8f0d8da935a6cd19c8f1c6b4d9a1b34e6c3873639b0da8d5ad1073356b4369cd18e6c7386d1b588f3639b0738dc36a1b8f0d69b343669b361c0d69cb340
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrllrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r.l.r.r.l.l pass_llllrrrrrrllrlrlrrlrrrrllrlrrlll pass_llllrrrrrrllrlrlrrlrrrrllrlrrllr

theorem pass_llllrrrrrrllrlrlrrlrrrrllrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x7cc3b1bc6ee3701cdf1c00f61d8dcdd0e6ec00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrllrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r.l.r.r.l pass_llllrrrrrrllrlrlrrlrrrrllrlrrll pass_llllrrrrrrllrlrlrrlrrrrllrlrrlr

theorem pass_llllrrrrrrllrlrlrrlrrrrllrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x73c377a1e07c78399cf34e703ce37078f0d5ad03771e07c70e66cd8d9b40073e3c0f8f0738de61d8dcd8e6f006ec3b8739bb0739c000
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r.l.r.r pass_llllrrrrrrllrlrlrrlrrrrllrlrrl pass_llllrrrrrrllrlrlrrlrrrrllrlrrr

theorem pass_llllrrrrrrllrlrlrrlrrrrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r.l.r pass_llllrrrrrrllrlrlrrlrrrrllrlrl pass_llllrrrrrrllrlrlrrlrrrrllrlrr

theorem pass_llllrrrrrrllrlrlrrlrrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r.l pass_llllrrrrrrllrlrlrrlrrrrllrll pass_llllrrrrrrllrlrlrrlrrrrllrlr

theorem pass_llllrrrrrrllrlrlrrlrrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x7b0ec6f1cf3c078e6f1e003d8770e7c3b1b7873700f61d8d9cdc39b000
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r pass_llllrrrrrrllrlrlrrlrrrrllrl pass_llllrrrrrrllrlrlrrlrrrrllrr

theorem pass_llllrrrrrrllrlrlrrlrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l pass_llllrrrrrrllrlrlrrlrrrrlll pass_llllrrrrrrllrlrlrrlrrrrllr
