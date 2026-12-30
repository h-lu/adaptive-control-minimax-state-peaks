module

public import PeakReview.Proofs.BoxHigh.Part071

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7740 leaves, numbered 557127 through 564866 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x79bcc1b8371e1e6366ec3a76839bce00d73771e039bcc07379837a0ecdc1b3c3878e356b4359b461f1c399ab683673639b073639b0da803a79bb06e0778783c71d3cd8dc0f38dc1b8f0d69b3603771c1f18d6cd8e6c000
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.r.l.l pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrrlll pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrrllr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x7c70e66cd8f474f00e66cda39bc073639bb0355e393c580e9ae6f381cf4079bcc1b83787879c399e6835e686b9c30e9e6c6e079c6e0dc786cd366e400359b37219e549d52c7a3a7a0e6f8e0365a6a76c366e1c367871d620f46b626b8ba4771e0f1c6ad9a0e66ae6c1cd39b0ea07ac59a0f1b89b8ba4798d9ab9b035ae6c1cd370ea07ac59a1d2ae69cd8751b69a89b69a2e420
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1cde7037a0f33706e3c36cd078e36cd0d9a6cda1c1f1c399bc3c6a3d1ceb600d9bc398e6eb80737839bcc0d5a6a75c39c70e71c79a200
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.r.l.r.l pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrrlrll pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrrlrlr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x6cf61d3cd3701cdf1e00e6ee3c0737981ae69cd839b1b86dc9a8371b86da686b366e430ee3c1e38e99e391bb0ee1cce01e38de1e391bcc3b1adcd00dd87635d078dd9e01e2d3535b46d89b4dc38e400
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.r.l.r pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrrlrl pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrrlrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.r.l pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrrll pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrrlr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1e8de7a1b80e6f8c0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.r pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrrl pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.r pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrl pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.r pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrl pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.l pass_llllrrrrrrllrlrlrrrrlrlrlllrrrll pass_llllrrrrrrllrlrlrrrrlrlrlllrrrlr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x74dcdf1c0e7a03cf43c1bc38f31ade61d37379839e01cde601bc6f306e0e7a1e1e7870dc674d78d8e780f3386e3365b30379874dcd3c00d6ec39b0e6e07a3760e7835c6b931b34763670d9b00e9b9ba1e07c6399ceb0e6b0f1b8006ee30e9add1cf38c1cf000fc61d8e78de60e6e00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.r pass_llllrrrrrrllrlrlrrrrlrlrlllrrrl pass_llllrrrrrrllrlrlrrrrlrlrlllrrrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.r pass_llllrrrrrrllrlrlrrrrlrlrlllrrl pass_llllrrrrrrllrlrlrrrrlrlrlllrrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.r pass_llllrrrrrrllrlrlrrrrlrlrlllrl pass_llllrrrrrrllrlrlrrrrlrlrlllrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.l pass_llllrrrrrrllrlrlrrrrlrlrllll pass_llllrrrrrrllrlrlrrrrlrlrlllr

theorem pass_llllrrrrrrllrlrlrrrrlrlrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1dc39e3b1bc6e03d876367370e6e00367b0ee1b39b873700e7707c78371ce6366c01e3c6f1e03d87639b639b00e6dc39b81e370dd876366873a366c06dc39b839b46cd873636683747361ce3661acd8d6359b01b39b87360db87361cd8d6399b039b1cd8734d8d9a1ccd8d98d9a6a00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrllrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x6f1e0e786e8e6e71c0dc78db00f1e1bc3b1cd60dd87636681b8e6d8371e3683731ccd586cd8d9a1cd8d9a359b00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrllrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1af46f8c1ce0e6e8786e6e87839e1c7c6399b8e6c3c6c0de36370738f0d9b1b340ddc61d35ab00e66ee30e9ae6683c6e81ba39b5839e83c66cd3646cd34d5872cd8d9a1d63668d66c03a6bc6e86e07718f19cd8e68d9b003c7874de370dc0ee31e3399b1e36037473738e01cf38c3a6b71b1ce03c73cc0e7a1e1d6366c359b0e6c7341d8d68d9b0dc734359b1ad1b34d81b8da39b0d65acd0d9a6c6cd86ad906bc6c73839b1e1b363660f1c6cd351b334d600
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrllrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.r.r.l.l.l pass_llllrrrrrrllrlrlrrrrlrlrllrrllll pass_llllrrrrrrllrlrlrrrrlrlrllrrlllr

theorem pass_llllrrrrrrllrlrlrrrrlrlrllrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1e39e60f1cdcf00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.r.r.l.l pass_llllrrrrrrllrlrlrrrrlrlrllrrlll pass_llllrrrrrrllrlrlrrrrlrlrllrrllr

theorem pass_llllrrrrrrllrlrlrrrrlrlrllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1b3d1cdce3c07c3b1cdc6dc00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.r.r.l pass_llllrrrrrrllrlrlrrrrlrlrllrrll pass_llllrrrrrrllrlrlrrrrlrlrllrrlr

theorem pass_llllrrrrrrllrlrlrrrrlrlrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1d8def0f03e31e33771c1e635bcc3a6e6e8780e6e807a37c600f47373c3c00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.r.r pass_llllrrrrrrllrlrlrrrrlrlrllrrl pass_llllrrrrrrllrlrlrrrrlrlrllrrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.r pass_llllrrrrrrllrlrlrrrrlrlrllrl pass_llllrrrrrrllrlrlrrrrlrlrllrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.l pass_llllrrrrrrllrlrlrrrrlrlrlll pass_llllrrrrrrllrlrlrrrrlrlrllr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x7373c0de3c1cf0dc736c1bc3a6c03c6f1e0737873703c786e39a399ac03c786ec3b86ce69a0e7986d8d9b01b8f1b983787639b039b639a1e36366686d34d58d59a1b358d668d9a6b01bb0ec6cd839d86d358371cb1acd86ccd86cd358d9a0dac6cd86cd3586cd358d9a1b33635a3669b01b70e6e0e6d86d35874d8d9a0dd874d61ce36686cd358d9a3669b039b1b361cd3586cd358d66c1b34d8d9a3669a80
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1f0fb03b1b7873701b39b8737603786dc1cdce0db1b30f1b61cd3580770d9cde0e6e036739d0f1cd81cdc39b83a6c6b361cd8d600
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.r.l.l.l pass_llllrrrrrrllrlrlrrrrlrlrlrllll pass_llllrrrrrrllrlrlrrrrlrlrlrlllr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1fc1f603e1f07378f0378f078f0dc76378db01bb0ec6ce69a00f1bc6dc0736e1cdc0f1bc1cec3b1b3439b46d35800
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.r.l.l pass_llllrrrrrrllrlrlrrrrlrlrlrlll pass_llllrrrrrrllrlrlrrrrlrlrlrllr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlrlrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1cf0dc737306f0f1cf1cd8039bb06e39b9e01b9c70dc71cd36371b0366ae4734e68d8378f078f0d9b1b36078f0d96c8d9b1b346ad00e6f06e3c6da076398d9a39b91b68e1b3341e39b90e66d30de38738d96a1ccd8d5983699b1ac6ad4ce63580
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlrlrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x6e38f8c6b71b478d81b96c39c786ad41bb8c3a6b65c80e9bc6e1b81dc63c67336371b01ba39e71c06e39c39e0d69a734d836731ad1cd63686ad64365b3471ad4c3c673636371b06e39a39b835a69b34d0734f0da8d96c980dd1ce1cf06ccd98d68f1b31ad06b572396c70d99b0ec6b5a1b3983669a7334d80
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.l pass_llllrrrrrrllrlrlrrrrlrlrlrlrllll pass_llllrrrrrrllrlrlrrrrlrlrlrlrlllr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1be30ec73c6ec1ce039dc1b9e0d9cde0e73cc00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l pass_llllrrrrrrllrlrlrrrrlrlrlrlrlll pass_llllrrrrrrllrlrlrrrrlrlrlrlrllr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1e3e0e79e8781f18e66ec39b0f1b807373c0dcf073c39b86f0f1cc00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l pass_llllrrrrrrllrlrlrrrrlrlrlrlrll pass_llllrrrrrrllrlrlrrrrlrlrlrlrlr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x7e87c0f8787c6399bcc3cc6bc6ecf01cde600f46ef43c00d7a39e78780e7a0737c60dc37379c0e7a07374370ecf078e36cd073373439a7361c1e635e3639b80dcd8f073c38da69ce36006e33cc6b5c86cd986ec3a6c0e79b1e076396d06e8e7581cce638ea4d6399ab91b2e68e1b33407c635be30e9af1b1ce03c6f300de37437073c3c3cb878cd5a86b3661cdcb83c6b000e79e8781bc7839c6ee30e9add1b873c0371cde3c000
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r pass_llllrrrrrrllrlrlrrrrlrlrlrlrl pass_llllrrrrrrllrlrlrrrrlrlrlrlrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.r.l pass_llllrrrrrrllrlrlrrrrlrlrlrll pass_llllrrrrrrllrlrlrrrrlrlrlrlr

theorem pass_llllrrrrrrllrlrlrrrrlrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1f703fc3e00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.r pass_llllrrrrrrllrlrlrrrrlrlrlrl pass_llllrrrrrrllrlrlrrrrlrlrlrr

theorem pass_llllrrrrrrllrlrlrrrrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l pass_llllrrrrrrllrlrlrrrrlrlrll pass_llllrrrrrrllrlrlrrrrlrlrlr

theorem pass_llllrrrrrrllrlrlrrrrlrlrrlllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1b8dd1cf8f01b8e6f1c039bb0737606e6e1e0e7871cd8d9a399b0366cd8e6c1b3639b0d9a6a0de3c1b8e6c6c8738d99a399a6c039cec1b8e6d81bc78371cd8d9839c6cd351cd34d60dcd1ccd586cd8d981d8e6e39836734d1cd3583b1b3586cd8d60e6c731b2c6cb361acd3586b34d636680
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllllllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.l.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1ade473ccc1cf40f46f307386b66c730e6c731ab0d99b1b343b1ad1b36039c67635a369b0dc7341d368e6c371cc359b1b346cd3603e31adc73473606e6c6d839c786cd8d903c66cd8d986cd8e6361ccd363668758d668d66c1b2cd6359a6b06b2d356359a6b0dac1acd8d9a3669b0d5a6cd0d669b347074d8e68d9b0d9a6c6cd0d9a6c6cd1ad350d9b1b26ac6acd80
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllllllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.l.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1bc8e79e8780e6ec0f19d378d8e703b8c78cd9a6a0de473b01cf38e0e9ad9a683c6ec0e6c786b34d986cd8d98d86cd34d8d986b56359a3666c078dd8370d6ac6b346cd35874d636683ac6b346b4d61d3639a1acd3668d9a6c079e1e0e719d358d9a366c0d9b3639b06cd8e6c366c6c80
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlrlrrllllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.l.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.l.l.l.l.l.r.l pass_llllrrrrrrllrlrlrrrrlrlrrllllllrll pass_llllrrrrrrllrlrlrrrrlrlrrllllllrlr
