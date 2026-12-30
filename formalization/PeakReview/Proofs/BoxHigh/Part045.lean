module

public import PeakReview.Proofs.BoxHigh.Part044

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7968 leaves, numbered 348306 through 356273 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrlrrlrrrrlllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x6f1e378de01ec3b1ce6e1cde003c73ce078e6f1e01bc6e0f1e1bc3b1b71cdc03761dc3673639b003c786ec3b1ce6c736039dc1e70d9cd3501b8e6f1e037878dcd037370e6c1e370d9b1b36078db0d9b1b30d9b1b346ac1b39b1cd0e6c7346cb439a69ab1ab34037370e6e078dc39e781f1c371b34d41cdcd0db1b34078de0e6e61b6366878da369ac0dd87639b073b0e9ac1b356359a359b0d99b1b3400
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.r.l pass_llllrrrrrrllrlrlrrlrrrrlllrll pass_llllrrrrrrllrlrlrrlrrrrlllrlr

theorem pass_llllrrrrrrllrlrlrrlrrrrlllrrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.r.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x770d9cd8e6c0d9cd8e6873639a3669a8378f06e3669a8738d58e59a0dc6c6cd86b363646cd8d98d86cd35363661b34d4d635668d66c0db1cd86cd8d9a1b363668d5a1b34d4d635668734d35635668d99b06b2cd58d669ac0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrlllrrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.r.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x1cdd8371cf3c037370dc1b8f0d9a9ccd81e3c3a67346e360d9cd1b8d86b4d6681b787360f1e1b36366c0f1e1b3636686cd8d9a365a03e31ccd9b1cd81b3c6c7360e6e1cd86cd4d9b01e783673639b0371cd8d9a1cd8e68d9a6a06cd8d9cd0da8dac4d5a6cd871c8dc6c6cd86b4d91acd364e1b335363640
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrlllrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.r.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.r.r.l.l.l.l pass_llllrrrrrrllrlrlrrlrrrrlllrrlllll pass_llllrrrrrrllrlrlrrlrrrrlllrrllllr

theorem pass_llllrrrrrrllrlrlrrlrrrrlllrrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.r.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1e7c1b8371e1b4d6399ce40f19d33b1b23761d3581bc3b1a8f473a0d5a6cb3580f8c6b71d351e3701cf1b87360e786e1cd358d9b00d9cb1ce4d586c6d49ad3966a3391d339a8dc7360d66b3435a6b3518d5a6b1b361b51b520d9b1b3c6a1b586ad5a272cd4da6ac38da478dc39e0e59a6cd60d9a9cd3586c39a6b1b361ab51ad366306b4e59a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrlllrrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.r.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1f30e9e6c7380e6ee3c03c71ad366c1b34e6c3873639b0d6b4359ad11ae6c7360e6c7386ad6839f06e1b353726ac1b358e66d0da035cd8e6c1cd8e70da8738dc35a6cd0d9a6cd87079c6e0dc786b4d9b03c71b36367341b368f1b0d6b406d2ce535a6cd19c9b52c0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrlllrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.r.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.r.r.l.l.l.r pass_llllrrrrrrllrlrlrrlrrrrlllrrlllrl pass_llllrrrrrrllrlrlrrlrrrrlllrrlllrr

theorem pass_llllrrrrrrllrlrlrrlrrrrlllrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.r.r.l.l.l pass_llllrrrrrrllrlrlrrlrrrrlllrrllll pass_llllrrrrrrllrlrlrrlrrrrlllrrlllr

theorem pass_llllrrrrrrllrlrlrrlrrrrlllrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1d8dcddc780e6f300dcde60e6e06e3c3e38733673478d81af46f073740e6f073c1b3963c726ac074f370dc0db8f0738e69b1b36003b1b39b8737601b39bc1cdd80db873707378f0378dc1e3c3669a83b1cda721ce58da6c00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrlllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.r.r.l.l pass_llllrrrrrrllrlrlrrlrrrrlllrrlll pass_llllrrrrrrllrlrlrrlrrrrlllrrllr

theorem pass_llllrrrrrrllrlrlrrlrrrrlllrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1f1e0e66ee3c0f8e1ccd9b1b3980de61d3cd8e6ec00371bcc3a6f1bb81cdd00dd1cde3c01cddc780e6ec0d6e3a639bc07370e6ec0d669b36581cde60dc3c726e2d1d8d935a6a0ec6c9ae391d3c3b1b21ab5681b9ba1b8371c78d9359a3a71cd039e1ce39b0dc6c1b8e70f1b0d66b1acd800de3c1cf0dc736e3701bb0ec6db1cd801cf0de1d8db8e6c06ec3b86ce69c80f1cf3c06e39bc606f1b60f1e1b8d8d9b03c786cd8d9a1b363668d99a839cd8e6878d8d9a6a1b8e4d58d59a00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrlllrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1bd839bb80
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrlllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.r.r.l.r pass_llllrrrrrrllrlrlrrlrrrrlllrrlrl pass_llllrrrrrrllrlrlrrlrrrrlllrrlrr

theorem pass_llllrrrrrrllrlrlrrlrrrrlllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.r.r.l pass_llllrrrrrrllrlrlrrlrrrrlllrrll pass_llllrrrrrrllrlrlrrlrrrrlllrrlr

theorem pass_llllrrrrrrllrlrlrrlrrrrlllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1b9cee3c078e6f1e00fcc1bd81e7cc1b8371e1e70e670d6d1ad88e9d6c1d9b83678700f1c74ed3983ce3706e3c36b03771e07c70e66cd39b006ecf03e387335a7340f9874f3639c0399b871b26ad68b478e356b4359cd18e6c7361b1b520378f0738dd9e07c70e66ada06f30e9b9b1ce006e379874dcd8e701b8f1b71b70039bb8f01ce7701ae69cd839b1ce1b439c6e1acd9a1ad3668c3738dc1b8f0d69b341e3c366c73360d9b1b361b5000
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.r.r pass_llllrrrrrrllrlrlrrlrrrrlllrrl pass_llllrrrrrrllrlrlrrlrrrrlllrrr

theorem pass_llllrrrrrrllrlrlrrlrrrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.r pass_llllrrrrrrllrlrlrrlrrrrlllrl pass_llllrrrrrrllrlrlrrlrrrrlllrr

theorem pass_llllrrrrrrllrlrlrrlrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.l pass_llllrrrrrrllrlrlrrlrrrrllll pass_llllrrrrrrllrlrlrrlrrrrlllr

theorem pass_llllrrrrrrllrlrlrrlrrrrllrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1b71cd83c78733636683c786cd8d91b363663560e736391b8e68d961b4d36359839a6c6cd1b2d1b34d4d86acd3586acd358d9a0d9b1b361b34d46cd353561b2cd3586cb34d98d6686ccd358d9a6c0d9a6a6c6cc6b361acd8d61b34d8d6686b34d6359b0d9a6a0d9ac6b346b361acd8d61b34d6359a1acd8d6359b0d9a6a1acd8d93563659a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrllrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x1b39cf3c078e6e6039bc1cdd81e783673639b036736366873639a36583e386e3666a1ccd58d6680e6ec1cdd81f1c371b34d4399ab1acd0db1b346ccd607636cd0dcb1b343b1cd86cd35839a69ac6acd1acd86b363580e786f0f1b437474d81cdd83c73836c6cd1b3361b3635a078e70dc734366b1b346cd360e9ac6cd1b34d86b4d8d980
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrllrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r.l.l.l.l pass_llllrrrrrrllrlrlrrlrrrrllrlllll pass_llllrrrrrrllrlrlrrlrrrrllrllllr

theorem pass_llllrrrrrrllrlrlrrlrrrrllrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x78f0e7c781f1e0e786cd8d9a07378dc0db8e478e36580de1d8dcd8e6c06ec3b86ce69a06e371cd1b360e6c7361acd8d9a0e6c7361b34d46cd353560f1e1b34d4736364d586cb34d980dd8770e734d06f30ec6cd073c366c6c8e6c6cc6ac3669a9b1b30e66c6acc6b3606e6c7343c6c6cb43669ab1ab34366b1acd1acd83659a6b1acd1acd3580f86dc1d8dcb0dac6cd0ec7346b3606f30ec6cd0e746cd8399a6cc6b346b363581ce8e6b0e6c6cd0d66c6b1acd83666c6b46b4d86b363640
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrllrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x6f3c0f8f06cf1cf306e3c6d8039f1e06f1e0e786ec3a6c371cd00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrllrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r.l.l.l.r pass_llllrrrrrrllrlrlrrlrrrrllrlllrl pass_llllrrrrrrllrlrlrrlrrrrllrlllrr

theorem pass_llllrrrrrrllrlrlrrlrrrrllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r.l.l.l pass_llllrrrrrrllrlrlrrlrrrrllrllll pass_llllrrrrrrllrlrlrrlrrrrllrlllr

theorem pass_llllrrrrrrllrlrlrrlrrrrllrllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1e3e0e6f1e06f1b83c786cd8d9a078db639a0dcd347335603761d8e73639a06f3c0f31b396073c371b1b360f1b1b361acd8d90d9b1b346cb46cd35360f1c6cd351b34d4d86acd3580ddc1e70d9cb073cc3b1b341e3c3669a8d9a6a6ac3659a6b0d9a6b1acd06ce6c7236c726ac399a6c6cc366c6b31acd835669ac6cd1b34d80
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrllrllrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r.l.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x6e3c6f1b603761d8dcd8e6c03678e70dc73607370e6e0e6a6cd1cd3581cdc39b0e6c6b1acd839b1ac6d361acd3641b8dc6c6cd839b1cd86b363660e6c6cd1b34d46cd35360378de078f0dc734738da078f0dc73473360dc7346cd86b3636681b9b1cd83c78733636683c6e1b34d46cd8d93560734d9a39b1ac359acd0d5a6b3618d66c6cc6c6b2366c6cd1b2c6cb4d1ab33580
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrllrllrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r.l.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1e3c3770770d9cd8f1ce01cf8f03e3c1b8dc7361b8d80371cde3c06f0f1b7873601ce6c7398371cd86ad6839b873706ce539a6b06cd8e69b34368366e39c371cd07370e6e0d9ac6cd3581cdc3c6c3669ac6b360e6c6b1b361ad3500
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrllrllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r.l.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r.l.l.r.l.l.r pass_llllrrrrrrllrlrlrrlrrrrllrllrllrl pass_llllrrrrrrllrlrlrrlrrrrllrllrllrr

theorem pass_llllrrrrrrllrlrlrrlrrrrllrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r.l.l.r.l.l pass_llllrrrrrrllrlrlrrlrrrrllrllrlll pass_llllrrrrrrllrlrlrrlrrrrllrllrllr

theorem pass_llllrrrrrrllrlrlrrlrrrrllrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1bb83b86ce6ee078e7c7800e7c781f1e0dc6e39b9a0de1d8da00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrllrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r.l.l.r.l pass_llllrrrrrrllrlrlrrlrrrrllrllrll pass_llllrrrrrrllrlrlrrlrrrrllrllrlr

theorem pass_llllrrrrrrllrlrlrrlrrrrllrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x78f839bc6f01be1b703c786f3c0f8f06cf1ce1b8da039f1e07c7839e1b36366801d8dcdc39bb00dcde0e6ec078de0f1b71b41b6723c66ac1d8dac39b1acc00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrrrllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r.l.l.r pass_llllrrrrrrllrlrlrrlrrrrllrllrl pass_llllrrrrrrllrlrlrrlrrrrllrllrr

theorem pass_llllrrrrrrllrlrlrrlrrrrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.r.r.l.l.r.l.l pass_llllrrrrrrllrlrlrrlrrrrllrlll pass_llllrrrrrrllrlrlrrlrrrrllrllr
