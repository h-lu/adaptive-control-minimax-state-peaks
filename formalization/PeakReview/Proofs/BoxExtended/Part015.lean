module

public import PeakReview.Proofs.BoxExtended.Part014

/-! Appendix B, extended tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7899 leaves, numbered 116147 through 124045 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.ExtendedProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllllrlrrrrrllrrlllrllrrrrlllrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.r.r.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1b368ee1b786f01cf381bb0d9f0f83c7603c6d726bc407936f08e79c0db26cf1d847636bc4d7200d9c738e1b8e39c70738ee1e70763b0371e4f23b1d80de2dc70f16e381ce5a72d1ccd399c80dc9ae479c3b360ed1d681b63c9e4763b01b39e1b878ec39c1cec3c3b1e7073c039cb4d68e672733900e71d8ec26cda8ec7611b3c5b8e1e2dc70367336399cc39c738738e7006ce5c8ec761366ad68763b08d9ce3c39b1cec0e71b873639d80736399cc6ccf186ce3b1c3671d8e000
  decide +kernel

theorem pass_llllllrlrrrrrllrrlllrllrrrrlllrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.r.r.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x6ce36783671b3c0eb475a1d68eb40d9ce1acec706cf1e0d69d8f01d68eb43ad1d680
  decide +kernel

theorem pass_llllllrlrrrrrllrrlllrllrrrrlllr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.r.r.r.l.l.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.r.r.r.l.l.l.r pass_llllllrlrrrrrllrrlllrllrrrrlllrl pass_llllllrlrrrrrllrrlllrllrrrrlllrr

theorem pass_llllllrlrrrrrllrrlllrllrrrrlll : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.r.r.r.l.l.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.r.r.r.l.l.l pass_llllllrlrrrrrllrrlllrllrrrrllll pass_llllllrlrrrrrllrrlllrllrrrrlllr

theorem pass_llllllrlrrrrrllrrlllrllrrrrllrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.r.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1ce37836c6e0e71bb073639e700da761b4ec1d9b3e0c3b35e3c180e6731cce61b38ec63671dc306b4d7386c9b435a6e6378c36d80f4e8f60ce61e9d1d8ec19b00e5e3872dc707638e9c35b723cb06e706bcb1c37301ccd3968e66c78ce60ec7961b8738f074e8dc36706ad4d96c8d9c7386cd9c366b80dab535a6b40dc738e4dc6e1b8e06d9ad350359b1cb4e5a1ce39c366e1b3701b66b4d681b3639672e436d5a800
  decide +kernel

theorem pass_llllllrlrrrrrllrrlllrllrrrrllrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.r.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x78e39c783c71ce3c0d9bc61b37307672c3b36580e6731cce61ce39c39c7306cd9b1e3c26d0d9b370d93683b2cd877459b00d9b1b63c3b1d0e6d72e701cf81b366e71c836e806cb64d97338366cf1c7381b6c1bcb43706e3738e60db60dd86e06cd9b86cdc1b39c367380dad35a35a6b40dcb670e5b8e06d9ab5a0366c6b370d9b8367386cd9b01b56a6b4d681b3c71ce1ce3639c6e036cd69ad000
  decide +kernel

theorem pass_llllllrlrrrrrllrrlllrllrrrrllr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.r.r.r.l.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.r.r.r.l.l.r pass_llllllrlrrrrrllrrlllrllrrrrllrl pass_llllllrlrrrrrllrrlllrllrrrrllrr

theorem pass_llllllrlrrrrrllrrlllrllrrrrll : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.r.r.r.l.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.r.r.r.l.l pass_llllllrlrrrrrllrrlllrllrrrrlll pass_llllllrlrrrrrllrrlllrllrrrrllr

theorem pass_llllllrlrrrrrllrrlllrllrrrrlr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1d8ec370f3879b073c0ec79b073c1e70db36c83b1d80
  decide +kernel

theorem pass_llllllrlrrrrrllrrlllrllrrrrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.r.r.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.r.r.r.l pass_llllllrlrrrrrllrrlllrllrrrrll pass_llllllrlrrrrrllrrlllrllrrrrlr

theorem pass_llllllrlrrrrrllrrlllrllrrrrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x72dc70e5e383b36378f01d9d81d72e70760f8e07671e3d0f1e80ecf1c78e1e38f1e00f2d9c396ce0f47a1e8f407671d38e4ec71e6200
  decide +kernel

theorem pass_llllllrlrrrrrllrrlllrllrrrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.r.r.r pass_llllllrlrrrrrllrrlllrllrrrrl pass_llllllrlrrrrrllrrlllrllrrrrr

theorem pass_llllllrlrrrrrllrrlllrllrrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.r.r pass_llllllrlrrrrrllrrlllrllrrrl pass_llllllrlrrrrrllrrlllrllrrrr

theorem pass_llllllrlrrrrrllrrlllrllrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.r pass_llllllrlrrrrrllrrlllrllrrl pass_llllllrlrrrrrllrrlllrllrrr

theorem pass_llllllrlrrrrrllrrlllrllr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r pass_llllllrlrrrrrllrrlllrllrl pass_llllllrlrrrrrllrrlllrllrr

theorem pass_llllllrlrrrrrllrrlllrll : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l pass_llllllrlrrrrrllrrlllrlll pass_llllllrlrrrrrllrrlllrllr

theorem pass_llllllrlrrrrrllrrlllrlr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x6ba70d8d98
  decide +kernel

theorem pass_llllllrlrrrrrllrrlllrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l pass_llllllrlrrrrrllrrlllrll pass_llllllrlrrrrrllrrlllrlr

theorem pass_llllllrlrrrrrllrrlllrrll : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1ad8ce99acd97235cb906b6706b5b1b43b06ccd9726d8e391cb3a583ad3435b396358741e63a3a4eb4c747483674b3a58d68399d98ba4ecc5a36686cd9835b1f1726c6cc3a8eb344ea58ea591b8d66878e7836668e6d86c0
  decide +kernel

theorem pass_llllllrlrrrrrllrrlllrrlrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1d98e674ee4d83760db6687a0de61c7a20e9b37784366f63b083e0e59a0d69b938eb474749d2c1ce39fc20b369f1e135d8ec21ad39763b09b38ec75841e3b06a0
  decide +kernel

theorem pass_llllllrlrrrrrllrrlllrrlrrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x738d9b0dc9cb91b370f0d6c70e67361d876380da736cd81ad366cd9e3c01b8dd9c0e6c764d78f83c7c00766cb0eb583ad1d681ad3678ee0f1d81ba674e80d69b8f38770763b036ce9d00f19d8c6cf87707c3b80dc793c8f31e601de0cf4e86366c79c3ce0f3879b01cd8f2791e63cc00f63b0b3b1d8587b1e16763b0b075a3ad00
  decide +kernel

theorem pass_llllllrlrrrrrllrrlllrrlrrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1b3c67278b90e6c770ee0e78371b686e0f386d9b5073b06d8dad83780366ec1b4e79c0738f1f207f0b0ee6583d1da06b4ecd86d9b035a6de1bc0db374039b1d9c36cde01b398dbc3781ae9d1d8f300371ec2cf6161cec7616763b0b06e35a39ad00
  decide +kernel

theorem pass_llllllrlrrrrrllrrlllrrlrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.r.l.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.r.l.r.r pass_llllllrlrrrrrllrrlllrrlrrl pass_llllllrlrrrrrllrrlllrrlrrr

theorem pass_llllllrlrrrrrllrrlllrrlr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.r.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.r.l.r pass_llllllrlrrrrrllrrlllrrlrl pass_llllllrlrrrrrllrrlllrrlrr

theorem pass_llllllrlrrrrrllrrlllrrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.r.l pass_llllllrlrrrrrllrrlllrrll pass_llllllrlrrrrrllrrlllrrlr

theorem pass_llllllrlrrrrrllrrlllrrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1d8e8ec7660dce0dd270
  decide +kernel

theorem pass_llllllrlrrrrrllrrlllrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.r pass_llllllrlrrrrrllrrlllrrl pass_llllllrlrrrrrllrrlllrrr

theorem pass_llllllrlrrrrrllrrlllr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r pass_llllllrlrrrrrllrrlllrl pass_llllllrlrrrrrllrrlllrr

theorem pass_llllllrlrrrrrllrrlll : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l pass_llllllrlrrrrrllrrllll pass_llllllrlrrrrrllrrlllr

theorem pass_llllllrlrrrrrllrrllrll : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x72cec74763a0ec366b9c723733906ba706bb1d0db06ba71ce0f2c3671b86e361ce8e3670e71c6ce06d8ec3b1d0e66b35a6b0d66e38e701b36b1e581b36b1b960d73803cb1d1ce3939c731ce30e71c9ae70e3a40f2c746ce398d9c6ce1b38d83b1c726ba743b0db10733672c6b40763a3a70d74b35d8c7987a63a0e86b74b186b74b18d7300
  decide +kernel

theorem pass_llllllrlrrrrrllrrllrlrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1d8e8d9c6ce1d9c3b81ec3c3b1d80e6738e4dc6c6e383966d8ec3b1c0399ce393b8783c678f01b35ce3986e71c80f47866758eb0d58e59cb0738e4dd31d86d8ec0d9ce8e703671b386ce36706cdc336371b9c721b835ce19b1d8ec3701b35635d3a0d6c6e60d9d8ce71d3a1e3c21b399b3a70d90078cb3ac75866c35d8e8e9c1b99c86ce370dc6e0ec66c738e1d336367036c6d86d8ec1b366b634366ce9800d6cb1af4b186b63cc1ba63a67a3d0eb475a0d0e69ad9e8f4180
  decide +kernel

theorem pass_llllllrlrrrrrllrrllrlrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x74e39c3b1d8763b0374b0
  decide +kernel

theorem pass_llllllrlrrrrrllrrllrlr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.r.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.r.l.r pass_llllllrlrrrrrllrrllrlrl pass_llllllrlrrrrrllrrllrlrr

theorem pass_llllllrlrrrrrllrrllrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.r.l pass_llllllrlrrrrrllrrllrll pass_llllllrlrrrrrllrrllrlr

theorem pass_llllllrlrrrrrllrrllrrlll : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x6b74ba463cc374c743b19add33918f30f631d0ec66cec3a760ecd961d6b03678f01b3a7474c6b6b470dcc35d8c7607a5a0733a7474e875e30eba606f1835cb3cc761d8e83a03674e8e9d01cce9d1d26b5d8e8e9d070d79630d6e99c8c7a607a581ccf31d1d3a1ae99c9ec3d0760d6e9d1d230d6bd1e8386f2c606e99d20d72cf4c74763a0e80
  decide +kernel

theorem pass_llllllrlrrrrrllrrllrrllrll : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x72cdc7878e0d74e39c0e71ce1b38dc1b5b0f0f1c36e5a1e1e381b3ac7960dce0d74e86d83738e47586b4d6397272d0dc71ce1b38d9c3671b8074cd69ad35a1cb9371b86e380758e3669cb4d68738e4d71b86e3c0366b59a35ce39800dcb91e586cb670e71c738d836c761d8e1b35b46e71c83673a0d9d3b06b600
  decide +kernel

theorem pass_llllllrlrrrrrllrrllrrllrlr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x72e70e5b8e0e59d8ec3b1d039c6c738e70763c370ee1e1ce06cd9ab61acdc71ce03676372d0366d9a35ce3906ba740e5c9e38f1e06ce9d1d381ad35a3969cb90d9c6e1b38dc1ad39c7835a6e3806d8f2c366d46e38dc70d9c6ce1b38d9c01b3c71d383738e435a6b472e4e5c86e370dc6e0d9b1b386ce36700f2e4746ad8d5ad0e71ce1b38dc35c6e000e6c6e71cc1b9396c8d7386d86d8ec1ce36738e4dc6e1b8dc039b5cb980e67363966e38f1c06ce6e5800
  decide +kernel

theorem pass_llllllrlrrrrrllrrllrrllrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.l pass_llllllrlrrrrrllrrllrrllrll pass_llllllrlrrrrrllrrllrrllrlr

theorem pass_llllllrlrrrrrllrrllrrllrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x73399c9b36366c1ce3936c761b63b00d9ada35ce3980d9acd9c738359d8e3a701b372d1e580
  decide +kernel

theorem pass_llllllrlrrrrrllrrllrrllr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r pass_llllllrlrrrrrllrrllrrllrl pass_llllllrlrrrrrllrrllrrllrr

theorem pass_llllllrlrrrrrllrrllrrll : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l pass_llllllrlrrrrrllrrllrrlll pass_llllllrlrrrrrllrrllrrllr

theorem pass_llllllrlrrrrrllrrllrrlr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1b98dd30db0
  decide +kernel

theorem pass_llllllrlrrrrrllrrllrrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.r.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.r.r.l pass_llllllrlrrrrrllrrllrrll pass_llllllrlrrrrrllrrllrrlr

theorem pass_llllllrlrrrrrllrrllrrrll : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x6cd8d74b939d874e83a0d72c6b5d3a3a61835d2d3cc761e63a0e86bd1e833ae5875ab074d68eb41e3c21ad74e3a463b19dd8c3e983ad1d683640
  decide +kernel

theorem pass_llllllrlrrrrrllrrllrrrlrll : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x7a3d0e38eb47586c738e4d71c6e380ec71d386b6636e0d7631b981ce3936761cec073b0e371c39d1c6ce0dc66c7399c9b38d9c0db41b36336366cd9c7381b80d9b1b366b361b3c7806ce58d9b5a37301b367a3c1a9d3a3a743b1d84366bc7833a71d3a1e3c200
  decide +kernel
