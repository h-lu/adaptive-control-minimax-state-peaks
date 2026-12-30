module

public import PeakReview.Proofs.BoxHigh.Part060

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7504 leaves, numbered 472582 through 480085 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrlrrrrlllrrrrrllllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.r.l.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x6b9bae0737980e6f3073d076364dc71c8f31cce1ada36c40e7a1b879c399b4366d39a1b4e6383a6da6c1dc63c66b40798d6d0db4dc1b370d8376781f18d6ac0da59cb1b370e364d699a03b8e1b8ce9db07670e66c1bcc3a6d806b791cdb073c0dd1ba1cf06b58d98d99a3a6c6cd00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrrrrllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.r.l.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.r.l.l.l.l.l.l pass_llllrrrrrrllrlrlrrrrlllrrrrrlllllll pass_llllrrrrrrllrlrlrrrrlllrrrrrllllllr

theorem pass_llllrrrrrrllrlrlrrrrlllrrrrrlllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.r.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x1bcc3a6e6f306e039bc8399bcc3cc6b6d03d1bb3c01e8e9d6c0e6f380e671c9ad8cd1d6c35c63671b1b481cdf1c0e7a0d734dc1ccdc361b8f0d66b4359b3470771c3c66b366835b3639b0736398da80ecf06ce36878cd69b3435a73470798d6d39a0dcd8d8738e36a06cb39635a73471c9b52c06e6f306e0e7a1e1e70e66d0d6d39a1b4e6383a6da68758d9b00f19d3734c3cc6b60dd1b81bb30e9ad83c6e0e666c6c9b34d46b4d6366c00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrrrrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.r.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.r.l.l.l.l.l pass_llllrrrrrrllrlrlrrrrlllrrrrrllllll pass_llllrrrrrrllrlrlrrrrlllrrrrrlllllr

theorem pass_llllrrrrrrllrlrlrrrrlllrrrrrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x78e379e8781dc783c71bc3b1b23761d35c01bcc3cc6b9bae07379800df1c1e6399bc3a6c39bb007a3a79ba1b806e3c39a6c6cf1c8399b1b3c686ad68378763647a376072cd3659b2c1cb34d69b2c368399bc3a68e6ec078dc39bb0359a9cd36581cde60e7a0ec6c9b8ce476399c35b46d20ec6c9cce391d35c3b61b886b4e59a00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrrrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.r.l.l.l.l pass_llllrrrrrrllrlrlrrrrlllrrrrrlllll pass_llllrrrrrrllrlrlrrrrlllrrrrrllllr

theorem pass_llllrrrrrrllrlrlrrrrlllrrrrrlllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.r.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x73760dc366cb1d8d935c720d9b2c74d4f1c86b5a0e9ae1da3646ec3cc73381acd3659cb072cd3659cb0da0f1c6f0ec6c8dd874d6c06f0ec6c8f46ec0e59a6cb36581e8e9d6c0e6f380e671b26b633475b0d718d9c6d1b4835b1b26b8ce475c371c399b46d21ad396680d6b4669b2c72cd3659cb0d8da4d69acd1c720
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrrrrlllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.r.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1d35cde0e7a03cf43706e3c3b1b31ada3691bb0ece1ce3803771c1f1c399bcc3cc6b5b40f46ecf000f46f0737606cb3963c726e3341ab3963c6c9b33436b41dc3718e66c6c8e9ad8766c3671c0d5a6cb3960d669b4b3961b06e3c3b1ac6b63691bb43b38738e03a71d8d91bb0f31cce06b34d9672c0dd9c1f1c399b681bcc3a6e69b806ce38e4dac58e66d86da26d39b0d8d90738e3935b4668d6b686b631ccdc363690d66ad00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrrrrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.r.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.r.l.l.l.r.l pass_llllrrrrrrllrlrlrrrrlllrrrrrlllrll pass_llllrrrrrrllrlrlrrrrlllrrrrrlllrlr

theorem pass_llllrrrrrrllrlrlrrrrlllrrrrrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x6f983c3ce3706e3c3669b36078e367346e3a6a0d9ce478d86b4e59a0798e66ce639b035cde0e7a073760dc3672c7635367200ee3878e366c6cd81ccd9cd1cd839b1cdc1ad36681d35cd8e780f3d0dc1b8f0e69ab1b3c7201b34d9b0da36a4d69acd1c7239b1cdc1ad36686b4d9ac386cd58e99e390d6b435ad180
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrrrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.r.l.l.l.r pass_llllrrrrrrllrlrlrrrrlllrrrrrlllrl pass_llllrrrrrrllrlrlrrrrlllrrrrrlllrr

theorem pass_llllrrrrrrllrlrlrrrrlllrrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.r.l.l.l pass_llllrrrrrrllrlrlrrrrlllrrrrrllll pass_llllrrrrrrllrlrlrrrrlllrrrrrlllr

theorem pass_llllrrrrrrllrlrlrrrrlllrrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x7f43c0f8e1ccde7a1b81dc783c71d3c3b1b23761d35b007cc3cc6b9bae073798003e61d3e8ddc780e7a00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.r.l.l pass_llllrrrrrrllrlrlrrrrlllrrrrrlll pass_llllrrrrrrllrlrlrrrrlllrrrrrllr

theorem pass_llllrrrrrrllrlrlrrrrlllrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1af9bb8e06f4079ec1b83e1e1e6399bb0e9ae0e6ee00d7376780e6f301cde60de83b61b89ce36364798e66c35b3686cd8e00e79e86e0771e0f1c74ecd83b8f06e38dac0df1c1e6399ad39b0001f8f03e31ccdf1c1e635e8e79c6e039bc807a3771800
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.r.l pass_llllrrrrrrllrlrlrrrrlllrrrrrll pass_llllrrrrrrllrlrlrrrrlllrrrrrlr

theorem pass_llllrrrrrrllrlrlrrrrlllrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1fa18f4fb360f8e1e38dac0f9874d734e7003f30e9ae6c7380e6f8e01e8de71b80df30399ad39b06d39b0d8736370d5ad0d5ad1c1e71e0dc786b35a0f19b36366c1b3639b0da803e6f8e06f4077a1e0f1e1e635b3639b03cd8de0736370d69b3603771e07c70f1c6cd8d9cc000
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrlllrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.r pass_llllrrrrrrllrlrlrrrrlllrrrrrl pass_llllrrrrrrllrlrlrrrrlllrrrrrr

theorem pass_llllrrrrrrllrlrlrrrrlllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.r pass_llllrrrrrrllrlrlrrrrlllrrrrl pass_llllrrrrrrllrlrlrrrrlllrrrrr

theorem pass_llllrrrrrrllrlrlrrrrlllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.r pass_llllrrrrrrllrlrlrrrrlllrrrl pass_llllrrrrrrllrlrlrrrrlllrrrr

theorem pass_llllrrrrrrllrlrlrrrrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.r pass_llllrrrrrrllrlrlrrrrlllrrl pass_llllrrrrrrllrlrlrrrrlllrrr

theorem pass_llllrrrrrrllrlrlrrrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.r pass_llllrrrrrrllrlrlrrrrlllrl pass_llllrrrrrrllrlrlrrrrlllrr

theorem pass_llllrrrrrrllrlrlrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l pass_llllrrrrrrllrlrlrrrrllll pass_llllrrrrrrllrlrlrrrrlllr

theorem pass_llllrrrrrrllrlrlrrrrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x7dcf8e078e7407c736c1e383e86c798e66ac35a6b0e6c6c07e38c3b1ae580f9c1e63ce8e63607a3a7607d83e0f3c1b39b1cd06ce69a8e69a6ac1e6366ac35a6b039b71b06e69a399ac1d368d9b073639a3669a8d9a6a6ac35669ac359a6b1ac0ec6d46d361ccd86b34d6358d661ad358d6364d99a6a0d9cd8d8d1ce336661b34d680
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1ff60fb803f7037e3807c3f03b1ce6e1cd81b39b1cd836c7361b3636681e783673639a0d9cd351cd34d5803df8c1b9d01dce86c3e19e6366b0d69b0e66c00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.l pass_llllrrrrrrllrlrlrrrrllrll pass_llllrrrrrrllrlrlrrrrllrlr

theorem pass_llllrrrrrrllrlrlrrrrllrrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1cde3c0de36c1e3c366c6cd03b1b71cd0739a68d99ab03c6d86e39a39a6c1b8d8d9b0d66c6cd06cd8d9a3669a8d9a6a6ac1cd8e68d9a6a3669a9ab0d59b1ad039e1b36366c1cd8d9b0d9b1b306cd8d98d99a8d969ac1e38d9a6a36669ac359a6b06b363668d9a6a36669ac3566c6b0d59b1ac6b340
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrllrrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x7c3e0ec6e71b81cdc6dc0f1e1ba39b0dc7301d8e6dc39b03673639b06d8e6c399b1b34039f1c1e78371cd8d9b01cf8f0378dc1e3c366c6cc06e3c3a6b58763586e8e6c0e6d874d61b8e706cd358d9b0d9b1ac0dc7361b8d86cd8d6359b06cd8d6359b0d66c6cd03c6d86e36399b06e36366c359b1b341b363668d9a6a3669a9ab00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrllrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.l.l.l.l pass_llllrrrrrrllrlrlrrrrllrrlllll pass_llllrrrrrrllrlrlrrrrllrrllllr

theorem pass_llllrrrrrrllrlrlrrrrllrrlllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.l.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1b34d8d9b0d66c6cd0d9b1b31b43669a9ab1acd83669a6ac6acd86cd35836a669b2c6cd35366836999ab1b334d9a1ad683669b1b346cd3586b34d66c1acd366c3683669ac6cd86cd8d61b36358d66c1b34d8d66c3669b306b363668d9a6a36669ac0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrllrrlllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x7a3771839e0d6e398e7078d8e70d9a6c6cd81ce3366c6cd0d9b1b31b3341e635b33436b1acd80d78d8dc1cd8f0d66c6cd078cd9a68d99a6ac1d35ab0ec6cd06b363668d9a6c8d9a6a6c3566c6cd0d969ac6cd1acd80e9ad61d636686e8e706ccd358d9b0d9a6c35a6b1b341acd8d9a359b0d66c6cd0d66c6cd1b34d80e66ec3a6c39b81ba39c39b0d69b1b34734d81cd8e6c39b1ac6cd839a6c6cd86cd8d980
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrllrrlllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.l.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.l.l.l.r.l.l pass_llllrrrrrrllrlrlrrrrllrrlllrlll pass_llllrrrrrrllrlrlrrrrllrrlllrllr

theorem pass_llllrrrrrrllrlrlrrrrllrrlllrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.l.l.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x6e3c3a6d61d8d686e8e6c0e761d3586e39b06b36358d66c359b1ac0dc7361b8e61b363663669b0736358d66c359b1b340
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrrrllrrlllrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.l.l.l.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1dc63c66cd8e60d733472cd839d61d35a0d9b1b346ccd46ccd3586b363586b363668d66c0d9a69ab1ab361b34d61b34d6366c1b34d63668d9b1ac0
  decide +kernel
