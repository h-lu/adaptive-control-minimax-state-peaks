module

public import PeakReview.Proofs.BoxHigh.Part136

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7692 leaves, numbered 1061912 through 1069603 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrllrlrrrrrlrrlllrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1f8f03e3c1b9d8d1bb83cf0738037c781f1f036f3c0f8f06cd5ad037c6d81dbc1cdc0f1e1b4d639a6b40039b1b781ad5a1ad369ac273535c8ee1a738d6d10e3572b447377039be3700e59b4a6ce369369cd1720f1c9cb91e70d98dc6d46d39a21b50f3c1b36a1b35a6cd0e69cd861f1b7039e1ad366a0f1e1b4d63a69b341cf1a3747360dab406b4dad167286b68b36a539b1cda1c6d49ab4d66b0b90c0
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlrrlllrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x73c3e3c1d9b473c681be1dc351bb83cf07380dbb07379e01b2ce535c9ada2c07c7836f0ee1b2379c1f1b60dc6d68036f8f03e3706e35a6cd40ddc7378079bb073740f1e1cd35a3b1c9b33401cdf1e039cedd839ba00d9b51b39a273639b438da91cf0d69b4e5839b1b3c6870d9d8d1bb0e9ac1ab5686ad3969ac200
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlrrlllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.r.r.r.l pass_llllrrrrrrllrrllrlrrrrrlrrlllrrrll pass_llllrrrrrrllrrllrlrrrrrlrrlllrrrlr

theorem pass_llllrrrrrrllrrllrlrrrrrlrrlllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1fe3c07f1e00dc7c783b5a0eb4d9b073639c383cf06d9a6cd81b66d1b3b1b20e6c737606ae56a00
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlrrlllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.r.r.r pass_llllrrrrrrllrrllrlrrrrrlrrlllrrrl pass_llllrrrrrrllrrllrlrrrrrlrrlllrrrr

theorem pass_llllrrrrrrllrrllrlrrrrrlrrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.r.r pass_llllrrrrrrllrrllrlrrrrrlrrlllrrl pass_llllrrrrrrllrrllrlrrrrrlrrlllrrr

theorem pass_llllrrrrrrllrrllrlrrrrrlrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.r pass_llllrrrrrrllrrllrlrrrrrlrrlllrl pass_llllrrrrrrllrrllrlrrrrrlrrlllrr

theorem pass_llllrrrrrrllrrllrlrrrrrlrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l pass_llllrrrrrrllrrllrlrrrrrlrrllll pass_llllrrrrrrllrrllrlrrrrrlrrlllr

theorem pass_llllrrrrrrllrrllrlrrrrrlrrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1ab4d59ca2d36a58db49ae68b1b6a369cd139b1ce61c6d621c6e5689b52cd4d69b4d961726e568b0b90
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlrrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1e786f700f1c6cd963c6a6e40e71d8d4f1b48f3c1e1d5ad0e69cd841ec3ce1c3e781f1e0db5a03569b68b3940ef9e039be3c01cf0ee1a6da8d6d11f1e0db50dad366873639b0e01e3c3e3c1b56cd06d9b1b3720e6c7361b507c7c0db36399cd9039cced1b88e768769cd0f1e1c078e783c73b4e680e569ce2d36a58037c781f1e0db34d9b406fc3e03f0f81b399e3711cf0eb9a1cf080734e6c2da9356ce51639b1e3986d686b4d9b289b937163b46e273c336a438dad100
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.r.l pass_llllrrrrrrllrrllrlrrrrrlrrllrll pass_llllrrrrrrllrrllrlrrrrrlrrllrlr

theorem pass_llllrrrrrrllrrllrlrrrrrlrrllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x6e3b866da8d73447c7836d436b4d9b073639cc380f7079e0db507e3c0f8f81b5a6cd806d2b4da7345c9b5a2c0fc781f1e0db36366e407f0f80fc3f01b99da39c478eda0ed39b078f0e0073639b0cda935a6ce5168e731f0f1e06e5686b4dc9b8b09b64e7168eda1cf09e3c38dad10e35cad106d69b3439a73618e6c7361b51ad367288db36399e3641ce63c73c0dab41e39da0f1e3b4e6c036569cf0b936b4583726e2c768e713c7871b588703572b40
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlrrllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1ccda6cb1e353720d9cd91f0ee186d43d879c3c1f3c0f8f0756b4072b4d6d167286ae4db163c6b689cd39b0b90e0
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlrrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.r.r.l pass_llllrrrrrrllrrllrlrrrrrlrrllrrll pass_llllrrrrrrllrrllrlrrrrrlrrllrrlr

theorem pass_llllrrrrrrllrrllrlrrrrrlrrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1cddf381fc7800e6efc780e6fc3e000
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.r.r pass_llllrrrrrrllrrllrlrrrrrlrrllrrl pass_llllrrrrrrllrrllrlrrrrrlrrllrrr

theorem pass_llllrrrrrrllrrllrlrrrrrlrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.r pass_llllrrrrrrllrrllrlrrrrrlrrllrl pass_llllrrrrrrllrrllrlrrrrrlrrllrr

theorem pass_llllrrrrrrllrrllrlrrrrrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l pass_llllrrrrrrllrrllrlrrrrrlrrlll pass_llllrrrrrrllrrllrlrrrrrlrrllr

theorem pass_llllrrrrrrllrrllrlrrrrrlrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1e6c7360f8786ada7283c786ade27286cd37a1e8d908f3d7037e3c01e38f1b89ccb91dc353b51ae6881ccef06b87a8d73447c783ad36683b34d9b641cd8e6c3ac03e781f1e0d6ad681f8f03e3c1d9b1b37201ada2ce539b1cd871b526b4d9ca2e403a956e2ce5356d26d39a2d0ba93b52a50d9b1b39b21c6d689ab9c5c9d28b1bc3b87323dc1e783b50356d2b50dc59ca6ae4d6d16135c6da2734e6c2e4759b3439a73618e6c7361b51ad367288751ab6a59a884
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x7379b1cd80e6f3639f003c7871b526ad9b0b91e3c356b43669b361366e473b1b21c6ae56883b4e6878f0e1e3c36b435a6cd11e6c7360f1e1ab5a0f1c6ce53726cb06cdc8d9e364381ab95a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.r pass_llllrrrrrrllrrllrlrrrrrlrrlrl pass_llllrrrrrrllrrllrlrrrrrlrrlrr

theorem pass_llllrrrrrrllrrllrlrrrrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l pass_llllrrrrrrllrrllrlrrrrrlrrll pass_llllrrrrrrllrrllrlrrrrrlrrlr

theorem pass_llllrrrrrrllrrllrlrrrrrlrrrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1cf37e1f00e6fd83ee000f37f07d8039cef60e6e801f0f83f0fc06ce769cd81e6c7360f1e1ab66a073cd8e6c0f3639b078f0d9a6c806e39e6e1cd81e6c7360f1e1b3636681d8f3639a0f34d1e38d580f1e3cd8e6c07b0ee1e69a078f0d9a9b360d9b46cd86d4366c6cd1ab1b34d4c3c786cb51b34d4d1b2cd35807ee06f6039e1d8f363983cd34734d83cc6d61b4d980f1e1d8dac369acc3b1b1b3607cc3b1b43747360d9a6b1acd1acd35800
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlrrrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x73bf1e039be3c00edf1e039be3e0078f0f8f06d9b1b3681b678d1bb0f3873039bc1cddc06ad3966d281f1e0e6e3b1b2377079b8378700e6f383e3c1b8dad039dc736076c73703c786cd4da6b00737c6e03c73cd8e6c03671b49b4e68b91cf0d5ad0da6cd84d9b46ce6871ab568800
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlrrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.r.l.l.l.l pass_llllrrrrrrllrrllrlrrrrrlrrrlllll pass_llllrrrrrrllrrllrlrrrrrlrrrllllr

theorem pass_llllrrrrrrllrrllrlrrrrrlrrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x6c
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.r.l.l.l pass_llllrrrrrrllrrllrlrrrrrlrrrllll pass_llllrrrrrrllrrllrlrrrrrlrrrlllr

theorem pass_llllrrrrrrllrrllrlrrrrrlrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1f87c0
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.r.l.l pass_llllrrrrrrllrrllrlrrrrrlrrrlll pass_llllrrrrrrllrrllrlrrrrrlrrrllr

theorem pass_llllrrrrrrllrrllrlrrrrrlrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x7f0f80
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.r.l pass_llllrrrrrrllrrllrlrrrrrlrrrll pass_llllrrrrrrllrrllrlrrrrrlrrrlr

theorem pass_llllrrrrrrllrrllrlrrrrrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x7f43c0f8f06de78c78d81f1b1cdd6c03e8786e4e53b46e2738e36a406f376c0df3c00f3f1e037e3c01e3c3b3c1cce1ad6b4369cd847c783ab5a0db34d9b41cd8e6c36a000
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.r pass_llllrrrrrrllrrllrlrrrrrlrrrl pass_llllrrrrrrllrrllrlrrrrrlrrrr

theorem pass_llllrrrrrrllrrllrlrrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r pass_llllrrrrrrllrrllrlrrrrrlrrl pass_llllrrrrrrllrrllrlrrrrrlrrr

theorem pass_llllrrrrrrllrrllrlrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r pass_llllrrrrrrllrrllrlrrrrrlrl pass_llllrrrrrrllrrllrlrrrrrlrr

theorem pass_llllrrrrrrllrrllrlrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l pass_llllrrrrrrllrrllrlrrrrrll pass_llllrrrrrrllrrllrlrrrrrlr

theorem pass_llllrrrrrrllrrllrlrrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1ccecc39a73721399cd85d52378cdd2375cd075cd0f1e1c07bc0ee1e83e61d3cd3e1cc03a55e3c3a8d5b344d5b34581ec3b1e83d1bcd39b00e55cf0e35b344d6cd160f46b989ad8b479a7360dc7d07727283c787727286cd3a71cf1087503ea54a8f2a55aea35cd84d7345d23cd3e1e3073637bc0356e4e941b8fb03ba4e50dc9a9dc3c39b6210ea8ea55b9394ee1b26b8db442f2b44eb9a2cd144d56cd3b1c73c42f62b13e2b14584
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1ecf03cf078e3b4d03fe07f1c01fe07d035f0cdd23cc75cd81d7360dc787500373459a78d8f9874f40f8a8da69e8d6c4d9e17521357a3784de175217a9520f1e1dc9ca1b34d9cdc426cd39bc42f8b24733b87326aec479e0f0eada1cd39b083da1d9b0e71c1ecf03e3c1ad5ad01cacd6d1672c0f9e077835d41f8f03e38766c73c6a01e4ab9b1b8751ab5a26ae668ba90733a8d5cd135cd85d48ecd366c1cd8e6c3873639bc0d5cad0d9a6e4d9610ea07a950
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.r pass_llllrrrrrrllrrllrlrrrrrrl pass_llllrrrrrrllrrllrlrrrrrrr

theorem pass_llllrrrrrrllrrllrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r pass_llllrrrrrrllrrllrlrrrrrl pass_llllrrrrrrllrrllrlrrrrrr

theorem pass_llllrrrrrrllrrllrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r pass_llllrrrrrrllrrllrlrrrrl pass_llllrrrrrrllrrllrlrrrrr

theorem pass_llllrrrrrrllrrllrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r pass_llllrrrrrrllrrllrlrrrl pass_llllrrrrrrllrrllrlrrrr

theorem pass_llllrrrrrrllrrllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r pass_llllrrrrrrllrrllrlrrl pass_llllrrrrrrllrrllrlrrr

theorem pass_llllrrrrrrllrrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r pass_llllrrrrrrllrrllrlrl pass_llllrrrrrrllrrllrlrr

theorem pass_llllrrrrrrllrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l pass_llllrrrrrrllrrllrll pass_llllrrrrrrllrrllrlr

theorem pass_llllrrrrrrllrrllrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x6aaaaa
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1e54ab95a6ad668b365166d4a6acb535a3592d5a935454ab56955552
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x7f1b1c8794f19a1e3686d2ccd54d63643c6d19aa6ad34a3a9353e1e1b4d351ce368d93546cacd546ad4d1aa9ab534d4cd654d635926caa52
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x6cd5cd360e6d1e36875439a73466ad48f1e1b4d369a1e368dc6d0d65ac86cd3668cd5a983aa3655b334d617549a9b334d636669ac38d65ac935a135a69ad345d48f1c6ca6cd8d9346cab46ad346aa6b2ccd54d8d926aa8bca956b2aa4
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel
