module

public import PeakReview.Proofs.BoxHigh.Part164

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7671 leaves, numbered 1278268 through 1285938 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrllrrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1fd8731e8e700dbe398e6c03ec1f606cba9353666ac9ad079c3d439ad23b1d1cd60ea8738d8e71b0ea35a69ad3447c3c359a6b1acd83a71cd1ccd61acd364399ac6cd86ad46b34d9303f3c0f387583d876381b3ad1ce273336474d98d6681bc39b31ad1cd8d683d873661e39a1ad34d6681f473878e60f1e1cd358da6c0f1e1b4d8d9a1b36366c365a81b4e68b9353599a6b42ea4ea535a6c6b346c6cb526acb40
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrllrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.l pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrllrrlrrll pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrllrrlrrlr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrllrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1fa0fcd8f1cc039578f0b56cd1356cd143d19ba479b1f0f1839ab6e26e2836adb26a1cd8f5a1cd084f19ba479b1cd836ad90d9cb92174ab9b1cd85ab5a49a88
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrllrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.r pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrllrrlrrl pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrllrrlrrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.r pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrllrrlrl pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrllrrlrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.l.r.r.l pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrllrrll pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrllrrlr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrllrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1d4
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrllrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1f9a73603f3b18f61d8e00e785c9ab5a2c78f0ea35a6cd1366c76336c85b95a20eb9a1a6da8da734479b1cf1839b5a0d9ae53726cb07368e74d90e06d43cf18f8770c1cd69b36506cdc9b8b1d8e64d96a0e768d1ec3ac7306d5a07e61e63a1ec3a70371cd9365a39a9b340e7874d6359a39a6b07a39ac3c734359a6b340752b4da569ab4d61726d4b073639e342dab44d5ca72e4d585c8f874d91e39b06ad5a1cb354d5a6b09acd358d69b0e356c90e0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrllrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x78fb680d5b2b943669e335c84f466e91e69cd8370dab5ca1cd39b08672ad73459b5288
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrllrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrllrrrlrl pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrllrrrlrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrllrrrll pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrllrrrlr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrllrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x6adc9ae68a2e4d4ed46d39a273639e30b6b4475a9b4e5839b1cec61c3e1dc31f383e31d81aba5686cda536d26d34b90871ab4d5ad459d4a26b94dc9b68b0b93d4a94f51b4e689cd392d91d3598d66871ab566a26ad358d66c2da90ba90
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrllrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1fcf01fc7803dc3b683b4e6c1e3c383e3c1d9a6cdc81d9cdc46f0eb1cc83f07d81cad3659ca00fc783cdc8d9da39c40ef0f473c23769cd079a68f1c6c07e703f3037167529e3c2da93565a03e3e0776875a399873b0e9b301dd61d3661ce39a0fa1f06cd35359a359a6b007f61dc3c1f383cc75600fec3a70f1ce00f1f701ab657286cd3c66e427633c6da23ce1e1d58e590ea395a6b4b3511f60fa0e71726acb1b33535a0ec673591d8e39b06d43b1d1cd61ce39a1ab4d6686ad358d69b0e00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrllrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1f87d80f33723c6768e7840f33723c75cd075cd0f1e107e83f3639e300e55e3c2dad1356cd140
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrllrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.r pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrllrrrrrl pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrllrrrrrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.r pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrllrrrrl pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrllrrrrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrllrrrl pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrllrrrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.l.r.r pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrllrrl pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrllrrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.l.r pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrllrl pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrllrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.l pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlll pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrllr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x6cd363669b0b55ac93535a6c6cd19b2cc6b42ead344
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x72b4d5969ac2e4dab458d9a6b1acd1c6ad49ab2d0b6a4e55acd1636599a9b346cd3586d46ad36689acd35335642
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1d5a6cd16728
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x7c783ccd8d9b03b36366873639b0d583e38765875639660d66c6cd1b1ab31b3361ab33635a0f1b1cd86cd351b363668d86cd3534d661cd34d3566359a1ab4d6359b039b1cd1b1ab31b3361accd8d686b4d8d9a1acd358d66c3560
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrllrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.r.l.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x7cc3b1c3d874e0e5a66c6b1acd3583ab1ccd1b3361cd636686b4d366839a6b1cd3586c6b2d64c3c731cd86b36364734d63668d586cd8d934d5983a956ad350d669ac6b4d8751ab4d926ad4b46cd3534d98d6684
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrllrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.r.l.l.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x7c3b1e69cd03dc1e63ac0da7345c9b52c7363938d59365a0eda1cf09e3c38d5b2479a68f1c6c399a6c86d43cd391e38d5878cd35661d8d98d99b06ad359a1b34d4b5356359a6b08f61d8e1e8e706b334d68d69b074d98d668e69ac3569b21cd8d68da6c3669a8d66c6c9a0d5b52b50
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrllrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.r.l.l.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1fe3c07f180f9e0ed43ad366873639b08f8e1d69a875639a69a03f1e0ecd3643b2d4734e4d0f31d1d36607b83ce1e5a83e61d8e839b1cd1b1ab526accd46b3358d680fd83e07b1d1cd61ce39a07a71cd1ccd83d1ce1e3986cd358d6680f1e1c6ad689b34d9b0ba91e3c35a6a366c6c93669a9a6a1c6ad95a89ab2cd4d669ac2ea47334d98d668d669ac3569b235a6b1acd1359b1b269ab20
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrllrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.r.l.l.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.r.l.l.r.r.r.r.r pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrllrrrrrl pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrllrrrrrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.r.l.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.r.l.l.r.r.r.r pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrllrrrrl pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrllrrrrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.r.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.r.l.l.r.r.r pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrllrrrl pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrllrrrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.r.l.l.r.r pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrllrrl pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrllrrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.r.l.l.r pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrllrl pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrllrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.r.l.l pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrlll pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrllr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1ab668abcf07a87a8d9cd847f07e7803b3723b8678d73440f8cdd23e3c1d5ad0756c8e6c7361078e7a0f8763cd8e6c03a55cd8e6c2da9356c940795738b936b45151cce6c2ea4ea539cc78e7681b95a1b394db273c2e4278e7139e17523b4e6c1e3c3878f0da8d9a6cd10b56d68b39442739b0ba93a94f1b87c3c7074ab9725a6a1e8e784d968f2e478f0d86ccd09cd358e69ac2d56b242f52ad96a5ab26a2a42f952a4f54a94
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.r.l pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrll pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrlr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1fe3c07e603f1e0f33636683b3636478e3560f8c7561d8d6603e70ecb50e6d30ec7473581cdd60e7383c699ab31ad1b33635a03f43e07b1c7361ce3681e71cd1ccd83c73878d86b4d8d9a03cd358d9a1e3639b0d96a1cd8e68cd96a61b5639a69a3599ac1b334d63669ac1b36364d3566359a3666c6b4355b21ad34d69a33596c91ccd63668d9a6b0d669a8d69b1b346ac359a6a66acc0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x7fb07d803fc3c0379b1cd83c786b2d6439c66ad4c3cd8e478e3561cccd5981f3639b03cd39a1d96c83e6c721e69a36c0e66c6cd86c6b2d931b346cd3534d98d681eb439c3d61ce60d69a6b4d0e6b4c6b47336635a1ab506cec6cc6ccd873635a0f5874d9878e686b34d6359b03c7361e3686b4d36686b34d6359b0d580
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.r.r.l.l pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrrlll pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrrllr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1bcd8e6c1e3c359a6a1e3c3658d9a6a68796399a3666b03e6c736079b1cd0db2c1f2d0eb1b41b363668d58d96635666c35666b1ad03e69a1e58da1e8e6b06cb3358d9a3669ac1b5639663599b0e66b1ad0d69b1b340
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrrlrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x7bc39b80f370e6c1e6c6b46d3603e6c736079b1cd0ecd3503b1d1cd61ce39a1ad36359a1b33635a35a6c356a1ad36359a3563669a9873363668d58d9a6a68d599ac0f4d98d668e69ac1e8e70f1cc3669ac6b341e398e6c359b1b239a6b1b346ac1d9b1b30e6c7361ab0e6c731b1ab306b36364b64d58d99a6b40
  decide +kernel
