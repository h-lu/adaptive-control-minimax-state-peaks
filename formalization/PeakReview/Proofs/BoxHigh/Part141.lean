module

public import PeakReview.Proofs.BoxHigh.Part140

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7647 leaves, numbered 1093073 through 1100719 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlllrlrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.l.l.r.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x7ad366c1e3c3878fb0356d2b50dc9b8a78d9365a11ec673591d38e683e1f072b4d59a83e1e1ab4d6359b07353668e69ac36a03e6c736079e31ec3b1836b4dc9ab01fc3a63c7303e8e70f1b0739a6b1b4d806ad9ca2cda94db26cb1cd4d685b5689ab4d9a2e40
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlllrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.l.l.r.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.l.l.r.l.r.r.l.r pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlllrlrrlrl pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlllrlrrlrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlllrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.l.l.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.l.l.r.l.r.r.l pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlllrlrrll pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlllrlrrlr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlllrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.l.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1ffc3c07f1e003fe60fa00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.l.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.l.l.r.l.r.r pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlllrlrrl pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlllrlrrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.l.l.r.l.r pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlllrlrl pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlllrlrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.l.l.r.l pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlllrll pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlllrlr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x78fe680f8a8d9a7cd0cde6884d9a7cd0cde485f34548fcd8f61ce01fc73878d8078fc0f2a356e4d9613573935a17548fa1f06cb3535a6b076364d968e6c6b4387358d68e69ac3a8d69a6cd1079b1cec60dab5ca0dab9b26b41cdc8f1cd43a83ec3a70f1cc1cda6b1cd3581b39a6b1b360f1cd1cd86ad3503956ad359a2ce5079b1e360dab69a0db1cb930f8d8e6c1b8da69b341bc36396c983a956ad4b4d439b478da1d46ab5a689ab52d1cd8e6c356359a6a635666842
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x7c7f00ecd3e19bc40ecd3e19b9078fe40f8a83fc780fe3c01f8fc07578cdc81d5ccd83c7c1d507ec1f03e638e6a3a71cd03ce3639c6c1f0f0d69a6b3401f8f0756c873661f1e0ecb6439b303f2e41f972078f0e356c935a3c786c6cb64c6cd00ea55cd73684d73617548db93539ac6b41f0e6c8f473583acd073639b0e3596b242ea956cb93536669ad0bab44ea51355ad3450
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.l.l.r.r.l pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlllrrll pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlllrrlr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x7c7e03ad366c0ecd3e19bc41e3f40f2a0fdc0fe3c01f19b6479c38ed6873c207cf07a8756cd0f1e11f1f80eb4d9b03b3723b19cd41e3e0d5b2b403f34e6c07e78c78e601ce2e4dad14f1e1c6ad7289b36539b26ad0ba900ea55b394dd26d39a2c2e4d5b52b9450
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x7f1fc00ffc780ff60fb0003d46b9b09ae6c2ea47726e29da8e784f1e16d68839db431eb683cd39b0781b95a0f5cd81d734387cd8f8770c0fc3c63e61d8e81b7278a78da4d65a8076729b64e71617276952878d6d135cda1748dab672873639b64273c6c8f61d3660ea395a732e4d58420
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.l.l.r.r.r pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlllrrrl pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlllrrrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.l.l.r.r pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlllrrl pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlllrrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.l.l.r pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlllrl pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlllrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.l.l pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrllll pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrlllr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x79a73436ad4366b4c3cd39a1bc356a1b335a98355ad3439a73466b2d649ad1cd3668cd65a98d6875435a69ad3466ad48f34d1e38d586ccd59874d98d6686b4d359a1b2ccd635a359a6b0d65a86b4d359a3356a60ea8d956ccd3617549a9ad363668cd964d684
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrllrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.l.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1e54
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrllrllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.l.r.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x7c73878d8371cd358d9b039e1b4d8d9a1cd8e6c36583cd8e6878f0d9a6a1e38d58d9a6a6835a6c6cd1c6ac9ab2d1ab33535a0f1cd1cd86b34d46b4d8d9a361acd364d35646cd8d934d598d6686ad5a0e6c6cd1ab1b2cc6accd86accd635a1acd36686b34d6359b0e0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrllrllrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.l.r.l.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1ed39a0f2d1e38c3d61d3660e55ab4d43c785b526acb47334d4d6684d99a6b1acd3585aad648f1cd1e3686b3636686b34d6359b0d586b4d8d9a36365983ca8dab455acd352d935684
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrllrllrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.l.r.l.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1e6c7c3b860dab674a0db935b458f1b4e689cd34b641cf47388f6875a3c660da83ee0f8c760f61d8e0736d26d34b474d9359a06ce9acc6b3473635a0f61d3661e39a1ab35359b00e55cad3659a8b4dad1439b1cdb885b95a26cae539c5c9ab2c2e47c3ac7323d1cd60dab437166ca6cb4d684d99a9ad1b34d61c6ad9a218
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrllrllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.l.r.l.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.l.r.l.l.r.l.r.r pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrllrllrlrrl pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrllrllrlrrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrllrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.l.r.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.l.r.l.l.r.l.r pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrllrllrlrl pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrllrllrlrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrllrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.l.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.l.r.l.l.r.l pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrllrllrll pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrllrllrlr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrllrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.l.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1cab7167528abc785b5a26cd3668b91e38d58d964d599a1c6ad5689b2cd4d69b0b90ba93ca94d99ac6b46b4d61ab51acd8d9a26cd3533646b34d4d3566359a1d46cad4d69ac26ad35359b0ba90
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrllrllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.l.r.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x7f43e07a71cd1ce3681e71b473360e6e1cd86b4d8d9a07c783b3636683b34d473639a35603f8e639b01f9b1c81bc39b0d669ac6b360e6b1b34734d61ab4d439a6b1b361b2c6b34d4d0e6c7361b2c6cd364d1b2d4cd603f3639a07d6073639b0d9a6a369b1b346ac3669a99ab30e69c9a6acc6b341e6c7360f1e1b34d43c786cb1b34d4d0f33478cd1ccd35836599ac6cd1acd3580
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrllrllrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.l.r.l.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1fc6c78d80fe363c6c03e1f072ad969a87a371365a3ad1ce31b33426d36369b0b55ac91f0e6e0d99a6b1ad360e9b31acd1cd3586b2d90da6c6d3619acb64c0fce0ec70f9876381bd4734e6c26b4b475639663599a0739a6b1cd3583c73478e686ab5907d1d3878e60d9cd635a39a6b0378734d6366c1e368e6c365a81d4ab565a6a2ad669ac6b3471ad3526cb40
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrllrllrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.l.r.l.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x7f83f3c01d9b1dc33c6b6881f19ba479e0f5a0f51cd39a20fd07e69cd01d2ae69cd85d49d4a07f8f01f603e783c3ab51cd8e688f31d5874d6603f1c3b2c3ab1cb30ec7473581f583e0e69a69ab26ad1acd35803fb0f3c1e0f9e07c70eac01fe61d8e87a39c01e3ed0372b436729b64e785c84f1b89bc2ea4769cd0f1e13c7871b34d485ab6b459ca23ed341f41b4e68b36539699a9ab41db439e13c71c6ad48eb1ccc6ccd43a8796399a3666b0e9ac6b343569acd0d5969ac6b4d840
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrllrllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.l.r.l.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.l.r.l.l.r.r.r.r pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrllrllrrrrl pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrllrllrrrrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrllrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.l.r.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.l.r.l.l.r.r.r pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrllrllrrrl pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrllrllrrrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrllrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.l.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.l.r.l.l.r.r pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrllrllrrl pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrllrllrrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.l.r.l.l.r pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrllrllrl pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrllrllrr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.l.r.l.l pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrllrlll pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrllrllr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x7a8de13785d48ecd3cf07a87a8e7841e3f34e6c03cf0ba93a941e3f34e6c03cf0ba93a943669e69cd83d43d4734e6d0842ea55b34ed39b0787a8e69cdc842eb68b3a944f34e6dc42ee2a4eca94513a956cd3cd39a1ea1cd690bcd39a2ea93513ad34514
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.l.r.l pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrllrll pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrllrlr

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrllrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1fec1f600ff0f803799b1ccd83c786b2d6439c66cb64c3b36366878db0d961b39a3365981f8e63c6c0f3639b06e365b20f9b1cd079a68f1c6ac0e69ac734d61b1acb649b2d1b34d4d3566359a07ad0e730f5873660d69a6b4d0e672e4c6b4733356635a1b2d906eac734d346b33587358d683d61d3661e39b06b34d635a6c0f4735878e686b4d36686b34d635a6c365a80
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrllrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x7fc781e70ead41f8f03ce1d5a807d87387b0e703736635a39ad31ad01fcc3b1d0f474e03ec39c3c730739ac6b4734d600
  decide +kernel

theorem pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.r.r.l.l.r.r.l.l pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrllrrlll pass_llllrrrrrrllrrllrrllrrrrrrrrrlrrrrrllrrllr
