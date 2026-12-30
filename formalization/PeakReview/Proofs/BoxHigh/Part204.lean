module

public import PeakReview.Proofs.BoxHigh.Part203

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7953 leaves, numbered 1579910 through 1587862 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrrlrllrrlllllrrllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1e36f0e6e037370e6e078f0e746cd873636680ec6e6e1cd81ce6c7360dc7361cd3636680e6ec1e39c1b58d9a3666b0da6b1b341d8e6c3669ac3a6cc6b3436669ad1b34d81d8d98d66c39b1ac3669b1acd0d9a6b1acd86cd35078e6c371b43669ac6b360e6c6b1acd86cd350d69b1b346cb1b2d340
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllllrrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.l.l.r.l.l pass_llllrrrrrrllrrrlrllrrlllllrrllrlll pass_llllrrrrrrllrrrlrllrrlllllrrllrllr

theorem pass_llllrrrrrrllrrrlrllrrlllllrrllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1cee3e0378de078f0dd98798d9b073b0e9ac03c6db873701b9b873703c7c1cd8d9b0e6c6b00e6ee0737606e4dc58ed1b89cce39076364d6723cc6e1b63590dad0798db436b1cb30ec7361b34d60e59a6ad35835a59b2c6ccd35a1c1cdd83c73836b1b31b334733636683b1cd1b335874d636686acd4d66c0e9ac6cd1cd3586b4d8d9a1b34d8d668d5a80
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllllrrllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x6dc39bb03cf06cf61d3b06e3c6d9a01b3c7373341bc3b1b6039bb073760766c36718e66c6ac8dac6cd1b33601f1e0dc6ec3b1b43761d3580e786ec3a6c371cd078e70dc7360d9ac6cd1b34d600
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllllrrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.l.l.r.l.r pass_llllrrrrrrllrrrlrllrrlllllrrllrlrl pass_llllrrrrrrllrrrlrllrrlllllrrllrlrr

theorem pass_llllrrrrrrllrrrlrllrrlllllrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.l.l.r.l pass_llllrrrrrrllrrrlrllrrlllllrrllrll pass_llllrrrrrrllrrrlrllrrlllllrrllrlr

theorem pass_llllrrrrrrllrrrlrllrrlllllrrllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x6f43c3b1b89cce36479c35c36b686d3620e9e1da35c46ee0ecf073381ad36967283766e0771e0f1c6b5a06f8e0f31ad9a73406b68b4da9639c6e1b1b526b4d9a3390738e36935a7345c8e66ad686d39a2736370da36a436b03c7874eb683cd37078e36837670798d9ac06f383cc6b5b40f473ac0d9c5c9b58b1e33635a4d666a07a39d60dc78da0e66b351ad34c6b34d46cd366359a0f34d1cccd86cd3661b6366359b072cd35a6b00d5ab459b2c6d2ce5369a6726cb0e36a4d69acd1720
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllllrrllrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.l.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1bce0f31da0f46ed3700dc59cb1ce38d9367345a0d71c9ad8b1db0d7139e1c6d486d43b4e686cf0e1b8f0dad0d66cd11dc783c71ab5a0e5b34d9b06cd8e6c3606ad36a59ca1b4b394d69cd1726d4b0e0e6f8e0737606b5b4369cc4e6c6e1b1b588f34d86e38da1e38d58d5981d9e0f1c70e66ad686d39a30f31ad6686e58d99b0395a6d4b3581e636cd390dcd346ccd83b1cd61cd3660d69a99c9b2c6ccd366839b1b1b1b26b3346cd358d9a1ad680
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllllrrllrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.l.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x74f379c0e7cc03cde60de078f0f8e1b36d06b5a7360e6c7387074f34e6c0f363706e38d5ad0039dc781bc6f03c786ee383cc6cd5839d87636600
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllllrrllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.l.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.l.l.r.r.l.r pass_llllrrrrrrllrrrlrllrrlllllrrllrrlrl pass_llllrrrrrrllrrrlrllrrlllllrrllrrlrr

theorem pass_llllrrrrrrllrrrlrllrrlllllrrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.l.l.r.r.l pass_llllrrrrrrllrrrlrllrrlllllrrllrrll pass_llllrrrrrrllrrrlrllrrlllllrrllrrlr

theorem pass_llllrrrrrrllrrrlrllrrlllllrrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1bd0de0f3637a078f0d9a9b36078e3c67391b8ed1b8836763647b0ec781ace59a07c78399b3c6c8de1dc350366ee0f386ce0f98763ada01e375b039bce0365a6d2c6e369366c5c803cc6e6c78d81f46e1cdd80e7b06e1b3963c726cb4073cde0de80f3e60dc1e38ec6a78da474ec3ad8738c01b3636734368dad1395a6acd9619c8f874c73781ad3659ca1b35369b2c3878d939c5c8eb87326cd8db10dac3572b440
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllllrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.l.l.r.r pass_llllrrrrrrllrrrlrllrrlllllrrllrrl pass_llllrrrrrrllrrrlrllrrlllllrrllrrr

theorem pass_llllrrrrrrllrrrlrllrrlllllrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.l.l.r pass_llllrrrrrrllrrrlrllrrlllllrrllrl pass_llllrrrrrrllrrrlrllrrlllllrrllrr

theorem pass_llllrrrrrrllrrrlrllrrlllllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.l.l pass_llllrrrrrrllrrrlrllrrlllllrrlll pass_llllrrrrrrllrrrlrllrrlllllrrllr

theorem pass_llllrrrrrrllrrrlrllrrlllllrrlrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x73cc3b1b343c6d86d35839a69b1b31acd1acd8d60d9ab1acd1b3361b33636686b34d66c0d99ac6cd1b34d61acd8d9a1ad363668d583a6c6cd1cd3586b4d8d9a1b34d8d668d9686b36364d58d59a0d66b345a6cb1ab33535a0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllllrrlrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1ce73cc1e39d80de1cdd81e70d9cb0d9ab1acd0ec6cd1b336039bb07370763668d99ac3a6b1b341e36c369ac3a6c6cd0d99b1ad1b34d80d9b8e6c371cd07370e6e0e6b1b346cd3607370f1b0d9a6b1acd839b1ac6cd86cd3503734d1e34d586cd363661cd8d66359b06b2d358d9a6b06acd353668d669ac36b41acd8d6359b0d69a8d66c6c9c1acd8d68d69b0d669b2359b1b31ab0d9a6a6c6cc0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllllrrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.l.r.l.l.l pass_llllrrrrrrllrrrlrllrrlllllrrlrllll pass_llllrrrrrrllrrrlrllrrlllllrrlrlllr

theorem pass_llllrrrrrrllrrrlrllrrlllllrrlrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x6e6f381cde700f1f0770e64d71b48f386d8735a369a603e1b70798dab6839cd34738e4d83cc6cd61b3635981bb3c0f8e1b3560e798763668369cd1726cb1cb34d9359a039ce760f1ce81b70e6ec0f31b3586cd3661d8d98d66c073760e6e0ec6cd1b3361b3636683c6d1b35874d8d9a1acd8d6359b00f1b49b362d1b5b439c4f1c71b521b51ab95a26d4b394d599a6b0e3691b99a39a6c359a6b0d9a6b1acd0d5a6b360d966b1b34d870d9a6b1acd86b51ad3520
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllllrrlrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1bb0ec6e6ee0739e600ddc1e783678e74371cd803c7873b43b4d8738e0e76781f1b60f1e1b501f30ec76d0378763734e680d7166cb1cf0e369369b25c81bb0ec6e6c7340dd87639ac0f1e1b586ada27363668e36478e356365a98d59a6a0db4e6c1b8f0e1e38d5a8d69a91b9a68e69ac359a6b06ad3659a81e3c3c6da721b968e66c1d8db0da6b03761d8e6b06ec3b1b3078e3563564d99a8d99ac6cd03761d8d9a1ce8e6c1b34d63668d669ac1b34d98d668d66c6b0d9a6c6cd00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllllrrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.l.r.l.l.r pass_llllrrrrrrllrrrlrllrrlllllrrlrllrl pass_llllrrrrrrllrrrlrllrrlllllrrlrllrr

theorem pass_llllrrrrrrllrrrlrllrrlllllrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.l.r.l.l pass_llllrrrrrrllrrrlrllrrlllllrrlrlll pass_llllrrrrrrllrrrlrllrrlllllrrlrllr

theorem pass_llllrrrrrrllrrrlrllrrlllllrrlrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x75c3998e66d46b688f31ada1da73439a6e1c0d672cd0e569ad8b369618e69cd871b26ad68b46e3c36b4359b344d9b1b361c6d486d46ad5a23a769ce079b1b83c71ab5a06ee3c0f8e1b3669a81ab68b4da9639b1ce1c6d49ab33906e3c38da935a6cd172399ab51ad39a31cd34d8d90dac1ccd9a6cd0d9b1cd1b0e69c9ab1ab30dc6ac6b346ccd8395a6acd60da966b1acd3587035a6cb350
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllllrrlrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.l.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x6ce2e4da963c71b1b689b4e6c3390d8dad1395a6ad68b369619c8d6b4e68734e6c38736370dac356b446e6c7360dc786d683c786cd351b34d4e06b4da59a86cb3535a6cd1726cb0e1b363668e36a4d5968d9669b26b3436a356ad10
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllllrrlrlrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.l.r.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1b9be3c0737700dc7c1dc783c71b58399ad366c1cd8e6c383e31ad9a7341ce6c7239c7346ac03e1bc1f18d6cd8e6c0e73639a1b8e68d9683ce1b39a6a1b356359a06ee3c0f8f06cd9a6a0e798768e66c0e6c6e1ab51ad36626cd3536364734d363566359b00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllllrrlrlrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.l.r.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x7e61e63ada07a379b1b8039bcf01be606b8da4da6e19c8ece686cf0c78f0da8d5ad1039f306f079a7360dc786d4371e1ad36686cd366c383b8dc1e38d69b341ccd9b1b360d9cc78d86d6807c70d6b4e68373639b0736370dac0e9e6c736079b1b8371c6cd366c035ad166cb1b34e6c38da4d69b345c80
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrlllllrrlrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.l.r.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.l.r.l.r.l.r.r pass_llllrrrrrrllrrrlrllrrlllllrrlrlrlrrl pass_llllrrrrrrllrrrlrllrrlllllrrlrlrlrrr

theorem pass_llllrrrrrrllrrrlrllrrlllllrrlrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.l.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.l.r.l.r.l.r pass_llllrrrrrrllrrrlrllrrlllllrrlrlrlrl pass_llllrrrrrrllrrrlrllrrlllllrrlrlrlrr

theorem pass_llllrrrrrrllrrrlrllrrlllllrrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.l.r.r.l.r.l.r.l pass_llllrrrrrrllrrrlrllrrlllllrrlrlrll pass_llllrrrrrrllrrrlrllrrlllllrrlrlrlr
