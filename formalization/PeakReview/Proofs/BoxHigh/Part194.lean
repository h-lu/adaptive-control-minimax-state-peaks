module

public import PeakReview.Proofs.BoxHigh.Part193

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7738 leaves, numbered 1503732 through 1511469 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrrlrllrllrlllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x7b0ec739b873603d8798d9cb03678e70dc7360737439b83a6b1acd1b34d60739c3c6c3669a6b239b1ac6cc6b2d0738d9b1a8e6c69b2c3659a6b036f0e6e078f0dc7361ccd607c36c39b1ac6cc371b1b31acd341b39b1a371a6cb0e59a6b0736366c39a6b0d9a6c6cd0d9a6b1b346cd350d669a66acc3659a6b1ac0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrlllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x6cf61dc3673760e73806f383e3c1b8f1cd1b3403c7378f807c3b1b6c73601ce6f0737603c6dc1cdcc36c6cd0ec6d1ccd6036e1cdc1d8db0d9a6b0e9ac6cd073b0da6b0e6c6cd0d99ac6cd1b34d80d9cdc3c7307370e6c39b1b34734d81cd8e6c39a6c6c8e69b1b26cb00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.l.l.r.r pass_llllrrrrrrllrrrlrllrllrlllrrl pass_llllrrrrrrllrrrlrllrllrlllrrr

theorem pass_llllrrrrrrllrrrlrllrllrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.l.l.r pass_llllrrrrrrllrrrlrllrllrlllrl pass_llllrrrrrrllrrrlrllrllrlllrr

theorem pass_llllrrrrrrllrrrlrllrllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.l.l pass_llllrrrrrrllrrrlrllrllrllll pass_llllrrrrrrllrrrlrllrllrlllr

theorem pass_llllrrrrrrllrrrlrllrllrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x7d836e83e3c1ce371b1b21e3366639a66a1d8d9a359a0ec6e6c721ce698da69aa1d8d9a359a1cd8e4d6698d9a66a8d566a359a683cc6cd46b4d61cd361aacd4b51ab4d6358d935960
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x78de39b80dce478dc365a83b1ce6c7341b3968e69a6a8371cd86cb51ccd39a4c6b478da3668d54e696a6350f1f06e368e6c6b41bc39cc371cd836669a6cd21b34e64cd65aa61b8e68e69b1a8e66c6a6cb0d9666a1acb59334b55690
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrllrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1cf8f0378de078f0dd8763661cec3a6b00e6f86dc06db87360f1e1ce3668e69a037873781e3734e6839b46e4c3ce1b3961b358d66073e3c0f8e1ce365a839b986d636683c6d86cb51b34d9361b4cd1ccd36366359a0736d0d9b0ec6d1ccd83669a6cd343666acc6b46ccd8d686b2d641cdd0e6e0ec6cd1acd86cd8d60ec6d1b361cd8d686b36358d6683a6b1b34734d1acb51b34d8d4d580
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrllrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x7c3ec0ec739bc1ce7601ce6e1e370378737073635a39b31ad01e783678e74371cd80dc6f0e6c371b41ce70f1cc366b1ad1b34d00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.l.r.l.r.r pass_llllrrrrrrllrrrlrllrllrllrlrrl pass_llllrrrrrrllrrrlrllrllrllrlrrr

theorem pass_llllrrrrrrllrrrlrllrllrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.l.r.l.r pass_llllrrrrrrllrrrlrllrllrllrlrl pass_llllrrrrrrllrrrlrllrllrllrlrr

theorem pass_llllrrrrrrllrrrlrllrllrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.l.r.l pass_llllrrrrrrllrrrlrllrllrllrll pass_llllrrrrrrllrrrlrllrllrllrlr

theorem pass_llllrrrrrrllrrrlrllrllrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x7e3e03f0fc073c39f1e06f1e0e786e368dc6c07378e0de3478cd9600fe1f01fa1e0f871e368da6b0e69b00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.l.r pass_llllrrrrrrllrrrlrllrllrllrl pass_llllrrrrrrllrrrlrllrllrllrr

theorem pass_llllrrrrrrllrrrlrllrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.l pass_llllrrrrrrllrrrlrllrllrlll pass_llllrrrrrrllrrrlrllrllrllr

theorem pass_llllrrrrrrllrrrlrllrllrlrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1cde3780dbc39b078f0e71b1b303b1b6c721b96366839b8737074d6359a39a6b0736366c39b1ac3669b1b21cd8d6364d6698d669a6a873634d963659a359a0f1e1ba39b0e71b06e39b0dc6c3669ac6b341b8e68d9a359a6a359a6a6ac1e33658d9668d6686cd358d663669a3669a9aa355a6b0d669a0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrlrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x7c3e0ec6e6ec1cdd80739bb0739c0de1cdc1d8e6c3669ac3a6b1b340770d9ce70f1cc0d9e398d9a1cd8e6c39a6c6a039f1e07c7839e1bb0e9b0dc73407378dc0df0db078f0e66c6c81f0de0f1b69a1b58d9a1d8e68d99ac0de61d8d9b073b0e9ac1ccd58d59a359b0d66c6b40e761d35873636686ccd63668d9a6c1b34d63668d9a6c359b1b3039b87361cd63668e69b07363668e69b0d69b1b21cd358d93658d96680
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.l.l.l pass_llllrrrrrrllrrrlrllrllrlrllll pass_llllrrrrrrllrrrlrllrllrlrlllr

theorem pass_llllrrrrrrllrrrlrllrllrlrllrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.l.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1b39a68e69a6c359a6b0d9a6b1b343666c6cd1b34d8359a6b1b346cd361acd8d9a0d9a6b1acd1b34d46cd353560
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrlrllrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.l.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x6f86d83c786e39a399ac0f1e1ccd6366c1b8d8d9b0d9a6c8373639b078dc366c6c86d8e68d99a3669a9b039b1b34734d86b3636686b363668d961b34d4d6356686cd3535635668d99b0371cd1b361b34d8d9a1cd363668d9a6a1acd8d9356356686cd8d98d58d9668d99ac1b334d8d98d66c359b1ac0d9b1b346cb1b335361ab34d61ab34d636686ccd8d68d9a6c1b3358d9a3669b0d66c6cc0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrlrllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.l.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.l.l.r.l.l.l pass_llllrrrrrrllrrrlrllrllrlrllrllll pass_llllrrrrrrllrrrlrllrllrlrllrlllr

theorem pass_llllrrrrrrllrrrlrllrllrlrllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x6ce73cf01e39f1c039b873760770d9cd8e6c0d9cd8d9b073639b0d9b1b303e3c1b8e6c6cd0738d9a6a39a69ac039bb0737981f1e0dc6cd8d9a0e786cd351cd8d93560de3478cd58733636607636e39a0e736391e363560ee1ce586cd8d66839b1cd1b34d46cd35361ab34d61acd358d6680dc6e3c6d83761d8e681cdd83c73a0dcc733561b34d61b4d6359a078e74371cd836c6cd1acd86b363583b1b346b361b363586b34d6359b00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrlrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.l.l.r.l.l pass_llllrrrrrrllrrrlrllrllrlrllrlll pass_llllrrrrrrllrrrlrllrllrlrllrllr

theorem pass_llllrrrrrrllrrrlrllrllrlrllrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.l.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x7c36e0ec6db1cc1b9a68e69ac1d8e6b0d9a6b0379c1e6366b073b0e9b3078e3658d969a35669ac359a6b1b340e761b6366878da366c1acd358d668d669ac1b34d98d66c359b1ac3669b1b340
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrlrllrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.l.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x78f0e7c781f1e0e786e39a366c07378f036e39b078f0d9b1b300de1d8dcdc39b01bb0ee1b39b1cd01b8dc7361b8e6839b8739873635a3669b039ce1e361b34d8d9a1cd358d9b0d9a6a0e786cd8d9b0736366c3669a86cd8d9a3563659a03761e783673639a06f3c0f8c6e356078f0dc6c6cd83c6c6cd86b36364366c6cd1b3351b34d4d83c71b34d46cd35361ab34d60739b1cd83c6d86cd8d9a0e6c7361b34d46cd353560d9cd351cd34d5872cd3660d9b1b31ab1b2cd1accd61ab34d636680
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrlrllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.l.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.l.l.r.l.r.l pass_llllrrrrrrllrrrlrllrllrlrllrlrll pass_llllrrrrrrllrrrlrllrllrlrllrlrlr

theorem pass_llllrrrrrrllrrrlrllrllrlrllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x6f3c0f8f06e3c7378f01b8ec6d68039f1e06f1f039e1bb0ec73437473600
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrlrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.l.l.r.l.r pass_llllrrrrrrllrrrlrllrllrlrllrlrl pass_llllrrrrrrllrrrlrllrllrlrllrlrr

theorem pass_llllrrrrrrllrrrlrllrllrlrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.l.l.r.l pass_llllrrrrrrllrrrlrllrllrlrllrll pass_llllrrrrrrllrrrlrllrllrlrllrlr

theorem pass_llllrrrrrrllrrrlrllrllrlrllrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.l.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x78f0e7c781f1e0dc6e36366c073e3c0de36878f0d9a6a03787636d8e6c06ec3b8739a681b3c731b8d839b87361cd358d66c0e6c7361acd8d91b363668d5839e1b3636687363668d961b34d4d6356680dd8770e7363906f383cc6cd6073c366c6cd0e6c6cd1b34d4366c6c9ab1ab343c66ac6acd1b33606e6c7360f1b86cd350dc7346ac6cb343672c72d361acd3583669a9b1acd1acd86b363580
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrlrllrrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.l.l.r.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1f1e0dc6e3c6c374736039e1ba39b0dc7341e39c371cd0d9b1ac6b36037c36c1e3c371b47336078f0e66c6cd0d9b1b361b34d40e761d3661ce366c1b3358d9a3669ac1b34d63668d9a6b0d66c6cd06b34d6359b0d9a6a359b1b26ac1cd8d6366c359b1b2359b1b31ab0d9a6a6c6cc0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrlrllrrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.l.l.r.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x78e6f1f00de1d8db639b00e73760e7381bc39b83b1b61cd35874d6359a07370e6e0ec6cc6b361cd8d60e746cd873635a1b34d6359b01b3c7361b8da0e6e1cd8736358d66c0e6c7361acd8d9a1cd363668d9680
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrlrllrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.l.l.r.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.l.l.r.r.l.l.r.l pass_llllrrrrrrllrrrlrllrllrlrllrrllrll pass_llllrrrrrrllrrrlrllrllrlrllrrllrlr
