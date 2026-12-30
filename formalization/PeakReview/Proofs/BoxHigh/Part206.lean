module

public import PeakReview.Proofs.BoxHigh.Part205

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7696 leaves, numbered 1595433 through 1603128 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrrlrllrrllllrlllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1e3c39f1f01f86f039e1ce8e6b0e71cd01cef0e6c0f3639b078f0e69b1b3403e1e37370e6e01bb0ee1b9b1cd806e3761d8d9873a39b03c73a1e39b06cd366359a359b1ac0f1ce1b8e686b36358d69b07358d9a3669b0d66c6c83c78738da39a6c1b8e68d9b0d66c6cd06cd8d9b0d9a6a359a6a6b00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrlllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.l.l.r.r.r pass_llllrrrrrrllrrrlrllrrllllrlllrrrl pass_llllrrrrrrllrrrlrllrrllllrlllrrrr

theorem pass_llllrrrrrrllrrrlrllrrllllrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.l.l.r.r pass_llllrrrrrrllrrrlrllrrllllrlllrrl pass_llllrrrrrrllrrrlrllrrllllrlllrrr

theorem pass_llllrrrrrrllrrrlrllrrllllrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.l.l.r pass_llllrrrrrrllrrrlrllrrllllrlllrl pass_llllrrrrrrllrrrlrllrrllllrlllrr

theorem pass_llllrrrrrrllrrrlrllrrllllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.l.l pass_llllrrrrrrllrrrlrllrrllllrllll pass_llllrrrrrrllrrrlrllrrllllrlllr

theorem pass_llllrrrrrrllrrrlrllrrllllrllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x73743c738369b31acd1acd3583b1b346ccd873635a1b34d6359a0e6b1b34734d86b363646b4d8d9a3560f1cc7361acd8d91cd363668d586cd353635660d69b1b3471b26acb46accd4d9a0d669ac6b361acd46b34d931b2cd351b33534d98d6686ad5a0d9a6a6c6acc6b361acd8d61acd36686b34d6359a360
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrllrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x78f0da8d69b344d9a6a71b239a6c6acc6b3435ab43569ab3513569ac6b361c6d48d99b1ad1ad361acd351acd8d98d86cd3534d983572b4395a6b2cd44
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrllrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1f0de0dc9b2c7637139e19c8399ce473c3b6873886d60e7687673439e1c1e3b4e6c0dcd8e61e38d581cad35ad166cb06e2cda963c7871b526b352e43839bb0737981d9cd0e7870f1c6d1acd48dcd3473361b34d607636b683734e478e383b86d61b6359836a59a9ab2d3581d8dcb436b1acd0ec7346ccd835666a6b46b34d60e69b1ac9acd1acd8d61ab5a0395a6ad59a8b4da960d69b2cd45a6d4b1ce2e4d963669a6c9acd0e36b13569acd85c870
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.l.r.l.l.r pass_llllrrrrrrllrrrlrllrrllllrllrllrl pass_llllrrrrrrllrrrlrllrrllllrllrllrr

theorem pass_llllrrrrrrllrrrlrllrrllllrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.l.r.l.l pass_llllrrrrrrllrrrlrllrrllllrllrlll pass_llllrrrrrrllrrrlrllrrllllrllrllr

theorem pass_llllrrrrrrllrrrlrllrrllllrllrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x6ec3b86e6c7360379e07c70d9cb03c78738d6366c1b8da366c359a6c86cd8d9a3658d9a6a6878e3666a3669a9b0d59a6b0373639b078dc39a6c6cd06e39b0d9a6a366c6c9ab0739a6c8e6c731ab0e69a69b306b363668d58d9668d666c35666b1b340
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrllrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1e3c39f86f01f86dc0f1e1ce39a39a6b01e3cd8e6c0dcd8e6c1e3c366c6c80dd87637370e6c06ee0ee1ce6c734073c39d1d358738e683c7386e39b06ccd8d68d9a6c0dc7361b8d86cd36359a1b34d6359b0d9a6a0f1e1cd358d9a1b8d8d9b0d9a6a1b363668d58d96680
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.l.r.l.r.l pass_llllrrrrrrllrrrlrllrrllllrllrlrll pass_llllrrrrrrllrrrlrllrrllllrllrlrlr

theorem pass_llllrrrrrrllrrrlrllrrllllrllrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.l.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x7e1bc0e7873e383cc6e3560e761d8d980f1e1cec3b1b343c746cd606f0ec6d0dd874d8399b1acc6b361acd8d603737439b81e3c3c6d1b361cd8d681e3e0e6c6cd1cd360dc73473361ad3636680f3c1cda6c86ce66a39a69b0798d9ac3669ac1b52cd4d99a6b0734e68ce4d596359a6a6cd0da86b34d63668d669ac35a6cd0d669acd1874d98d668e6c6b0d69b1b343669ac6b346b350d66c6c9ab1ab340
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrllrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.l.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1e39f86dd803e1d8dcdc39b00d9bb0ee1b9a720de70798e6c0737c7039cec0dcd39a1e3c3878da35635647358e5a68d666b01ce760f1ce8372d1b4d361acd3586cd358d9a0f31b3561b34d9876366359b06ccd3668d9a6c073c3761d3661ce39a0f1ce878e6c1b34d63668d9a6b03c7361b8e686b34d6359b0736358d69b0d669a80
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrllrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.l.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.l.r.l.r.r.l pass_llllrrrrrrllrrrlrllrrllllrllrlrrll pass_llllrrrrrrllrrrlrllrrllllrllrlrrlr

theorem pass_llllrrrrrrllrrrlrllrrllllrllrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x6e379e07c78366f0ec6d6d03761dc3734d006f8f03e3e06e37987636686ec3a6b003c73e3e01e39de1cdd0073c731bb0ec6e039bb07379c06ce535c9b8b039bb81cdf1c06e364e717236b6873626e393635641d8d8db46b688f3c1cda86cd58e69a60d5cad0366ee0f387369a0de61d8d9a0737c60f1cec0db46b689b4d3391b3563598d99a078e760f1ce0e6b1acd1b3361b3358d9a0f31b361b34d61d358d6686acd635a6c00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.l.r.l.r.r pass_llllrrrrrrllrrrlrllrrllllrllrlrrl pass_llllrrrrrrllrrrlrllrrllllrllrlrrr

theorem pass_llllrrrrrrllrrrlrllrrllllrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.l.r.l.r pass_llllrrrrrrllrrrlrllrrllllrllrlrl pass_llllrrrrrrllrrrlrllrrllllrllrlrr

theorem pass_llllrrrrrrllrrrlrllrrllllrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.l.r.l pass_llllrrrrrrllrrrlrllrrllllrllrll pass_llllrrrrrrllrrrlrllrrllllrllrlr

theorem pass_llllrrrrrrllrrrlrllrrllllrllrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x7c78371b8e68e66c0e787336366c1e36366c359a6a0f8db078f0d9a6a1e38d963669a9a0e6c6b46d361acd351acd8d93561b34d4d3661b34d4d3598d6683c731e361ad363668734d63668d96a1b36364d58d59a1b36364d58d9668d99b06acd358d9a3669ac0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrllrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x737c7c03c73e3700de3c760f61d3606dd839b83ac6cd1b33586cd636681cdd0e6e0e9ac6cd1b34d60e9b1b347363586b4d8d9a06cdc7346cd839b87361b34d8d66839b1cd86b34d91b363668d580f8f06cdd876361ba39b01b3747361b8e6839ce1e3986cd8d6359b01f87839e1b8da366c0e7873363668736366c3669a81d8db0da6b0e9b1b34359b1ac6b4d83666b1b346cd3586ad364359a6b1acd86ccd46cd35360e69ac6cd86cd351acd35361b2cd3580
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.l.r.r.l.l pass_llllrrrrrrllrrrlrllrrllllrllrrlll pass_llllrrrrrrllrrrlrllrrllllrllrrllr

theorem pass_llllrrrrrrllrrrlrllrrllllrllrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.l.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x6f839bb03e37073c359b341e3c3669a8e6c6cc6c1e6c723c71ab0e66c6acc0f1e6c73606e6c7343c71ab50763734d0dac6cd0734d9b0ce4d5963659a6a6b340ec6e69a1b9639a68798db0e69ac1b34d4d366359a359b1ac1e335635668d99b0d666b1b34359a9acd80e6ec1cdc1b6366359b0d9b1ad07639a399ac3a6b1b34359a6b1acd81d358d668e69ac359b1b343669b1acd1b2c0da96729ab2d35866c9acd9a2d1b34d8d668d8d69a935666a0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrllrrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.l.r.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x6f8f03e3c1b8d9b1b340e7c6c1d9a3c71ab039b1cd86d46ad689b34d938d91cd8e6356356636668366b4d9b073639b0e1cd8e68d58d69a91cf0d99a8e69a9b0d59a6b06b4d59a839e1b34d4736364d5872d4d3661ccd366359a1b2d358d69b06acd353668d9a6b0da83c758763661d8d8d9b06b3358d9a3669b06cd358d668d669ac359b1b341acd8d6359b0d9a6a359b1b26ac0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrllrrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.l.r.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x770de39dc73603e1e37334039e3c79a683761d8da073760e6ec0ed8e6878e365873356356686d63668d99b00f8f06cdd8763686e8e6c06cdd874d86e39a0e6e1e39c1b358d9a3669b00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrrllllrllrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.l.r.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.l.r.r.l.r.l.r pass_llllrrrrrrllrrrlrllrrllllrllrrlrlrl pass_llllrrrrrrllrrrlrllrrllllrllrrlrlrr

theorem pass_llllrrrrrrllrrrlrllrrllllrllrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.l.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.l.r.r.l.r.l pass_llllrrrrrrllrrrlrllrrllllrllrrlrll pass_llllrrrrrrllrrrlrllrrllllrllrrlrlr

theorem pass_llllrrrrrrllrrrlrllrrllllrllrrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.r.l.l.l.l.r.l.l.r.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x6f0ec72377079e0d9c0d5cad0d66a6cb9369618e71b49b4e68b91b8d5ad0da736139b1cd1b1b21b51ab95a239e781f1b839e1ab5073b8e43cb4733606d39a2d36a58e69a71b26ad06e3636d139a6c9723c71ab1b2cc6accd436a1e38d9639a6a68d599ac3669ac6cd0d5a6b343659ac6cd361c0
  decide +kernel
