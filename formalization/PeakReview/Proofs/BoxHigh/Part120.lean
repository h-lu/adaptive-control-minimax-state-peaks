module

public import PeakReview.Proofs.BoxHigh.Part119

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7794 leaves, numbered 930078 through 937871 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrllrlrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1ab5a2ce535a6d2c738d6d139a73617216d49cad356a59a8b42e4d5b52ce516366ad9a1cd39a273639363564738d58e598d666c1b5686d4ad3569ac26cb4d635a6c38da91b33635a35a6c3669a8d66c6c9c3669a9a6a1b51cad35659a89b2d2d356359a6b0cda90e36ac4da95a6ad352e4d585c8d9a6a69ac6b346b34d61ab4d91b34d8d9a386b34d4d3551acd334d54d46a9b52cd4d649ab2a8b572a4d5552
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1fd0dc0f8d1f0e3a6a6b1a83d91d43f187636878da1cd34d56358d51b658e699a35668d6935946cd2ad546aa8f87c1f18d9b28d9a6a39a9a1cf343a9ac39c6c39669ac6b1a8738da364d65356999a1ccd539526ab34d334d54a399aa6ca956aaa8
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x6b34d4cd93568d5a68cda93554d54
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x6e36698e69a6a8d59a8d669a3569a63559a9a6a6a8d55a8
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1d8d9a3666c39b1ac3669ac6b2359b1ac6b346cd30d69a6a6a9aac3659a6b1ac3659a6b1ac6a359a6a69aac6ad1ac9acb0
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrrllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x7c7839b363668366cd351cd8e4d583cc6cd586cd3660d9b1b26ac6acd1b3361b33635a0e6c7346ccd46cd35346acd35872cd358d9a1acd358d66c0e669a6cc6b346b34d61acd8d91b34d8d668d960e9b31acd1cd3586b4d8d46cd358d936586b2cd3583669b1acd1ab1b34d49ab3351aacd4d0
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrrllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1bdc1e7837363641be30f31cd80e6f8f01cdd81b9b1cd8371cd86cd350e6c7346cb1b34d4d0e6cb1cd34d1accd6039bcc1ce741b669a8e69a6c39669ac3669ac6cd07c6366cb0d9b1acc3b1b31acd835666b1b346cd360366ec3a6b0dc7341e39c3c730d99ac6cd1b34d078e70e6c3669ac6a39b1ac6c9b2c0f1e1b3636473363668d586cd353635661b34d8d598d66c1ab3358d68d69b06ccd4d358d668d669ac359b1b21acd358d66c3669a8d669a9a1acd8d6359a3666359a6a68d566a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.r pass_llllrrrrrrllrrllrlrlrrrrllrrrl pass_llllrrrrrrllrrllrlrlrrrrllrrrr

theorem pass_llllrrrrrrllrrllrlrlrrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.r pass_llllrrrrrrllrrllrlrlrrrrllrrl pass_llllrrrrrrllrrllrlrlrrrrllrrr

theorem pass_llllrrrrrrllrrllrlrlrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.l.l.r pass_llllrrrrrrllrrllrlrlrrrrllrl pass_llllrrrrrrllrrllrlrlrrrrllrr

theorem pass_llllrrrrrrllrrllrlrlrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.l.l pass_llllrrrrrrllrrllrlrlrrrrlll pass_llllrrrrrrllrrllrlrlrrrrllr

theorem pass_llllrrrrrrllrrllrlrlrrrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1b4d334d5635354b5952
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x6cd358d64d9636699a35568d5a4d65359a694
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrrlrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x6b36364d58d598d66c359b1ac35a6c6cd0d669ac6b361ab0d66c6c9ab1b2cd0d66c6a6a9b2cc6ad0d95a9ac8
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrrlrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1cf3639b03cd8e6c1e3c366c6c83c79b1c879a68e66c0dc7346cd86b34d91ad363668d586cd3534d5986cd3534d598d6683c78734d636686e368d9b0d9a6a1b363668d58d99a9a1e38d58d9a6a68d599ac1b2cd358d9a359a6b03c786cd351b34d4d1b2cd3586cd358d9a1acd358d66c1ab3358d68d69b0d669a83b1d874d61d3636686b34d635986ccd635a35a68d669a1b34d635354d9660d99b1ad1ad361ad351acd8d931b2cd351b2cd35350
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.r pass_llllrrrrrrllrrllrlrlrrrrlrlrrl pass_llllrrrrrrllrrllrlrlrrrrlrlrrr

theorem pass_llllrrrrrrllrrllrlrlrrrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.r pass_llllrrrrrrllrrllrlrlrrrrlrlrl pass_llllrrrrrrllrrllrlrlrrrrlrlrr

theorem pass_llllrrrrrrllrrllrlrlrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.l.r.l pass_llllrrrrrrllrrllrlrlrrrrlrll pass_llllrrrrrrllrrllrlrlrrrrlrlr

theorem pass_llllrrrrrrllrrllrlrlrrrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x78f83e386d9a6a1cd53966874d635837c61e6399aa1ba39a1cd8e4d53659a3568d643747351cc9ab4a6b3534d4d50
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1be3e03f0f81b3747361ce36037c707c6399b2c0e6ec1cdc1b58d668d666c366c6b41e636b0e69ac3a6b1b34359b1ac6b341d366359a39a68d69a6a359a6b1a9aa1cd8e6359639a69a68d5668366ec3b1b30dc7360739d0f1ce0d9a6cc6b346b34d6078e70f1b0d66c6b1ac8e6b1b346d346b34c1b8e66c6a3c6c726b2c39669ac1accd63668d9a6c359a6a35a6c6c9aa3659a6b0d5669a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x7e3c0f8f0737c70798e6ac1bb0e9b300fc7c07c78366e39a399a03ec1be6079b1cd83e1e1b4d8d9a0f1e1b34d46cd8d93560f34d1e33561cd34d981d8f8d8e6c0f3639a1e370d9a6a0ee1b9a686d639668366c6cd86cb46b34d4d1b2cd3586cb34d636681dc3734d0dcb1cd34d0ec6d1ccd60d9a6a69b31acd1acd358371c9ab1b2cd1b3361accd8d686cd358d6681cdd0e6e0da6b31acd1b34d60ec6d1ccd873635a1b34d63590e6b1b346d346b2c6b4d35340
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x73c3b1f1e3cd8e6c07b0ec79601bd8770f34d07b0ec6d037ce07376079b1c8f1c6cb0e69b1ab30db1acc6b3601e7837b0ec6c3c7340de8e6c371b07370e6c366c6b1ac80
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.l.r.r.r.r pass_llllrrrrrrllrrllrlrlrrrrlrrrrl pass_llllrrrrrrllrrllrlrlrrrrlrrrrr

theorem pass_llllrrrrrrllrrllrlrlrrrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.l.r.r.r pass_llllrrrrrrllrrllrlrlrrrrlrrrl pass_llllrrrrrrllrrllrlrlrrrrlrrrr

theorem pass_llllrrrrrrllrrllrlrlrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.l.r.r pass_llllrrrrrrllrrllrlrlrrrrlrrl pass_llllrrrrrrllrrllrlrlrrrrlrrr

theorem pass_llllrrrrrrllrrllrlrlrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.l.r pass_llllrrrrrrllrrllrlrlrrrrlrl pass_llllrrrrrrllrrllrlrlrrrrlrr

theorem pass_llllrrrrrrllrrllrlrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.l pass_llllrrrrrrllrrllrlrlrrrrll pass_llllrrrrrrllrrllrlrlrrrrlr

theorem pass_llllrrrrrrllrrllrlrlrrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1d8f3639a0f34d1e34d583cc6d61b4d660d9b1b26ac6acc6b361acd8d60f1e1b34d46cd35346cb34d61cb34d636686b34d6359a0e69a6cc6b346b34d61acd8d91b34d8d93560e9b1b34734d1acd351b34d8d4d51acb3350d69b1b3471b26aad1ab4d0d599ac6b46b4d86ad351acd8d9386cd334d46cb3353586ad4359a669aac6b1ac9aa6b2c8
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1e69a3c6c6ac39a69acc369acc6b343659a9ad360d9666a6b46b34d61c359a6b1acd86ad46b34d48d9b1ac6b361b34d46b34d9361b2cd358356acd4356b459ca6acb53584d9669a9ad1acd3586d46ad688d99a9a6b1acd1acd3586b363646cd363668d86b34d4d35660dcad0e569acd4b4d584
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrrrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x6d62ce5359ca6b935a585c9ab95a2c2e4d5cad16366c6b26b3346ccd635a1b51acd6689ad363668cd91b34d8d9a356365a98d599a86d46ad3566a26acb4d635a6c336a438
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrrrllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x72b4e569ab2cd45a6d4b0
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrrrllrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1e3e0e6b1b34734d60dc734738d86b4d8d9a0dc6d1b361b34d46b36364d583c786cd351b36364d586cd3534d60d669a9a6ac9acd1acd8d60d669ac6b346cb1b34d4d1ab33586cb34d636686ad359a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrrrllrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1e3c3e31cd8736359876366359b037987636686e8e9ac1b4d2d356359a6b03761d3586e39a1acd358d66c1b3358d9a3669ac3569a83e1e1cd8d68da6c1ce39a399b0d66c6c87336366c365a359a6a68395a6b345c9b52c6cd353364d5a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrrrllrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1cf379839ba03cdd0e6e078f0ec7346ccd87358d680e79ce1e3981f1cc7360f878734d8d9a037c70798dab06ec3a6cc1cd392e4d58d669ac1b6369a4d666a3669ac6cd0da8734d98d668d669ac3569b235a6c6b34706e39a399b0d69b1b34359a6b1acd1b2c359b1b26c6acc0
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrlrrrrrllrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.r.r.r.l.r pass_llllrrrrrrllrrllrlrlrrrrrllrrrrlrl pass_llllrrrrrrllrrllrlrlrrrrrllrrrrlrr

theorem pass_llllrrrrrrllrrllrlrlrrrrrllrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.r.r.r.l pass_llllrrrrrrllrrllrlrlrrrrrllrrrrll pass_llllrrrrrrllrrllrlrlrrrrrllrrrrlr
