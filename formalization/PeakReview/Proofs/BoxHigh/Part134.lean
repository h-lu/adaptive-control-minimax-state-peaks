module

public import PeakReview.Proofs.BoxHigh.Part133

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7451 leaves, numbered 1039227 through 1046677 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrllrlrrrrrllrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x7379b1cf5c01e6c6f700f1c6e4e53b86ba1b8d734406efc780dbe3c00ff1c0e6f3c01e3c3e3c1d9a6f43c6c81d9a7c3c6a0e6c73dc07569a81f1e0dbcf03cf06ecd037c7c07e1f6036733723c7875a3990039bcf03cf06ecd037e1bd807c78371ccd8e71b00737c7c03c73bc39b8037668734e6c2734e6c2ea46e399b91d8eb0d9b303e1e3c1ec3b1b41cab999b26b40f1cc6e39a1aad691cd358d9b1ac3a8000
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.r pass_llllrrrrrrllrrllrlrrrrrllrrrrl pass_llllrrrrrrllrrllrlrrrrrllrrrrr

theorem pass_llllrrrrrrllrrllrlrrrrrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.r pass_llllrrrrrrllrrllrlrrrrrllrrrl pass_llllrrrrrrllrrllrlrrrrrllrrrr

theorem pass_llllrrrrrrllrrllrlrrrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r pass_llllrrrrrrllrrllrlrrrrrllrrl pass_llllrrrrrrllrrllrlrrrrrllrrr

theorem pass_llllrrrrrrllrrllrlrrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r pass_llllrrrrrrllrrllrlrrrrrllrl pass_llllrrrrrrllrrllrlrrrrrllrr

theorem pass_llllrrrrrrllrrllrlrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l pass_llllrrrrrrllrrllrlrrrrrlll pass_llllrrrrrrllrrllrlrrrrrllr

theorem pass_llllrrrrrrllrrllrlrrrrrlrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x6ad36b459ca2e4da9636729cd939c5a16d26ada96728b1db439c4f1e1c6d688f34e6c1e3c3878f0d5a8d9a6c90dac395a6ad68b3944d69b361726b2c6cd3534d9359a1c6d621c6b95a26d4b353569acd85c9b2c2e4336a4
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x6ce6c8f8770c36a35a6cb3944d5a6d2c78db44da7361721c6d48f7079e0dc1be3c0f8f0735a6cd01cad369cd169b52c1ae4d6d1639b51ae689cd8e6c336a4386d5ad0e69cd84e6c7361b51ab5a239b36399b907398f1cc36a1e39e0f1e3ada0395a6e2ce50da6cb1e37139e1721c0d72b4395a6b4d9ca2d36a58436a3569b568b3944
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.l.l pass_llllrrrrrrllrrllrlrrrrrlrllll pass_llllrrrrrrllrrllrlrrrrrlrlllr

theorem pass_llllrrrrrrllrrllrlrrrrrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x6d4b394d9a6cd85c9ab95a2c2d9356cad14
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.l pass_llllrrrrrrllrrllrlrrrrrlrlll pass_llllrrrrrrllrrllrlrrrrrlrllr

theorem pass_llllrrrrrrllrrllrlrrrrrlrlrllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.r.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x75b439e13c786d46ad688dcd8e6878dc36a1e368d58d99a983572b4395a6b364b4d9613669b3466c9acb46accd4d9a1c6b5688dcb1cd34d1accd61b34d636686acd4d66c1b334d68d69b0da86cd36359a3563669a9836ad0e569ab52cd944
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlrlrlllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.r.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x1b366c733c6c839cc7c3c61b5683c73c1ec3b1da73406cad39c5c9b52c1b937163b46e273c336a43839e1d8f0eb6873c23b86d7341b9a72371cd1b01ec3b86da0de781f1c36cd3503716729ce6c2e4d59606ee0f3c1b9a6a0df18798e683c7871ad49b34d4b91cd34d3598d66836d39a1b8e6c386d8e68d8d591b563969a3599ac1ab56a0395a6ada96728b36a5835a6ce51726d68b1b8da4e6c5a36b5a1b4e689cd3938d90e3572b44da966a6ad3585c870
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlrlrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.r.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.r.l.l.l.l.l pass_llllrrrrrrllrrllrlrrrrrlrlrllllll pass_llllrrrrrrllrrllrlrrrrrlrlrlllllr

theorem pass_llllrrrrrrllrrllrlrrrrrlrlrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x6b8d6d139a73617239ad3668734e6c31cd8f1cc36a35a6ce510da8d5b52cd44d5ad166d2c6d3658f1b89cf0b90e36a4e569b5a2ce51721c6d48
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlrlrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.r.l.l.l.l pass_llllrrrrrrllrrllrlrrrrrlrlrlllll pass_llllrrrrrrllrrllrlrrrrrlrlrllllr

theorem pass_llllrrrrrrllrrllrlrrrrrlrlrlllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.r.l.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x78f37c780e6f8c03cdf1c0e73b01f0f83e3c1cd9a6c86cd9639a69a1e6366c3669ac03b1bc73b078e701bc73878e703e1b7074d6359a39a6b00ddc1e7836d39a06f8f03e3873666a0738b936b458dc7361b1ab526acb41b68db44d9cd871b5239ad36473639a38734d36356436a1b9b1b3439b1cd1b0e6c726b1ab30d9ab1acd1b3360e569acd60d69a969ab1acd358706f30ec6cd0e74735839669ac6cd1acd358366c6b31acd86ccd8d686b34d6683666b1ad1b34d86b34d46b363668d580
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlrlrlllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.r.l.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1f836ee03bd839bcf0078f0ec76d06da7360f1b87079e0dcd39a0dcd351cd8e4d58078f0ee1b9b1cd06e6c72371cd1ab07c70db2c39b1acc0de781f1e0db34d41bcc3b1b341e36c356a35a6c9365a66a39a69a6cc6b34079bb073740f1f0798e6ac3669acc3b1b31acd80f87c1d8d9a3666c39b1ad06ec3a6b0e71cd0d669ac6b3600
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlrlrlllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.r.l.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.r.l.l.l.r.l.l pass_llllrrrrrrllrrllrlrrrrrlrlrlllrlll pass_llllrrrrrrllrrllrlrrrrrlrlrlllrllr

theorem pass_llllrrrrrrllrrllrlrrrrrlrlrlllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.r.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1bc73f60dbb801e39e6f8e07376003e1bd81f86f6039e1b363c66b9039e1e33c6c8ec6e1b5b439b6107b0ec6c379c1e7836d603569b62ce503cde780e6f8e01e3c3b869b6a35b447c7839b50e6ac734d301e3c3e3c1b66c86d9a6a39a69b0798d9ab0d9a6cc0df1e07c70d9b2c1bb0ec6cd0734e68ce4d5963599a9b3400
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlrlrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.r.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.r.l.l.l.r.l pass_llllrrrrrrllrrllrlrrrrrlrlrlllrll pass_llllrrrrrrllrrllrlrrrrrlrlrlllrlr

theorem pass_llllrrrrrrllrrllrlrrrrrlrlrlllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.r.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1f0f83e3c1b3669b3606cd9b91ccf1b8839cc78e781ab95a07e1f80dc7337239c768e71039e1ced0ed39a1cf0c3b1da7341e6c7360f1e1b5a01f0ec75b40f61dc3734e6c037166d2c78f0e36a4d69b345c8037c781f87e03786cd8e66e4073bd839bb803b760e6f3c01e3c3b1b1b68e6c479e0db6836d366c1cd8e6c3801cd8e730e36b44d69b4d961723c731f0ec7606ad966a1b394dc9b8b0c78dc4e785c8dae6873709e36c36a356b4436a3572b440
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlrlrlllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.r.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x79be3c0737c7c00f1f07678399c366d686d39a23e3c1b356b41b3669ccd839b1cf186d00
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlrlrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.r.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.r.l.l.l.r.r pass_llllrrrrrrllrrllrlrrrrrlrlrlllrrl pass_llllrrrrrrllrrllrlrrrrrlrlrlllrrr

theorem pass_llllrrrrrrllrrllrlrrrrrlrlrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.r.l.l.l.r pass_llllrrrrrrllrrllrlrrrrrlrlrlllrl pass_llllrrrrrrllrrllrlrrrrrlrlrlllrr

theorem pass_llllrrrrrrllrrllrlrrrrrlrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.r.l.l.l pass_llllrrrrrrllrrllrlrrrrrlrlrllll pass_llllrrrrrrllrrllrlrrrrrlrlrlllr

theorem pass_llllrrrrrrllrrllrlrrrrrlrlrllrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.r.l.l.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1b5a2ce53669b345c9ab2c2e4d5ab5163659a6a6cd1acd3586d46ad36689acd3538d90
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlrlrllrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.r.l.l.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x6e39da7341e6c7360f1e1b581d8f3639b03cd8e6878f0d96a03e1d8f34e6c07b0ee1b9b1c81e3c38da935a6cd168f1e1ad46b4d9a26cd3533640f61dc373639a06f383cc6d6078f0d69b34366c6cd1c366c6c9b1ab23c6c6ac6acd1b336079b1cd83c786b4d90f1b86cb46cd35343734d46cd361cb34d60da966a6ad3580f1e1dc3734d0dac6b343b1b4733581be383cc6d583761d3660d9c9b1ab31acd86ccd8d681bb0ec6cc371cd83599ac6b46cd360e69b31acd1acd3586b3636680
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlrlrllrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.r.l.l.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.r.l.l.r.l.l.l.l pass_llllrrrrrrllrrllrlrrrrrlrlrllrlllll pass_llllrrrrrrllrrllrlrrrrrlrlrllrllllr

theorem pass_llllrrrrrrllrrllrlrrrrrlrlrllrlllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.r.l.l.r.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1ee0ee1b960de61d8da0f1c6ac6cd35346accd61accd636683cd3478d8d58734d3661b4d66359a1b2d358d69b036b1acc6ccd86cd8d686cd36359a1acd358d66c35a6a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlrlrllrlllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.r.l.l.r.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1e39e6c73603e1d8f3639b00f1e1c6b5a26cd366c2e478f0d69b34366c6cd870d9b1b346c6ac83b4e6c1e3c3878f0d5ad0d69b3611e6c7360f1e1ab5a0f1e1b34d46cd8d93606ada966a0f3639b078f0d9a6cd078f0d9a6c8d9b1b346ac1e6c723c71ab0e69b1ab306ad62cd9635666a6b41b36366c38d6a4d965a3669a9a6cc6b3436a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlrlrllrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.r.l.l.r.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.r.l.l.r.l.l.l.r.l pass_llllrrrrrrllrrllrlrrrrrlrlrllrlllrll pass_llllrrrrrrllrrllrlrrrrrlrlrllrlllrlr

theorem pass_llllrrrrrrllrrllrlrrrrrlrlrllrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.r.l.l.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x6fe0fb00fd837ce01cf0f1e6c736079b1cd0f1e1b34d41dc3734d0dcb1b34d00e76f30737601e6ec1cdc0f1e1d8da369ac3a6b1acd00
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlrlrllrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.r.l.l.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.r.l.l.r.l.l.l.r pass_llllrrrrrrllrrllrlrrrrrlrlrllrlllrl pass_llllrrrrrrllrrllrlrrrrrlrlrllrlllrr

theorem pass_llllrrrrrrllrrllrlrrrrrlrlrllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.r.l.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.r.l.l.r.l.l.l pass_llllrrrrrrllrrllrlrrrrrlrlrllrllll pass_llllrrrrrrllrrllrlrrrrrlrlrllrlllr
