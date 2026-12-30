module

public import PeakReview.Proofs.BoxHigh.Part002

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7535 leaves, numbered 23485 through 31019 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrllrrrrlrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l.r.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1d8e6e36c0d9cdc39b06d8e6c399b1b3603b86ce6c7360738e6c6a39a69b33039b87370736366c39b1ac1ce3668e69b0d9b1ac6b360736358d9b0d65b2359a6cc6b50736366c366c6cd0d9b1b31b3343669a6ac6b340f1e1b8e68d9b06e36366c3666c6cd06cd8d9a366c6c8d9a6a6ac1b639a366c6a3669a9ab0d59b1ad06cd36366c3669b30d9a6a6cb0d9699b30d999ac6cd1acd80
  decide +kernel

theorem pass_llllrrrrrrllrlrllrrrrlrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l.r.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1f83ec0ec7371b701b39b873703c6dc1bb0da6b0e6c6cd80770d9cdc39b80dc7370d9b073639b0e6c6b1b3600e6e781bc7839e1b39b0dc7301d8de37039b639b078dc366c6cd01e3c39b961d8d686e8e9b0375874d686e39b06b363668d66c366c6cd0371cd86e39a1cd363668d9a6c1b363668d9a6c3669b1b36036c7361ce3668e69b06e39a399b0d9a6c6cd81ccd8d9b0d9b1b30d9a6a6cb00
  decide +kernel

theorem pass_llllrrrrrrllrlrllrrrrlrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l.r.r.r.r.l.r pass_llllrrrrrrllrlrllrrrrlrrrrlrl pass_llllrrrrrrllrlrllrrrrlrrrrlrr

theorem pass_llllrrrrrrllrlrllrrrrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l.r.r.r.r.l pass_llllrrrrrrllrlrllrrrrlrrrrll pass_llllrrrrrrllrlrllrrrrlrrrrlr

theorem pass_llllrrrrrrllrlrllrrrrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1f3e03f83ec073e0e7c781bc6e0f1e1b3636681cde360db4d1b35600fe1f01fa1c399d368da6c39b00
  decide +kernel

theorem pass_llllrrrrrrllrlrllrrrrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l.r.r.r.r pass_llllrrrrrrllrlrllrrrrlrrrrl pass_llllrrrrrrllrlrllrrrrlrrrrr

theorem pass_llllrrrrrrllrlrllrrrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l.r.r.r pass_llllrrrrrrllrlrllrrrrlrrrl pass_llllrrrrrrllrlrllrrrrlrrrr

theorem pass_llllrrrrrrllrlrllrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l.r.r pass_llllrrrrrrllrlrllrrrrlrrl pass_llllrrrrrrllrlrllrrrrlrrr

theorem pass_llllrrrrrrllrlrllrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l.r pass_llllrrrrrrllrlrllrrrrlrl pass_llllrrrrrrllrlrllrrrrlrr

theorem pass_llllrrrrrrllrlrllrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l pass_llllrrrrrrllrlrllrrrrll pass_llllrrrrrrllrlrllrrrrlr

theorem pass_llllrrrrrrllrlrllrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x7ec1f03e1c7636b0d9a6b0e9b1b03e19d358d63661ce3634d669a0ec6b586b4d60f31b3961b34d6874d63586cccd53568d668d66872cd4d68d9a359a359a69a86ccd35335661b2cd4d68d6683d874d61e361b34d6358d6686cd358d63663669a6a1acd3356356686cd35a3661acd34d4d963659a35a359a683999ab1ab31a9b326aa6b34b530
  decide +kernel

theorem pass_llllrrrrrrllrlrllrrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1e39b0e6d86cd98366a5b3348db1b346b46e35a8e5b2635a1aad50d5568ec6d61b33474d8d61accd2d691b358d635359a3551ad0d696a8d6a6696ad4cd266ab54c5acd2d4cd5498
  decide +kernel

theorem pass_llllrrrrrrllrlrllrrrrrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1bb0e6c37873983669b1ccd3583666cc6b4738dc98d9a1acb590d96b4c66ad4c3c6d8738d987639b0d9a6b06d336358d99ac6b41ccd8d663668d9a6c6cd0d69a6b4d06b4d3669a36365b260d6a5a6a6ad9336350d9a69ccd361ad46b2d64c6b46b36358d9a6c356c8d666cd18e66875435a5ad2668e9ac6cd1b34d86cd36366c1b34d8d9a3669a86b34d93635661b34d4d9635668d6686cb533662d66a46cd3535635668d99a359b1b0d696a86ab52d0
  decide +kernel

theorem pass_llllrrrrrrllrlrllrrrrrlrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.r.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1ec3b86ce6c73603dc1f18d9cb0371cdc3c7341cdc39b0e9b1b34734d81cd8e6c39a6b1b3439a6c6cd1b363641e3c366c6cc39b1b26cd3436666ac6acd039b639b078f0dc731ccd81b639b0e69b1b34366c6cc6cd3506ce6c7236c69b330e59a9ad0738d9a39a6c3669b1b343666c6cd1b34d43669a9ab1ab360d9a69ab1ab346b340dc7363661cd8e4d9a68733356359a1b34d68d986cd8d4d963659a35a359a686cd335635668d668d9a68d66a5b20
  decide +kernel

theorem pass_llllrrrrrrllrlrllrrrrrlrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.r.l.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1ce6e0e78736371cd039b872d98736371b0d5a8367370e6c1b8db0e71b34734d81cd8e6c369a6cc399b1b346cb640e6c6e361ab51b2d698c7334736358e69ac365ac8d69a6cd1b0d968366e1b8e6c1cd36366c6b07398d68d9b1b30d65ac86cb5a4e356a61b8e68d9b0d9a6c6cd0d99b1b346cd350d9a6a6c6acc1ab533635365a99b310
  decide +kernel

theorem pass_llllrrrrrrllrlrllrrrrrlrrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.r.l.r.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1b9e0d9cdd839cec039e1b370dc73681cde0e73a0f1cd873361b63668d66c0378f073c371cda1b8e6c078f0dc7361b8e68371cd86e361b363663666c0371cec1b8e6d81ad72399c6c3666c36d1ccd586cce606e71c3719b33668366c6b4c3731b3586cd8d98356c99b31ad1ace36635a07398d68db1b31b343596b48d9a6c6b34d61ab506f0ec7343747360d9b1b346b361acd8d9a0db1b346b361b363661acd8d6359b0359b1b346cd361ad34d9a1b3363668d5a80
  decide +kernel

theorem pass_llllrrrrrrllrlrllrrrrrlrrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.r.l.r.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x78f1b9e03e1d8e6e36e00dcdc1e3c3747386f0f1cd807370e6c6e39a0e6e1bc39cc1cd36399b1ac06ce6e1cde03c6dc1cec36c6cd0e6d1b4d6039b8737078dc3668e9b1b341cec366b0e6c6cd0d99b1ac6cd3600
  decide +kernel

theorem pass_llllrrrrrrllrlrllrrrrrlrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.r.l.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.r.l.r.r.l.r.r.r pass_llllrrrrrrllrlrllrrrrrlrrlrrrl pass_llllrrrrrrllrlrllrrrrrlrrlrrrr

theorem pass_llllrrrrrrllrlrllrrrrrlrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.r.l.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.r.l.r.r.l.r.r pass_llllrrrrrrllrlrllrrrrrlrrlrrl pass_llllrrrrrrllrlrllrrrrrlrrlrrr

theorem pass_llllrrrrrrllrlrllrrrrrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.r.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.r.l.r.r.l.r pass_llllrrrrrrllrlrllrrrrrlrrlrl pass_llllrrrrrrllrlrllrrrrrlrrlrr

theorem pass_llllrrrrrrllrlrllrrrrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.r.l.r.r.l pass_llllrrrrrrllrlrllrrrrrlrrll pass_llllrrrrrrllrlrllrrrrrlrrlr

theorem pass_llllrrrrrrllrlrllrrrrrlrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.r.l.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x6e39b0d96c8d9a6cd1a8d68e699ab1ab31a8d56a8d65b266a96b3498
  decide +kernel

theorem pass_llllrrrrrrllrlrllrrrrrlrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.r.l.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1d8de36e03673c39b81e36e0e71ad1cd8d603b1b39b873606ce6c73439b1cc6cd35039b873741cd8d68ec6cc6b41cec366c39b46cd83669a6cd360734d8e69a356a3596b261cdc3c6c366c6b1acd0e6c6b1b346b36350d9a6a66cb303c786ec3b1ac371cd81b8e6c371cd8369ac6cd1b34d606e8e6c371b0d9a6c6b34366c6b1acd86b2d906f0db0e6c6b1b34371b1b346b36350d9a69ab1ab341b3358d68d9b1ac3596b23669a6b346c356a5a359b1a9b2c6cb346b40
  decide +kernel

theorem pass_llllrrrrrrllrlrllrrrrrlrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.r.l.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.r.l.r.r.r.l.l pass_llllrrrrrrllrlrllrrrrrlrrrlll pass_llllrrrrrrllrlrllrrrrrlrrrllr

theorem pass_llllrrrrrrllrlrllrrrrrlrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.r.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1bc39b9e039b781b78378736371b4039cd8dc1ce370d96d307363356c986f0e6c6e36839b1b8e6c1b4d3669a0e69b346c6cb593039b8dc1e370e6c6d1b8e681cdc365b3439b1b8d86ad41bc39b86e39b039bc1ce76078e6399a36c6cd86ccd80e6c6e39b06d34d9a687398d6366b1ad0d96b20734d8dc6c356a3596b498d9a39b1ac6cd98d686cb591ad34d9a68c6ccd036c6e386ccd1bc396c8e69b346d0d9686b4b5a46b64ce635365ac99b3130
  decide +kernel

theorem pass_llllrrrrrrllrlrllrrrrrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.r.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.r.l.r.r.r.l pass_llllrrrrrrllrlrllrrrrrlrrrll pass_llllrrrrrrllrlrllrrrrrlrrrlr

theorem pass_llllrrrrrrllrlrllrrrrrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x79f0367c3c739b80e761de0d9cdc39ce0037c1e39b60e6de06dc37872d901f0e73780f70778371cd8f1b00dbc1cdc396cd06e3635b261bc39b1b8da0e6c739c1b4d3669a0e69b31b1b2d64c03f0fb01cf839e781bc7839e1b8e6c371b01e378f036e3478cd9a601f0fb03b1cf1b606cd72371b1b2d41d8d9ccc366a6b40e79e06f18f19b34c1cec369ac1e3c371b1b34371b1b346b34d4365a66acc359ac6ad1acd00
  decide +kernel

theorem pass_llllrrrrrrllrlrllrrrrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.r.l.r.r.r pass_llllrrrrrrllrlrllrrrrrlrrrl pass_llllrrrrrrllrlrllrrrrrlrrrr

theorem pass_llllrrrrrrllrlrllrrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.r.l.r.r pass_llllrrrrrrllrlrllrrrrrlrrl pass_llllrrrrrrllrlrllrrrrrlrrr

theorem pass_llllrrrrrrllrlrllrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.r.l.r pass_llllrrrrrrllrlrllrrrrrlrl pass_llllrrrrrrllrlrllrrrrrlrr

theorem pass_llllrrrrrrllrlrllrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.r.l pass_llllrrrrrrllrlrllrrrrrll pass_llllrrrrrrllrlrllrrrrrlr

theorem pass_llllrrrrrrllrlrllrrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1fb07c0f63e8e70d83e38c6cd9983a7474d80f635b0da6b43c6c1e8e6c36366a6b46b346b340
  decide +kernel
