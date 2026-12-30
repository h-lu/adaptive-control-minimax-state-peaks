module

public import PeakReview.Proofs.BoxHigh.Part194

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7348 leaves, numbered 1511470 through 1518817 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrrlrllrllrlrllrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.l.l.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x73c3761d8dcdd839bb006ee0f3c1b39ce1e39c00e73e3c078e6f1f006f46ee381cdd80e7a1e1e6c6e0dc786ad68399b34d986cd8e68d83cc6b65a1b58d6680f1bc1e635b34d0dac6cd0ec6d1cd3581bb30ec6cd839d874d60e69a6c6b31acd1b33636680e73760e7381bc39b83b1b473361d358d9a07370e6e0e9ac6cd1cd35839c6cd1cd8d61b34d8d9a00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrlrllrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.l.l.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.l.l.r.r.l.l.r pass_llllrrrrrrllrrrlrllrllrlrllrrllrl pass_llllrrrrrrllrrrlrllrllrlrllrrllrr

theorem pass_llllrrrrrrllrrrlrllrllrlrllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.l.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.l.l.r.r.l.l pass_llllrrrrrrllrrrlrllrllrlrllrrlll pass_llllrrrrrrllrrrlrllrllrlrllrrllr

theorem pass_llllrrrrrrllrrrlrllrllrlrllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1bb0ee1b39bb07379e00379c1e783678e7c70371e36c00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrlrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.l.l.r.r.l pass_llllrrrrrrllrrrlrllrllrlrllrrll pass_llllrrrrrrllrrrlrllrllrlrllrrlr

theorem pass_llllrrrrrrllrrrlrllrllrlrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1e3e0e7c781bc6f03c786ee0f3c1b39ce878e6c039f1e07c78371b8e68d9b001e36f0db80db70e6ec078f839f1e06f1b60f1e1b34d41e36d390dcb1ccd800
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrlrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.l.l.r.r pass_llllrrrrrrllrrrlrllrllrlrllrrl pass_llllrrrrrrllrrrlrllrllrlrllrrr

theorem pass_llllrrrrrrllrrrlrllrllrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.l.l.r pass_llllrrrrrrllrrrlrllrllrlrllrl pass_llllrrrrrrllrrrlrllrllrlrllrr

theorem pass_llllrrrrrrllrrrlrllrllrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.l.l pass_llllrrrrrrllrrrlrllrllrlrlll pass_llllrrrrrrllrrrlrllrllrlrllr

theorem pass_llllrrrrrrllrrrlrllrllrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x7b0f386cf1d8dbc39b807b0ec6ce6e8737000f9e07e1f0366ee0f3c1b39cc7340e7c61d8d9a00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.l pass_llllrrrrrrllrrrlrllrllrlrll pass_llllrrrrrrllrrrlrllrllrlrlr

theorem pass_llllrrrrrrllrrrlrllrllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x7f87d807ec1b7700f87c1e36f0e6f00dcdd839bb8078f839be1b606db1cd83c786cd8d9a076373639a0e734d1e34d5803b1b9bb0737601b39bb078e740db873741d8e6b0d9b1b30ec6cc6b36001cef60e6f3c00f37c780e73e301f83ec0f386ce73878e6c06cf1cd86e360e6e1cd8736358d641f1c371b36350e66cb1cb3400
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.r pass_llllrrrrrrllrrrlrllrllrlrl pass_llllrrrrrrllrrrlrllrllrlrr

theorem pass_llllrrrrrrllrrrlrllrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.l pass_llllrrrrrrllrrrlrllrllrll pass_llllrrrrrrllrrrlrllrllrlr

theorem pass_llllrrrrrrllrrrlrllrllrrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1b8da371b4356b235a69b34d18d99a39b1ad1b8d98d686b2d646cd34e669a386ad0d696a8d5ac99a6a6b2d64cd898
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrllllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1cb4d3699a6b0baa4d4d5a99b1ac6accd8d61ab51ad2d6931ad0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrllllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.l.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x7378f036e39b078f0e66c6cd80ec6db1cd81ce6c7343c6d1b3340e6e1cd8734d639a6c1ce3668e69b0d65b306d34d9a38d5a9873639b0d9a6a3669b26ac3659b1b303c786e39a366c1e398d9b0d69b1b341b36366c3669a8d66c6c9ab078f0d9b1b2366c6c9ab0d99a9b1b341acd8d9a3568d96a6399a35669ac6cd03c6d86cb646cd3668d86b53361cd34d58d59a3666c1ad34d69a1b2d336635a359b1ac356a0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrllllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.l.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1bcc39b9a6c0e79e06de0de1cd8dc6c03c66d2d9a1ce363c6c356a1cb933661cf0d9a734d8371b1b8da1acb590e5b266ad4c0d6e398e6c1e370dc359b1ac7363581b8dc365b23669b346c1b8e6e1b8e6c0e6e1cdc1cd98d68d9b1ac0e6c78e61b2d691cd358e69b0d5a81ad2d69a38d5a935a3669a6cd361b46b2d64c6cd036d1b31ccd1b8d6c8e673470d99a1ad2d691b5336358d5b26731ac356a0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrllllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.l.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.l.l.l.r.l.r pass_llllrrrrrrllrrrlrllrllrrllllrlrl pass_llllrrrrrrllrrrlrllrllrrllllrlrr

theorem pass_llllrrrrrrllrrrlrllrllrrllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.l.l.l.r.l pass_llllrrrrrrllrrrlrllrllrrllllrll pass_llllrrrrrrllrrrlrllrllrrllllrlr

theorem pass_llllrrrrrrllrrrlrllrllrrllllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1e635ab4366cc3c739721b3698399a69b334d60e5cc71ab531ad1ce6c36365b2636687590d696b499ab52378f073c365b306e38d6c986ce6c7360db1cd86d34d9a0d9cd1b1b2d9306ad4cd8d6356c99cc6b0736371b0d5a8d96b4c6399a399b1b361ab51b34d4e1b33435a5ad21ad34d69a3356a60
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrllllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x6f1cdc0f1bc1cf38f03b1b360e6f1b81b68e786ad403c6e1b8e68e6e1b341b8e6c39dc1d8d98366c6b1b3398d603678ddc0dc7378dc01cde0e6ee03bc1b39b1e39a06e39a6cd0e6c7361ab641f1e0e786cd8d9b03c786cd3661cd8d9a3658073783c73b03b1cd873361b723c71ad43699b03c7367341cda37261e7836734d0dc6b1cb3072e4cd98d68d96a66b31ad00
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.l.l.l.r.r pass_llllrrrrrrllrrrlrllrllrrllllrrl pass_llllrrrrrrllrrrlrllrllrrllllrrr

theorem pass_llllrrrrrrllrrrlrllrllrrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.l.l.l.r pass_llllrrrrrrllrrrlrllrllrrllllrl pass_llllrrrrrrllrrrlrllrllrrllllrr

theorem pass_llllrrrrrrllrrrlrllrllrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.l.l.l pass_llllrrrrrrllrrrlrllrllrrlllll pass_llllrrrrrrllrrrlrllrllrrllllr

theorem pass_llllrrrrrrllrrrlrllrllrrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1b4d39a6c3a36b24d4d9b1cd86ad46b2da4c6cd0cead4b4d44
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrlllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x6cba4e94eb9b073370ea1b3c3a8db34438ed9a2d35136d2d3514ee3c1e33669b8e681ad9a7343c6c7386d9074de370dc0ee3878cd96cc06ae69b0ba9394dc6c7361ab591ad34e69b0e86ad4cd06f0e68f46e0dab4d439669ba35935a18d669b4d19d48e78787398d68e6c6d074d70e6c3761cd8359a6cd3606cd8f1b0d5a8d65b4c60ed64b4d41cb336a635a35b1ad31b343ac8d57334d610ea8
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrlllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1e38d9b1be0ec733037878d47a3a75b806ae65d274a0de1cd1e3706ab59c9a86ae9353ac6ce1acd0e835bc8e9d6839ba0737c60dc35cd39b0736370ea1b38e356c91f18e5b34d9b035ab472e301b8e39b31ad1ce39a0e9b6873986e8e706b4d36669ac03d2a55cce8db344d968dcb91cd3c3a1b3343aa356cb64ba4d44d56b250
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.l.l.r.r pass_llllrrrrrrllrrrlrllrllrrlllrrl pass_llllrrrrrrllrrrlrllrllrrlllrrr

theorem pass_llllrrrrrrllrrrlrllrllrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.l.l.r pass_llllrrrrrrllrrrlrllrllrrlllrl pass_llllrrrrrrllrrrlrllrllrrlllrr

theorem pass_llllrrrrrrllrrrlrllrllrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.l.l pass_llllrrrrrrllrrrlrllrllrrllll pass_llllrrrrrrllrrrlrllrllrrlllr

theorem pass_llllrrrrrrllrrrlrllrllrrllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x778371cde0dc736c03787370dc73607370f1cdc0e731ad1b36635a0378f078f0dc7636b06ec3a6b01e3c3761cd9873a366c0dc78da1ba39b06cd358d68d66c6b00e6e1bc39b0736635a399b4c6b41d8e6c399b0e6e473c36a1b4cd835a69b34d0734d3669a38d65ac9873ce0ec6ce0e761b4d60d99acc6b46ccd635a0d9cb1acd86b3361b34d636686cd34d9a6836669b1acd346c6b2d64c0
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1e39b780f1e378db80373c1bc39b86f0e6c06f0e69b3439b1b8da1b2d641b39b87376037873781cdb436730ec73586ccd60371cdc1cd3639a68736368f1b1ad0d65ac80
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.l.r.l.l pass_llllrrrrrrllrrrlrllrllrrllrlll pass_llllrrrrrrllrrrlrllrllrrllrllr

theorem pass_llllrrrrrrllrrrlrllrllrrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x73c7373c07c3b1b9b873760039bb81e39bc7806f1e0e786e39b9e03787639cdc39b0039e1b8e6d83761e39ae4078ddc0dc78de36c036f06f0e5b21b8cd6a61ce71cd8371cd86d33668367346c6cb64c037c36e078f0dd879e0d9cd8e6c073cf03e386e3669a8078f839f1e06f1e0e786cb507373436b1b3603761d8e734d06ec3b1b3606e39b1b3439b1cd1b3350e69a9ac6acc399ab1acd1b335800
  decide +kernel

theorem pass_llllrrrrrrllrrrlrllrllrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.l.r.l pass_llllrrrrrrllrrrlrllrllrrllrll pass_llllrrrrrrllrrrlrllrllrrllrlr

theorem pass_llllrrrrrrllrrrlrllrllrrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.r.l.r.l.l.r.l.l.r.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1bd0e6e0f3c3c1e339b1b46e3681ad97239b1ce1ad41d8e78d8e6c0db361e370d5b203c9add1cd873701b9b1e0e7871cd36399b01cde3703737073c3c6c6e368073c39a3d1b8359a6cd3436669ac6cd98d687543596c99b5239e1bc1cd358e6c6b074d639a39b1cd0d65ad21b34d9a3356c980
  decide +kernel
