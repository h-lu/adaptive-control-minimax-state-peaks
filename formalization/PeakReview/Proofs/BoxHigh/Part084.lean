module

public import PeakReview.Proofs.BoxHigh.Part083

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7618 leaves, numbered 650657 through 658274 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1f703fb876e03e63bc63e1dc3670003b61b63a1b63a373447c7c1f0dc70763cdc0ef1a3d874d701e37c0d9a6ce58037636c1f0f386ce6d80738e4e96371b686e386d39ac3a3640f7076c371d81ef83f300fe0fa07d0e3c726cb91e635b60eb61b370e801b8ce93a53c731bdc072af46e26e2d0734e53b1b27338d90ea86e4e53b1cce86ba3a43aa36da2d3441b36c3718db175239c7358f19ae3906e378c359ad078f0d746c8f61d9e0e71b03956d8e34e58359a6cccd961d40d6b668b93500
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x7f07c3b607f83e80fe0e1f1cdc1b8db11d3e3723d1bc03cd8df01b8fa0d578e4d6000
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.r.l.r.r pass_llllrrrrrrllrlrrlrrlrlrlrlrrrrlrrl pass_llllrrrrrrllrlrrlrrlrlrlrlrrrrlrrr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.r.l.r pass_llllrrrrrrllrlrrlrrlrlrlrlrrrrlrl pass_llllrrrrrrllrlrrlrrlrlrlrlrrrrlrr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.r.l pass_llllrrrrrrllrlrrlrrlrlrlrlrrrrll pass_llllrrrrrrllrlrrlrrlrlrlrlrrrrlr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1fef807fb07003fd0c0
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.r pass_llllrrrrrrllrlrrlrrlrlrlrlrrrrl pass_llllrrrrrrllrlrrlrrlrlrlrlrrrrr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.r pass_llllrrrrrrllrlrrlrrlrlrlrlrrrl pass_llllrrrrrrllrlrrlrrlrlrlrlrrrr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r pass_llllrrrrrrllrlrrlrrlrlrlrlrrl pass_llllrrrrrrllrlrrlrrlrlrlrlrrr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r pass_llllrrrrrrllrlrrlrrlrlrlrlrl pass_llllrrrrrrllrlrrlrrlrlrlrlrr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l pass_llllrrrrrrllrlrrlrrlrlrlrll pass_llllrrrrrrllrlrrlrrlrlrlrlr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1e8dd839c35ad1ccdc36a1b339874d6cb90dc6cc0dce3c1ce38d99b341cb68d5c9874dcd30ec6cd81ab64cda635a39a6c6d1ab31ccd039b1cd1b8d86b33669a1b34d8d66c6b0d5b20e786e8e6c371cd81ba370e73835b1ad1acd873636606ce6c371cc3669b1b34d839b1ac6b361acb6680e669ac6d3398d61ab646b335a68e1b4cd1b38d98d68d9b1b343596b4d0d9a6c6ccd86ad90d5b266cc0
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x7935ba39e0e780dce38738ce6c6b1b8da03c6f1e073c6dc0f1e1b8da371cd00dd87361cdc1ccd8d636731ad06b8da63668ec6ce1b360d699b34d06d34d9b0da8d5ac9878db839b1cd1ce36683761cd86f0e6c1ccd363666c6b0371b1cd8d61ab646b335a68d80
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.l.l pass_llllrrrrrrllrlrrlrrlrlrlrrllll pass_llllrrrrrrllrlrrlrrlrlrlrrlllr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrllrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x7c6399b3639a0d734c7333560dd61d35a0e66c7361b2d91b34d4d86ccd8733358d9a359b0366c731b34d46ccd3586b363661b363668d66c1ab336635a359b1b340
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrllrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1be30e9b9b8780e6e83c674db0ec6b0dd1b81cec3a6b0f1b83669ac6cd86cd8d6078dc370d9b1b31cd360e6c6b1b361acd8d9a06e71c3719b36366835b36398734d3560396e8e9b0e6c1ba39c39c359b1b34734d81ce38e69b1b360e69b1b361b3636607c6399b3639a0d734d1cccd606cd363668d9b1ac3669ac6b360d9a6c6cd86cd8d98359b1b346ccd46ccd358366c6cd1b34d46cd353561ab3636680
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.l.r.l.l.l pass_llllrrrrrrllrlrrlrrlrlrlrrllrllll pass_llllrrrrrrllrlrrlrrlrlrlrrllrlllr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrllrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x78dc39c3669b1cd8d6836731ad1d3639a1acb5a683666cd86d46ad64c35b8e68e6e06e8e70e70d9a6b1cd8d60738e365b2369a6cd86d40d5b266d26b46b4d39a6c36a356b26399a0d9a6c6ccd8d61ab646b2d69a386d3346b363668e69b0d666cd0d66c6cd86ad90d5b266cc1aada669ac0
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrllrllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.l.r.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1b5a68b9394d9b1ac6cd361ab661acd366c3a86b53390ea8db52e4d44dad345c8d66c6cd1b34d46ccd4d61ab363661ab363668d66c1acce4d68d66c6cd06b3635359a359b1b34356b3606cd363669b0d5b23596cd1c0
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrllrllrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.l.r.l.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1e8df1839c35cd8e70736370d9b1b341b8cd9a6a36669ac1e4d6ac36c6cd037363c1ce38d9a6a1ccd5a3566c1d35b0ec6b06cd36636668d59b0d9b1ac359b1b346b3603a6b587636686e8e706b363668d66c359b1b341b36358d9b0d66c6cc359b1ac6ccd80
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrllrllrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.l.r.l.l.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1b8cda69b360e6c6c6e361b2d660d9731c6d4c3738f0738e3669b30733568d59b036a6726b46cb668e35a6366835a69b361b51ab64e1ccd86cd35356359b0d99b06ace669ac0
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrllrllrrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.l.r.l.l.r.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1bb8c3a6b583c6e839c71b34d46ccd3586acd8d986b63668d99b0399ab46acd86cd8d61b6366359b06ce34d6359a6cd036c6cd1acd873639a1b34d8d9a6c1b36358d9a6c3566cd80dc674d8e6c371b073639a366c3669b1acd81b3639c359b1b34366c6cd1b34d40d9726a6cd3636687546d6689ad64b91b36358d66c359b1b34366c6cd1ad43669a9b1ab380
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrllrllrrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.l.r.l.l.r.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x7718f19cdce383b1cb583746ec035ba370e781e370dc366cc6cd1d358e6c039b9e1c1e635b8d8e6c03a6b96c1d8d986e8e6d81ae4cd935a399b46ace1ccd81cd370d6c8d96cc70d99a35ab1acd86ccd60d56ccd35a06cd358e6c6b4356b23599b34d875073743c3b1b346b361cd8e683b1ac6cd86e3986cd8d98d9a6c0dc7347361ad34d9b06b36366c365b300
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrllrllrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.l.r.l.l.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.l.r.l.l.r.r.l.r.r.r pass_llllrrrrrrllrlrrlrrlrlrlrrllrllrrlrrrl pass_llllrrrrrrllrlrrlrrlrlrlrrllrllrrlrrrr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrllrllrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.l.r.l.l.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.l.r.l.l.r.r.l.r.r pass_llllrrrrrrllrlrrlrrlrlrlrrllrllrrlrrl pass_llllrrrrrrllrlrrlrrlrlrlrrllrllrrlrrr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrllrllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.l.r.l.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.l.r.l.l.r.r.l.r pass_llllrrrrrrllrlrrlrrlrlrlrrllrllrrlrl pass_llllrrrrrrllrlrrlrrlrlrlrrllrllrrlrr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrllrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.l.r.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.l.r.l.l.r.r.l pass_llllrrrrrrllrlrrlrrlrlrlrrllrllrrll pass_llllrrrrrrllrlrrlrrlrlrlrrllrllrrlr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrllrllrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.l.r.l.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x6f8c3a6e6c780e6e83c6734d8dc6c1ce368e6c3596b341ccdc368d5b261b9c70e719b34d435b2d1ab360396e39a39b06e3639c359b1b360738f0d96cc3669b26ac1dc63c66ccd0d6b1acd81b34d8d9b0d5b2365b31b0da66c3669a9ab1acd86ccd603b1ccda1ace61cec39ac1ccd358d99b1ad06ad336635a3669ac6cd83599ad340
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrllrllrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.l.r.l.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1af1b1ce0e6e1b86cd358e6c6d03c66cb661b34e6c36a0e9adc731cf01b9c7839c71b2d9a035a69cd361d46d649cb46e3639b0d96b4d0d69a7363586b50d5b2673039b31b3473c39b06ab669b06b4d366731ad0ea86cb598e36a47a370e70d66c6b1cd6366836c6cc6cd1d358e6c1ad34d9a6b0369a6e361ad91b2d668e072ad96b3471d49ad035a6731ad1ada3572636686ab5a686b4d3666c6b0ea0
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrllrllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.l.r.l.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.l.r.l.l.r.r.r.l pass_llllrrrrrrllrlrrlrrlrlrlrrllrllrrrll pass_llllrrrrrrllrlrrlrrlrlrlrrllrllrrrlr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrllrllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.l.r.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x6bc6f8c1ce0e6e86e1b9e1e0e7871d8d6c366c3761cd60396e3639b06e39a39e0d69a734d80e9af1ba1b81dc63c6736363c6c00dc674dcb60ec6cc37473b01cdce383b1ada0f46ec0e6786d46cb663873361ae5cc39b1b86ad90d666cc03c9add1cf38e073c06e7870e71c74d6ac36c6cc3761d3600
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrllrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.l.r.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.l.r.l.l.r.r.r pass_llllrrrrrrllrlrrlrrlrlrlrrllrllrrrl pass_llllrrrrrrllrlrrlrrlrlrlrrllrllrrrr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrllrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.l.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.l.r.l.l.r.r pass_llllrrrrrrllrlrrlrrlrlrlrrllrllrrl pass_llllrrrrrrllrlrrlrrlrlrlrrllrllrrr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.l.r.l.l.r pass_llllrrrrrrllrlrrlrrlrlrlrrllrllrl pass_llllrrrrrrllrlrrlrrlrlrlrrllrllrr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.l.r.l.l pass_llllrrrrrrllrlrrlrrlrlrlrrllrlll pass_llllrrrrrrllrlrrlrrlrlrlrrllrllr

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x7935ba39e71839e0373c3c1ce33a6b66c7306e66359b06e8e6d00
  decide +kernel

theorem pass_llllrrrrrrllrlrrlrrlrlrlrrllrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.l.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1e33a6bc6e1b81dc63c673363c6c06e8e79c6039b9e1c1e635b8e6c39c07a37c6073743c3ac6ce1acd8736c39ac0f31cb561b8d986ec3a6b06d3398d68d9a6b1b340dc6d1cd86b335a686cd3639b1ac356c835e370e7078dc370d9b1ac733606e3399b1b360d9b1cd1b33500
  decide +kernel
