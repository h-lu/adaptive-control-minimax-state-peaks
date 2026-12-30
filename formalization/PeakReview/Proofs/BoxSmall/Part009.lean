module

public import PeakReview.Proofs.BoxSmall.Part008

/-! Appendix B, small tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7978 leaves, numbered 68975 through 76952 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.SmallProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrlllllrrrlrlllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x6be8f43d1e831b3399b46cd788db35a6b40763669b5b4d806ccd98d9b1b639726b91b398d9cc03ba70c6ccd6c6b9368d9b31cd801d3666b98d730ecc7583ac7843a6b69c763c1a0eaeb1d61d68eb4187d8f0f13007d1e1e8f418d7635b6b03b1d83b931adad1ab9c60763b4e03a7587a1e8f401f5a72f3879c10ead9763c20a3f66687a8507a3d08
  decide +kernel

theorem pass_llrlllllrrrlrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l pass_llrlllllrrrlrllll pass_llrlllllrrrlrlllr

theorem pass_llrlllllrrrlrllrlllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1fa9ea5947a851e85355ea599a3a3a4cd0
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x753aa32
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1d4ea8c
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x6ab59a6b34d59b2c72e4e583b360eb4d61d0ecd351d1d48f2cd351d1d49a1d669a1e9669a8e8754b1d52c8eccd0
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrllrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1aad5da38e93a58e9668754759a2754b1d52cd0
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrllrrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1aaf455d5d63b0eb1e0c3af1789829accd699b336364d66c6b3839c67886b5b1ad06b9672e468ecc1ab5a71ce14f2cd350f2ca75074ea321aeb47a14d75a62e93a963419a357a59a6b0e8ea4ea58ea590f53acc3a4a759a0c
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrllrrrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1aaf1e15b39c3673829b334e71c738e1cb9c1ab4ec3a7086ad9b1cd853572e4e58e590668d5d9b1b30ea3aa4ea58ea590fc653acd0ea4a759a0
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrllrrrrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x7669a3a3a936364da6a6d46b61b368ec1acb64e8e9c1ae596c8eb0eb127339399c8d9b1b360d6ac9b1b4e1ad363670478b358d4e5a6a6cd3646ce38d921d8e393a58e964e5a72d1b3636706ce35c3671c23599b3639641d4e3a4d8cd66b1acd86ce36367079d18356cb3963a0d666ce364e5c8e1d660758b2d4d5972c9b46b4da1ad368d6c16b58d6b0d69d839c60d5b638e4ba59a0d56b63b0ec70ba59875683a79a1d20d56ad69a8ec3b44ecc58eac59a0
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrllrrrrlrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1d62cd358f1789cb91d8b26b4d68d69ad0d99b31b33611b34d9b1cb21cb34d4d59ab1b2e48d6cd06cccd96c9cb91e5c83b38356cd3a1d06ad366c6b61ad8e16b63a3b13d1720f2cb5835cb92d9a1d43d8d61d1d20
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrllrrrrlrrrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.r.l.r.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1ad39a75a761d3a0d9ea1ce10d69af4b1cb20
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrllrrrrlrrrrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.r.l.r.r.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x6b356cd8761d8e174ba48ecb43d2cb51d0ba747498d99c9b33916ccd9c3666cc26d91ab52d9724da1b334d92d671b24db2356a6d05d68f0b3a7458e5c96b1ab52d59cd8c0f159d2b1ab356b0366f8a1cdd00e965ac6b4d8d9b0d9b1d82d66b68761d8e87ac38f440
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrllrrrrlrrrrllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.r.l.r.r.r.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x6bb1725b23ac3ab12eb166c35a6a5b3363649b1ab5361ab2e593635a6c16b8e392ec5c9d8b0d5972d353666c6ccd80d5b1ad6c0e596b1b2d59b2c1ad6c0f4b31d99b1b3386ce3906f2cd074ecb9360f600
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrllrrrrlrrrrllrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.r.l.r.r.r.r.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1b33663666cc2e671cd9ad35a0e1cce39b561c136ac8e5c9cb916db0cdc636c66cc26d0d99cc6cce45b38e6d1c3671b8e09b6472d3968b666c6ccd84da0bd2e93361d99b059d3a2c6cd58d68d8e71b0d99b1b360b5b1ae61ad3b06b4d6cc3a76035a6b45cb935c8d66cc6b36601d9b0eb60b3a7458d9b1e1ad8e174e8e4e9d186b4d68b5c9ad1acd98d9b006cfa8f427b31d610d9d3d63b080
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrllrrrrlrrrrllrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.r.l.r.r.r.r.l.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1aebc5987a1635d698ba4b5835e8ac7560e71e0
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrllrrrrlrrrrllrrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.r.l.r.r.r.r.l.l.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrllrrrrlrrrrllrrrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.r.l.r.r.r.r.l.l.r.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x7662cb5365c9d8e391cb3a586cd69a8d69a9ad3506b4d369ad06cd8d8dab1b3560d73816bb19e318eb4d60d6cc7982357638ec4ba590
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrllrrrrlrrrrllrrrrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.r.l.r.r.r.r.l.l.r.r.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x6b2d35b1ad1cd6c1ad86cce6c3b05ab66c6ce583cc3b361d08
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrllrrrrlrrrrllrrrrrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.r.l.r.r.r.r.l.l.r.r.r.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1cd9b0e371c39b1c6ce0d596ac9b1ad361ab536366c0d9b19b1ce3706ccd8d6c1b2cd6359b4359ac6b60366b4d686b4d68d99c9b33903666c6c9b38e371c1ad8e393b1c7621b5635a6a72d39680d9c731b38e1b3635b0d9b1c1b363b0ec70d6c761d8e06cd69ad0d69ad1cce4e5a072ce58e59b0db1ab356a02e9ad874e874e8f419acd98d9b30d66cc6b3660ec78474b3a58d6399a6a6ccd8d99c1ace3670d69c73807a334cd9ac6b61b358e6c1a3666acd97239672c04
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrllrrrrlrrrrllrrrrrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.r.l.r.r.r.r.l.l.r.r.r.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x6ccd6cd8d6879876627965a8e8eb11d98b3a583ad343d2cd8d61d0ba5d24
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrllrrrrlrrrrllrrrrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.r.l.r.r.r.r.l.l.r.r.r.r.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.r.l.r.r.r.r.l.l.r.r.r.r.r.r.r.r pass_llrlllllrrrlrllrllllrllrrrrlrrrrllrrrrrrrrl pass_llrlllllrrrlrllrllllrllrrrrlrrrrllrrrrrrrrr

theorem pass_llrlllllrrrlrllrllllrllrrrrlrrrrllrrrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.r.l.r.r.r.r.l.l.r.r.r.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.r.l.r.r.r.r.l.l.r.r.r.r.r.r.r pass_llrlllllrrrlrllrllllrllrrrrlrrrrllrrrrrrrl pass_llrlllllrrrlrllrllllrllrrrrlrrrrllrrrrrrrr

theorem pass_llrlllllrrrlrllrllllrllrrrrlrrrrllrrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.r.l.r.r.r.r.l.l.r.r.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.r.l.r.r.r.r.l.l.r.r.r.r.r.r pass_llrlllllrrrlrllrllllrllrrrrlrrrrllrrrrrrl pass_llrlllllrrrlrllrllllrllrrrrlrrrrllrrrrrrr

theorem pass_llrlllllrrrlrllrllllrllrrrrlrrrrllrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.r.l.r.r.r.r.l.l.r.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.r.l.r.r.r.r.l.l.r.r.r.r.r pass_llrlllllrrrlrllrllllrllrrrrlrrrrllrrrrrl pass_llrlllllrrrlrllrllllrllrrrrlrrrrllrrrrrr

theorem pass_llrlllllrrrlrllrllllrllrrrrlrrrrllrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.r.l.r.r.r.r.l.l.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.r.l.r.r.r.r.l.l.r.r.r.r pass_llrlllllrrrlrllrllllrllrrrrlrrrrllrrrrl pass_llrlllllrrrlrllrllllrllrrrrlrrrrllrrrrr

theorem pass_llrlllllrrrlrllrllllrllrrrrlrrrrllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.r.l.r.r.r.r.l.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.r.l.r.r.r.r.l.l.r.r.r pass_llrlllllrrrlrllrllllrllrrrrlrrrrllrrrl pass_llrlllllrrrlrllrllllrllrrrrlrrrrllrrrr

theorem pass_llrlllllrrrlrllrllllrllrrrrlrrrrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.r.l.r.r.r.r.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.r.l.r.r.r.r.l.l.r.r pass_llrlllllrrrlrllrllllrllrrrrlrrrrllrrl pass_llrlllllrrrlrllrllllrllrrrrlrrrrllrrr

theorem pass_llrlllllrrrlrllrllllrllrrrrlrrrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.r.l.r.r.r.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.r.l.r.r.r.r.l.l.r pass_llrlllllrrrlrllrllllrllrrrrlrrrrllrl pass_llrlllllrrrlrllrllllrllrrrrlrrrrllrr

theorem pass_llrlllllrrrlrllrllllrllrrrrlrrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.r.l.r.r.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.r.l.r.r.r.r.l.l pass_llrlllllrrrlrllrllllrllrrrrlrrrrlll pass_llrlllllrrrlrllrllllrllrrrrlrrrrllr

theorem pass_llrlllllrrrlrllrllllrllrrrrlrrrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.r.l.r.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1b4d8da9b4371f06d8f80f4e8f40d66c6b3586ce3c70d9c7a381d69f13361ad366c039c73872e4761b36366c399b1ccd83d38dc35b0e66c7600d5b26d1ab593a1b58e3a91c6b358d66b0d9c6e386ce36703ad35b0e9ad01cb34e366c6cd87338d91ec71c80
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrllrrrrlrrrrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.r.l.r.r.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1cd8d9c71e384dad35a239cb26d90d9b1cb26d5a91cd3683665b89ab51cb362db1356c83cd87474974b26d8e3663666c2d9b1b86b61b363846acd9725cb921ab4d99c6c97638e48d6ad41399c9cce46cd8d9b06b5a6b44d8d6ad49c35ad3526c6d4e08e6d1e1ad8e1b4e3a475a3a3a49cb4e5a3669b34369c6cc6ce36610
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrllrrrrlrrrrlrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.r.l.r.r.r.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1d3a370ea747383671b383965a7334d92d71c7246b56a1ace5972c8eb04e5a72d1b34d9a1b64e369c36c9c6d308
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrllrrrrlrrrrlrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.r.l.r.r.r.r.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x7339399c8d66c6cd8365ad35a26c6b5a6a4e1b2d69ad13635ab52704
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrllrrrrlrrrrlrrrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.r.l.r.r.r.r.l.r.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrllrrrrlrrrrlrrrrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.r.l.r.r.r.r.l.r.r.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x6b4d8d59ab51b2e4f1c720d6cda0d6b4d9b0760b5cb3a58d687661d6624db56a1c6e8c6db0e37185ab53969a8d96c9b338d90dc369ad1b0d9ab1b3961b8738d823b165a9b336399b0b66c71ad8e10
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrllrrrrlrrrrlrrrrrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.r.l.r.r.r.r.l.r.r.r.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x6cd9ad83b0f361d0bad34747493719b31b8ce616b635b0d8d9c366c6c6ce08
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrllrrrrlrrrrlrrrrrlrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.r.l.r.r.r.r.l.r.r.r.r.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1b6ad438db618db56a1c6db0c2d69ad1cb939721b339366723699b31b336606e1ab535a6b43969a9b336366c0d86b4d68e5a72d0d99a6ccd1b33663666c0dc3566ac6acd961b04
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrllrrrrlrrrrlrrrrrlrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.r.l.r.r.r.r.l.r.r.r.r.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1e2f1c3c5e3835ad35a1d87989d96a3a3ac435a6b472d39686db0e36636c66cc35ab26c6d386b4d8d9c039c6b46cda8d99b1b26ce38d9c03c71c9e38e474b3a586b4d4e5a72d0d99b1b3386cd8d70d9c701accd6c72ce580bb316752c6b46b635b0dc366c366c6e1ad83965cb26d91acda1ad368d6c0d69b1b635b06b61ad9b0ec1ab3565cb23ad0d6ad47601b335b1c727638e4762ce9606b3366c71d8e1ad8ec3b1c1d8e3a4ec5d20f2cd8d604
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrllrrrrlrrrrlrrrrrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.r.l.r.r.r.r.l.r.r.r.r.r.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.r.l.r.r.r.r.l.r.r.r.r.r.l.r.r.r pass_llrlllllrrrlrllrllllrllrrrrlrrrrlrrrrrlrrrl pass_llrlllllrrrlrllrllllrllrrrrlrrrrlrrrrrlrrrr

theorem pass_llrlllllrrrlrllrllllrllrrrrlrrrrlrrrrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.r.l.r.r.r.r.l.r.r.r.r.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.r.l.r.r.r.r.l.r.r.r.r.r.l.r.r pass_llrlllllrrrlrllrllllrllrrrrlrrrrlrrrrrlrrl pass_llrlllllrrrlrllrllllrllrrrrlrrrrlrrrrrlrrr

theorem pass_llrlllllrrrlrllrllllrllrrrrlrrrrlrrrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.r.l.r.r.r.r.l.r.r.r.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.r.l.r.r.r.r.l.r.r.r.r.r.l.r pass_llrlllllrrrlrllrllllrllrrrrlrrrrlrrrrrlrl pass_llrlllllrrrlrllrllllrllrrrrlrrrrlrrrrrlrr

theorem pass_llrlllllrrrlrllrllllrllrrrrlrrrrlrrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.r.l.r.r.r.r.l.r.r.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.r.l.r.r.r.r.l.r.r.r.r.r.l pass_llrlllllrrrlrllrllllrllrrrrlrrrrlrrrrrll pass_llrlllllrrrlrllrllllrllrrrrlrrrrlrrrrrlr

theorem pass_llrlllllrrrlrllrllllrllrrrrlrrrrlrrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.r.l.r.r.r.r.l.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1ce71c78f0dc139ad35a23cb926d5a90d9d8e39c3b1c6e09b5a6b446e71c936ad48356c9b46cb64da0
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrllrrrrlrrrrlrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.r.l.r.r.r.r.l.r.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.r.l.r.r.r.r.l.r.r.r.r.r pass_llrlllllrrrlrllrllllrllrrrrlrrrrlrrrrrl pass_llrlllllrrrlrllrllllrllrrrrlrrrrlrrrrrr

theorem pass_llrlllllrrrlrllrllllrllrrrrlrrrrlrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.r.l.r.r.r.r.l.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.r.l.r.r.r.r.l.r.r.r.r pass_llrlllllrrrlrllrllllrllrrrrlrrrrlrrrrl pass_llrlllllrrrlrllrllllrllrrrrlrrrrlrrrrr

theorem pass_llrlllllrrrlrllrllllrllrrrrlrrrrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.r.l.r.r.r.r.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.r.l.r.r.r.r.l.r.r.r pass_llrlllllrrrlrllrllllrllrrrrlrrrrlrrrl pass_llrlllllrrrlrllrllllrllrrrrlrrrrlrrrr

theorem pass_llrlllllrrrlrllrllllrllrrrrlrrrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.r.l.r.r.r.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.r.l.r.r.r.r.l.r.r pass_llrlllllrrrlrllrllllrllrrrrlrrrrlrrl pass_llrlllllrrrlrllrllllrllrrrrlrrrrlrrr

theorem pass_llrlllllrrrlrllrllllrllrrrrlrrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.r.l.r.r.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.r.l.r.r.r.r.l.r pass_llrlllllrrrlrllrllllrllrrrrlrrrrlrl pass_llrlllllrrrlrllrllllrllrrrrlrrrrlrr

theorem pass_llrlllllrrrlrllrllllrllrrrrlrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.r.l.r.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.l.l.r.r.r.r.l.r.r.r.r.l pass_llrlllllrrrlrllrllllrllrrrrlrrrrll pass_llrlllllrrrlrllrllllrllrrrrlrrrrlr
