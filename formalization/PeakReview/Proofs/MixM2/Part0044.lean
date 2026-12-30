module

public import PeakReview.Proofs.MixM2.Part0043

/-! Mixed root 2, leaves 775355 through 793008 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M2

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrrrlrlrlrlr : start.l.l.r.l.r.r.r.l.r.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6bc6399e70e0e6e1c6da366c39b81b366c36e0d9b1a73a366c03d1ae6399b70e039cda1e1b6370d66cc3b387670766c36cd806cd6c6e0e736835b361b6c3b0d99ccc06cd8d3718d9a9b368e9e10d9b1a6b3634770ec35c73301ae798798ecd81b9d03c6798ece0db361ad9b039d1d98ece00e6c71ce3744e9e61a1b6339b8369b474f4273637440399e63b81d3730738d9b0d9b360d9b1d86d3630e719b8d9b074f30d9b1e01b4d78c3b866e366c3b81b39b0f0e9b19cd9b006cd99b360d9b8d836cc750e786cd8d1e70e3ce1c1ceb0de0f387603738786db0ec35b361b383cc76706d9b0db3601b369b0ee0e66e361db0ec35b361ae01acd8d39c635b1cce1b4da3a7a18366c69b363479c38d6e1ccd800
  decide +kernel

theorem part_llrlrrrlrlrlrl : start.l.l.r.l.r.r.r.l.r.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.l.r.l.r.l (by decide +kernel) part_llrlrrrlrlrlrll part_llrlrrrlrlrlrlr

theorem part_llrlrrrlrlrlrr : start.l.l.r.l.r.r.r.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1cccd9b1d3874ecd81ae8f40f1c6e67381d373074da366c371b360d9b1e1b358d0d9c71ce8d9b074f30d9b1d80366cd366e06b66c1d98e8763b360e9d83d18e6cd8734763c3ce0764ece0f3876e0039c67339c3a63a7673035d1ba06b9d686e1e883b336366c6c1d9c66cd8c1d9ac6cd8d6c0ecd8d81b56a6cb646d365a1b4d5b2366b406d4d6c8ec6b63390ec761cd987366c66b6340ece1b99b81d8f306cb3658e59a8d969b2c6cb365a01d9b46d86cd83b4d5b2366c366d1b36035acd366c366b1b360763d0cd966c6b3586ad365a359b2c01d9b1c8ecd8db0d9b036ccd6c366c6cd81d9b19b36307666cd30ecd81b56c9b2d91ace65a1b5356c8d9ab00f638f13b31d8763b0366c6d68b9369a00
  decide +kernel

theorem part_llrlrrrlrlrlr : start.l.l.r.l.r.r.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.l.r.l.r (by decide +kernel) part_llrlrrrlrlrlrl part_llrlrrrlrlrlrr

theorem part_llrlrrrlrlrl : start.l.l.r.l.r.r.r.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.l.r.l (by decide +kernel) part_llrlrrrlrlrll part_llrlrrrlrlrlr

theorem part_llrlrrrlrlrrl : start.l.l.r.l.r.r.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1ae4d6a366d0d6a6b646cd82d96c9b2d46cd686cb64d9728d9b4135a6d1b3686b935a8d9b416ad35a35a6b0d5a9ab51ad35a08d9b16d25b4b926cd8cd9b12d696d2435a6b46cd86cd8d9b05ad35a8d9b4366b51b36826b535a8d9b435a6b51b3682d5aa6ae51ad35a1ab5356a35a6b411cb2d64da5c972d20
  decide +kernel

theorem part_llrlrrrlrlrrrl : start.l.l.r.l.r.r.r.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1baec635d8f01dd03e173a399b70ec1ce37387603bc635d8e00dd8c6bce1e07338d9cc3666c6cd81ce8d9cc73366701b8d9b0f0db19cc39c66ce6c1b36336c60d9b1e29b363b19ac0d6c78cd9c1b33670d9b1b3601b3738760e66e70ec0e719b31b361b3718d9b03cc6bb18738d9b0d9c6cd80e719b31b366c61ce3366371b078b65a3b8761ad8b690ec5b3364763b0d9b1a6cd8d01ce6c38dc670d99b706cd8cd98366c78b1b363b19b2c00
  decide +kernel

theorem part_llrlrrrlrlrrrr : start.l.l.r.l.r.r.r.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1ec6e60f3a0e71ba70ec366cd873366c0dccdc1b3666cd8074f0ec66e70dce07638d9b361b9c00db8d8f1b81ce3cc6c72798d66cd8e7036cc6b736003ce1d8738cd9b3606e70ee0e719b306cd8d9b0d9b1d99c6ce301e3366cd879c0ec71b366c39ce0366c6738c6cd86ce718d9b01b366c639c6e0dd86c74ec39e03c66cb4e58d672c35a6cb46b36580e719ce31b4d9b18736339c6371b41cb968ee1e1b2d0ec5b4cd91d9b0d9b19b363006cdce0d99b30db1b0d9b1e66c6ce360763b363666c03b1d86ccd9ce0763b0d99b306cd8d9b0d9b1b666c80d9d3874ecd81ba3d0766b646cda86cda36c06ce718dd86e0d9b1cec3703c66cb9365a365a6cb436c9ab646cd96800
  decide +kernel

theorem part_llrlrrrlrlrrr : start.l.l.r.l.r.r.r.l.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.l.r.r.r (by decide +kernel) part_llrlrrrlrlrrrl part_llrlrrrlrlrrrr

theorem part_llrlrrrlrlrr : start.l.l.r.l.r.r.r.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.l.r.r (by decide +kernel) part_llrlrrrlrlrrl part_llrlrrrlrlrrr

theorem part_llrlrrrlrlr : start.l.l.r.l.r.r.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.l.r (by decide +kernel) part_llrlrrrlrlrl part_llrlrrrlrlrr

theorem part_llrlrrrlrl : start.l.l.r.l.r.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.l (by decide +kernel) part_llrlrrrlrll part_llrlrrrlrlr

theorem part_llrlrrrlrrlll : start.l.l.r.l.r.r.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x74e8d9ad439c73835a9ab51b4d5aa1b4d6a343a746e536a1b3a741ad4d68d95b8a6ae50d729ad46b64d96e220da366d1b1b31cb361ab65395738a36a5ccb67123975268d95b329ce2b9b1478cec782dc67636c126cb664ba6906366c66cd8cd86b63369d1b4d6a1ce3906b3561b3366c36999acd838366b1b3586cd639c6e06cda36b436b4766c06b4dc5a35a9ad0d69ad1ad356a0d9ad1ad935686b4d635a72b640738d8e71b839c6e1d83b361c766c3835a9ab651b355e3286cd6a366c1b66e0d8d6d8e1ad43a6b1b501b3639d8371d83ad1d9b0766c3835a6b46cd686cd68d9b06cd5a36cd836b61c0ec761d89d9b06cd8d9b0d9b18eb3601ad38d5a9b40
  decide +kernel

theorem part_llrlrrrlrrllr : start.l.l.r.l.r.r.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x7636370d9b1c9b39c366e0395ce370e435cc935ac6b46cd8c366c726cd8ec371e072bb1d87887949ad635a359ac6a0
  decide +kernel

theorem part_llrlrrrlrrll : start.l.l.r.l.r.r.r.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.l (by decide +kernel) part_llrlrrrlrrlll part_llrlrrrlrrllr

theorem part_llrlrrrlrrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6b6c70d6d8f0399b3878d8d8db1b361cdb00dad86b660e6b46b35a1b8db40d99ce36c39c1b636c367361b39c073634e6d1b398d86e360d9b1ce1b36366c366c6e01cce669cd8dc0dc66cd8e606b3658d66b0d9ac6cd60366ce9c39b06cd9ce1b606cd86ce70db0da6d1ad35a1d3a369b40d6c761b4e8d69ad0e71b4da0356a1bc63d30e9d0d9b39c39b06cd9d386cd81d3681b367836738366c6cd86cd8d9b0367386ce706ce366cc366c6cd80d9b31b3586cd6366b06cd8d9b0d9b1b3606cd367383969b8d0da6d1ad3968366b1b3586cd6366b00e6c761ce366c39c6cd81ad8db0e71b358738d9b01ce366c371cd8366c76878ed80e9d1ad35a1ce369d06cd6366b0d9ac6cd600d9b1ad86b4d68d69ad00
  decide +kernel

theorem part_llrlrrrlrrl : start.l.l.r.l.r.r.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l (by decide +kernel) part_llrlrrrlrrll part_llrlrrrlrrlr

theorem part_llrlrrrlrrrllll : start.l.l.r.l.r.r.r.l.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6
  decide +kernel

theorem part_llrlrrrlrrrlllrl : start.l.l.r.l.r.r.r.l.r.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1b35a35b26ad0da6b1ad356c83b1e16ce6c36e0c6d8e336cdc1c0d69ad1ad35a1ad35a356a6b41b358da6b0d726b1b70e3035b26cae711b4ec715b637086cd5b236b41b99ce0d6d8d836c743669ac1cae535a8ecd86d9b056d9b0db360a769c3b3682bad368766b4143715ce29cae51d8e2b6c6e14ecd86d9b056d9b0db360a0e738785b66c36cd8359b0ed38766d0766b0db3580c738da6c39b8336c786cd8766c36d836cd86b0680
  decide +kernel

theorem part_llrlrrrlrrrlllrr : start.l.l.r.l.r.r.r.l.r.r.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1b358d9ac369ac6b4d60d9b1e326b64d8e738710da71ad3686b4da35a6b41b36366b0d9ac6cd60396e26b4766c36d82db361b66c13b38766c15d9b0ecd821b2e71395b88ec65b63c2766c36cd82b6cd86d9b041b8e6c36e0b6cd86db06ccd8766c3b360db361b66c04e71b358739c19b63366c36cd86d86b66c3660c1ad35a3b1d985798eb4e0a73a2ba761435a9ad1d9c3b3682bb4da1d9b414ec76615e63b4c28369ac7663b360bb361b66c13a7985763b30872dc4d68ecd8766c1b66c368763b4c3b38766c040
  decide +kernel

theorem part_llrlrrrlrrrlllr : start.l.l.r.l.r.r.r.l.r.r.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.r.l.l.l.r (by decide +kernel) part_llrlrrrlrrrlllrl part_llrlrrrlrrrlllrr

theorem part_llrlrrrlrrrlll : start.l.l.r.l.r.r.r.l.r.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.r.l.l.l (by decide +kernel) part_llrlrrrlrrrllll part_llrlrrrlrrrlllr

theorem part_llrlrrrlrrrllrl : start.l.l.r.l.r.r.r.l.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6b4d68e5729ab50d6a6b46ad4e56ca0d6a6b51b2b714d5ca1ab94d5a8d5b29b8adc5035a6cb46b4d686b4da356a6ad41ad35a35a9ad0d6a6b472b94d5a80b55b29b8ae7146b536c7856d8db0a1ad3656ca366b541ccad9c539c573628f19b8cec6d814dcc574a1cae5356a3b361b66c15d9b0db360a75a6b43b35a0aeb4d68766b41439c5738a6e2b7146d8e2b6c6d8536cd86d856d9b0db360a0dc56e29ab946d9b0db360b6cd86c4eb4d68769ad05d69ad0db4d68227362e6d13716e22db61b16b66c36626d9b0db360b6cda1b1104
  decide +kernel

theorem part_llrlrrrlrrrllrr : start.l.l.r.l.r.r.r.l.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6b4d68d69ad0d69ad1ab535a0d69ad1ad4d686ad4d68e5729ab5035a6d1ad35a1ad35a35a6b41ad35a35a6b435a6b46b4d680b95ca6ad4766c36cd82b6cd86d9b053b4d8766d05769b0ecd6828738ae714e56e28db1e15b636c29d9b0db360adb361b66c141b8adc535728db361b66c15b66c35b360a75a6d0ecd682bad35a1b69ad050e6c57368a6e2b7146d8f0d6cd86cc3b361b66c1b66c36cd80a1ad35a3b1da615d8eb4e0a74ec2ba7614356a6b475a6d0ecd682bad368766b414f31d69b05798eb4d82835a9ad1e63ad382bb31d69b053a7615d3b0a1cae535a8eb4d686da6b4175a6b436c89d98eb4d82ecc75a6c1104
  decide +kernel

theorem part_llrlrrrlrrrllr : start.l.l.r.l.r.r.r.l.r.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.r.l.l.r (by decide +kernel) part_llrlrrrlrrrllrl part_llrlrrrlrrrllrr

theorem part_llrlrrrlrrrll : start.l.l.r.l.r.r.r.l.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.r.l.l (by decide +kernel) part_llrlrrrlrrrlll part_llrlrrrlrrrllr

theorem part_llrlrrrlrrrlr : start.l.l.r.l.r.r.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6cd6366b0d9ac6cd8366b46cd686cd8e0d69ad1ab535a1ad35a35a6ad41b35a396c9ab435a6b1ad395b202d9b1b361b3639b073c3b1da06b5395b28d9e32bb194366ad46cda0d5b26e2b9c46b4db1e15b636c21b3656c8dc04d9b1b361b361b363b43b1d81ad35a366b4366d1b360d9ad1b35a1b358d9b019b36364ec761d3a0d9b1b361b36361b363ad0eb475b008d9b1b361b36366c1ccdb0ec75a06cd8da6d0d9b1b368369ad91b2e64e5b886b4da36c6c06cd8d9b0e6c760eb475a1d68ecd80d69ad91b356c86cd68d9b06e67383636e31b0e9ac6d6806cd8dc366c3b1d6875a3b0366c6cd86cd8d9b073636b436d1d680dc761c9db1b1b381b3639c6c39c731d83b36366c366c6cd801ad0
  decide +kernel

theorem part_llrlrrrlrrrl : start.l.l.r.l.r.r.r.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.r.l (by decide +kernel) part_llrlrrrlrrrll part_llrlrrrlrrrlr

theorem part_llrlrrrlrrrrl : start.l.l.r.l.r.r.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x73369c3674e0da6c6b4d686b4da35a6b40d9b1ae61ccda63671ad3602d69ad1ad35a1b4da35a6b41ad35a35a6b435a6b46b4d681ccda70e9c6b4d68369c6b4da1ad368d69ad0136c761d3a35a6b439c6d3681d8e8e71b4da1cce9d01ad1d3a35a6d0e71d3a0d69ad1ad35a1ad35a35a6b40e66d3a1b3a706b4d68d69ad0d69ad1ad35a030e67338738d9cc1b38d9b0d9b1b3606d35cc36731ccd9c06ce6366c366c6cd60d9b1b361b36369b035cc6d3369c1ccd9c3671b3601cce366e30d9b1b358366c6cd86cd8d9b0399cce1ce366c1b38d9b0d9b1b360366b1b3586cd6366b06cd8d9b4366c6cc1b4d8d69b435a6d1ad35a0d9ac6cd61b358da6b006b660
  decide +kernel

theorem part_llrlrrrlrrrrr : start.l.l.r.l.r.r.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x738d9b0d9ce0d9b1b361b36366c0e66d3cc1b3a706cd8d9ac366c6cd6038d9ac6cd61b358d9ac1b36366c366c6cd81cb4e668d69b8b435a6d1ad35a0d9ac6cd61b358d9ac0636c71ce366c367381b63b0e71b3586ce701ab51ce366c36738366c6cd86cd8d9b03a746b4d686ce9d06cd6366b0d9ac6cd6035a0e71b361ce366c1b36366c366c6cd81b36c70d9b36c0d9c6cd86cd8d9b01b3718d9b0d9b1b360d9b1b361b36366c0d99b39c1b366c61b8cd98d9b06cd8d9b0d9b1b3601cce6c36738366c6cd86cd8d9b0366cd86cd9b06cd8d9b0d9b1b360366c6cd86cd8d9b06cd8ec39d81b3718d9b0d9b1b360d9b1b361b36366c01ad3635a6b40
  decide +kernel

theorem part_llrlrrrlrrrr : start.l.l.r.l.r.r.r.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.r.r (by decide +kernel) part_llrlrrrlrrrrl part_llrlrrrlrrrrr

theorem part_llrlrrrlrrr : start.l.l.r.l.r.r.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.r (by decide +kernel) part_llrlrrrlrrrl part_llrlrrrlrrrr

theorem part_llrlrrrlrr : start.l.l.r.l.r.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r (by decide +kernel) part_llrlrrrlrrl part_llrlrrrlrrr

theorem part_llrlrrrlr : start.l.l.r.l.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r (by decide +kernel) part_llrlrrrlrl part_llrlrrrlrr

theorem part_llrlrrrl : start.l.l.r.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l (by decide +kernel) part_llrlrrrll part_llrlrrrlr

theorem part_llrlrrrrll : start.l.l.r.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x74da359a6cd35a0d78c6bd36861d60f19ba30d9b9b431b74339b46b6367306dd01ad986cdd36c1c3ba19ba35cc7336703ce80d666b4d606d35e30b5a6be1843a6e61b36366c359ac6b4d681dc3371acd61dd03d3a1e1d368d9b0e6cd6035a6b1b36356a07368d9a6ad1acd8d69ac0e9af861acd69ab01dc339d1ae636730739d039cda1b706d8db0d9b3873366c0e746b6367300d9b1b346cd8d9b03c66e35cc6b9c0f3a079d0f0e9d8733670e66ce06e36c6b9806cd8d9b0d66c6b36035b70c6f0ce6d1b4d7306f01accd5a9ab506bba18f19e369ae60f035a6a6cd35a00
  decide +kernel

theorem part_llrlrrrrlr : start.l.l.r.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360d9a9ad8e66c0d9b1b361b36366c1b36366c36a0db26d1ccb69b61356e21b4d8d5d3a26b99078cb71d35a1e1373a1c69b4db0d6c6cd983c6da0c1b3635a6c366c6d9368366c6b361b2e78640ec6b61d8db60763b0d69ad1ad35a1ad35a35a6b406cd8d9b0d9b1b360e9ad8758d6b01ccd8ec71b0d9b1d38d83cc71d38d731b39c0d9cda07638d9ae636c1b6c7601ad35a359ac35a6b46b4d680d9b1b4d86cd8da6c1e334d9d3686e18e66c6ec743b0d600
  decide +kernel

theorem part_llrlrrrrl : start.l.l.r.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l (by decide +kernel) part_llrlrrrrll part_llrlrrrrlr

theorem part_llrlrrrrrlll : start.l.l.r.l.r.r.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6db5e61ba0fb1c3763c01cdaeb0dc03e9d8387ecc3767039e00d9b1ad361b36369b05ae4d635a6c35b26b91ad36826cd8d9b0d9b1b360b66c6cd86b4da366d046cd8d9b0d9b1b360b66c6cd86cd8d9b04d9b1b361b36366c16cd8d9b0d9b46cd821b36366c366c6cd82da9b646b4d686cda35a6b41366c6cd86cd8d9b066d935a8da6d0da6d46b4da82366c6cd86cd8d9b05b36366c366c6cd826cd8d9b0d9b1b360b66d1b3686cda366d040
  decide +kernel

theorem part_llrlrrrrrllr : start.l.l.r.l.r.r.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1dc38d9ae6367381ce9b603b1d86cd9ce1b39c0d6d8db00d9b1b361b36359ad0367386ce706cd8cd9b1874dcc3999b3306ce3366c63b0e71b38738c706ce70d9ce0d9b19b3630d731b986cd3366c60d9b1d9b06ce3363b01ad3635a6d036770f073374e87606cd8d9b0d9b1ad35a06e3666cc374db035cc6ce70674db0d9b03a746ccd986cd9ac1ccd9c39c638d731b39860d69ad1b3635a80
  decide +kernel

theorem part_llrlrrrrrll : start.l.l.r.l.r.r.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.l.l (by decide +kernel) part_llrlrrrrrlll part_llrlrrrrrllr

theorem part_llrlrrrrrlrl : start.l.l.r.l.r.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6f13d3a1e1e63e30f38761ce337186cee0d9ce3039d1b36770399b33807cc7b183ce8376386bb1e07338d9b0d99b1b6074ec3b19b3361ce366cc00ddd3cc1e0d6e3731adc0f4e80366c6cd86cd8d9b05ad368d9b0da6d1b3609b36366c366c6cd82d9b1b361b4d8d9b046cd8d8d9b18b66c66cd89366c6c6cd8d85b3636366c621b36366c366c6cd82d9b46cd86cd8d9b04d9b1b361b36366c16d36366c366d1b3608db1696cb49b36336c4b66c5b240
  decide +kernel

theorem part_llrlrrrrrlrr : start.l.l.r.l.r.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1b3ce8760f19cdb1b60f380d9b1b361b36366c0e9d1ce3670e718735cc6ce701cce70e66ce0d9b0d731ae61b3606d8d730d9c66ce30e746ce70d9839c6cd86ce366c1c6ce70e6738366c06cd369b03b1af186cd8d9b0d9b1b3607a7438e7473339986da6b039b635cc1e741b635b0d9b0dc6b39980d66b4d80
  decide +kernel

theorem part_llrlrrrrrlr : start.l.l.r.l.r.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.l.r (by decide +kernel) part_llrlrrrrrlrl part_llrlrrrrrlrr

theorem part_llrlrrrrrl : start.l.l.r.l.r.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.l (by decide +kernel) part_llrlrrrrrll part_llrlrrrrrlr

theorem part_llrlrrrrrrl : start.l.l.r.l.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x73366c6cd83b1d86cd8d9b0d9b1b35a03b1ad87636c1d8ec366c6cd86cd8d69ad00d9d3a1ad86cdb4366c1d8f0e66d8db07336c6d80e9c6ce67380d9b1b3586cd8d9b01b36c3731d8738366c738db40f31d87638d9ce1b39c0e66d8d7301d8e8d9b63b06cdb1d806cd8d9b0d69ad1ad35a00
  decide +kernel
