module

public import PeakReview.Proofs.MixM6.Part0006

/-! Mixed root 6, leaves 123803 through 141090 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M6

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrrllllrlrll : start.l.l.r.l.r.r.l.l.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1b3663666cd835a9ad4369ad86b4d68366b1b2e4d586b4d6369b06cd8d9ac1b35a635a66ad35839ac70366c6cd61b358d9ac1b36369b41b35a63666b4d68366a6b5073639a36b47436a8d69ad1cae535686ad4d5a36c691b3636c40
  decide +kernel

theorem part_llrlrrllllrlrlr : start.l.l.r.l.r.r.l.l.l.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x74f8c366cc73371b86c0f4d6c0dcd871ce35b1b360e73681cd9b0dce0d6e361ce35b1b3601cd8e70e70d9b1a9cda3710d9b1a73639d06d369b1a81f139739b43c0d9ce31ce339b46e2738035b98f81d36cd81ce38e6c7361b8dc0dc6e1ce1b38ce6c681d3f0c35ce31cce71b873806cd99b360d73360db31d0d9b19b36346cda1b3636c0dce871ce35b1b39839cda0736c6c3736835b3361ce35b1b398073639b439c35a6b1a9cda3710d9b1a9cd8dc46d365ca00
  decide +kernel

theorem part_llrlrrllllrlrl : start.l.l.r.l.r.r.l.l.l.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.l.r.l.r.l (by decide +kernel) part_llrlrrllllrlrll part_llrlrrllllrlrlr

theorem part_llrlrrllllrlrr : start.l.l.r.l.r.r.l.l.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1b8cd9b37073361b360d6d9c1d36c1b38e6c66e370366e1b873339b1cd803a667399ce0d6cd83cc741b3639c366c6cd86d1b66c361b66c3639b00e719b38d3671b386ce31b33606b9c6e1ce0366c761d8ec1e6686cd8d9b0d9b1b360d99b36075a6d1b30b9c6d86d8eb41d5681d66c3a8d9b1d8763b41e6683aaec66c40
  decide +kernel

theorem part_llrlrrllllrlr : start.l.l.r.l.r.r.l.l.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.l.r.l.r (by decide +kernel) part_llrlrrllllrlrl part_llrlrrllllrlrr

theorem part_llrlrrllllrl : start.l.l.r.l.r.r.l.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.l.r.l (by decide +kernel) part_llrlrrllllrll part_llrlrrllllrlr

theorem part_llrlrrllllrrl : start.l.l.r.l.r.r.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6cb64e5b22d9b135b26cb645b3622d696b49ad2d6c916cd89acb96c935a5b2d922d69ad11372716d3626d9368b69ad11c72d535a2d9b1365ab526cb7116b4d688c3656ca5ab949b2cd6c58b56ca435b26b645b3689b4da8b66c45acb65c935a5ccce7188b66b44d5b26cb716916cda226d9368b69ad136c9b45b4d688d8d96ad626cb9c45ad35c89ccb59b1365ce22d69ad1186d2b94b95a9366c59b36296cada520
  decide +kernel

theorem part_llrlrrllllrrr : start.l.l.r.l.r.r.l.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x7d0b9c6cdc6366d81e36c6b603ce1e741cce70e6d1b1cd68d9b3670036c6d86cd8d9b0738db1ad81b366c3666cd836cd836731b36706cd399a06d8d8e66c369b61b363673039b1b1b31d9b06cd9b0d9c6cd836cd803f426f1b635b307d01e39c38da6b61ad8d9b06e39d039c6d36c1e3706ce6366ce0d99ccd0da6b61b4d6c00
  decide +kernel

theorem part_llrlrrllllrr : start.l.l.r.l.r.r.l.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.l.r.r (by decide +kernel) part_llrlrrllllrrl part_llrlrrllllrrr

theorem part_llrlrrllllr : start.l.l.r.l.r.r.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.l.r (by decide +kernel) part_llrlrrllllrl part_llrlrrllllrr

theorem part_llrlrrllll : start.l.l.r.l.r.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.l (by decide +kernel) part_llrlrrlllll part_llrlrrllllr

theorem part_llrlrrlllrl : start.l.l.r.l.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6b35c99a39c798f307386cb64d96d236c5a835672e4cd9474e374e1e60e71d3a0d96c9b2da46cd8b9b1035b3319a6e94da346b69936d68c8d5ad35a35ad0c8da4da96d49ab5946a0
  decide +kernel

theorem part_llrlrrlllrrllll : start.l.l.r.l.r.r.l.l.l.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6ad4d6a3596b26ad50
  decide +kernel

theorem part_llrlrrlllrrlllrl : start.l.l.r.l.r.r.l.l.l.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1b35a32e9c6c6b69a70d6d93a0d6c1b339d1b81356c99cce8d6d4ea19ba9d0c35a74ce9823a7474e1b336635ac196ccd99b0db1c6cd8d98359b36366c0d6d9c18d672d1b361b36309d38e98d6999b2d9330cb59ce2746b4d9365a1c9ab993b2359b26cb64346b4d6366c4e59b389ce2d91b36c36c6c2359cb06b9935b713a0da790db33626b56410
  decide +kernel

theorem part_llrlrrlllrrlllrrll : start.l.l.r.l.r.r.l.l.l.r.r.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1d4eb42da6b644f45ba22d5b2d1cb4d916b3664d996cd889d4d5a8b6a6ad9911356ae64ec89ab6a76445ad35a336c5b26cb6434d6a66ad9365b21a239b51d35a85ba2dd11ab5a35a6cd88d5b26cb642e9ad91b4d5b211ab5a35a6ce2359b26cb690ce9ad46d4d5b21365a6cd89b362d9b11b3636c6c269ab664d996cd88d6c6cda1304
  decide +kernel

theorem part_llrlrrlllrrlllrrlr : start.l.l.r.l.r.r.l.l.l.r.r.l.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6b5c3b435a6cb91cb4d90d3572d1d685ab5a35a6cd888b6d1b1b31b2d9365872732e4d9cc4e7168b65a6cd89b362d9b11135b4e4e1ac6b35a7389d116cccd9b0d670da699ad3586b08d66cb46b4d91ad35a35a6866b58d672d0d5ad1ad36426b64d935635a6b0d66cb91b2e4d91b2d93696835a1b4d36635a6b0d72e1acd721ad35a4d65a0e5c8d9b19b4da36635a6b06b9604
  decide +kernel

theorem part_llrlrrlllrrlllrrl : start.l.l.r.l.r.r.l.l.l.r.r.l.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.r.r.l.l.l.r.r.l (by decide +kernel) part_llrlrrlllrrlllrrll part_llrlrrlllrrlllrrlr

theorem part_llrlrrlllrrlllrrr : start.l.l.r.l.r.r.l.l.l.r.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1d4ba4d5b63ad09ab9d1139c5d33a88f1ce16e25d36b0da9b3642e74736849ae74337384b5ad1da1acd9365a1cea36c6cd906b4439726bc4b5a46cba9d11b362f1789ad135c9b45ce8e9ad42dc5ba220
  decide +kernel

theorem part_llrlrrlllrrlllrr : start.l.l.r.l.r.r.l.l.l.r.r.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.r.r.l.l.l.r.r (by decide +kernel) part_llrlrrlllrrlllrrl part_llrlrrlllrrlllrrr

theorem part_llrlrrlllrrlllr : start.l.l.r.l.r.r.l.l.l.r.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.r.r.l.l.l.r (by decide +kernel) part_llrlrrlllrrlllrl part_llrlrrlllrrlllrr

theorem part_llrlrrlllrrlll : start.l.l.r.l.r.r.l.l.l.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.r.r.l.l.l (by decide +kernel) part_llrlrrlllrrllll part_llrlrrlllrrlllr

theorem part_llrlrrlllrrllr : start.l.l.r.l.r.r.l.l.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6b66b47136d8c8e70e99d31b32b66c651974ba4d9b195acca32635694
  decide +kernel

theorem part_llrlrrlllrrll : start.l.l.r.l.r.r.l.l.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.r.r.l.l (by decide +kernel) part_llrlrrlllrrlll part_llrlrrlllrrllr

theorem part_llrlrrlllrrlr : start.l.l.r.l.r.r.l.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1ad96c9b435b2d9c4da0e9d0e655d38e9c3666cc6c3270da64da5b526d6a46e4d8732e6cd864e9a936a5d21ad536a356d8e25aba76123972752ea43c7368578bc49ce35b1b30cb9d1b635b0646da70cb73a1936cc6a738d6c6cc3441b3363a59b0d66e325ae638ce5b38738c626d98d99b1b09d35b0bab446b66c3535cc7331b36366c1a2d9b361b39b0e136cd1b39b0e16d9a6206cd8cd69b26c758d8ba6b61365e20d9ae906ad3568d66ac3596ad26d640
  decide +kernel

theorem part_llrlrrlllrrl : start.l.l.r.l.r.r.l.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.r.r.l (by decide +kernel) part_llrlrrlllrrll part_llrlrrlllrrlr

theorem part_llrlrrlllrrr : start.l.l.r.l.r.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1d38d8f4c798738367386cda0e66ce9d0d9b81b35cc6d81b3a7435b0d6a6b46ad94d5b8a1b4e8d69ad5036731b61b4e8d729ad0e9d1ad535a806b6c70dd8e0e99ce8e4d61cce99ce26cb901ad35a3569aad0d69ad1ad4d6a0399b1d8e8d86cd8d9b06cd731ad83763a0d731b61b4e8d726c4e716d3688763a3a71b3626cb9c40dad4da1ba7073367386cd1366cb9c4d5b2035a6b46b4d686b4d68d69ad00
  decide +kernel

theorem part_llrlrrlllrr : start.l.l.r.l.r.r.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.r.r (by decide +kernel) part_llrlrrlllrrl part_llrlrrlllrrr

theorem part_llrlrrlllr : start.l.l.r.l.r.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.r (by decide +kernel) part_llrlrrlllrl part_llrlrrlllrr

theorem part_llrlrrlll : start.l.l.r.l.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l (by decide +kernel) part_llrlrrllll part_llrlrrlllr

theorem part_llrlrrllr : start.l.l.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1ab9b18d6d8dad0e60e71b67306c6da3a7436741ad98d9b70f03666ec3873636369b1b361e378036b61adc7035a6ae51ab4d95a86d68d9ad403b6331d9ad1ac686b666ce0d98d4d9b46c68db1b1cc738e4e71ce06ae71c86b9926cd5a35b0d80dad3566ba360799835b3a74339b1b0d9c99ac399b1d86e366c3670d6cc1d98ecc36c75a1e386b566b01b3671d83a7661ce06b35a356a36b46b581b4d4e71b31b6362399b8d8d399a436b4d472d9835cc0e9c56a9d9b0ecd839d0e73839c730e59ac1aab6ccc6726cb44369b8e70cd9b1b06b4d9b866cd81ccad5a3540
  decide +kernel

theorem part_llrlrrll : start.l.l.r.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.l.l (by decide +kernel) part_llrlrrlll part_llrlrrllr

theorem part_llrlrrlrlll : start.l.l.r.l.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6b9c36738366b46b4d686d8b6c4369b61b33661b36366cc1b3635ad0da5b620ec6d86b4d68d69ad0d9b16cd8874e3666e7039c6ccd8359ad1ad35a1b362d9b103e9d83e07c9f1c06b4d5a8da356a6cb991b60d9b1b26e38d90d66cb471ab3996a386b6364e671b20d97326cb991ad35a1b38b671366c5b36235a6b41b39a364db1b361b36706c86cb64e716c8d68d9c5b26cd8b691ac366b1b626ce39c70d7235a900
  decide +kernel

theorem part_llrlrrlrllr : start.l.l.r.l.r.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x6ba70d738366b46b4d686cd68d69ad03738761ce339c6cd81b636c3999b306cd8d5ad0d9b1ab5a03a761ad35a35a6b435a6b46b4d681cce73870e66ce70dce0366c6b351acd635a6b4039b6c7836cd8e6c074f7106d368da6d0da6d1b4d683635a9ad1ad35a1ad4d68d69ad06356c9b2e646c732e64d9c5b3623683671b1b4da385ad363359ad189ab365a3365a6ce2d10d69ad1b4d6874e369b419ad35a35a6b43569ad1ad35a0c732e71365ce2358d9b16cd89b362d9b11ac1b4d68cd9b44b5a6b45ad68939c5a738b45b362d366c5880
  decide +kernel

theorem part_llrlrrlrll : start.l.l.r.l.r.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.l.r.l.l (by decide +kernel) part_llrlrrlrlll part_llrlrrlrllr

theorem part_llrlrrlrlr : start.l.l.r.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x76c3b60f35a1db40e71ad35a35a6b4369ad1ad35a03ad686d66c1d69ad0eb4d681ce35a6b46b4d686b4d68d69ad00d6d686ce706db4366d681b3cc760d9d3835a6b46b4d686b4d68d69ad01ad8d9b0dad35a1b366c0d9d8e1b3b1c1ad35a35a6b435a6b46b4d6803b35a39ad0db16d886cda6b46b4d686b62db1075a6cb643ad365b20f38db1b609d9b3610e6b4d68d69ad0d9b16cd881ccdb46da1b2e43b1c6b4d68d69ad0db16d8836b4d96c86cd69ad0766b613b621b636c35a6b46b4d686ce62d9ce100
  decide +kernel

theorem part_llrlrrlrl : start.l.l.r.l.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.l.r.l (by decide +kernel) part_llrlrrlrll part_llrlrrlrlr

theorem part_llrlrrlrr : start.l.l.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x7671cc39c6cd8e7036d8dc371b0738d9b1ad35a1b3636b4036738d1ccdb1b61ce06d8e371b86ce0d9d3b06cf06b4d68d69ad0dad1b5a00eb46b99a1db1b1ad0e66d8d8e5c81d3ac3738d1db46e1ac0366e86cd86cd8e706d636a39c399cc1b3b1d836738366c6b35a1ad8dac0d9b1b39873339c61b4db0d73306b4da369b40797b30f80dad16d6272d1cb935a1ccd8d9c6cd838da66c6b535a35a6b41c369b361c6b365b238356ccd16b3666c26d98cdac406b399a359ac366e1ce1b63635c86da368e70da6c6b40e9b34dc66d8c6d3a1d2e4da7400
  decide +kernel

theorem part_llrlrrlr : start.l.l.r.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.l.r (by decide +kernel) part_llrlrrlrl part_llrlrrlrr

theorem part_llrlrrl : start.l.l.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.l (by decide +kernel) part_llrlrrll part_llrlrrlr

theorem part_llrlrrrllllll : start.l.l.r.l.r.r.r.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1ad335a6d0d69ad1ad35a0d5aa6ab650d69b3661ab5356c835a6b472d36272d362e6d16e89cb446cad94d95ce3286cd93665b323569aad5035a6b472d3626b4d8b9b16e272d11aad94d95b3286b4cd99366c5b3623596a9aad507362dc4e5a2da6b61b4d686e3705366d86d35a1e37065ad8d9a35a6b50d9b474d68323666e8dc361b8d8d8da6b4729b8e419366c5cb4d89cb4d62e6b45b89cb446ad9365b4c88335b1b346e26da36c1ab5356c8dad136b4686b5356c8da6d135a6cd86e236731b399871b38d989ab54d56ca36b4418
  decide +kernel

theorem part_llrlrrrlllllrl : start.l.l.r.l.r.r.r.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6cd8d9365b3236c6b618d9b31b3366c1d36c23666cd8e61b636366d81ad8733631b36359365ce3235c6cc435b46e1b361ae3635a1b36364d9b1b236c6b61c1ccd3669ac35a8e66cdc361b8cd9b3701b368733636035b0
  decide +kernel

theorem part_llrlrrrlllllrrl : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1ad698
  decide +kernel

theorem part_llrlrrrlllllrrrl : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x738b71395b2366cd8739c1b436c786b47366c35a0e66ce70d9b06ce366cdc06cd35a0d5a9ad1cd8adc53c572872b65356a39b45738a7368adc506cb9c64d999b8dc36340e71b38d9b81ad1ad9b0d46e6354da86ce6738366d9b03731c36691b635b0ada6d8539b4573628d9b1b361b363661d35b0da6b606c4dc6c6b6366c1ce8d9b41b16ccd99cc35c6c6b6366c0d688dc6e1b1b4d6c366c39c7381b36366c371b8366c66d36c366c06b4d680
  decide +kernel

theorem part_llrlrrrlllllrrrr : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1ae4d639b45ce278ae4396c9ab47368b9c4e6c573883996cd8e26e32dc73873860d69ad1ad4d686b4d68f15ca6b41b358d9365b320d6c6b616d35b09b368ae6c46cd8e70d9b1b30db1ad86d35b0361b3635b1b360e9b46d36836359b3361ae36366c6cd81b41ce39b0e70db1ae1b361cda39b03671b361b8e706cd8cda6b86cd80d66b06e2b65356a369ad856cda29b8adc50e6d15cd8a6e2b946b6366c2b69ad85369b615cda283665b8dc3626cd8d8b66d1b361b8d840
  decide +kernel

theorem part_llrlrrrlllllrrr : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r (by decide +kernel) part_llrlrrrlllllrrrl part_llrlrrrlllllrrrr

theorem part_llrlrrrlllllrr : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.r.r (by decide +kernel) part_llrlrrrlllllrrl part_llrlrrrlllllrrr

theorem part_llrlrrrlllllr : start.l.l.r.l.r.r.r.l.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.r (by decide +kernel) part_llrlrrrlllllrl part_llrlrrrlllllrr

theorem part_llrlrrrlllll : start.l.l.r.l.r.r.r.l.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l (by decide +kernel) part_llrlrrrllllll part_llrlrrrlllllr

theorem part_llrlrrrllllrl : start.l.l.r.l.r.r.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1cda369ad837835b1ccd6986cd98d666a1b68e6b5035cc7335a707335a635a6687368da6b606b4e35a6b435a6b46b4d68356a9ab5435b1ccd6986cd9365b3203acc371b866d35a366c39c1cda366c39e0d6c6cd98789cda39b01ad660
  decide +kernel

theorem part_llrlrrrllllrr : start.l.l.r.l.r.r.r.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x6cd98e66cd83666cd86cd8d9b03a6b61ad8d9b30366c6cd61b358d9ac1b36364d5b21b35a63699ad35a0d99b361b36366b00d9c6cd61b36366b06cd8d9b0d9b1a1ad98e66b4d83666cd86cd8d9ac06cd6369ac366b1cb935a0d96cc6ccd9835a6d1ad35a1ad35a35a6b41b358d9366b1b2035a6b1b3635a0da6b61ad8d986e39b41b3663666cd839d1369ad86b3606cd8d9cc3666c369ad86b63583671b361b36351d3a361b366399b383c41ad35a35a6b40
  decide +kernel

theorem part_llrlrrrllllr : start.l.l.r.l.r.r.r.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.r (by decide +kernel) part_llrlrrrllllrl part_llrlrrrllllrr

theorem part_llrlrrrllll : start.l.l.r.l.r.r.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l (by decide +kernel) part_llrlrrrlllll part_llrlrrrllllr

theorem part_llrlrrrlllrl : start.l.l.r.l.r.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1b38d9ac366b1b4d60d5b26cb6435b1ccd6986ccd99a83969ac6cb93561b8b713568d9b46d873846cd8d99ccd09b33598d699ab4d60d9ab50366b1cb93586b4d6371b8711b398d9ce30c6b4cd69b435a6b46b4d6835a9ab641cd8e6c370b6c6b61b35873639b04da6d86d361b8dc16cd8d9b30d9a6d0da6b61b4db030e719b634e61ce39c39c366c6c9cd8d063569ad1cae535a1b8ae535a39b456d8a72b506cd6366ccc20b666b351b89b5a346b5356c8db44db1a1ab64d96c8da6b61366c6cd46e2366c6cce66866b8d989ab5365b236d104e6b46d6871ad366a36b0e61ae63699b3235a6b50db46d683596b26ccb651b5a29b356a36b405cccd98d9b1a6c6b6393608
  decide +kernel

theorem part_llrlrrrlllrr : start.l.l.r.l.r.r.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x74da35b1b3660dba0d731ccd9c1b334d9c6a1cda35a6cd80d731ccd9c1b33670d9c61cda35a6b606ce366b0d9ac6cd60d6a6ad90d731ccd6986cd98d99a0339b46cd61b86b4d9b0d371b81b4d6c366c371cd8366cc733661e26d35b0d9b01d0f19cdb431e3a6b438da6b61ad35a1cf016cd98e6e19b68ce08
  decide +kernel

theorem part_llrlrrrlllr : start.l.l.r.l.r.r.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.r (by decide +kernel) part_llrlrrrlllrl part_llrlrrrlllrr

theorem part_llrlrrrlll : start.l.l.r.l.r.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l (by decide +kernel) part_llrlrrrllll part_llrlrrrlllr

theorem part_llrlrrrllrllllll : start.l.l.r.l.r.r.r.l.l.r.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1b635b22da9ab644e6d45cda22e66cc9b32d9b116cb664d996cd889ad4d96cc8b5a9ab66444e66cc9b2e7116cb664d96cd889ad9365cc8b5a9ab66445b362d9b1366c5b3622d9b16cd89b362d9b113665b3626cd8b66c45b2d9b1366c5b36222369ad46d4d5b21e37416ce64e65b362365a6b4369ad91ad4d5b209b364d96ce2365ac9acb4369ad86b5356c82d996cd89b362d991b4d6a26ce64e65b362366b1acd9a1184e5c9b16da8b6d44d689d36a2e9ad44f1722d5b26cb6645ab64d96cc89cd6a2e6b5111cb93636d45b689ad0e6b51736a272e46d366cc2b69ad614dd15ba2822
  decide +kernel

theorem part_llrlrrrllrlllllr : start.l.l.r.l.r.r.r.l.l.r.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1ad362dd16e89cb44db26d174e2da9ad91399736888d69b1ba2dd135a1b8b744d68e9b61ad4d6c878dd044d9b16cf189b38b9726b11b362d9b1366c5cb93620c
  decide +kernel

theorem part_llrlrrrllrlllll : start.l.l.r.l.r.r.r.l.l.r.l.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.l.l.l (by decide +kernel) part_llrlrrrllrllllll part_llrlrrrllrlllllr

theorem part_llrlrrrllrllllr : start.l.l.r.l.r.r.r.l.l.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1b362d9b1366c5cb4d88d9b16cd89b362e5c9b10d9b26ccb6691ab993665b3620b9726c5b68b744d689cda2e6d139722d6a6ae645ad4d5b226da8b6d44472e4d8dc6da1c4dd1cda1b16b5356c8d9b13c6e8226ccb664d9b16b4d88d99b31b3635a9b044
  decide +kernel

theorem part_llrlrrrllrllll : start.l.l.r.l.r.r.r.l.l.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.l.l (by decide +kernel) part_llrlrrrllrlllll part_llrlrrrllrllllr
