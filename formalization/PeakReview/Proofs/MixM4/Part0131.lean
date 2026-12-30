module

public import PeakReview.Proofs.MixM4.Part0130

/-! Mixed root 4, leaves 2570230 through 2590217 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrrrrrlrlrrl : start.l.r.r.r.r.r.r.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b36363670d9b1b361ad35a366c0d9b1b46d361b36366c35a6b46cd80d9b1b1b386cd8d8d9c0d9b1b1ad8e1a738cd9c3591b2b650cd69b46cd86cd8b5a6b41ad35a35a6d0d9b473616cd886d36366c35a6b46b4d6835a6b46d361cb6935c8d69ad01b36366c366c6cd835a6d1b361ad35a35a6d0366c6cd86cd8d9b06d36366c35a6b46b4da01b3636369ad86cdb06cd8366366b61cda1b361b4d8d9b4db01b30d9b1b1b4db0e70d9b0738d86e36366c366c6cd86d8d7306d36c39b0371c0d99b363869b3636366c6cd86cd8346b4d68d68d9b16d0d726b46b4d686cda39b42d9b1018
  decide +kernel

theorem part_lrrrrrrrlrlrrr : start.l.r.r.r.r.r.r.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1b3636396365b361b62d90d9b1b1b386cd8d9b0db16cd80e71c6cc738e3660e6c71b3869b33663646ad433666cd8d86cc6cd8e6366c6cd83661ab671b0dc70d99b1cd8dc366c1b381b36366c365ca3656c9b362d94366c6b61b36366c1ad368d9b0d9b16d36806cdc366c366c6cd8364d9b1b36c1b4da366c1b2366c6c6ce6c366c1ce361b35b0dc366c369b1b366d0371b03666e31a6cd8d8d9b1b360d91b2d98d4d99b1b36366c1b3018
  decide +kernel

theorem part_lrrrrrrrlrlrr : start.l.r.r.r.r.r.r.r.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.r.r.r.r.l.r.l.r.r (by decide +kernel) part_lrrrrrrrlrlrrl part_lrrrrrrrlrlrrr

theorem part_lrrrrrrrlrlr : start.l.r.r.r.r.r.r.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.r.r.r.r.l.r.l.r (by decide +kernel) part_lrrrrrrrlrlrl part_lrrrrrrrlrlrr

theorem part_lrrrrrrrlrl : start.l.r.r.r.r.r.r.r.l.r.l.ok :=
  Work.join start.l.r.r.r.r.r.r.r.l.r.l (by decide +kernel) part_lrrrrrrrlrll part_lrrrrrrrlrlr

theorem part_lrrrrrrrlrr : start.l.r.r.r.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1d2ea672d9b1ae60f21cc6d998dc6c6cd86b6360ece63718d9ce1b03656a1ae5ce39d0d8751a1b0
  decide +kernel

theorem part_lrrrrrrrlr : start.l.r.r.r.r.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.r.r.r.r.l.r (by decide +kernel) part_lrrrrrrrlrl part_lrrrrrrrlrr

theorem part_lrrrrrrrl : start.l.r.r.r.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.r.r.r.r.l (by decide +kernel) part_lrrrrrrrll part_lrrrrrrrlr

theorem part_lrrrrrrrrlll : start.l.r.r.r.r.r.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6b4d5a8da35a6ad46d835b1b1b368db02da9b46b4d5a368738d5ad1b04d9c56ce29b36362b9b1b146e362b66c5366d873856cd8dc286ad4d995ca8d56a9b32cd9941732d371b16ce2368d9b174e26cd8d8b9b1b11b60d5ab46d1ad3665ca36c08d69ab51b61b2d9386b4e3985ab4d5d3236c356c9ab5646d835a6b46d86b4d68d827334ae71b14db1b61cc56d8db0e6c28d5b3166ccd366c6c2c3659ab662c6b542e71b16b4d89b368e70b66c73846d86cd8d8b5a6c4db1b61b3616d8db0d9b08d6c1ab53665b3236c356a6ccb6646d810
  decide +kernel

theorem part_lrrrrrrrrllrll : start.l.r.r.r.r.r.r.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1b34db1b0cb66c6c6cd8d9b0698d6cd86ce1b3636366c6b60cc35cc56ccd9b0a6cce5c2d96c6cb644366c6c6cd856cd8d9b0d9b0a6d8d8d9b1b834d9b1b361b36366c1986ccd98ad9b1b8d85399b256cd8db1b0a0cda6c6cd86b4da369b07266b535a35a6d0d69ad1ad4d683931b36366369b1b360d9335a6cd1b6361ad4da369b41b3186cd366c6c34cd9b1b386d368d9b06cc63666cd8d8666cd8d8d9b1b360e4c1b36366c366c2d99b31cb91366c6cd86cd8d9b066b4da35a6d0d9b1b360c35b30d9b1b61b636c199b35a366c36c6d8331b3636366c6cd834cda6c6cd86cda369b069818
  decide +kernel

theorem part_lrrrrrrrrllrlr : start.l.r.r.r.r.r.r.r.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1b8d8d9c2b6c6d86cd858d9b1b636196cd8dc366c6cd834c397315b38e70cc6b98ad99b36190d996b4c9b36362d9b1ce11b61aad99399a5b3639c236c0cdb1b61cd867336635a26cda366c36c7360d35ad1ad35a1b4d6c1a1b3586d8d8e70cd99a9ad18d99b6361c9b36366c366c6cd8390d9b306b4e8b5a744d9b1b16cd8d688db0d6996b4d689b36362d9b873846d818
  decide +kernel

theorem part_lrrrrrrrrllrl : start.l.r.r.r.r.r.r.r.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.r.r.r.r.r.l.l.r.l (by decide +kernel) part_lrrrrrrrrllrll part_lrrrrrrrrllrlr

theorem part_lrrrrrrrrllrrll : start.l.r.r.r.r.r.r.r.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6ad68d69ab50da6b60b39b546e14d56a72d91ad4d86b4d68d69ad0666ab65a8d56a72d50dad1ab5a0cc356a6d46b4da1b35a35a6d0666ab56a356a6b50da6b5a0cc6d36369b360d6a6d1b4d8393356a9b946b4da1ad35a8d5a9b507260e71b85d326d8d9b0d9b0ba6d86e11b61b636c39b0b99b31ad1366b46cda1b4db05ad6366b4366d8235b02
  decide +kernel

theorem part_lrrrrrrrrllrrlr : start.l.r.r.r.r.r.r.r.r.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1b4d8d9b0d9b1b360ccd69ad46ad4da86cd8d9b4198d9b1b6361b4d8d9b06b4d86d36366c35a6b46b536834c366c6cd86cd8d9b0699b4d8d9b0d9b46b4da0d31b3636366c6cd835a6c366d86cd86cd8d9b06b4d80da6d873615b36c39c29b35a369b436c6d82cd9ac6cd686d36c161b6366c366c2b6c6cd86cd85366c6cd86cd8d9b059ad368da6c35b1b360b02
  decide +kernel

theorem part_lrrrrrrrrllrrl : start.l.r.r.r.r.r.r.r.r.l.l.r.r.l.ok :=
  Work.join start.l.r.r.r.r.r.r.r.r.l.l.r.r.l (by decide +kernel) part_lrrrrrrrrllrrll part_lrrrrrrrrllrrlr

theorem part_lrrrrrrrrllrrr : start.l.r.r.r.r.r.r.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1b3639c2d726b44db1b361b3619b6366c39b08d6c371b61ce172d935a26cd8d9b0d9b60cd9b46cda1b36c186b60d9974c9b8d8b71b11b61b32d69939b1b16cd8d88db02ec65a6e8d8b991b61b398d68bb1935b1b361cdb06736a370c35b06ae65a368e9969b8d8bb191b604
  decide +kernel

theorem part_lrrrrrrrrllrr : start.l.r.r.r.r.r.r.r.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.r.r.r.r.r.l.l.r.r (by decide +kernel) part_lrrrrrrrrllrrl part_lrrrrrrrrllrrr

theorem part_lrrrrrrrrllr : start.l.r.r.r.r.r.r.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.r.r.r.r.r.l.l.r (by decide +kernel) part_lrrrrrrrrllrl part_lrrrrrrrrllrr

theorem part_lrrrrrrrrll : start.l.r.r.r.r.r.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.r.r.r.r.r.l.l (by decide +kernel) part_lrrrrrrrrlll part_lrrrrrrrrllr

theorem part_lrrrrrrrrlrll : start.l.r.r.r.r.r.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1eb1cd87968f33581dc38768d8ed86c36703e718ec3b8d687671a0eb4767075a3b3580eb1d879c63b07598eb0ecd31d9c600eb64e719e383a6b671a0d8f46ad986d99a6cd8e6073a81eb6370e9b079b46cd81d9c66cd8d9b03ad8d9e0da6b601dc8ecce60da9ab66c6c074d9b0d9a39b386ce0e9ad8db0d9b074e71b46cd80f3351d6c35876c71cc3b636c367000
  decide +kernel

theorem part_lrrrrrrrrlrlr : start.l.r.r.r.r.r.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1d9cc6c6cc763671ad0e731cc1d9b0d8f31b0f38d61d35c6b406cb9726c365b4d8369b1b58d9cc1ce369b4039b6c4ec761ce66c36c0d9c6b65b3600e9d36d1ad87336c0e9ba366c0ece70d9b0d69b46cd81d731b39c1d4d5b403b36370db1b6075b1b361d36c07999b3636703b36366366c6cd80366cc6cd8d9a1cce63986ce9b60d6b46cda1cce60d9b1b3a8d9b01ad8d9c6a35b1b361b360ea6cd8d9b0da707635ad1b361ccd801d39cc731b31e6e46ce0eccec07746cd83ce1ce0eb9c366c369ad81e6e46ce01b2e731b0d973398d8399cc731b31d8e6746cd83c6ce1b3800
  decide +kernel

theorem part_lrrrrrrrrlrl : start.l.r.r.r.r.r.r.r.r.l.r.l.ok :=
  Work.join start.l.r.r.r.r.r.r.r.r.l.r.l (by decide +kernel) part_lrrrrrrrrlrll part_lrrrrrrrrlrlr

theorem part_lrrrrrrrrlrr : start.l.r.r.r.r.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1ecce6d0766c1d6b6360ece9ac06b535e30e9d81dc6b43b1cc3b635b0e6d07746cc0ecce61dc6b41d96d8d83b6363a6d800f98e3b361e60eb61e61ec3ad80e56b99878e6398ee3661e600f4d6ccd0f0d3b370d8d9b1b36075b86cd87535b406b66e1cc39b871a738e70dc6c06e663999b36367039e501eb668766c1ad635ac1d8ec3741e791b83c730f2dc367837272e701f26dc1b80f2d8d3a6b6079b1b81d5b3743c60eccda6b98003666eb60e6b660d87a3d0f434f4d8f1ac359e361cce7807a3d0de807d198d66b6718d9b4d83a6d983d180
  decide +kernel

theorem part_lrrrrrrrrlr : start.l.r.r.r.r.r.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.r.r.r.r.r.l.r (by decide +kernel) part_lrrrrrrrrlrl part_lrrrrrrrrlrr

theorem part_lrrrrrrrrl : start.l.r.r.r.r.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.r.r.r.r.r.l (by decide +kernel) part_lrrrrrrrrll part_lrrrrrrrrlr

theorem part_lrrrrrrrrrll : start.l.r.r.r.r.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6ad54d5b328d5aa8d6b1c2d9995ce38d26b6362b66c6cd8586cccb39c6c6c586acd958d6a84da55aad54a8
  decide +kernel

theorem part_lrrrrrrrrrlr : start.l.r.r.r.r.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6ccd2d9b1ce14d99c99b63636c6c30d99a572d343556ccd29ad50b66c73856cd8e70a6cd8e6c366d82b66c6cd86cdb0586cd8e70adb1b1b3614d9c6cd856cd8d8db1b0c86ccad994e6c6c57363628d55b329b334ad9b1b14139699b36366c6c346b4d366736361a1ad33a686ce36363366c6c6ce1a355a85b3636366c6cd8366366c6cd86cd8d9b06cc36669b3639b06cd86cd8d9b0d9b1b360da6c0d99b361a6d8d8d9b1b0d986b66364d99b36361b3036c6d86cd856d8db0e6c29b36366c366c6cd834d9b46cd86cd8d9b061b638e63366c6cd86cd853671b31a6cd8db0d9b1b360d0235a56d346ccd98ad99b3851acad651aab66694d6a85b3352e68d99b3856b663435a5b33583719cc56ccd98d46ab430
  decide +kernel

theorem part_lrrrrrrrrrl : start.l.r.r.r.r.r.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.r.r.r.r.r.r.l (by decide +kernel) part_lrrrrrrrrrll part_lrrrrrrrrrlr

theorem part_lrrrrrrrrrr : start.l.r.r.r.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1b2eb1e8636c9acd6c6c1cdb306c76c71ce0f4d8d703b336c6c1d9b1b1b636c0375a1cd6cc03a9adccc6ad9b1cc1ba1cc0da70eb4d63738e343a6cd86b4766399b1b4c0eb1d99a0d69b1accd98d61b3356074ecd8d8e61d96ce074d9b1b361b38e703b36368d9b1b3601dc6723b641b33639a71a8d96e31b368d8da60e9d9407994ea0
  decide +kernel

theorem part_lrrrrrrrrr : start.l.r.r.r.r.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.r.r.r.r.r.r (by decide +kernel) part_lrrrrrrrrrl part_lrrrrrrrrrr

theorem part_lrrrrrrrr : start.l.r.r.r.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.r.r.r.r.r (by decide +kernel) part_lrrrrrrrrl part_lrrrrrrrrr

theorem part_lrrrrrrr : start.l.r.r.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.r.r.r.r (by decide +kernel) part_lrrrrrrrl part_lrrrrrrrr

theorem part_lrrrrrr : start.l.r.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.r.r.r (by decide +kernel) part_lrrrrrrl part_lrrrrrrr

theorem part_lrrrrr : start.l.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.r.r (by decide +kernel) part_lrrrrrl part_lrrrrrr

theorem part_lrrrr : start.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.r (by decide +kernel) part_lrrrrl part_lrrrrr

theorem part_lrrr : start.l.r.r.r.ok :=
  Work.join start.l.r.r.r (by decide +kernel) part_lrrrl part_lrrrr

theorem part_lrr : start.l.r.r.ok :=
  Work.join start.l.r.r (by decide +kernel) part_lrrl part_lrrr

theorem part_lr : start.l.r.ok :=
  Work.join start.l.r (by decide +kernel) part_lrl part_lrr

theorem part_l : start.l.ok :=
  Work.join start.l (by decide +kernel) part_ll part_lr

theorem part_rlll : start.r.l.l.l.ok := by
  apply Work.checked _ 0x6c
  decide +kernel

theorem part_rllrl : start.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1cb4d4d69ad1b5a5b22d355acad947236b19b53075a5ac86b4d68d66cae51d1ab695b28ead07538eac703ab4d681acd366c6cd0f4e0d99b3635c1d69b00eb4750d66a6cd9a56b4a3ab4366b4ad651d836cad91d46b55b23b01d5b23ad06cb5935aa6d51d386b4da358365a9b4d39c3666c0d96b26d906b399d4e1b360ec63566d8e1a9b5381b0
  decide +kernel

theorem part_rllrrl : start.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1cb4e5b2355a6f0d8d9d86c36726c6cd8d81f4386ae6731e3360d5b36366c0d66a1ad3695b4a3b4366b2b5946d81aad36c9c6ccd86b4e35b1c0ec35b36366c6c1ad9b1b3606b53583672b94761b355aa3b00db65b21db2d9035b16c9b2d93b1c733b0365a9b366c0e3969ad1b836731d86cd86cccd9a16ab06b52d9366c9b361b2d9366cc19b34d68d86cad9b30b56cd84d56a81d96c8e5a0d6c9ad1ad3599a96cb24d6c8d69b2ab65946cd90d69cd364ad9b251d6a1acd9656cb4a36b4076d0ecad641ab4b5a4d9a6cd85ad3272e46b64d9b0b669b36135a5a0e996b49b552d6aa8e5c8d9b196b46b40d6c9b2da40e70
  decide +kernel

theorem part_rllrrr : start.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1e70b99396a3ae5369cc356cd839c6b36359ac35b1ad81b38768eb435a6cd86cd9b03d81ad34e6d1c1ce35a6b4735a0ec399b35b0d6b41e43972726b4d5a8e80dcd6939ab503656ce61b2b66c1ce36ac6d9b03cf40d5a799b8c36666cd8e07ad0e0da9ae51e1ab53a56d28dd035a6b46b38d707986acd9a99b363b06d8e36c740e7a06b4d5a8ec356a72b651d6806e715ad86ad6807669b1acc6b59ac66b48e3a746cd4b65470d99b63836b4b5a466cd9b16b2386b606d69ab46ad4c1b398d9b0dad1ccd98b9a691d86b4d8d965cce60ec1b3986cad4d9b15b3628ec93656a6cd8ad9b14756ca03aad68db400f9738875ca0
  decide +kernel

theorem part_rllrr : start.r.l.l.r.r.ok :=
  Work.join start.r.l.l.r.r (by decide +kernel) part_rllrrl part_rllrrr

theorem part_rllr : start.r.l.l.r.ok :=
  Work.join start.r.l.l.r (by decide +kernel) part_rllrl part_rllrr

theorem part_rll : start.r.l.l.ok :=
  Work.join start.r.l.l (by decide +kernel) part_rlll part_rllr

theorem part_rlrl : start.r.l.r.l.ok := by
  apply Work.checked _ 0x1d92ea7c87a866b934b6b49acc6c6d64db8ce635a0e706e38733c70c3999cc729d2d66b1cd8dc1ad35a60f4746d69b638359b337180e6d46f2740d9b51ce0d9acb51b5a6d31ab506e387380eb949bb31b31e4d01e4f951c0dab663568ecc7a1db1b361b36c0ed9370e6c07653b1ce1d8e0ecc766c793741b3601ecc3f20ea76606f195a8d69cd38ad650da6d681cb6af1c1b33643b31e1d9b361b3703b3636c03749db30f80e9d473a035d8ce459ad35a34daa96d26cb646cb64d681d9b1b23b34766c6d80f9439d684d6672b658d5a80d99ad986ccdcc1d69ad1a3b301abda4e5ab23788a764bb6361c3b38d4760e58e3472d503d917523968
  decide +kernel

theorem part_rlrrll : start.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x76a6730f3398396b4b5a4da5ad23635a5ad26b62d6c47075a5ad26b4b5a471ad2d6935a5ad2380e5ab5a3ad0399cc733986b4b5a4d9b1b46cd8d839c35a5ad273398b99cc470d5a9ac6b4d68da6d071ad3635a6d1b34381bad1d680
  decide +kernel

theorem part_rlrrlr : start.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x72b6d368b56a471b56a5b230ed68cdad1839762736334d66a73686c39c9b364669ad35a4d69ad239c9b4da436074bc4ec3974369b45b2d92738b66c46c6b4d68b5a4db1b61c6cb66c23603ad1d46bca71da5e62f148dda40eb46b40ee66c33b36187b3619d4c1d4b94d96cc6cb646cb66c36731b3606b63356a35b19b3621b636cd81b2b6635a6b4356b1ab5a0d99b9c31b33661b336c631b3378f063666dc30d969b62d039d86d697480ecb64da35a6c366c6cd86b46cd8e71b0da0db28d969ad1ad935a1b3378f063666e70c36730e6c6d68d86b606e9d1c6cc01ce3d9a1d680
  decide +kernel

theorem part_rlrrl : start.r.l.r.r.l.ok :=
  Work.join start.r.l.r.r.l (by decide +kernel) part_rlrrll part_rlrrlr

theorem part_rlrrr : start.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6ecd1d6833a9d44dad35a16ad48
  decide +kernel

theorem part_rlrr : start.r.l.r.r.ok :=
  Work.join start.r.l.r.r (by decide +kernel) part_rlrrl part_rlrrr

theorem part_rlr : start.r.l.r.ok :=
  Work.join start.r.l.r (by decide +kernel) part_rlrl part_rlrr

theorem part_rl : start.r.l.ok :=
  Work.join start.r.l (by decide +kernel) part_rll part_rlr

theorem part_rrll : start.r.r.l.l.ok := by
  apply Work.checked _ 0x6
  decide +kernel

theorem part_rrlrl : start.r.r.l.r.l.ok := by
  apply Work.checked _ 0x76a6d686e366c38d9ceb41c35a39ccd1ad9b0f336c606cd86bb38dc703573c39c3c6e1ce039d41cea38d9b547806cd56ac1cb4d968e669b334666ad646ae71cc371c73836a3c57293671e1b4cc0ed038
  decide +kernel

theorem part_rrlrr : start.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1ee1723e70b9c43f1e17621f8785d3885d5278e39339d1cc9b0d9ad19a6d38cd6a616cd96c8f2790da70d69cb691b686b4d696b48db40da0e9b2b65a43659a6d68dae8370e6cd870d686e541e54ab9c6c9ad1cb71369b06cda66d30d9b2d90d9d683671b2cb4d9666b41b3b0366c3746e86cd36b0d669ad606cea1ceb43599ad86acd9b03b381b34d981d3a395ad89ab5a41b8ad68d5b360d9ab5a356b41b61ce371b835b06ce61ceb4356b46b5b0373839d476730ecf181cf03719cda8e039c72d339c5a9ad003ee1720
  decide +kernel

theorem part_rrlr : start.r.r.l.r.ok :=
  Work.join start.r.r.l.r (by decide +kernel) part_rrlrl part_rrlrr

theorem part_rrl : start.r.r.l.ok :=
  Work.join start.r.r.l (by decide +kernel) part_rrll part_rrlr

theorem part_rrrll : start.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1ed5c3c30e8
  decide +kernel

theorem part_rrrlrl : start.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1f29b99b07359b343a3936718d9a6e3c3987663ce39b0dc072b9c786c874eb660ea1ad355b8ca35a6ccadd1b1436c6d6a807998f358c35b31ad9a1c6cc9a9ccf0d399c9ce39c0f28d5cb135a6b51b8c06b94dae43b4c0
  decide +kernel

theorem part_rrrlrr : start.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x7735a1d18ee9c3a74360ee334d4db1b1b1ccc369b471b29a6b4d6cd0d9ad4366d1b360db1b1cb80d66a6d6c36364d9835a6cccd4d47506da731cc738c6e38cd986d36cc39a6cc6ccd8d371b036d1b4da6cc0d6d35a1ad6d036c6d872d835c96b34d636c6c3666c6b4e81b64da35a6b1cd8d86ccd639b1b806acda8db4da06cda35c06e38ce718d99ce30d9ccd359a1ae66366cd8e606cd8db06d8db0d9b073c8dce31b5366c6c0ecc77187718ee36c36c0374da1b3c0db1b5a86cd80752d669b1b8c9b34ce7190e71b33358d699b8c00
  decide +kernel

theorem part_rrrlr : start.r.r.r.l.r.ok :=
  Work.join start.r.r.r.l.r (by decide +kernel) part_rrrlrl part_rrrlrr

theorem part_rrrl : start.r.r.r.l.ok :=
  Work.join start.r.r.r.l (by decide +kernel) part_rrrll part_rrrlr

theorem part_rrrrlll : start.r.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1d9b5a5ad21e1ba754383b4dad2d50e3754e1c0e7e247c76827393a748bb478bc4a366c9b3626ccd399cc47a53ca2dcb92c6e58874e8dc5d3a4079c2ee4761365b31b38d9c1cec86b62d9b18e5d21b3579072ce34d9cc4d9c726cd88d69b1ce39c363986b366d1c26cd8d8e71ce1b1ce0d99b358e1839c6ada5ad200f29ea1e92b733352d6a1d5a1a3b8dc3c700
  decide +kernel

theorem part_rrrrllrlll : start.r.r.r.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1d98bd24dc667396c8db643c46e38f2634e6ab651b6a86b4e872c1b339c4e9c6e70da1d63cc3ccd876701ba70e761e81d8f2ec703c7c80e7546c6b4c6e33a61b2d93596b23596c9b362d9c436ad46d5a835b26d0d9ab65a1cea86b64d6806b698e355b8e34d0d666e26ab9c6c69b33900
  decide +kernel

theorem part_rrrrllrllr : start.r.r.r.r.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1f23d0bab936135b1b33661acd66c1b97236b41b38e626e64db4d839c366c73846b4e3366c68d6c6b469ad3a3435a69b346b4d396c6b1b03996c9ad38ba661b2d63599acd8c0dac6d86d4d83663665ccd8d3661ad8d366371b1b1b1ccd8d81b2b65369731ccd336606cd8d9b086cd6d0d9b0db1b0d64db4da1ba741ac738d239b61ce6c1b3366b41b4db30d9b06e3639c1b31ad8d9cc39a6cc6cd8d8d983731b661cd98e6ce035c9b3335a686b4da6b40da6c6ce10738cd64d5b28d726cb46b4d97321b5a36d41b3636705b6536cb6439c3671cc43569ad46cda36c393962dab91b5a1ce1cb480
  decide +kernel

theorem part_rrrrllrll : start.r.r.r.r.l.l.r.l.l.ok :=
  Work.join start.r.r.r.r.l.l.r.l.l (by decide +kernel) part_rrrrllrlll part_rrrrllrllr

theorem part_rrrrllrlr : start.r.r.r.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1d5a6e7196ccd06dcb2d5078f03bad49b5a91b80
  decide +kernel

theorem part_rrrrllrl : start.r.r.r.r.l.l.r.l.ok :=
  Work.join start.r.r.r.r.l.l.r.l (by decide +kernel) part_rrrrllrll part_rrrrllrlr

theorem part_rrrrllrr : start.r.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1e5d351acccd56e38d341cd69e437540f4b4da5e9d219b69b49ad35a4380f92eb370e707c41d72798d8f61d81b39b1e3807f444f674e8e7903cc0738e712dc6c6e3619cb943672b651cdca1cd8e6c278e3c711ab64d66cc6b4e8cd60da9ab56836a6d686d36834db6646e1b637083cb929b8cdc64da366ad46da86cda36c1738e7101f92393e53cb21ec8bd24d680
  decide +kernel

theorem part_rrrrllr : start.r.r.r.r.l.l.r.ok :=
  Work.join start.r.r.r.r.l.l.r (by decide +kernel) part_rrrrllrl part_rrrrllrr

theorem part_rrrrll : start.r.r.r.r.l.l.ok :=
  Work.join start.r.r.r.r.l.l (by decide +kernel) part_rrrrlll part_rrrrllr

theorem part_rrrrlrl : start.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1dc9d37219baa30f4ed3e089fc38e307c26ad694b56a5ccd8e632366b45c983aea50
  decide +kernel

theorem part_rrrrlrrl : start.r.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x759cb3527539c6c6c6b21cd5a87588dc5d97889b368cd93694b65b2cc6b46ad4b644d6c6cd661b36c1b4da39b06ccd9869accd663966b19ccd8d0e70d9b33986e0d96a6b32d991b1ad365b230d0d9b19c9a9a6b4d935a35b172350dc666b16b4cd96c98d6d18d71c689ad540
  decide +kernel
