module

public import PeakReview.Proofs.MixM2.Part0030

/-! Mixed root 2, leaves 546166 through 563887 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M2

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrlllllrrrrrrrl : start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1fc3ad86e639b1cf078e639b00f1e369b8dc39c6e00f61d8e678e63c730f1cc78e601e70eb986ce639b1ce1e39a39b000f8f0e71ce07ce3c70366c7370e6e0e6e1cdc0d697483e67381ce3c3636e1b706dc36e06ccb5b180fc78781ad8e6e1cdc1b70e6e06ac1f38f1c0d9b1cdc36e0e6e1cdc0d699ad300f38e70e673073639b0e69cd0e71cc6e38e7046ce6399ce0d69b34366c5cb626d621e71b1cd39a0db1b8734db07334e66c239c6c738e706b586cd2d9b1307399e31b8c8f19cd1b26e36371c3761b08e67387339c1b1b38e62e5a6cc439cd39a366c4734e68d9b139c731b8d8d9c11ce39c39c73835a366c733616b56200
  decide +kernel

theorem part_llrlrlllllrrrrrrrr : start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x7de731e603c78e5e398f1cc3c731e39803cf98f1cc3cc00f3c3c6e07c8ddc3e0d83f1e1e06b39b87370770e6e06ac0f91b6ec1f06cd80f38e70e6730739b0d8e714734d9b1b360d9aa1e71ce1cce60f1b1cd878cf1878e371c371c2369b46cd8d9b06ccb535a731079cc6358db1b0f3398c6cf1c51b4da36372a00
  decide +kernel

theorem part_llrlrlllllrrrrrrr : start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.r.r.r (by decide +kernel) part_llrlrlllllrrrrrrrl part_llrlrlllllrrrrrrrr

theorem part_llrlrlllllrrrrrr : start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.r.r (by decide +kernel) part_llrlrlllllrrrrrrl part_llrlrlllllrrrrrrr

theorem part_llrlrlllllrrrrr : start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.r (by decide +kernel) part_llrlrlllllrrrrrl part_llrlrlllllrrrrrr

theorem part_llrlrlllllrrrr : start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.r.r (by decide +kernel) part_llrlrlllllrrrrl part_llrlrlllllrrrrr

theorem part_llrlrlllllrrr : start.l.l.r.l.r.l.l.l.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.r (by decide +kernel) part_llrlrlllllrrrl part_llrlrlllllrrrr

theorem part_llrlrlllllrr : start.l.l.r.l.r.l.l.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r (by decide +kernel) part_llrlrlllllrrl part_llrlrlllllrrr

theorem part_llrlrlllllr : start.l.l.r.l.r.l.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r (by decide +kernel) part_llrlrlllllrl part_llrlrlllllrr

theorem part_llrlrlllll : start.l.l.r.l.r.l.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l (by decide +kernel) part_llrlrllllll part_llrlrlllllr

theorem part_llrlrllllrlll : start.l.l.r.l.r.l.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x754f3348d69acd26ad99b310ea751d64ea83b54756cd21d6835a3b3349d1ab54d474cd8755ad23a3a84db1ad91ad8e68734e6c1b3619ad936c8d68d69ad0cd691b64d8d969ac39b26d91b36365a0d9b0b969a6b346cb64e58d69b05a1ad39c39934cd66c6c9635a6cb1ce3566ac1ccd639c7381b616b4d9ab43669b360b06b6359a4d66b352366d473636686d39c1cd8d9a19b5368d69ad0d69cc38d690d9ce1b3a1ad1b3636631acb4d606b561b3358d9a8b365359ac6b4d585728d5a569acd66c8ad0d5a6a6ccd98d9a2b5946d362d3608
  decide +kernel

theorem part_llrlrllllrllrl : start.l.l.r.l.r.l.l.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x733670e71b360e6c4d9b1b4d86cd8da6d0723cc6b9c1cd89b38d9b0d9b1b4d834366c7358e6c86cd8e67341b3626cb4d68d5a6cb468d69ad1ab4d0d1b338da6c366cc734d8366c4da6d1b2d3626b4da3569cb11839c6cd86ce366c1b3709b36369b4369b46cd68391ccd9c399b360d9b44d9b1b4da1b3635a6d06c86cd8d4d9b0d69366c69a6cd8d9a2366c6d3686cd8d9b41b8d6c19b36359ac366c6d360e359ac40d69a6b4b5a4369b1b349ad358d9a45acd4d66c89acd64d66b22db446cd359b0d69b360ad69b3614d66b1ad35a15b6286cd3668d9a6c356a3366c6b45366b46b35a199b4d6c28d9a5ab526b2c6b35a359b30b4d9ad141d0
  decide +kernel

theorem part_llrlrllllrllrr : start.l.l.r.l.r.l.l.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6cd8e70d9366d1b8d86cdc1a3671b361b38d9b06cd89b4d8da6d90d9b1b3683436719a738f0e70c6cd8d9cc36c6c359369ad1b361ad8ec1a0d9b38cc6cd8e70d9366c6cd86e386873aa39ac9b671b1035a6c6ccb4359ab46cd873368ec19acd68d8d9b1d09b2d35a366c635a6b46cd0cd669ac9acd63511d9a6cc33ab51366c6b46ad45b36287699b0ceccd18d699b34d9a19b3356a23b349d646d9a6cd136ad481d0
  decide +kernel

theorem part_llrlrllllrllr : start.l.l.r.l.r.l.l.l.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.r.l.l.r (by decide +kernel) part_llrlrllllrllrl part_llrlrllllrllrr

theorem part_llrlrllllrll : start.l.l.r.l.r.l.l.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.r.l.l (by decide +kernel) part_llrlrllllrlll part_llrlrllllrllr

theorem part_llrlrllllrlrll : start.l.l.r.l.r.l.l.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1b3635b26d0db26c6e2d94da0d3669ad272b4d636691399b386ce366c19acd4d66b2239b16a72d1d9b0d8ce713ad361d916e226cad4e7168e719ce26d936339c46869ad5a35a6ad50a6d363b1da705b29ba2e50d69b475a6d0ec8b9d13cc769c16e888cdac6b55a14399ce26e4733365396a1b35366ca35a9aae506d26cb9358d97268d5a9b2e46cb64e5a0d66a26cd8da6d0da6c6b4da0e4d65ac9b34b5a446ccb4d9b168e99b1ccd4366c6ccb4738e70362d9a6b4d586b4d8d9b058d966c7632d3a7453b3627646763ac286cb4d63566a9d9b0ec32ea7450716b3959aa35a6ad36568282dab159ca9cab546b358d669ab42b5359b34568d6b255b4a84
  decide +kernel

theorem part_llrlrllllrlrlr : start.l.l.r.l.r.l.l.l.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1cd98d9b63630e71acd439c73661ce39c0d9366a9b2b651b2d31ab536366c13669b4db09b711b3336539d16ca1b36718d99b362359a9cccd941b26b8ad94d95a8da5a6b13665b26b62d91a6cb64da5c8c239c738761e70ecc1a6ba26ad4d69b316a3b1c674e26c365a731ab5360d3666ca6b35190e7387b06e3c1a7669ac6cd360c734d9a8dc6b50e71cd1e60da4d5a9b2d91b35a1acd359a187664eb48d69b346c99a6b4d68d92d02d969ab456a6b33569ad0ad1aae546ba2d4d7269ac9acd45728d9b2b04
  decide +kernel

theorem part_llrlrllllrlrl : start.l.l.r.l.r.l.l.l.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.r.l.r.l (by decide +kernel) part_llrlrllllrlrll part_llrlrllllrlrlr

theorem part_llrlrllllrlrrl : start.l.l.r.l.r.l.l.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1d3e30e399b386ce366c135ad8d7308e673387338d9cc1c9b36369b0da6c6cb536826d35cc3366b1acd610dce1ae706e26ce366c366c6d360c73a39399b31ccd9b046cce636c9b0d9b31cd936836c4d6c9b1ce2d94e5a1b2d4d6a3656ca6cae506399b31b33670726cd3668da6c6ad36083a359ac6b3585c9cd8b1ab353596b22d36b4586b4d668d9a6b4d42da6b5135a6b617235a6b46cd359a15b4a6b4d6b0ae504
  decide +kernel

theorem part_llrlrllllrlrrrl : start.l.l.r.l.r.l.l.l.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x73a2d9365a35a6b45b29b362d439c5b26cb646d362d94e716a0b59a6ad1b2cd8d66a1366c72d361acd8d969b416ad66a88d95a9b2b46cb39626cb4d968d356c9b116ab5a589cad3535693659b16cb3522da4366c5aa6cb51b34d56a1b2d365a8d69ad05ad35a35a6b0d69ad1b2272d368d5a6b4365a6d1ab4d682d59ab1acd35911b363668d9a6cc2d5b19359ac6cb4e586cd8d9ab06b45ab66a282
  decide +kernel

theorem part_llrlrllllrlrrrr : start.l.l.r.l.r.l.l.l.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x79c38dc6730e7706cd9835a6b0d9b1cba6d84dce21b4d8d5b63626e71070d73b81ad9c1b35a1b363726c366c6d93608dc6e1d8d98ec733073363b1c7636606ce26d8d8b66c6cd84e716cd8d9b08d9b1b16cb1b36366c2dc50d96cd8d89ce2d6c6b446ccd8db1b16ca0c738cdc639b26e436738c7636636c8369365b4da26d91ad8d6c2dc53717286e2da6c4d97388db1b16ca6d362d9410d9c6cd86cd8db06cd89b53635b26b9c4369b46d36c83476336670e786cd9839b1366c6d93686cd8d6c9b641a1b398dc7360dc6e0d935b1b2d61ce36686e35b0f3068d9b1cd98e9b21ccd8e673581b389ce2d94d96ca356a9b2b650d969b2d46ad360d035b30
  decide +kernel

theorem part_llrlrllllrlrrr : start.l.l.r.l.r.l.l.l.l.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.r.l.r.r.r (by decide +kernel) part_llrlrllllrlrrrl part_llrlrllllrlrrrr

theorem part_llrlrllllrlrr : start.l.l.r.l.r.l.l.l.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.r.l.r.r (by decide +kernel) part_llrlrllllrlrrl part_llrlrllllrlrrr

theorem part_llrlrllllrlr : start.l.l.r.l.r.l.l.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.r.l.r (by decide +kernel) part_llrlrllllrlrl part_llrlrllllrlrr

theorem part_llrlrllllrl : start.l.l.r.l.r.l.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.r.l (by decide +kernel) part_llrlrllllrll part_llrlrllllrlr

theorem part_llrlrllllrrllllll : start.l.l.r.l.r.l.l.l.l.r.r.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1f4e6b0db50dc6c0fb3639c0db6731ce03d1ec83656a736362d651aad3565a1b3568d9ac037c866d359a8ce9b3626d66b11b6693721cd4db3236a6d01d98d6cc35d9a1b38ceb03e8f40d99a6c9d8ce46b353a70366738cd9b1b3873639c06ad8e71cc7387334e6681b3399b1ccd399b036ad98da81f38e7035b3399b1ccd80dbb1b1cc1d99acd406b358b534d6359a5a9a6b00f87d05ad3ca750c78e3ad1d42d9b186b6d1b46cc3a72d87639ac878f06ab3583b1c6ac74b46d8da1b66c39b1cc68db1ab668d0db1ab626b643a6cb1d63a69cc6c874d9a4db483595acb00
  decide +kernel

theorem part_llrlrllllrrlllllrl : start.l.l.r.l.r.l.l.l.l.r.r.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1f583ee380e3b5a366c4d96d235a6b0daa6b6691b4da03ce8e616ad4c7668e6731d0db46ad9a30d9ab49b43a6b5a1b58e66c741cd64dab48355ab4837ab41cce6ba078edb1b980ee370799ce806f661eb603bb63706b9b801b362d3d386730d969e98ce60da6c6cd1ada4d8d9b01b38e635a35b19b6386d435a66ad588eda36c1d87631db31ad983b0ec60f3361d87568e1db1e1b636c1b360f3370c0d5a6ad46cd39837271b31cd5a98e8da70740
  decide +kernel

theorem part_llrlrllllrrlllllrrl : start.l.l.r.l.r.l.l.l.l.r.r.l.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b33e6d87381ed35cc03b1ee339c6e00e9c6c9b36363631cd369ad461b6370d8d66c70db1ad85ad6239c1ccd4d99b18e71b26b4d8e30d9c6cd86cc6cdb0d1b5380db38d9b43c71b36078e39a6d0f1e1ce39a0d69ac6cd986ad41b5b1ccda60e5b31ce369b41ab59a30738e70d99ab50d9ac6cd86c6ad98e839731d8e706b4d68c6ccd68d9b1acd0e39079c761cf03ce1e61e3c1ad38e669b33603733670e71b41e38e69b43c71ce36835a6b1acd986ad40e71ce1ad38d9a6ce06cd8d9b0d9b41b398e66c76361aad6839ab53806b3668cda4da5a3697272c366c6c6cd89acd68b691d6334d96835a66cd340
  decide +kernel

theorem part_llrlrllllrrlllllrrr : start.l.l.r.l.r.l.l.l.l.r.r.l.l.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6f433d61cd991ccd4d99b1ad21cb635b0db349ada41e8ea371cd643b536cc80f8e31f0bb4d8d98dcc73601f1b86cd878f03d878e7078f06b4ce669b33601f3383cce36669b363603799a74d81d399b1ce1ab6601e718f71b1ce07c2ecd635a3731b600eecd8399b1ce38d66c01b363670d935a66c8d69a9d334399a73361749ab52c6ad1ce362d6c4d66a5d48d5a5680
  decide +kernel

theorem part_llrlrllllrrlllllrr : start.l.l.r.l.r.l.l.l.l.r.r.l.l.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.r.r.l.l.l.l.l.r.r (by decide +kernel) part_llrlrllllrrlllllrrl part_llrlrllllrrlllllrrr

theorem part_llrlrllllrrlllllr : start.l.l.r.l.r.l.l.l.l.r.r.l.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.r.r.l.l.l.l.l.r (by decide +kernel) part_llrlrllllrrlllllrl part_llrlrllllrrlllllrr

theorem part_llrlrllllrrlllll : start.l.l.r.l.r.l.l.l.l.r.r.l.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.r.r.l.l.l.l.l (by decide +kernel) part_llrlrllllrrllllll part_llrlrllllrrlllllr

theorem part_llrlrllllrrllllr : start.l.l.r.l.r.l.l.l.l.r.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1df8e071af9c78e037b70e00e7f38c1dad9c73639b006fb8c03e8673ec67381f33a6037c66e3c07c782f313da1e1b668e6d0798f30d9b5a00df38d0fb1c7380766b71b83da1e1b64db2000fe4277ec1b5e70dc6e01e3dc7000
  decide +kernel

theorem part_llrlrllllrrllll : start.l.l.r.l.r.l.l.l.l.r.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.r.r.l.l.l.l (by decide +kernel) part_llrlrllllrrlllll part_llrlrllllrrllllr

theorem part_llrlrllllrrlllr : start.l.l.r.l.r.l.l.l.l.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1bbcc76703a7663ad03d87b300d9ed83ce0ec751ce3b603766c1ec1d9d686ce3500de7b381db5b01f60fa01cfc60d8dce3cd86e38c3d8c7633a61ad8e0e71cd876d1c00d7c7b066ecd83a764371b8075f1e19ba35b60f46c00
  decide +kernel

theorem part_llrlrllllrrlll : start.l.l.r.l.r.l.l.l.l.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.r.r.l.l.l (by decide +kernel) part_llrlrllllrrllll part_llrlrllllrrlllr

theorem part_llrlrllllrrllr : start.l.l.r.l.r.l.l.l.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x7d1e8635f61e9b076d41f0f03e6a6d1ce07f1c6e03ecd3980fd03ab9c731366c5ad2356b49a8da9cad9b11b54d68037a6d46da1ce075b3390f35acd6839ac8f51c35a56d3300f47b3639c07a6b66c00
  decide +kernel

theorem part_llrlrllllrrll : start.l.l.r.l.r.l.l.l.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.r.r.l.l (by decide +kernel) part_llrlrllllrrlll part_llrlrllllrrllr

theorem part_llrlrllllrrlrllll : start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1d8cf66c36cd80f31db360379d0e66e0ec78e0d9cd4733539c660ec6c76399a1ce8d9b403ec386de707c06cd9b1e36c6b6136e21ccd8d69ccb1ce71403d38f31b0e7873839c7381ee30fce3603367319ab671cc4d65ccd8d9b08d7363626d5a90da9b9b1b11b536ac806ec6d473b073598ecd873363076363b1b439c735980f99ce1ce701f636c0798e5ae66c733603d8f07c70f0da71ad26b8d807b8dc1dd1b80f31f38d83c5ae66c01cccd939c5ce23671b1b326cd8d6c2da6d10d5cc9ab646b36718d5b320dacd626c6cc6d66b13636600
  decide +kernel

theorem part_llrlrllllrrlrlllrll : start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6ce71c71dc39d1939c878db0dc636cd8733631d8dc503e9d07387a3760f387e1c1b3365a369b46cd8c0dd1e8d69b358076e635cc0f703b98dd07d3c0fa0da6d1b36346d368d9a073d0f31f1c1ccd993a66cc8074da2d69ad14d6ca366c6cd616b5a26d8b91b0d6c6b61a6cd8d9b0b1ba2db146cd8d9b0e366c6cd84d69ad16d88d80
  decide +kernel

theorem part_llrlrllllrrlrlllrlr : start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x6f3a1b3666cc1d8e6b3607666cc39c6c6a3b33661b398d9cc3641e6368f386b66c0e74759b0dc6c6a03dc78dc1cdc076ce70d9ce01f135ce39c3cc39d87b00eb9c3707d3c0f839a6d1cd34736368d9b007cf0f0e6e1cdc03b8c7ce39c0d7363d0f1e801ccd9c39c738364d9a6cd1b361b1a36731b39c1b26cd8d9b0b0d9b1b1b31ad36386cd9b0d66cd0d8d9b1b3611ba9360e71b869b2d356a46ce70d9ce0d9366c6c661ad8d8d9b0d9b1a36cd36689b00
  decide +kernel

theorem part_llrlrllllrrlrlllrl : start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.l.l.r.l (by decide +kernel) part_llrlrllllrrlrlllrll part_llrlrllllrrlrlllrlr

theorem part_llrlrllllrrlrlllrr : start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x7e741e0e5bb636c0f700dd8f0d8e9d1b361ccda70e66d3a0e478db1ae610f3878d8731ce366c399b368738d9b06c8f1b1ae636738300f279c1d9c6dc4d86cd8dd3a26d00
  decide +kernel

theorem part_llrlrllllrrlrlllr : start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.l.l.r (by decide +kernel) part_llrlrllllrrlrlllrl part_llrlrllllrrlrlllrr

theorem part_llrlrllllrrlrlll : start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.l.l (by decide +kernel) part_llrlrllllrrlrllll part_llrlrllllrrlrlllr

theorem part_llrlrllllrrlrllr : start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x6
  decide +kernel

theorem part_llrlrllllrrlrll : start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.l (by decide +kernel) part_llrlrllllrrlrlll part_llrlrllllrrlrllr

theorem part_llrlrllllrrlrlr : start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6ee3760dc0fb0cf63c036f871ee0ee00
  decide +kernel

theorem part_llrlrllllrrlrl : start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.r.r.l.r.l (by decide +kernel) part_llrlrllllrrlrll part_llrlrllllrrlrlr

theorem part_llrlrllllrrlrr : start.l.l.r.l.r.l.l.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x78bd8cddc6c6e3700f1ece03dc63b3398d99b303ccc7ac75a03e661f407ba3741e70759a6b30ed3681d699cc39c6d35839b1ce1a9b636730ec6d83990771c3cd83ad3398766c0ecd8766c1ec39b1ce1a803e63b361e67303b31eb0f603c7d01f5876b079ad07c3c0fe11f8f0c19eb439b1ce1b23ccd2762d8e67310ec71ad4e673174ce9883d1b874f33621da6ae71b1003a7cc766c6cd81cdd078f01d3e6b46d473800
  decide +kernel

theorem part_llrlrllllrrlr : start.l.l.r.l.r.l.l.l.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.r.r.l.r (by decide +kernel) part_llrlrllllrrlrl part_llrlrllllrrlrr

theorem part_llrlrllllrrl : start.l.l.r.l.r.l.l.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.r.r.l (by decide +kernel) part_llrlrllllrrll part_llrlrllllrrlr

theorem part_llrlrllllrrrllllll : start.l.l.r.l.r.l.l.l.l.r.r.r.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x6f5a0f1ad999b363039dd8e0771b83787879d00dbac75a078f9c37380365a738e3646ad3b19a1ad34d68d6d26c6b40d9b1c6c6d8d98db18d86b335ac476c760e3b4db070ec676306ce39c3b0d66b1c3b63c36c6d83670766c41ab3568d6686d938e636ad989b91b3830e71cd69b307b6075b361ba0d6ce61cf41d63ac360dda70ecda079cc6c37339cc0eb4759a181cd9b33360f1cd69b340ee3706f0de0f4e81b5b3986e835b8e61cf30758eb43601b4b394ea719b27593a8b90d9b169ad62c7a70ce4e99b1a6a0d66c6b3581ad8da8ce4e6d168dd86bac1b87389d669372d34363710da6d1b1b26b63666b0cda476cd1d83b0ec63ac5d8ec1b31ae30369c6b1ba4d8d9a0d6a6cd5a10
  decide +kernel

theorem part_llrlrllllrrrlllllrl : start.l.l.r.l.r.l.l.l.l.r.r.r.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1f1397b635cc0f380e6e26c6da3394da86e3635a6b61a36e235b1b39866b58b1b68b940fa1d3b0da1b873c8d5b30d9a6ccd518ec6d621b5b1ccda60e5b31ce369b06ad668c3e874e8e4397387639c1b368e1b335a366c6ad0d8e473c8d66cd0d69b358581ab4d636969a9cb343aa0
  decide +kernel

theorem part_llrlrllllrrrlllllrr : start.l.l.r.l.r.l.l.l.l.r.r.r.l.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1b38f9b1ce07b635cc03b1f3639c036c6c6b4d61ccd98d9c68da46e8da8d69b361a1cce6c39b0d935a718d6c733661a6d2c1ccd98d99b1ab588ec71cc9ccd98e71a3690ecc6b36a4738e6c398d93569c6036ce366c371b1b36078e39c6c3c78738e60d99ac6cd1ab506d6c733698396cc738d9b06ad668c1ce370d6ad43669d1b1ab668e0e5ce1d8e706cd355a1b335a366c6ad0d8e41dce1cd878dc0f61ce7078f06b4ce669b336036ce366d0dc6c6cd81e38e66c3c78738e6835a6b1b351ab503799a73074e66c731ab641ce370d66ad43669b346c6ad98e806b3668b9369636a5a728d9b1c6c9acd9b0cd91d8cd365a0d696ad340
  decide +kernel

theorem part_llrlrllllrrrlllllr : start.l.l.r.l.r.l.l.l.l.r.r.r.l.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.r.r.r.l.l.l.l.l.r (by decide +kernel) part_llrlrllllrrrlllllrl part_llrlrllllrrrlllllrr

theorem part_llrlrllllrrrlllll : start.l.l.r.l.r.l.l.l.l.r.r.r.l.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.r.r.r.l.l.l.l.l (by decide +kernel) part_llrlrllllrrrllllll part_llrlrllllrrrlllllr
