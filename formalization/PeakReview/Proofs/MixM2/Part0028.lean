module

public import PeakReview.Proofs.MixM2.Part0027

/-! Mixed root 2, leaves 493617 through 511090 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M2

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrlllllrlrlrllrl : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1b3e70f381e746cd89cda366c41e9e60ecd993a66cc80d9f361f036d9b0db08f98f30766cd1b366840e9d16c9b1ad35a2cd94e5687636c2e6d13716367166ca6cad40d9b1dc3b38366a6cd26cd4d9a43c7686d5a83ce1e706b535a874eb4381b363b361d9b06d9b0db09d6c3b360ea711d9b0ecd835a6cd613b361d9b06da206b35639669ab4d40
  decide +kernel

theorem part_llrlrlllllrlrlrllrr : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1ccfc279c67307e387c0f38eb1d139c732039f18ed03b368766c1a7364e68c7a63d30b5a9b36446b3669b344d5b34d6688da6c5d26ccb41d8f0cd9b18ece1b67066cd36688f33627666c6b11ab59ac4d5ab520366c738d9b19b30dad8cd983b1db06cd8d9b1366c6c8738d9a6a9b363501b3b1c6d474e36a06d39a2e7136b45c8d5ab5269b2b50d9b16cd89acd62db11d69a4eb235680
  decide +kernel

theorem part_llrlrlllllrlrlrllr : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.r.l.l.r (by decide +kernel) part_llrlrlllllrlrlrllrl part_llrlrlllllrlrlrllrr

theorem part_llrlrlllllrlrlrll : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.r.l.l (by decide +kernel) part_llrlrlllllrlrlrlll part_llrlrlllllrlrlrllr

theorem part_llrlrlllllrlrlrlrlll : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1b353669ab42ce536a54d6ad159ca8d9b1cb4e51b363666c9b2e416d526b9a8a6b353669cad0b4e51cad358d7269ccd0ce4d6ad1635aa95838
  decide +kernel

theorem part_llrlrlllllrlrlrlrllr : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x74f30d99b4c6ce366c439c6d36878e39c9b41ab59a88f1ad35b06b6399b4c390d9c73936878ec8d8e76273906b35359a6ad0e86cd3568f1c9b46b4d4368d6a46b698e66d3a0d6ac4d5a6b358660fc387d87c06d368db26c6369b46cd9372341e3c3b1d878e1371b8763cc3b1d8239669aad1b2d935a3569aa1d074f38366cc9d3366439c6cd89e38f1c6c46b359a88763b0f1d839b1cda0e9d8763b81e3c39c0d9a6b4733586cd35a35b4c0db1b3878e46ce4d686d8e6e0db1b30eb1d91e4f206b34d66983671cda361bb0d8e9d31b906b4d6369a6b341b34d5a39c6c9b46cd350da8373339c49b5a903a569a9ab49b4d68b9358d36b167290
  decide +kernel

theorem part_llrlrlllllrlrlrlrll : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.r.l.r.l.l (by decide +kernel) part_llrlrlllllrlrlrlrlll part_llrlrlllllrlrlrlrllr

theorem part_llrlrlllllrlrlrlrlrl : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6b9c6c3cc2d56b513a9d168d69b346b4e6672c1749ba28d69d1b1ad4b66926ca6ad3537269ab433aa4e50f315ad3361d2b46cce66ccc366cce0b59a6d336470eb4745c86cd4f30d8d93659a5ad26b4b35a58b0355ab4b50
  decide +kernel

theorem part_llrlrlllllrlrlrlrlrrl : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6b4d635a6cc2d6a4d94d66cd856a35b169b52c636666c9b3635b0b6c46cd3668ba4d46ab66c4d68ea560
  decide +kernel

theorem part_llrlrlllllrlrlrlrlrrr : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x7e0f0e749e3721d9c35a31cce7623b1c60f1e1ce939d8878f0e7447335a365a6cb0db19b34d68343ce1f61e06d8d8d9b26c4e789b476358dc6c8d0738f27627390f1e1d8ec3b1d8239669cad1b2e4e58d66a860dce1e7078f06cd63366c6c6e4d8e6074e371a3359a6b3439c5ce2750763a3c790e74c73b10dc763a1d3b0e7035a6b1b2d3946ccd35a6c1ab99a0ec6c78e46ce4d686d9b0d9b0dc6c733906acd5a6a1ccb9920dcce63b0e6781e70ce6399b3466cb41f60f839d89b91b58d9a361cd372399cc0dc78766c3b3609b368e9d8478d365c8d9a6b4369ac6ce635a0d9681cec3c6e0f3c0d9b1b34763b06cd8eb40ec71b8e61f1c1ad34d8d660e9ce33b135a1b9c67389d00
  decide +kernel

theorem part_llrlrlllllrlrlrlrlrr : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.r.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.r.l.r.l.r.r (by decide +kernel) part_llrlrlllllrlrlrlrlrrl part_llrlrlllllrlrlrlrlrrr

theorem part_llrlrlllllrlrlrlrlr : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.r.l.r.l.r (by decide +kernel) part_llrlrlllllrlrlrlrlrl part_llrlrlllllrlrlrlrlrr

theorem part_llrlrlllllrlrlrlrl : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.r.l.r.l (by decide +kernel) part_llrlrlllllrlrlrlrll part_llrlrlllllrlrlrlrlr

theorem part_llrlrlllllrlrlrlrr : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x7e70f3c079c7633c62738e99d8e107ce1e703b366c4e71e3362037e3c1f03ce3b61e139c7320f9c3e381e71d8e362738ec761e3100f31d9c17563acc274e8b711b4da369b1369b46d3622d59acd614d9b26cd645ca1da743b4e834dad346d9a44ec7985b4d6a2366c6b466b3626d362d5ac46cd8d9ac2cda6b450369b369ad26cd8d9a43b4371aad69aa186b639c6cd8e64d9b1b21ce9a9ad35073b0d9a6cd26cd8d9b10d9b5601b2cd355a3a6d917272c6cb4d39503e9d83ad64e66cd20ddd406f98f381e66cd89ce366c41f0eb64d6c806cd371668d969a6cda2b535a06b4e71c72738b0d9b1d8ec3569b335439c63b1d871b8835ab540
  decide +kernel

theorem part_llrlrlllllrlrlrlr : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.r.l.r (by decide +kernel) part_llrlrlllllrlrlrlrl part_llrlrlllllrlrlrlrr

theorem part_llrlrlllllrlrlrl : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.r.l (by decide +kernel) part_llrlrlllllrlrlrll part_llrlrlllllrlrlrlr

theorem part_llrlrlllllrlrlrrll : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x7bf0f83e072f63a1ecd803e707c787c3c0e71c78f0e68e71d3600e7e1f07c0e5dcc760ee6374c00378f0e7b03d87b07b0f6c01f8e0ee3c1dc6c3b836e3603f1c78f01b39c738366cd8766c1b363639c73803d3e27981f8f03ce3c1dc7386ec0d738e7003c78787a3c3c709b2e71b878f0366c738d81b39c7384d96e363c706b4d68d69ad0d981e38f1e0e71ce1e3c3c704d9b1ce1e38e70dc6e0e71ce1ce39c06cd8e66c0d749ce398f1c73826cd8e70d99a9ce363660d69ad1ad35a1b4078b3ce3a747380f38dc398d9b1b361ce3670366c6cd86cd8d80f1e1e1ec3d0f1e09b2e71ce1e3c0e71ce1d3a39c075365ce363c7039c738738e706cd8d9b0d9b1b3606b35a359ad0d9a6b6000
  decide +kernel

theorem part_llrlrlllllrlrlrrlr : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1fc9f4608f8e39c1e9f0bcc0e39f21ceca1e2cf339c6c0d99d69ad1ad1c81cf983e71a365b200
  decide +kernel

theorem part_llrlrlllllrlrlrrl : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.r.r.l (by decide +kernel) part_llrlrlllllrlrlrrll part_llrlrlllllrlrlrrlr

theorem part_llrlrlllllrlrlrrrll : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1e71ce1ce39c0f9c7381b366c366cd86cd9b06ccd9b0d9b01ece60d9b39c1b366c366cd8366c6cd807e38f1e0366cdc1b366c3b360d6c6c6cd80f9c7381b39c738366cd86cd9b06ccd9b0e71b006ce70d9b1738e708d9b19b36346cd8e6371b1b360d0d9b1a6b4b99c91b3639c6c3670d5ab4435b1b38b66c46ccd99a35a6ccd186cd8d36a8d9a6cd1ad8683c71e3c1ce39c3c71ce09b3639c39b1b1b8d8738dc39c7380d9b1b306b4e71cc738e704d9b1cc6ccd4dc6c6cc1ad35a35a6b4381ce39c39c6c738e704d9b1b361b36366371b1b3606b35835a72d399c89b36366c356ad0d69a9ad35a100
  decide +kernel

theorem part_llrlrlllllrlrlrrrlr : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x7e9e60eb986b98e6731b638d603ae1b8e6d36399c80f9c1f1c78f039c71e3c39a39c74e01e9e60eb986b639c6c6d8d8d9800
  decide +kernel

theorem part_llrlrlllllrlrlrrrl : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.r.r.r.l (by decide +kernel) part_llrlrlllllrlrlrrrll part_llrlrlllllrlrlrrrlr

theorem part_llrlrlllllrlrlrrrr : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x7be3c1bce1e03e707c71e3c0f1c738e68e71ce00df387c0d7a3c3d1ec003ce39c39c7381f88f31dc6c3b83b380fc71e701b366c366cd8766c1ccd366c03f1c1d6c3e1761d9cc3b83ce00d9c738b9c4738dc6e1b1a1b3633996a365a6ccd886ce70e71ce1738e708e719b31b8d8dc6c371b8736360d0d9b19cce62e67384738e639c3663666a6cd366106b3ad98366766c6c43c787878e39c26dc6e1e383671b306ce71cc4d5b34e61acd68d9ac3400
  decide +kernel

theorem part_llrlrlllllrlrlrrr : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.r.r.r (by decide +kernel) part_llrlrlllllrlrlrrrl part_llrlrlllllrlrlrrrr

theorem part_llrlrlllllrlrlrr : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.r.r (by decide +kernel) part_llrlrlllllrlrlrrl part_llrlrlllllrlrlrrr

theorem part_llrlrlllllrlrlr : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.r (by decide +kernel) part_llrlrlllllrlrlrl part_llrlrlllllrlrlrr

theorem part_llrlrlllllrlrl : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.r.l (by decide +kernel) part_llrlrlllllrlrll part_llrlrlllllrlrlr

theorem part_llrlrlllllrlrrl : start.l.l.r.l.r.l.l.l.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1e668de62c6ec585ab66c366c3b386cd0e71ce036e362da66cc0f647b20f4c5b934d93566874b87b19e30f66e0e8355b2cd4d43a9d11cce6336364d9a6ac6b46cd8d68eb21c7521f31c2d59b2c73346ad3983a5ad439c751e8786acc0
  decide +kernel

theorem part_llrlrlllllrlrrrll : start.l.l.r.l.r.l.l.l.l.l.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x7d90b9ac763c34e71873ca3b32766c6cc6cc41ce58e75940d7663cc16b358e719ce23ca751d69a6b13c839672c7653a80fac1f5a067669b362d1ab4d9b1686ad35681e8e3ab58d583e9c0eb4d4d4d69a80
  decide +kernel

theorem part_llrlrlllllrlrrrlrl : start.l.l.r.l.r.l.l.l.l.l.r.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x78fa0cf397247556ad48756b49ad076a8ead039c753a8675a333a983cc9cba1b99cc673383ce19e31ccd8cd07e38e0f2cd60f85db1b647386e639c074e71726cb407998e5d6b03bac72cd6807366c6738936ad648d699c6cce649b2d0d5a6b4ad4366cce4b6693671b1ce3616b487669726b6281b36356b326ad0ecb649d5a91cd9b16cd8937548366e86cd87569ad386ab5a40d5a99ae54c0
  decide +kernel

theorem part_llrlrlllllrlrrrlrr : start.l.l.r.l.r.l.l.l.l.l.r.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1f90b9e3351acec761a87a399c70d9b07358f47503e4f216b3b1d86359d3a2366c6b4359ac75380dd3b360fb0f0767326cd901f89d9c733601e783dc0d993b361d9b06c8f3879c1b2766b0ecd608e673466c6c9d2b46d368da6d1365b2364d9a6b46cd160f1e1a9d8e3479b0f360d93b3587468764ecd23a6cd8d89b5a6b1b4d8406ecd879c1ce6c9b3643ce035b671b33660f38e6c03b34766c1a6ea2753ad0b91aad36561d8e33a713b34745b88ecd2746d5b24d00
  decide +kernel

theorem part_llrlrlllllrlrrrlr : start.l.l.r.l.r.l.l.l.l.l.r.l.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.r.r.r.l.r (by decide +kernel) part_llrlrlllllrlrrrlrl part_llrlrlllllrlrrrlrr

theorem part_llrlrlllllrlrrrl : start.l.l.r.l.r.l.l.l.l.l.r.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.r.r.r.l (by decide +kernel) part_llrlrlllllrlrrrll part_llrlrlllllrlrrrlr

theorem part_llrlrlllllrlrrrr : start.l.l.r.l.r.l.l.l.l.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x7f908f38dc1de2e82db361b361b3366c366c1ce39d9403f20
  decide +kernel

theorem part_llrlrlllllrlrrr : start.l.l.r.l.r.l.l.l.l.l.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.r.r.r (by decide +kernel) part_llrlrlllllrlrrrl part_llrlrlllllrlrrrr

theorem part_llrlrlllllrlrr : start.l.l.r.l.r.l.l.l.l.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.r.r (by decide +kernel) part_llrlrlllllrlrrl part_llrlrlllllrlrrr

theorem part_llrlrlllllrlr : start.l.l.r.l.r.l.l.l.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.r (by decide +kernel) part_llrlrlllllrlrl part_llrlrlllllrlrr

theorem part_llrlrlllllrl : start.l.l.r.l.r.l.l.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l (by decide +kernel) part_llrlrlllllrll part_llrlrlllllrlr

theorem part_llrlrlllllrrllll : start.l.l.r.l.r.l.l.l.l.l.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x74
  decide +kernel

theorem part_llrlrlllllrrlllrl : start.l.l.r.l.r.l.l.l.l.l.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x733a9d6836e26d91b5a4d1b2cb546e7136e236e26e4365d49a6ca86ab590dad5239c6b61b335354dc9a6a6ad09a39e1b1a74e3272aad95ca692ba50f4c6e64dcc8dce26dc435b2d9a26ea46cba4d0da9d46e64dcc86d9b1cd84dcb62356b6626ea40d699b34d41cf25a5d4cf24d511cce9d60dba26e46e93472cb51bc7136e236e26e4365d49a6a86ab590dad521b639e1b4363659b29d52b1aa6acd9636572d457528da5691972aad95a9a4a0d55ab4755436aa4dd1c6ab56499ca9b2b52738d6d0d5a6a6e4d35356134dc71ab592639c65b29d2a1c9a356b45aaea956925ad54b48
  decide +kernel

theorem part_llrlrlllllrrlllrr : start.l.l.r.l.r.l.l.l.l.l.r.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x74ec3556ad48e4cd994da56a4ec761b335354f19a6c9b2ad06e26ca74ec3556ad48e4c73b0cb694ea54368cd556cab54d54536aa55ca8
  decide +kernel

theorem part_llrlrlllllrrlllr : start.l.l.r.l.r.l.l.l.l.l.r.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.l.l.l.r (by decide +kernel) part_llrlrlllllrrlllrl part_llrlrlllllrrlllrr

theorem part_llrlrlllllrrlll : start.l.l.r.l.r.l.l.l.l.l.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.l.l.l (by decide +kernel) part_llrlrlllllrrllll part_llrlrlllllrrlllr

theorem part_llrlrlllllrrllrl : start.l.l.r.l.r.l.l.l.l.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1ab66a3394da58d9669359ac6d34d5a1c6d49ab668b91ac6b58b93963434da93569a9cad3359168d66a72b356a1966b5a2a399b1acd1d336686b586b4d626b34d9a6b438da46b3399a70e36935a99c8733668f30d66b0d6718f1a6c6b347638d723669ac1ad686b4d5b08eacd619c9ad5acc33506ccd9a2ea93a58d68d99b1b38d8746b2b95a5a26ad98baa472b41ad549aab95ca6a8e89ad62d394e568d66a6cd35a1c6d26b58b46ce3353543596b34d0e4daa51b2ce5356a3b1a69c8cd5ab24d4d9ab46ad356a85a60
  decide +kernel

theorem part_llrlrlllllrrllrrllll : start.l.l.r.l.r.l.l.l.l.l.r.r.l.l.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1d8d9c363d3ab06cc69d8d934366c6cd878d9c1ead4796a1b0f23b1d3ab0c6c0e566a6d2b535a0d9b1c9b29b2d98b1b2b51b369a35a9356c963669ccd871ca35a95b28750
  decide +kernel

theorem part_llrlrlllllrrllrrlllrl : start.l.l.r.l.r.l.l.l.l.l.r.r.l.l.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x768cf18ea9755a3aad06b61ad8c79c59b28f6334d43b1d60d98d990db386cd8735a8c7b34d51d9a6b340ec3b18f4cd1e6686d68daad06cd86cd8c0d666b49b1cad1b35a8d698d748d969a0
  decide +kernel

theorem part_llrlrlllllrrllrrlllrr : start.l.l.r.l.r.l.l.l.l.l.r.r.l.l.r.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x7da6d03eb40f761bce01eec379c01f63a39c39c6c39c6c6e380f9c738738d8738d8e71b007ccec60f99d8c0f656a1ecad9407ec383f9c1e03cf383639726c1ee19b33663680f6c66ccc1ee70ce71b181d6a3d58073a3a743b4c75a6c1b6839d1b3603c6d9b63607d69b601edb603f603e6738738e707339c366c07cce70e71ce00f79c1ee01ef3879c01f38d8d98e71b1b303f1c738738d8738dc39c6c00f987cc1eb628f6581f63b0d83ec79c1b80f65a47b2d9203c9e61d98ecc1d99b29cb50f3a36371c4d96ca0dac9b5906e39d0eac76586e00
  decide +kernel

theorem part_llrlrlllllrrllrrlllr : start.l.l.r.l.r.l.l.l.l.l.r.r.l.l.r.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.l.l.r.r.l.l.l.r (by decide +kernel) part_llrlrlllllrrllrrlllrl part_llrlrlllllrrllrrlllrr

theorem part_llrlrlllllrrllrrlll : start.l.l.r.l.r.l.l.l.l.l.r.r.l.l.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.l.l.r.r.l.l.l (by decide +kernel) part_llrlrlllllrrllrrllll part_llrlrlllllrrllrrlllr

theorem part_llrlrlllllrrllrrllrl : start.l.l.r.l.r.l.l.l.l.l.r.r.l.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1b366c366cd83e67263d330761d8c7ab51e56a0ec3d10d9b1b61f64c7b261ea4f664c1b360ecd688365b266ad46ccce90d9cc6cd1b98d9b06cd366c356a1cb34e6726b0cd5b2474cda6a35a9356c9686cb5365ac8d335ac51b6c9c366c36d9c3a1cd98399b1b3661b2d983b274731ac764ec8f2743b25a1ab591b2da6688d6c6b1b36636686cd366c3a872cd399a6c3356a43669ab49b4cd395a46b5274a6ad4d96c8d306ab2d5ac956a90
  decide +kernel

theorem part_llrlrlllllrrllrrllrr : start.l.l.r.l.r.l.l.l.l.l.r.r.l.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1f87c1f339c1d9b03d69ad01e4f43d31e80cec6cda366b4d9a078d9b3607a33b6636c87b1b6603738ce9c6c639c69d8ec3621ae5c6cc73c33a71b181d5a8eb4d0d6a0f631e987670ed381e9d1b1ba326ccd943d8ec363a761b1371c6cc836b49b56901b671d9b1cd80ec6da399d3a03eb0f81b39d1cb3969837a39d03b347661b34d9a0738ed9361ec6d03d8e39c3b1c6c4e9d1b1ba3886e5ce1ce3631d8e363a71b106d95a4e6cb35200db1ac7b347587563b340ec760ecd86c1b4da3d9a3b341d876306ad9a3596cd0d9a6d1ad4748d66b51ab530ec761c729b2d0d9b1b33639c6c1b363568d5a46b5365b343566ccd4721ad8db0d6a35694e9d1c6c80
  decide +kernel

theorem part_llrlrlllllrrllrrllr : start.l.l.r.l.r.l.l.l.l.l.r.r.l.l.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.l.l.r.r.l.l.r (by decide +kernel) part_llrlrlllllrrllrrllrl part_llrlrlllllrrllrrllrr

theorem part_llrlrlllllrrllrrll : start.l.l.r.l.r.l.l.l.l.l.r.r.l.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.l.l.r.r.l.l (by decide +kernel) part_llrlrlllllrrllrrlll part_llrlrlllllrrllrrllr

theorem part_llrlrlllllrrllrrlrl : start.l.l.r.l.r.l.l.l.l.l.r.r.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6be707ce03b19b9cd83e700f98dce06e70d738366b51c1f43b1e61b48738f1d86b50e71b1ad23c6b366a1ce2c1d7386ce7035ce1b361b35a366cd0d5b303e637381e70dce0d9ad47039c78ec3666cd06d8d5b34359b31b50738ec6da1d439c6c6b480e71b38d9d0738da6d839c6c7638d986ad906cd9ac366e1b3399a306ce6c3786b5839ce1b3835a6d46cad96a26ea41d368dc6cd8d9b039b46d8d6c1b8e369b436e46e1b4da0d99a6cd360371b366b41b8e9b60e71b1ce3661ab640de1b8d741e374359b381b39c366d06cda3666cd0e65b26ce33591d50d66d1aad96881b8e393658da96728e9b61ad61ada26e38e46ccd98e4e4da960d96cd15b529a9ccd8d9c6c33a94d5b3453a9580
  decide +kernel

theorem part_llrlrlllllrrllrrlrrll : start.l.l.r.l.r.l.l.l.l.l.r.r.l.l.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1ce35a6d0e718e6d1ad61ba236746ce86b61ad26ccd98e390e71b4da359ad41ce3661b8f0ec3671ce3a1b0d666b5883665cc9b38b6646ab95946b2d698a6cb64d96c8e8ea51b2b65a2b6a946cd8b67139c5b3623656a5a9b2d3652d64399a6a73398d6853996c9b38b646ab5946b2d698a3659cb16a6ab658a0
  decide +kernel

theorem part_llrlrlllllrrllrrlrrlrl : start.l.l.r.l.r.l.l.l.l.l.r.r.l.l.r.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6f1e0de0d738e70e71ce035e70e1b636c365b2da74472e5ad20db1b61b2d5d8f08d96cb5d10366d1b361b36366c035b1b361d38e6731ce39c07638d9b1b660db646db21b63686d8db6435cba46d81b363668d9b1b3600f19b8dc1e3c371b81e38dc6e0dc786e3701ce39c39c74d9839c738738e703666c9b91ad6a4d86ce366365b2361b34d9365b2365b2d9a89ba90d9b1bc346ce3661ac1b34b54d9b16b48366c6cd87336399cc1b36363969a4dc9b1b31b2d9368d0d95acb00
  decide +kernel
