module

public import PeakReview.Proofs.MixM6.Part0011

/-! Mixed root 6, leaves 210890 through 228838 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M6

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrlrrrl : start.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x74d69ac3ccd1b63671cc0dd1b39a836d686e5a6ce366076b0371b86d86cd8d872c6ccd9c366c6c6c3666ce39c1b36366c366c0da6e61b38d3671b039c74e8738351e38e70db3366c1b66cd81b36d9b00db1b1b3836738e61b363670d9b06d9b0e6731b3606d9b0e71cc6cd836cd1b36366c0758ecc3b1e60e75873ac06d3639c07339339c6d8e1ac3747334d9b06da1b89a738d9b1b360d9ad8db0367386e0d606bd3b078739c689f1c3d8f039c738d98dc73606ce71c6c0366b5169a9b8d66b42e6c4da6d16c86b4da2e4d4d66cc6b45ad3689b362d9037a38dc472cd4d969a80
  decide +kernel

theorem part_lrlrrrrllll : start.l.r.l.r.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x73d9c1f41ec7701cf0ec71b3873b0db1ac0e7638d980e6f84e6d8e67381e6b981d8e6731b8d839b4e673800d9b1b346cd8d9b05ab5a356cd09ab668d6b0b591b34d9a366c6cd82d5b31ab66135a9b45b21b36366c366c6cd82d9b1b361b36366c1366c6cd86cd8d9b05b34d6366c6cd82366c6cd86cd8d9b05b363668d9b1b3609b34d6366c6cd0b569b34d840
  decide +kernel

theorem part_lrlrrrrlllr : start.l.r.l.r.r.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1cf89b6d83e0f1ae63718739b39803e5bd0f00d9b1b361b36366c16cd8d9b0d9b1b3609b36366c366c6cd82d9a6cd1b36366c11b36366c366c6cd82d9b1b361b36366c1366c731b3636616cd358d9b1b3086cd8d9b0d9b1b360b66c6cd86cd8d9b04d9b1b361b36366c16cd8d9b0d9b1b3608d9b1b361b36366c16cd8d9b0d9b1b3609b363670d9b1b360b66c6cd86cd8d9b040
  decide +kernel

theorem part_lrlrrrrlll : start.l.r.l.r.r.r.r.l.l.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.l (by decide +kernel) part_lrlrrrrllll part_lrlrrrrlllr

theorem part_lrlrrrrllrl : start.l.r.l.r.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6db360f5a0dd61e836b1ce39c3661ce71ce1b38d81d366c6c39ccd8d80da6c7383667386cd8d9b06cd8d9b0d9b06cd8d9b1b360d9b1b361b3607336366c6cd8366c6cd86cd8366c6cd8d9b06cd8d9b0d9b01d9a3ad360e76683b347661d98ecc06ce360f1c78e1cd6c7339c0db35b036cd8dc61b66cd806cd8e6c369b41b4e71b383666cd86cd83733986cd8d9b0359b38e706cd8d9b0d9b06b9c730d9cc6cd80e761b8d8d8e1cecc39d80d9b46cd80
  decide +kernel

theorem part_lrlrrrrllrr : start.l.r.l.r.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x7b43c36d9b07b03b1cce639c6ce06da733981b68e71ce1b38db03c6ce639c7380369b46cd836731b38d9b06cd8d9b0d9b06b4e71ce0d9b1b361b3606ccd98d9b1b360d9b1b361b360d9b1b38d9c1b36366c366c06ccd8eb4da0d9c6d86c79c0e9d69b06ccd8ecd806cd8e60d9cc76d0f0db4d9cc1db406cd8d9b0d6c6b41cd6c366b1b360f1b4d9b0367339c1b3366366c1b5a35a6cd80e71ce1b8d871ad8e673831b8d8d8ec399ce1b8d870366c6cd80
  decide +kernel

theorem part_lrlrrrrllr : start.l.r.l.r.r.r.r.l.l.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r (by decide +kernel) part_lrlrrrrllrl part_lrlrrrrllrr

theorem part_lrlrrrrll : start.l.r.l.r.r.r.r.l.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l (by decide +kernel) part_lrlrrrrlll part_lrlrrrrllr

theorem part_lrlrrrrlr : start.l.r.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x73671b3836cd86cd8e6c35b1b40e9b36371b0768d9b1b361b36366c03cce61b366c3671b381d9c6ce0eb1cd8dc39b1b00d99ce361b38e706ce63d8786da3c0d9b1b61b63606cd8f1b873836c6c6d8d8399ce1b6c36d836cda1b6c06cd8d6c366c6d806d3968dcc6cd8dc39c60db31b336706b4e71cc366c7361b3636c00
  decide +kernel

theorem part_lrlrrrrl : start.l.r.l.r.r.r.r.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l (by decide +kernel) part_lrlrrrrll part_lrlrrrrlr

theorem part_lrlrrrrrll : start.l.r.l.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x73c5e781ce3669ce7039ce3903666c6ccd85b36366c366c6cd826cd366c3666cd826ad9b0d5b342d5a46ccd36668b66c6cd86cd8d9b04d5b346ad9a1356cd1ad16c837a29ab52ad5a950
  decide +kernel

theorem part_lrlrrrrrlrl : start.l.r.l.r.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6d5b30dae71b035d3a0d69b61b334d99b0730e66366c6c6cd86cd8d8d86cd8d9b0d9b1b360d9b1b361b3606ce364e71b360d9b1a6cd8d81d4e8ea76683a9d41a8
  decide +kernel

theorem part_lrlrrrrrlrr : start.l.r.l.r.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6d8d99c6cd83b46cd8d9b1b3603a6ccd9b0399c7386cd8d8d86ad94394d9b1b1b361b3636361b36366c366c6cd8366c6cd86cd81b3636366c366c6c6c1d9c6c6c3b36366c3583a9d41a8e6d39c7381b733981d35a6ce367036ce71ce01ad399cc366c6cd86d8d839ad8738e70d9b1b6036676386cd8d98d86cd9b0d9c6cd86cc06cd8e61b36366c366c6cd8366c6cd86cd83671b361b36366c1b36366c366c0d9b1b361b36366c1b36366c366c1b36366c366c6cd8366c6cd86cd80eb4d87666cc6cd81d8ecd8db01d9c68ecd8d0ecd8766c6cc039c6c0
  decide +kernel

theorem part_lrlrrrrrlr : start.l.r.l.r.r.r.r.r.l.r.ok :=
  Work.join start.l.r.l.r.r.r.r.r.l.r (by decide +kernel) part_lrlrrrrrlrl part_lrlrrrrrlrr

theorem part_lrlrrrrrl : start.l.r.l.r.r.r.r.r.l.ok :=
  Work.join start.l.r.l.r.r.r.r.r.l (by decide +kernel) part_lrlrrrrrll part_lrlrrrrrlr

theorem part_lrlrrrrrr : start.l.r.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6e58e6678e1cb0ece3661ad39c738369b1b380da9ace98e58359cc73346b3b18d6c6c6cc1b36a0
  decide +kernel

theorem part_lrlrrrrr : start.l.r.l.r.r.r.r.r.ok :=
  Work.join start.l.r.l.r.r.r.r.r (by decide +kernel) part_lrlrrrrrl part_lrlrrrrrr

theorem part_lrlrrrr : start.l.r.l.r.r.r.r.ok :=
  Work.join start.l.r.l.r.r.r.r (by decide +kernel) part_lrlrrrrl part_lrlrrrrr

theorem part_lrlrrr : start.l.r.l.r.r.r.ok :=
  Work.join start.l.r.l.r.r.r (by decide +kernel) part_lrlrrrl part_lrlrrrr

theorem part_lrlrr : start.l.r.l.r.r.ok :=
  Work.join start.l.r.l.r.r (by decide +kernel) part_lrlrrl part_lrlrrr

theorem part_lrlr : start.l.r.l.r.ok :=
  Work.join start.l.r.l.r (by decide +kernel) part_lrlrl part_lrlrr

theorem part_lrl : start.l.r.l.ok :=
  Work.join start.l.r.l (by decide +kernel) part_lrll part_lrlr

theorem part_lrrlll : start.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1cb4d68d97239c5ce272d0d69d2d1ad1b4db0b744d6835a6b46b4d6872e4e5a397272d06b4d68d66b4396b589ad1ae935a039696b49ae4d68e5b26b41aad4d69a9b2e4d680e71763b09cbc473ad0a738bc7139c5e8f08f1e1d9ad0ed681763acd421d68eb9c0b5d27acc139723d339475a6b1b2853d8785e8e27a38b9c479d1b62e43b397483ad4d96a367385ce21d9ac6b62d9cc40bb4e3636c5c8759a673398b641072e4d68e714e5c9a738a0d6cb499cce95d29ab50c6eac31ad35b0b64d4eb19d649ad514d6c65b274cb47569b63c3a760b990eb99a5b320d9d5386ce60bad9961ad10d56a9aba76196a0d6973298355656a8
  decide +kernel

theorem part_lrrllr : start.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6cd6c6358d99cc9ad468d6a367386d86d368d6c6b60d9b06cd8d8da6d86d8db06cd81ad4e35a6b46b50d9b30d69b1ab686b4da35a6d0738d5a9b50366c9ad1ada36c356d1b6836738074da3a5d89adb10356a6b6366b0db1b5683a791d3ac073366335a731cb4d86d93a35a95a836666b4e99ad01ab99cc6cd0dad350d56a6ab519ad3568c1ad9b13744e66cc0
  decide +kernel

theorem part_lrrll : start.l.r.r.l.l.ok :=
  Work.join start.l.r.r.l.l (by decide +kernel) part_lrrlll part_lrrllr

theorem part_lrrlrl : start.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1ccd36c71c8ecd1b3366371b0356d1cb371b039d1ad3ccd06e8366c6c6d31ad35a365b2365b26d06cd8d9b0d9e1b38369b86d3986b4e68d7274e406ccd371b1e8f037266b49ccd8e9c9b4078cd4ed1e8793a0d97326b46e29d364e9cc8d9ce16e20e669d39368e50369a95b2d36528
  decide +kernel

theorem part_lrrlrrlll : start.l.r.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1b2b5a72d1b360d56b8d70d9b0355aa6ad466ad5355aa30
  decide +kernel

theorem part_lrrlrrllrl : start.l.r.r.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x7a53a8d5a96ad265acb64c8cd69cb91b5a1b2d9365b239c5b8b5885ad39723b23665b349ce2d9b109cb92d69369736a25cb923ca7516b34e8b59239726c5b68db42e5a273a39b42f1788b5ac6b36646b5356c85cda8e6b5090b66c5acd89d38b65a46cd8b66c4d69b1738b58846b5a74ba26b590b5b2e9c4ec84d5a973a37642dc6e849ad358cd96d89b8b642d666b64d96c849d2e92d96c996cb53245ab52e6e17893674d6a16b913a5d45ab4cb59220ea746ad4cb6466ad4ec8b56a732d9913717688d65b32738b645ab53665b3489b3568b6ad4435ab9c4ec85aea711acd635a6c3a71ab42b5a6cc7336140
  decide +kernel

theorem part_lrrlrrllrr : start.l.r.r.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1d8d8d939a68d66ce2e64732d4e9b5a1bad05bac37421b365a8d66ce2d9c41b365a3569b8d8b710d9ac6ce65cc80
  decide +kernel

theorem part_lrrlrrllr : start.l.r.r.l.r.r.l.l.r.ok :=
  Work.join start.l.r.r.l.r.r.l.l.r (by decide +kernel) part_lrrlrrllrl part_lrrlrrllrr

theorem part_lrrlrrll : start.l.r.r.l.r.r.l.l.ok :=
  Work.join start.l.r.r.l.r.r.l.l (by decide +kernel) part_lrrlrrlll part_lrrlrrllr

theorem part_lrrlrrlrl : start.l.r.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1b2cd99d3a361ad0d95ad3a5c8d66a0d99b31b1a99b32d5356a30
  decide +kernel

theorem part_lrrlrrlrrllll : start.l.r.r.l.r.r.l.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1d8cd5a9d8ae946b4d5a82e66ad3a5752359ad21355aa7636370aec6cd86ec146e333669b360a74ad545aad53ac6b5a1bad05d3ac375a093726c66b64d3585cb4d68cd9726d89ae4d093a5d25b32d69a6488
  decide +kernel

theorem part_lrrlrrlrrlllrl : start.l.r.r.l.r.r.l.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1d68cb59ad1ad3684bac65b58d9ad0936c6c6cd86d36366c15cb4d68d69b42d69b2d91b2d936c848f6315eb4649ce3638ae746c761435ad1b3686b35a35a6d056d4d6b436b1b35a0a6d36366c369b1b360ad69cb46b4db21ad35b235c9ad051b36366c369b1b360ad66b46b686b35a35a6d053666c6cd8d985b4d8d9b0db26d1b3090ba65b4d6b09732dc49acd68d69ac2d66cb472d365b212da6b16d4d5ad091eb464bd4c93a746b475a15ccd68eb0a1cda8e6d60adc5b8935ad1ad365a1acd68d69b216d35ac369ad90935ad1b9686b5a35a6b416d3ac369ad6096cb4d96c8d96c9ad90d69b26cb42d66cb46cb4d96c86b364d96c8484
  decide +kernel

theorem part_lrrlrrlrrlllrr : start.l.r.r.l.r.r.l.r.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x72e4dd325b99235a72e436c56b49cec369b60adc73851d2ba5399b58ed0573369d60a0b969b92e91ace5a1b2d939e15ad2395d26b9d0adb8504
  decide +kernel

theorem part_lrrlrrlrrlllr : start.l.r.r.l.r.r.l.r.r.l.l.l.r.ok :=
  Work.join start.l.r.r.l.r.r.l.r.r.l.l.l.r (by decide +kernel) part_lrrlrrlrrlllrl part_lrrlrrlrrlllrr

theorem part_lrrlrrlrrlll : start.l.r.r.l.r.r.l.r.r.l.l.l.ok :=
  Work.join start.l.r.r.l.r.r.l.r.r.l.l.l (by decide +kernel) part_lrrlrrlrrllll part_lrrlrrlrrlllr

theorem part_lrrlrrlrrllr : start.l.r.r.l.r.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1eb462f58c4d56a9aad5196ab54d5a93234
  decide +kernel

theorem part_lrrlrrlrrll : start.l.r.r.l.r.r.l.r.r.l.l.ok :=
  Work.join start.l.r.r.l.r.r.l.r.r.l.l (by decide +kernel) part_lrrlrrlrrlll part_lrrlrrlrrllr

theorem part_lrrlrrlrrlr : start.l.r.r.l.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1b6d18bd68c4da6c65aad5355aa32364e5c9b6a46d361cad9ce14dae628dd29b05cb9376325ba648d69ab90d9ce856dc29b635c35b1b360ae9b61b4d6c14762ba5366cc574cd6c760a09b36366c369b1b360b99ccd15d8cb99b1b36126ad99a6ccd851af314daa1ccd3666c2b66d86cd86cd8d9b053a95b6336366c6c28d5ccd3666c29b6a504763366c6cc3b19ab9374a369b0336c66c6cda36366c10
  decide +kernel

theorem part_lrrlrrlrrl : start.l.r.r.l.r.r.l.r.r.l.ok :=
  Work.join start.l.r.r.l.r.r.l.r.r.l (by decide +kernel) part_lrrlrrlrrll part_lrrlrrlrrlr

theorem part_lrrlrrlrrr : start.l.r.r.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1b635a364ec6b1b2365b26eb4370b7586e11b38b67136b46b4e65732875a36b505b5a35a6cae50eb46d5a086b4e67318d5a9bb43637586c306ad3746c5b362367173275a35a6ad43b1d682eb46b5a1ceb410d9ccb991ab4dd86c5b8d880
  decide +kernel

theorem part_lrrlrrlrr : start.l.r.r.l.r.r.l.r.r.ok :=
  Work.join start.l.r.r.l.r.r.l.r.r (by decide +kernel) part_lrrlrrlrrl part_lrrlrrlrrr

theorem part_lrrlrrlr : start.l.r.r.l.r.r.l.r.ok :=
  Work.join start.l.r.r.l.r.r.l.r (by decide +kernel) part_lrrlrrlrl part_lrrlrrlrr

theorem part_lrrlrrl : start.l.r.r.l.r.r.l.ok :=
  Work.join start.l.r.r.l.r.r.l (by decide +kernel) part_lrrlrrll part_lrrlrrlr

theorem part_lrrlrrrl : start.l.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b36366c366c7360d9b1b361b36366c0d9b1b361b33661b36366c366c6cd80d9b1b361b636c1b3635b0d9b1b606cd8d69b2e643666cd90d9b1b365a86cd8d9ad00db1b86e386cd8e6c39b1b606ccd98e70d9b1b361b3366078d8e4db1ce1b30d99b31cd86cd8d9b0d99b300d9b1b361b36366c1ad8da35b1b606cd8d9b0d9b1b360d9b1b361b36366c06b636c35b1d83a7474e0d9b1b3586cd8d9b06cd8d9b0d9b1b3601b36366c366c6cd835a6d1ada1ad368d69b40d9b1b361b36366c1b36366c366c6cd80db1b1ce31b4d8e646cd8d9b0d9b1b360d9b1b361b36366c00
  decide +kernel

theorem part_lrrlrrrr : start.l.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1ab58e71cc6d8db0dc703c669ccd4359ccd1b0d69a9b4e36c70e66cc1ad351cda3636635ad1a6d368c360
  decide +kernel

theorem part_lrrlrrr : start.l.r.r.l.r.r.r.ok :=
  Work.join start.l.r.r.l.r.r.r (by decide +kernel) part_lrrlrrrl part_lrrlrrrr

theorem part_lrrlrr : start.l.r.r.l.r.r.ok :=
  Work.join start.l.r.r.l.r.r (by decide +kernel) part_lrrlrrl part_lrrlrrr

theorem part_lrrlr : start.l.r.r.l.r.ok :=
  Work.join start.l.r.r.l.r (by decide +kernel) part_lrrlrl part_lrrlrr

theorem part_lrrl : start.l.r.r.l.ok :=
  Work.join start.l.r.r.l (by decide +kernel) part_lrrll part_lrrlr

theorem part_lrrrllllllll : start.l.r.r.r.l.l.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x6b63668d9b1acd60b66b1b36366c135a6cd8d9a16d99b308d999d6316b33a9d09ad4bacd10d69ad1ad1b362d91b36359ac399e31738da7821ad3968e5a36716b48d9b1acd878cd8b6c786d8f0416b4d68f2d0d9b616b48d66c71b363a2d908da6cd9b05db09d68b91acd8b9b13b17621b36366c365ad2366b46d0d9a6cd1ab5a46b58da0b66c7598733c62da787363c11b3638d96b486cd33b19d8974ec348d666ad410eb45d266b49acd8d356a3666b1ab9990d5a760b596ac646ad35a6d4761d25acd5a3b0d20
  decide +kernel

theorem part_lrrrlllllllr : start.l.r.r.r.l.l.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1cd6c2ec4e6d85e236c6b4d9b05b366b426d35a6cd82db35a10d69b361b546d8d86ad9b0d8db1b05b36366b0f19b1738d9e08d69b361ab5a4366c6b361ab6691ad366c36a823969ac6da2f13b1687363b0e71e0b5b1b46cd86d8d8e6c10f45c99d5a2ec4c74d8f0d8b669b361b46ad98d874d8f046ad4d574d8f0d20
  decide +kernel

theorem part_lrrrlllllll : start.l.r.r.r.l.l.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l (by decide +kernel) part_lrrrllllllll part_lrrrlllllllr

theorem part_lrrrllllllr : start.l.r.r.r.l.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1b33663969ac76c2f1358365a6cd8d6683ad135a75a2eb44d63b176261ad3599cb4c1d48
  decide +kernel

theorem part_lrrrllllll : start.l.r.r.r.l.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l (by decide +kernel) part_lrrrlllllll part_lrrrllllllr

theorem part_lrrrlllllr : start.l.r.r.r.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x762ec4d68d7498d9a6cd9b05ad366cd8272d2e90e599cb4c736c2ec4ed85e2369b4d85b366c27568bac40d5d3a8b4d4755a8355d2d26ad4ec9d685b26b06c366c6c9b36366c16cd8d9366c6cd826ce364b669b246b358d5366c68a6d8d9b0d9b360b6c6cd86cd9b04d9b1ad361b36366d05b363569ad0d9a6cd682366ad46ab646cd8d6cd21b3636366c6c16ad935a3996c8d59ad1ab6421ad3535a6b60b7135a968d69a653a6b61e85a9ad9a3b342d46b6363a6c398b66c6c6b4d841b363635a6c2d65acd1355a35a56b4a53a55aaca0
  decide +kernel

theorem part_lrrrlllll : start.l.r.r.r.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l (by decide +kernel) part_lrrrllllll part_lrrrlllllr

theorem part_lrrrllllrlll : start.l.r.r.r.l.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1b39c2db139c6d8db05b366c23596cd89ccd8b99b843666c738d61b36363968d6c6d872e416ccd8e71c6b4236c5b626cd9b0b9b847362db1366c5b3621ce36366c369b46b46cd8d82e66c6cd86d38d723666d04366d1b36366c16cd8d9b1b3609ad366c366c6cd60b66b46cd8d9b046d8e39c2da71cf04d9b1c75a3c16cd8e3b1d5ac086cd6368d96c8d9b1b361ad2d9b10d66b1ad1b8b646cd8d9b0d6c5cce620b69b1e86cb91ad368eb439b16c846e366d82d9b36136c6cd9b05cd6c23667385b3626d339e0b666e10d9b1b361ad91b35b0da1b36366c35b48d9ad1b416cd8f0da5ad88d6c71ae4366c756a1b398b99ce11b3638d96b4820
  decide +kernel

theorem part_lrrrllllrllr : start.l.r.r.r.l.l.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x6cd9b0b7384d9b35a1735b08d9ce16e626cdb1b60b66cd84366c6b61ad1ad368d86cd8d9b0d72359b346d05b6368d68d9b1ad0d9b1b361b2d691b36366c35a08db17626d8bc46d8bb139ce16d886cd8d8d9b0d6c6c6cd82e71b1b361b368d8d9b1b04366cd616db09b366c2db11ad8d9b1b360b66cd684db1b34d9b05b366b421b36366c396d2366b46b43669b361b2d691b363682d9b1b361ad8b66c46cd8d9b0d6c86cd8d9b0e67316ce708d69b361b2d6904762e4f168e6d85b62736c2f10da6c7361b3636c16cd68da36c6c366b1b46cd820
  decide +kernel

theorem part_lrrrllllrll : start.l.r.r.r.l.l.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l (by decide +kernel) part_lrrrllllrlll part_lrrrllllrllr

theorem part_lrrrllllrlr : start.l.r.r.r.l.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1acd68d69ad0e5a78b91cb936c5e20d9b1acd61ad35a35a72d0359ac72d396878b4e5a39b85b62736c2f106cd8d66c359b1cb4e5a035a72e46cb93b178872e4e6c5b623716e26cd8b66c41ad35a397278b90e5c9e2e46cb64e6c5b620762f13968ec5c9ad0d9cd85cdc26d366b60b66cd8473370b66c4d9b16b620d69b1ad3586d8bc4ee1788d9b16d89d8bb100
  decide +kernel

theorem part_lrrrllllrl : start.l.r.r.r.l.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l (by decide +kernel) part_lrrrllllrll part_lrrrllllrlr

theorem part_lrrrllllrrl : start.l.r.r.r.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6b9366ce0b666c9b8d9b04da5ad23671a9b363945366ce1b36705b366c366cd826ce63730b66ce1b366c11b363968d9b1ad0d9b1ad8b91b36396d20b671ac6cd8d96843666c9cd8d9b05b3364d9b1b3609cce4b666c91b4d8d94d69b1b28a6cd9b0d9b360b71b361b366c1366c6cd86d8d9b05b36366c36c6cd82366b51b39c2d91b3635a5b39886b4d5a8e71b16e2366c6cd8b99cc416b5368d96c8d5a9ad1ce2d90835a5cce626b51ab94a6d8e3670b66c6c6cd84d572a3656ca50
  decide +kernel
