module

public import PeakReview.Proofs.MixM1.Part0012

/-! Mixed root 1, leaves 254764 through 274295 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M1

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrlllllrlrrr : start.l.l.r.l.r.l.l.l.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x793671ad60f435e38e70e6c71cd8e06b4f5a1ee2dc41ce1ec3d9720e706e934d36c9ba47301ceb21f2e435a7ad60ec3d1c36a6d691ce1b36c8dc039d40
  decide +kernel

theorem part_llrlrlllllrlrr : start.l.l.r.l.r.l.l.l.l.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.r.r (by decide +kernel) part_llrlrlllllrlrrl part_llrlrlllllrlrrr

theorem part_llrlrlllllrlr : start.l.l.r.l.r.l.l.l.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.r (by decide +kernel) part_llrlrlllllrlrl part_llrlrlllllrlrr

theorem part_llrlrlllllrl : start.l.l.r.l.r.l.l.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l (by decide +kernel) part_llrlrlllllrll part_llrlrlllllrlr

theorem part_llrlrlllllrrll : start.l.l.r.l.r.l.l.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1d2cb5752c969a365b30d65ad4ad3169ad4a6c6cb99a2d3a94d8e97271b1b2ec4e972361ad1d4eaa26cb99a2d1ab0e8ea64d65d4ad345a3561d0
  decide +kernel

theorem part_llrlrlllllrrlrll : start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1ad4
  decide +kernel

theorem part_llrlrlllllrrlrlrll : start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1acb5695a92b5a94
  decide +kernel

theorem part_llrlrlllllrrlrlrlrl : start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6cb69365d88da636ca732da46b4bc4da0d8d9ad8ae9466cd9b1749ad8a3a86397271b1b2ec4e5c8d86b1d4eaa2356c95a8da6d946e2ec4d697886d368d5a9b8bb8416d336716b26cd8ba435ad2b50da6e472b536716b886cd9b15ad28391ccb9a4d97623698db29ccb9a46b4bac4da0d8d96c9b4ad4b65729cd29aa18732e5c9c68ba4d5b250d5b235d2a5ab355aad495d28c4
  decide +kernel

theorem part_llrlrlllllrrlrlrlrr : start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1b536cd88f942e6c6d651b6ac1ad836ce26d9b11b8b5b13596b486d4db388db3626e2d9b105cce716c9b362e90d6b4ac36b46ae71356c86cd695ad283435b26ba46c6b5a4d85d2e926cb5d2668ba436ce366c1b5372b66c43b942e9ab51b66c586dcad06a1d4e3c2e99b1c35ad26ba46c6b5a4e61754b6a48365ccd0d5a9ab62b5aa519b2cd9c6c69accd8a3aa1d0
  decide +kernel

theorem part_llrlrlllllrrlrlrlr : start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.l.r.l.r (by decide +kernel) part_llrlrlllllrrlrlrlrl part_llrlrlllllrrlrlrlrr

theorem part_llrlrlllllrrlrlrl : start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.l.r.l (by decide +kernel) part_llrlrlllllrrlrlrll part_llrlrlllllrrlrlrlr

theorem part_llrlrlllllrrlrlrr : start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6ad9b1365ad88d98db3626ad9b11cb5a4d82d6b4ae9466cd9b169ad28c4e5ad271b1b2d6c4e5ad2361c6b74a92356c95a8dce26d9b11b2d6c4e5ad21b57388db3626cb5b105cce716c9b362d0dd2a39ce2d91b3595ad2835a1b2d9b1365ad88da636cd89b2d9b11cb5a4da0b66b4ae9466cd9b1749ad28e861b2da668ba4d5b250d5b235a5b35a958c4d973345d26b529a72e4e36365d89cb91b0d8d6e9524d973345a35619ad48ea568
  decide +kernel

theorem part_llrlrlllllrrlrlr : start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.l.r (by decide +kernel) part_llrlrlllllrrlrlrl part_llrlrlllllrrlrlrr

theorem part_llrlrlllllrrlrl : start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.l (by decide +kernel) part_llrlrlllllrrlrll part_llrlrlllllrrlrlr

theorem part_llrlrlllllrrlrr : start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6cb92ea4d3a716cb989b0b5752c936395b4e26cb1ab645b2d9a2ea4d36c716cb6689ac2752c365b88
  decide +kernel

theorem part_llrlrlllllrrlr : start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.l.r (by decide +kernel) part_llrlrlllllrrlrl part_llrlrlllllrrlrr

theorem part_llrlrlllllrrl : start.l.l.r.l.r.l.l.l.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.l (by decide +kernel) part_llrlrlllllrrll part_llrlrlllllrrlr

theorem part_llrlrlllllrrrlll : start.l.l.r.l.r.l.l.l.l.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6ad64b4e94d359a69d2ba537528d585d29ab562d1ab0
  decide +kernel

theorem part_llrlrlllllrrrllrlll : start.l.l.r.l.r.l.l.l.l.l.r.r.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1d38dc70e9d1b8dc0d9a6cd83666d3346b4d3669aa18e66c738e61ad1d4baa43667334669d4b0e9d1b637074e8db1b606cd8d9b06d368d8db1b46d30d9b1ab51b36366a0d5b26ad5074e371c3a746e370366c365b345ab4d35a6a6a21b8e36371b8730d5b235a9ab551365ccd160d65ad2ccd0d99ad4b4d34752aad596ad4d1ab54574a9a18
  decide +kernel

theorem part_llrlrlllllrrrllrllrl : start.l.l.r.l.r.l.l.l.l.l.r.r.r.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1b3372668b97a549356c968d8db89ba46c6cdb88da61ad91b5c574a33672b4dc51d50e86cd369c6c3a36b5511d4ad0d9a6b1ab1b35a356a1b34d4db1ad0752754a6acb56a68d5aa29d4aa6cd8d69aa366c6b4d68366cd1b366c0d65b34d1b0d696cd3546b44d69a9ab1b36356a1ad34d9ac1d49d528e565ab531aab5a915d4a835a9d0
  decide +kernel

theorem part_llrlrlllllrrrllrllrrl : start.l.l.r.l.r.l.l.l.l.l.r.r.r.l.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6cd366c2d35a58d6366c6cd8746b93626cd8b46cad0
  decide +kernel

theorem part_llrlrlllllrrrllrllrrr : start.l.l.r.l.r.l.l.l.l.l.r.r.r.l.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x738d9b0e71b360e71ce1ce39c0d9b61b5b13686cda37389b41b36366c366c6cd81b34e71b0d9a6d80e71b4db0738d9b6073398e67306d368d8db1b46d30d9b1ad351b36366a0d5b26ad90369b472e4d86d368d5a72f107334e71b06cb699a359a9a6b4d4d5831b4da36369b46cc356c8d6a6ab564439c7361b8e70738e70e71ce073637326d839c6d4da0d9b361b366c0e71b1ce3986e360738d9b439c6cd8399cc73398366d86d3686cdb0db1b41b36366c366c6cd81b34e71b0d9a6cd806d368dca6cb4366d1b54dca0e71b1b8e0dad26d1b1b66c4d5a3986b4d68e55a8d9ad1aad4e541ad9360da6d872f1386d368d969cb907334e66c1b2da668d5a9a6b4d4d50c0
  decide +kernel

theorem part_llrlrlllllrrrllrllrr : start.l.l.r.l.r.l.l.l.l.l.r.r.r.l.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.r.l.l.r.l.l.r.r (by decide +kernel) part_llrlrlllllrrrllrllrrl part_llrlrlllllrrrllrllrrr

theorem part_llrlrlllllrrrllrllr : start.l.l.r.l.r.l.l.l.l.l.r.r.r.l.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.r.l.l.r.l.l.r (by decide +kernel) part_llrlrlllllrrrllrllrl part_llrlrlllllrrrllrllrr

theorem part_llrlrlllllrrrllrll : start.l.l.r.l.r.l.l.l.l.l.r.r.r.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.r.l.l.r.l.l (by decide +kernel) part_llrlrlllllrrrllrlll part_llrlrlllllrrrllrllr

theorem part_llrlrlllllrrrllrlrll : start.l.l.r.l.r.l.l.l.l.l.r.r.r.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1ce39c371ce0d99ccd0d99ccd1b34d6366c73341eaa0e71b1e38e986b646b53596b4d0c36673345d6aa26b64b4371cf06ce707368d8e71cc1cda3639c6d30db1b3986cd9b035b26b4ce669aa073c366d0e71e360d9a6d3360d99ccd86cd358d9b1ccd07aa81b368d8e6d1cc35b235b26acce66a6a863666d3361d1ea20ecd8761b34d4d9b1ac8758ec3a87668ed0d5acc3646cd354d9b1ab50e9d0ea4ea5355ac9c51d8f0d6c6cd26cd9b10ec71b3366a0ec761b34d4da6b21d3a3a0d9b1b346cd8d9b0763b06acb66a68e1acb5a6a389b34d5366c6b4363a4e940d99ad4b4d4d1aab55ad3156a60
  decide +kernel

theorem part_llrlrlllllrrrllrlrlr : start.l.l.r.l.r.l.l.l.l.l.r.r.r.l.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1bb8761cd366399b20de68f30d99b3474e03ce1dc1b3639b0738d98e71b360ecd876c0d99d3361ba0798f383999b8c399b1ce361ad4758ecc380de38e66e26e3641bb8761b4d98da6cc0763c39b1b60e71cd86e39c1d8ec1cda363c74730ec703ce1dc1b8d3668738da639c6cda0d99d3343b4761ba00dcc79c19b2e668b51ae9c5a1b362d3752879c3ce0d6a4e71b1ce8e61d463a6b546738e8dc4359cb19ad4ba46b56cd140
  decide +kernel

theorem part_llrlrlllllrrrllrlrl : start.l.l.r.l.r.l.l.l.l.l.r.r.r.l.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.r.l.l.r.l.r.l (by decide +kernel) part_llrlrlllllrrrllrlrll part_llrlrlllllrrrllrlrlr

theorem part_llrlrlllllrrrllrlrrll : start.l.l.r.l.r.l.l.l.l.l.r.r.r.l.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1b339c6c2e5d4c4d5b3168d639c6c738e706b646d68e8d9b347583a1d334e9b46c3a3a6b5511ab64ba4e94359a9aa6cd8d6919b549aad5a629d4aa6cd8d9a4d9b1b362355ad24d699b4d51366a6a9b3635a466d523596cd315752a0
  decide +kernel

theorem part_llrlrlllllrrrllrlrrlrl : start.l.l.r.l.r.l.l.l.l.l.r.r.r.l.l.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1ccdb361b66c0e66d68eb40e71cd9a36cd81ce35b50366c6cd8e1b36366c61b36358d9b1b3426cd8d6936c6cd235aa46cd8d9a68d9b1b36383596cd344d699b34d510f6c3b07b1e06b6cd876c0d75a3b01b366c635b2366c6cd86b6366c1366d89b646b4cda6a2366c6cd8c6cd9b186cd358d9b1b3426b6359366cd23aa40
  decide +kernel

theorem part_llrlrlllllrrrllrlrrlrr : start.l.l.r.l.r.l.l.l.l.l.r.r.r.l.l.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1cdc3b839c738738e7039c71cda8d9b072e71b41b366c36b439c6cd86cd9a0371cf06ce7078da3a63c6d873681cda3639e1b53a0da6ce61b366c0d5b31ad4d399a6a80e71b53721ce366d906cd39c6c1b366c36e2b94369d1b361b359a9b283a5d6306d368d8dc6d86d38356cc356c9ab53399a9aa18399ce39c39ce06b98dc8e71b361b366c1cd8e71b3601ce70db83c78736873c39e039c7368739b81cd9b0db607334e71b0d9cc6b46cd8d9a01ce39b0e760e71b1ce39c0e6d46cd86cd9b07363a6cd81b5a3a366cd87580e6e1b6368738db1b607334e6d1b06cd36a6d1b0d9cc6ad46cd8d9a6a0e9ab5900
  decide +kernel

theorem part_llrlrlllllrrrllrlrrlr : start.l.l.r.l.r.l.l.l.l.l.r.r.r.l.l.r.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.r.l.l.r.l.r.r.l.r (by decide +kernel) part_llrlrlllllrrrllrlrrlrl part_llrlrlllllrrrllrlrrlrr

theorem part_llrlrlllllrrrllrlrrl : start.l.l.r.l.r.l.l.l.l.l.r.r.r.l.l.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.r.l.l.r.l.r.r.l (by decide +kernel) part_llrlrlllllrrrllrlrrll part_llrlrlllllrrrllrlrrlr

theorem part_llrlrlllllrrrllrlrrr : start.l.l.r.l.r.l.l.l.l.l.r.r.r.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1f368db03c71d9b26cd9039c770ee0738e71c371ce30e71ce1ce39c1a1d8f0dcc6e60e71cd86e39c1d8ec1ce8d8e71cc39c03ec7607ce4dc81ec78371b8c7391ce39c39c738239c798ec1b39c39ce0ec70e78738738e707300f1c7334e668738e70e71ce0b65ccd11dc3b8366b0e71b1ce39875186cd8d9b0d6c366738d858d66b1d1ad4ba41cb999ccc39c7386e39c174da363b1b47308ec786cd36721e3c39d0f1e1ce0d99d33430d9b1b361b361ce3639c6e0b5a986b3635b0d99ccd173880
  decide +kernel

theorem part_llrlrlllllrrrllrlrr : start.l.l.r.l.r.l.l.l.l.l.r.r.r.l.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.r.l.l.r.l.r.r (by decide +kernel) part_llrlrlllllrrrllrlrrl part_llrlrlllllrrrllrlrrr

theorem part_llrlrlllllrrrllrlr : start.l.l.r.l.r.l.l.l.l.l.r.r.r.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.r.l.l.r.l.r (by decide +kernel) part_llrlrlllllrrrllrlrl part_llrlrlllllrrrllrlrr

theorem part_llrlrlllllrrrllrl : start.l.l.r.l.r.l.l.l.l.l.r.r.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.r.l.l.r.l (by decide +kernel) part_llrlrlllllrrrllrll part_llrlrlllllrrrllrlr

theorem part_llrlrlllllrrrllrrl : start.l.l.r.l.r.l.l.l.l.l.r.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6cd8da6d0e71b6368399a738d83669b93361b34d5366c6ad41a39c731b38da61ab661ab64d56b48c399a6d33619a6ad92c39c6d36c1ce366d0738e639c7381b71368d8dccc6d1ba4c366c6b4d46cd8d9ad0356c9ab641cd8da6d0e71b6368399a73360d9a6d3361b34d53669ab4186d368d8da6d1b4c356c8d6c9aab56a44d9a6d33619a0d65ab64ad343599ad92e935347552acb565ad35346ab5a45752a618d9a733619a6d4b1ac738d8d9c6cc356c8d5b26ad5136673345a356a59a1ad46ad93a88
  decide +kernel

theorem part_llrlrlllllrrrllrrrl : start.l.l.r.l.r.l.l.l.l.l.r.r.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1cdce1b9c1b336740db63730f03a761ad366c1b33668e9d431b8ea5c8379c3ce0d9b1ccd6073731b986b53740798f38366c6e360e66c738d8758ecd06b53839d1acd61b2d9a2dd1037459b46b1b63730cea5c8d728d69660d99b345ea26b52d1b1ce3639c6c35a8d6a6b2d9a68636673345ea235a969a1ad4d6b43a393653a954db346d9b06ab5a61ba2753ac29aad69a38ad506b530
  decide +kernel

theorem part_llrlrlllllrrrllrrrrl : start.l.l.r.l.r.l.l.l.l.l.r.r.r.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x738e6c371ce0d9a73360d9b361b5a1ccd9b0d9b341cba9839c731cf0d9c1ab661ab6635a67334d50c3666d336174bca989ab662d0dc738739c1ce3639c7381cd8d8d9b360e71b1b3366c0dad1d1b3668ea073c39b439c78dc0e669b4e8d83669b3a361b3635a366c73341b5aa81b36c8d8e6c6e4c356c8daae51c6ce66a8f2a1d0e669b4e361d1b5aa883b61d86cd3568da6b350763b0da87668ec355ad350dd11b2d4d95a6a35a6b46cd5360ea9356aa4d596b3535147638d9b3587366c0f1c6ccda83b1d86cd58d9acd41d38ea0d9ad1b34d86cd8d9b1b06b2d9a6a26b4cd9a6a89ad358d64d9ad1ad343a93aa40d666b64ba4e94d1d4aad596b3534574a60
  decide +kernel

theorem part_llrlrlllllrrrllrrrrr : start.l.l.r.l.r.l.l.l.l.l.r.r.r.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6ee1e1ce364e71ae40de70f3839c6c738d980f38770739c37381d36366d1b360e9a73636c0e669ce361ce0798f3836731b39839c6c738e61d98ecd81ab64d80f1c766b4735a06ee1e1ce364e71b20763c373879c0e74736361ce39c6c1ce3639c73839c0f387707398e730738d9c39c7360ecd876c0d9a73361d3a00f387706cb661b2d9a34c6d8f30e8ea586cd366c2d35a58763c3999ccc399b1ce3617523ce1e706b61b3399a2c366c6cd8746ad9389b358b40
  decide +kernel

theorem part_llrlrlllllrrrllrrrr : start.l.l.r.l.r.l.l.l.l.l.r.r.r.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.r.l.l.r.r.r.r (by decide +kernel) part_llrlrlllllrrrllrrrrl part_llrlrlllllrrrllrrrrr

theorem part_llrlrlllllrrrllrrr : start.l.l.r.l.r.l.l.l.l.l.r.r.r.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.r.l.l.r.r.r (by decide +kernel) part_llrlrlllllrrrllrrrl part_llrlrlllllrrrllrrrr

theorem part_llrlrlllllrrrllrr : start.l.l.r.l.r.l.l.l.l.l.r.r.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.r.l.l.r.r (by decide +kernel) part_llrlrlllllrrrllrrl part_llrlrlllllrrrllrrr

theorem part_llrlrlllllrrrllr : start.l.l.r.l.r.l.l.l.l.l.r.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.r.l.l.r (by decide +kernel) part_llrlrlllllrrrllrl part_llrlrlllllrrrllrr

theorem part_llrlrlllllrrrll : start.l.l.r.l.r.l.l.l.l.l.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.r.l.l (by decide +kernel) part_llrlrlllllrrrlll part_llrlrlllllrrrllr

theorem part_llrlrlllllrrrlr : start.l.l.r.l.r.l.l.l.l.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1b3366c7360d6c6cd8d9b0366c6ce961b2d91ab663a8373639b06cd8d9b1b3606cd745d23678f0b5b44365b23669b3a586cb6603a7334e9c6c2756c91d31ad39e4731f43ce239c18e9ccd3d271b08ead92740
  decide +kernel

theorem part_llrlrlllllrrrl : start.l.l.r.l.r.l.l.l.l.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.r.l (by decide +kernel) part_llrlrlllllrrrll part_llrlrlllllrrrlr

theorem part_llrlrlllllrrrrll : start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1b362d725366c5a8d695a366c6b472e4a6cd8b56c946b4b4d6942d56ace953135a59a69b362d4d6963585ad48d6a568d9b1b361acb1b3635a365b8961ad2d3669686ce366c356366c6cd872d2c35a69b1ad3a341ad591ba4e94d6c5a74a3536c9acba46ce3364d9b17486cd9509b363356cc5366c5a8d6966a366c6b61ce2e712c6cd8cd5b3161b362d35a5833599d2b35a54d11ad2da69a2e9356b250
  decide +kernel

theorem part_llrlrlllllrrrrlrllll : start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1b369b90e6d436673436c7561b63a86ba437389b46c6d4db0dd261ab646dc574a3366ad37147543a0d99b356a35b06cb66c1b2e4e5a1b2d6635ad0d6a1b36363996c9ce29b34366c71b3996c8d9b03659b2d435a666cd2d510d96cc5ae49ad929b38b935b14d68d54d5a9ce2e46cd86b4ae94d543a3aa4e95696b62ba5358c50f16cc6e8d8e66c1b68db26d0e6d8399a738d836b346d95a86d8db2872e981b6636366c36a6c6cd83666cd8db06b66c1b2e4e5a1b2d698d6b435a81cd398e396c4d973345ae92356a6c6cb35a535aa1b33659a1ad86ab589ce2d935b14d9a3a558d5a9ce2d91b361ad2ba53550ea3aa40d9d2a66ad3a535b15d28d0
  decide +kernel

theorem part_llrlrlllllrrrrlrlllr : start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1ce70dc366e1cd8399cd8d9b072e6c1b8d8e70d839c7361b8e70738e70dc7381cd8dcc9b9c439c6cdcc8366cd86cd9b039c6c738d8730366c6d36a8736369b41cb46e7136cd88d9b0d749c738b7136716b20d9b9c46cd86d71396b48d96c9ce2dc40e5cc46d368dca6ad0d9b46d53728371c6ce0dad26e91b1b66c4dad23986b4d68e55a8d9ad1aad4e541ad4d80f16e31b98d8d991b39c3760d9b86cdc0ec736a1ce1b66c3b06e370d9b0d81cd9b439b0d8da9b1b536b62366cb507363729b06cc8d9b1b4daa1cd8da6d073391b9c4db362396b49b0da9b9c46d6c4e5ad20d9b1ad355a1b3635a6b40d973103716e26b46cb1b38d9c3a35a646d3651cb9363563666c9ad1b2c369b40
  decide +kernel

theorem part_llrlrlllllrrrrlrlll : start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.l.r.l.l.l (by decide +kernel) part_llrlrlllllrrrrlrllll part_llrlrlllllrrrrlrlllr

theorem part_llrlrlllllrrrrlrllr : start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x72e6396ce1b98d8d90d5b38d9b0739b6439b0d8d9b1b536b88d9ab507336a6c1b20dcb1e2b671b38d40d5b1cb4d361b4da1b6365b0da6d03c5b386e8d8d9c6b606d9363671b360da9b1b38d6c073598e6c731ad1ad88d9c6cd86ce31b36356b25b236ab435b0d6c41ece0ece1d9c0ec6ce3706ce3666cd83671b301b64d94d9b1726b628d6a8da6d646b4d4d9a6721ad7280
  decide +kernel

theorem part_llrlrlllllrrrrlrll : start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.l.r.l.l (by decide +kernel) part_llrlrlllllrrrrlrlll part_llrlrlllllrrrrlrllr

theorem part_llrlrlllllrrrrlrlrlll : start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1ce370e70d99b30db361b61b4d86b90e74731ce39c1ab646b5a38d9b34750e839c9d86b4b4d9686d3b0ea1b364e6b4355acb0e66d10e6725cb49ab662e91b2ce58e8d6a4d56cb14396e3346cd8e66c1ce39c39ce0e669ce360d9b361b5a1cd8db06ba60738d69b0e66b360db4761b4b5365c86d8ec3a81b34d9b18d99b8e1d1d2f188d9b1ad86cd89b2ce58e8d6a40
  decide +kernel

theorem part_llrlrlllllrrrrlrlrllr : start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.l.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x72dc64f16cd8e707b1c0d73c361b68d8d9cd86cdb06d8db01ae6b476835b5a3b00f17370dc1b9b0d8db1b686cd81ce39b60e73839c731ce39c0e6d46cd86cd9b07363a6cd81ad68e366cd1d601ce35b26d0e71b64da0d9b26d1b2d9b1369b621b64e8d966cd40399d396d360f3879c074e5b383717639c39c1b9b0d8e6c6b5a1b36c0396ce1ae70738d9b26d0e71b364da00
  decide +kernel

theorem part_llrlrlllllrrrrlrlrll : start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.l.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.l.r.l.r.l.l (by decide +kernel) part_llrlrlllllrrrrlrlrlll part_llrlrlllllrrrrlrlrllr

theorem part_llrlrlllllrrrrlrlrlr : start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1f23ec7603c9d38e6e1b847c78366e31b91ce39c39c73820f986e5ca3ce1d38f1b86e103ccd8738dc4e7239c738738dc11e719b8c35a7389b4dc473a3639d1cc21b70dc366c371c6e316b48d9b1b361b361ce3639c6c2e907670e671ce370e708ee33986cdc4e67239d873873a39c10f1c6cd87332d91cd8e6c366c39c71b8e172e480
  decide +kernel

theorem part_llrlrlllllrrrrlrlrl : start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.l.r.l.r.l (by decide +kernel) part_llrlrlllllrrrrlrlrll part_llrlrlllllrrrrlrlrlr

theorem part_llrlrlllllrrrrlrlrr : start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x7750f83751f1e0d9c738e39887718d8e66cd8d9b06b2d9074d6a3b8e1cd80e679396ce0f3879c0731d3b383996e3391b36366c0f3879872d99b0eb80db3361acd8d9b11b38d9b0e670d9b1ad86cd883a6b66c1e70f21b671b3a0d9c6ce366c1ccd9c00
  decide +kernel

theorem part_llrlrlllllrrrrlrlr : start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.l.r.l.r (by decide +kernel) part_llrlrlllllrrrrlrlrl part_llrlrlllllrrrrlrlrr

theorem part_llrlrlllllrrrrlrl : start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.l.r.l (by decide +kernel) part_llrlrlllllrrrrlrll part_llrlrlllllrrrrlrlr

theorem part_llrlrlllllrrrrlrrlll : start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1b3372668b97a549356c9748d5a9ccb91b346b4acd46cd5a8da36715ad29ad06b546b5526cad35339969b29ad1a8a366b52a36c9b91b1cdb88e61ad91b65728cd6acd947431b34dad2746c3a397a5491b363639c5b26ce29b34366c6c6ad4e716c8d9b03659b2d435a666cd2d44d9aa6d1ad2b351b363639c56b4a6b41ad51ad548752b3a55a5ad8ae94d6315d4a0d6a8
  decide +kernel

theorem part_llrlrlllllrrrrlrrllrl : start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x73339c70b4d5b253639c6738c746ca6cd366c2d1ad0
  decide +kernel

theorem part_llrlrlllllrrrrlrrllrrl : start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.l.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x738e70dc738371ce1b8dc0e6c6c6e64dce2366c1ce36366e646cd81ce36371b0d839c6cd8738d9b0738e70e71ce06cdccc36b626e90d9b1b9c4dad88366c6cd86b6366c0d9a738d86d360369b46e535686cda36a9b941b33986d693748d5a9ccb64366cd8ad69436ce26d691b356a1b36716b26cd8a0d6a686d368e5c9b4369b46ad39720e669ce360d96d3346b4d4d35a6b1ab060
  decide +kernel

theorem part_llrlrlllllrrrrlrrllrrr : start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.l.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x738d9b0e71cd839c738738e70366e646cd86d713748d9b073636c37389b5b11b3606cd39c6c367039c6d368738d9b41ce398e71ce06dc4dac8d8db26dc46e930d9b1ad351b36366b40d5b26ad90369b46cb93686d368d5a72e41ccd371c1b39c5a6b4a3a8da6738b64e71686b5a560c6d368d8da6d1b4c356c8d5b26aad5a910
  decide +kernel

theorem part_llrlrlllllrrrrlrrllrr : start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.l.r.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.l.r.r.l.l.r.r (by decide +kernel) part_llrlrlllllrrrrlrrllrrl part_llrlrlllllrrrrlrrllrrr

theorem part_llrlrlllllrrrrlrrllr : start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.l.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.l.r.r.l.l.r (by decide +kernel) part_llrlrlllllrrrrlrrllrl part_llrlrlllllrrrrlrrllrr

theorem part_llrlrlllllrrrrlrrll : start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.l.r.r.l.l (by decide +kernel) part_llrlrlllllrrrrlrrlll part_llrlrlllllrrrrlrrllr
