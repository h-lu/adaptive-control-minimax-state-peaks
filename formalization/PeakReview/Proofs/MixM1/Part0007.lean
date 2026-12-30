module

public import PeakReview.Proofs.MixM1.Part0006

/-! Mixed root 1, leaves 137426 through 157187 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M1

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lllllrrrlrlrlr : start.l.l.l.l.l.r.r.r.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1cb744b5aec743684d74e866cb4d9a25b4e35b1d86b1b35a760235ad92366ccd366c1ba1bc925d2e93b26a76988da3d19ce25b3639c4924bcc5d26ba5d8ec1bb182ed3611d2d3b4c5d886ec760dd30d9ec70bb11ba7442e9c6cd6366b04d6762d1ace9687a4e36731b0b66cd8d9b04d9b1b361e93d8ec0dc16b636c366c235b2766c16ccd93666cd8216cd8d9b0eb635b05e626cd8d8b66c476c6d0bb1366c5ad8823a5b49ada705ba36363a5d924d6c6d1d3a2ec76135d2084
  decide +kernel

theorem part_lllllrrrlrlrl : start.l.l.l.l.l.r.r.r.l.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.l (by decide +kernel) part_lllllrrrlrlrll part_lllllrrrlrlrlr

theorem part_lllllrrrlrlrrll : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x763b0d8ecc761ad8ec0d9b1b387334d9b02d9b1ad86b36366b04d9b1b361b4d639a6b416cd8d9b0d96c88e9763b06e986ccec672366cd05b6368d9ac6cd826cd8d9b0e66a6b4763394d582d9b1b361b2d910e719b31b346cd6cc3366d18e719cc1ce33993668da6b466cda26b3505ad3639b1789ad0d69b1ad35a09b4d8d9a6b4369b1ad8d60b59ad46cda84738d9b1b360cd9b3366c1369b19b4d88d6cd8d9b0675b1b609b3636cd833666c4366d1b4e9b219b8d9b509b38cce7191bc64dd8b43a6cd1d3666c0ce71b64db3604d6c6b8735b219b34f420b5ab5a17627362f11da6c2ec4d9b17621f0b935a3d5ac17b09f0b904d66b1ac6d36335636706b3636639c666d1b3816b64db30db26d9a082
  decide +kernel

theorem part_lllllrrrlrlrrlrl : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lllllrrrlrlrrlrrll : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1b4e39936761d8cf1c0ecb1d87589d8ec3ab1d6035a6a6b4d6c1d69a3ad3680d6c9d8e391b36364eccd035a6b46b49d8e391b338e84d9d1d33b1c1b8e6730763a3a74366c1ad35b0da6b43b3861ae9c6c35b360e9c731b360d99b61b361b36366c1d9a306b4db1a3669b34359b346b4d9a0e9c731b360da6c71b38e1e630d9c6b47387398db0729b336358e6d0c0cd9ce1d46b61b34e8d61acd89ce370cd8da6c6d3687946ad836666c73333604
  decide +kernel

theorem part_lllllrrrlrlrrlrrlr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6cd9b0d6a6d3661b368366b661b36a35b40d9b1ccc738d60d66c9cd9b0db0da46d8d9b1d30db31d9b0764ec06cd356cc369b479c036c69b631b66368dc706ccd3586b358d93a7468d670359a366d46e3707368d9b06ccd86d8d9a6cd83b27668753b30369ab668738e70369b4791cd8c1b4da3670d9c72359b0d9a6b361b35a874ec8dd41b3366c35b0dc6c1ccce35981366c6c6b398e61b34d8d985ccd68d9b1ad0d66c6cd8d9a08
  decide +kernel

theorem part_lllllrrrlrlrrlrrl : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.r.l (by decide +kernel) part_lllllrrrlrlrrlrrll part_lllllrrrlrlrrlrrlr

theorem part_lllllrrrlrlrrlrrrl : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b366c6c3b3635b0369b1ac6ccd60ec9d986b64ec0ee2733b11de387740d9d4e0753ad43ad987ab501b668ec9c0d9a3b63687661b3635b0763a3b1d81e98d9ce0f31ad83ad1eb075a30e9b361d27698f43b3181366c6b61ad1b68d686b62d1ab4d6c35873c3c78366c39e1ac16cd8cd635b19b0e71cc6b4768f83b16356a08
  decide +kernel

theorem part_lllllrrrlrlrrlrrrr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6cd8d6c366c6cd836c6d1b36366c0d66cd1ce1ad98dc0da6c6cd8d9b06cd9b1b3606cd8d6c366c6cd835b1b47340ec6cd9b0da6d9076371ba07369c636c1d9b0d9b1b361b668ecd80ecd8733b276680ec6cd39b41d8fa00d9b1b343666cd8d9b06b6b606b58d8da6c1ad9b1ad83b6368369b1b1b3607366e0e6cd8371b0ec6ce9d076366c1e3e0e606cd0e71b1acd9a368d9b439c1b4e3637331b87381b347336399b0e71ad1b3635a08
  decide +kernel

theorem part_lllllrrrlrlrrlrrr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.r.r (by decide +kernel) part_lllllrrrlrlrrlrrrl part_lllllrrrlrlrrlrrrr

theorem part_lllllrrrlrlrrlrr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.r (by decide +kernel) part_lllllrrrlrlrrlrrl part_lllllrrrlrlrrlrrr

theorem part_lllllrrrlrlrrlr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r (by decide +kernel) part_lllllrrrlrlrrlrl part_lllllrrrlrlrrlrr

theorem part_lllllrrrlrlrrl : start.l.l.l.l.l.r.r.r.l.r.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.l (by decide +kernel) part_lllllrrrlrlrrll part_lllllrrrlrlrrlr

theorem part_lllllrrrlrlrrrll : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lllllrrrlrlrrrlrl : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6d8db0d6b1b39682e9d874ec1359d8d9c3c61ce4d3b4db06cd8766d821b362e7136717388ec761ad8d9b05ce8e6d826cd399b0d66cd8366366cd86d9b0416cf168d9dc2ec4359ab1b362d36b46c5ce208d6c72da6d1b1b3606cec5c8d9e9d8393b105b636c35ac6b9682762d3b636c1b361e9d08e969db1e90d93cc436c6d86cd8d9cc1c9d8ec35b1b3609cce70e6730e71b31e6c3e0de1c0d9b0d9b1b361b363c673046d8dd8ec0d9f83874cfa1c0d9a3b1d1b36366c136731b398766d0f60ed6361e6c0eb61ec1d999b0f601a9b36366c3d867c387a33d86082d9d8b46cd686e8e9b60b9b1366c6cd86e16d36362399ad8d9b05e9b426cd8d6c39c2e66c410
  decide +kernel

theorem part_lllllrrrlrlrrrlrr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1ba6f182ee137626d1b3636c398d9b5b0761b05b33b1c6c7633608eec7437485e626ccd6da1d86c769b0ec366c6b602d9d2d8d6c10
  decide +kernel

theorem part_lllllrrrlrlrrrlr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.l.r (by decide +kernel) part_lllllrrrlrlrrrlrl part_lllllrrrlrlrrrlrr

theorem part_lllllrrrlrlrrrl : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.l (by decide +kernel) part_lllllrrrlrlrrrll part_lllllrrrlrlrrrlr

theorem part_lllllrrrlrlrrrrl : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lllllrrrlrlrrrrrll : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1b4db0d9b1a9b3635a0d9b36350de4d1399b3635a366c6c1b4e366c6b46cd8d681bd8e1e741ca379c3640d53c9ec61b2eb0d70d75135d1ae1af2a35c06bd1e13d8ec3d87c0ec72e603a9d473875a4ea2738e70ecd29e51ce01d36668ec9b3341b66c368e9e84e9c63d87878f06e362753a8d8e4274b66c6e35c1b36360f63b0f18ec74763b01ec746c6b6074e3a74366c0e96cd8d98d9b07a746c6e83d2d8db039c726cd80d78e1b35a6d81d63d8f03a7b01b63730de8753e6601cdc3637187e1c3d0fa3da07ce0367586d873b4c36c0f3871f61c3e606e8db0e71db1c74e06e6c7803b1d878e1ccd81b3b1d83760ea7b3074f035a668fa1c7d0fb01cf074ecd8d8e60dab4d83c7507334068
  decide +kernel

theorem part_lllllrrrlrlrrrrrlrl : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x79d8367386b3a706e63703bb074d730dd039cdb0738e70e9c6ce0e71b1ce0736d8399b1ce39c1b3639c73803b89ae3a7439d0f11dd8f06e9d80d738733a7074dd01b39c4ecb91d61e93a1d4e236738e6369d87381d68ec3d8b1e5a0eb1d87699ce13b200da6c6a74e31b5b0d5b0dc61acd8d36731a35b361b61b398f01b39c37839939c63b1d1e386c9ce3a9c39039a68f1ba387391cdb4366c7339c1ad366c0db86e3607b1e60e9ae61ba0ee86e3835b363c78730738e70e6738399ce1e713a3a701db1ccd83a9d1ce806db0db360e4db1b584db346d61ba386d8d8e435cc6bc7073363a678e06e8e1b636c366c6ce60e46cd8f1c738366c738d9a0d731cce7074dc0d9b1ce3986cd8e66b06e3601b30
  decide +kernel

theorem part_lllllrrrlrlrrrrrlrr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6d8e39b31b0da761b3635366c6b40d9d34eec11bc9a0d935b1ccda61b3ba1788d9e9d834ee1068
  decide +kernel

theorem part_lllllrrrlrlrrrrrlr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.r.l.r (by decide +kernel) part_lllllrrrlrlrrrrrlrl part_lllllrrrlrlrrrrrlrr

theorem part_lllllrrrlrlrrrrrl : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.r.l (by decide +kernel) part_lllllrrrlrlrrrrrll part_lllllrrrlrlrrrrrlr

theorem part_lllllrrrlrlrrrrrrl : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1d2eb63687660db0d9c9ce706cd8d8d4d9b1ad86b41d3666c8353749b1d8e369b46c6cd83cc67336c3b013ad8da1da61b366c6c3b3635b01d3a3b276606cd8d8d9366cd86cd0d9b1ba326d8dd8e867630366c6c9b363506a74bb4d87660dd8c366c6b61ac6d8da361d8d9b0e91ad8da36c3666c366b46cd6808
  decide +kernel

theorem part_lllllrrrlrlrrrrrrr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1bce8760ddcc6e90f303c66d8d6c36cd83a6d86c1cd8f0d6c6cd86cd8d86d8d6c35b1b3600d9c3c9d1b66c6d835d368db60d9b013ad8d763b01db1b41b4d8d9b1b360d9b36366c07763a1ba43b30d9b36366c1d9b1ad806cd8d9cc3746da0d9b1b361cd83cda1ccd8d9cc39c731d9b0ed839c0770d9b1b361b36399cc0366c6cd86cdd1b0f1b06cd8d9b0dd1b3607339c36730dd8ec1d666c3d83b361d9b01ba760f4e87540d9b1b361b98e66c3d26b401acd8d9a1e63a35b3635b076c6d03a5da6d0ecc0d6c6b61b1b636c361d8d69ad1b839b3606cd8d9b0e635b1b46c3a6cd8d86e80d9a0
  decide +kernel

theorem part_lllllrrrlrlrrrrrr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.r.r (by decide +kernel) part_lllllrrrlrlrrrrrrl part_lllllrrrlrlrrrrrrr

theorem part_lllllrrrlrlrrrrr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.r (by decide +kernel) part_lllllrrrlrlrrrrrl part_lllllrrrlrlrrrrrr

theorem part_lllllrrrlrlrrrr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r (by decide +kernel) part_lllllrrrlrlrrrrl part_lllllrrrlrlrrrrr

theorem part_lllllrrrlrlrrr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.r.r (by decide +kernel) part_lllllrrrlrlrrrl part_lllllrrrlrlrrrr

theorem part_lllllrrrlrlrr : start.l.l.l.l.l.r.r.r.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r.r (by decide +kernel) part_lllllrrrlrlrrl part_lllllrrrlrlrrr

theorem part_lllllrrrlrlr : start.l.l.l.l.l.r.r.r.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l.r (by decide +kernel) part_lllllrrrlrlrl part_lllllrrrlrlrr

theorem part_lllllrrrlrl : start.l.l.l.l.l.r.r.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.l (by decide +kernel) part_lllllrrrlrll part_lllllrrrlrlr

theorem part_lllllrrrlrrlll : start.l.l.l.l.l.r.r.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x764dd0b9c76c3b0763b0738e366c6ce1b3568366b1b30d96b26cc367386cb64d9b4e07368d6c1b34d66c359b356c0e6c703a66b67168ecc874ec3ccb64d9b1a6b01b3536c4e69b606ce358ecb4d4365cd806cda368d9a6b46b4d686cd8d8e66681d8d3668b66c761ac6b8d84d9b16b35886cbb19d69b186ccb5a685356b2dc6488
  decide +kernel

theorem part_lllllrrrlrrllr : start.l.l.l.l.l.r.r.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1be3c3c1d8799e383ba81f19e3c0ed681b98db33b3839741cd6c767381d3a3b39807366c7c63e3c0738ed34073b31c750e9db0ceb620db31e673a0ece0f34e01ce38f862d99d3843c799b3606dda1bb603cf80dad8f2e43b4759cb406e6eb600e7a5d886b5a1db18f33a70e366b1d036b4b580e71b1f431ce361acdc370dd9a8636e87d81f4306cd8f2c35b343b19cc76699a1b6c5d89ae62e900366c7a386e71d99a06c9bb1d8cecd80db1dd406ccf633b1c366e0d9a6c1d690f1c795a9b8b360ed56a8078b73868d9b1e63cf01aeaa1bad0e1af2326b99cd873874cd8d9c1ce330ecb4c807392dc74ec1cda17336635a359b31d3ac0d5ac21e4ad9b1a73b5a0dc148
  decide +kernel

theorem part_lllllrrrlrrll : start.l.l.l.l.l.r.r.r.l.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l.l (by decide +kernel) part_lllllrrrlrrlll part_lllllrrrlrrllr

theorem part_lllllrrrlrrlr : start.l.l.l.l.l.r.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1e4b75a2d7112f2969bb363c781da1d9a730ed9b01b3a39ce0d71d3d403e8ce9cc60f63b60ec78371bc1b8dc07d471ce1b8e39c01bb475b07035ce31b33663a70da4d6746a16e6730d69b361e3ac39e0ec7606e673839c6c9b3606b4e70ee361d836cd1b370d9c3e1b01b33b0d9b1b1b34366761b3636366a03d356c8f31ad6a0e9d06b4db1cd8733c61b3600
  decide +kernel

theorem part_lllllrrrlrrl : start.l.l.l.l.l.r.r.r.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.l (by decide +kernel) part_lllllrrrlrrll part_lllllrrrlrrlr

theorem part_lllllrrrlrrrll : start.l.l.l.l.l.r.r.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1bc2d9ccd8d8ec711b366c6cd8763c398e71cd01b36669b239c6ccd98d99b01b34d99b23669b33506ecd366c1d9a1b35a361d66a3b308e673358e64237b0f606ce9ec07366c6cd1e3c36399b039b34d8e66c6cd80e71ab4d99ac1ce35a6b6036731b3366c6c1b36366cd8d81b4d6c35b1b360da6d1acd9b00e6c76c3b839a366d1cda1b360eb36668766ad81e63c61b36c3669b35836c701cd8ec786b4738d8d68766b0ed83968dc6b586ce706cd80738da66ad4734d366839c6b358d99a6ccd901b36399366c79c38f1c0dc7386cd86c6d35b0da26b98d8e70db1b46b639c1b351b38d680d69a9ad8d9b06b4d8d69359ac6b4d6800
  decide +kernel

theorem part_lllllrrrlrrrlrl : start.l.l.l.l.l.r.r.r.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1e3d9b039ec0db1c6e36371b836d38e701b4e39c731e67300e66cf4636730d9b1b99c8d87336c6c035dd1b079c63d33a07b360dd9b01ced839da0dc6ce1b37039b39c36730d9cc6b580db38f1e06e79c0799cc3ce363b877006b63b30d9b1b1f18369d98738d8f8cc06ec71b1d3c273363b4e1f306d80d9b8733639b1366c6cd8db0039e1ce1b370e6c1b5b1b61ad8db01db0eb9c0f61db036746b63b306e369d980ecd8e761b68366c6e8d81ce366c736639b06ccda9b40072e6e0f69871bac27337a46c1ce39c35a6d86d36836c366b46cd9366c84dcc6d38e9c1cd721b8dc35cc6d8366cd1b3586cd98d9b380d66b46ad366800
  decide +kernel

theorem part_lllllrrrlrrrlrr : start.l.l.l.l.l.r.r.r.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1e393e61bb36039c6cd8761b3689ccd9c3ac371b873639b06da6d1b368039ccf13671b620ecf079c1d27339d8371a6e369c0ecd91b5a8373869b3b0da444
  decide +kernel

theorem part_lllllrrrlrrrlr : start.l.l.l.l.l.r.r.r.l.r.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.l.r (by decide +kernel) part_lllllrrrlrrrlrl part_lllllrrrlrrrlrr

theorem part_lllllrrrlrrrl : start.l.l.l.l.l.r.r.r.l.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r.l (by decide +kernel) part_lllllrrrlrrrll part_lllllrrrlrrrlr

theorem part_lllllrrrlrrrr : start.l.l.l.l.l.r.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6e71c3738ec703674ec1ba0d738e371c1b9c74e8738e701ad8da6d1b4738e037639c1bb1d81bb1d8376c3b40dd8e3b877006cec6d686d8db07636c366d80d798e8eb6361db1c0e71b4d81b3a746da70dcc1ce366c00
  decide +kernel

theorem part_lllllrrrlrrr : start.l.l.l.l.l.r.r.r.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r.r (by decide +kernel) part_lllllrrrlrrrl part_lllllrrrlrrrr

theorem part_lllllrrrlrr : start.l.l.l.l.l.r.r.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r.r (by decide +kernel) part_lllllrrrlrrl part_lllllrrrlrrr

theorem part_lllllrrrlr : start.l.l.l.l.l.r.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.r (by decide +kernel) part_lllllrrrlrl part_lllllrrrlrr

theorem part_lllllrrrl : start.l.l.l.l.l.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l (by decide +kernel) part_lllllrrrll part_lllllrrrlr

theorem part_lllllrrrr : start.l.l.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6cd8d9b0d5b62e472d35d385dc21e9d1cc5b3623d38d3746e085d68d6b43ab1d9c5a823669b361ae968e8f4b924bad1d61d7385e23ad04356cc7563a8e4bb1d874e846aead1c724366c6cd8763b0ec760bb1d874ec1b06cd8d9b0ec761d8ec1763a3b1d83606cd8d9b0e9d87385ce3623669b361d8ec3a760bb1d873a180
  decide +kernel

theorem part_lllllrrr : start.l.l.l.l.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r (by decide +kernel) part_lllllrrrl part_lllllrrrr

theorem part_lllllrr : start.l.l.l.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r (by decide +kernel) part_lllllrrl part_lllllrrr

theorem part_lllllr : start.l.l.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r (by decide +kernel) part_lllllrl part_lllllrr

theorem part_lllll : start.l.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l (by decide +kernel) part_llllll part_lllllr

theorem part_llllrll : start.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6ad9a358d63664d9b1b361ce34e71ce0c6b366c3b1c731c1b34d9a396359d03789e85b2ad54d8d9366c6cc6b5368d9b05b36364d5a9ac6d36826cd8d8d98b669a91ce32d9a64d5a0359ca9c71ad9996a9a6c0
  decide +kernel

theorem part_llllrlrlll : start.l.l.l.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1b36a8d3698b56b49ae919ad4c4d3956aa4da66d4c6cd985ad2d665a635ab09b2d1b4cd935a99ad4d82d599a6acd61355aa0
  decide +kernel

theorem part_llllrlrllrl : start.l.l.l.l.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x75a6b6d1d86ce07572c1e8e0f1d3616cb666cd8e4da683ad1ce2e67313599ab4839671b3359b06ce2d9635683b271d9360374a5cb91e2d98f989d943571aae857594c2d696c69b20
  decide +kernel

theorem part_llllrlrllrrlll : start.l.l.l.l.r.l.r.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1cb4b4b698e9d1696b4d68cd4d0
  decide +kernel

theorem part_llllrlrllrrllrl : start.l.l.l.l.r.l.r.l.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1e2d3c5cc7628d5b1cad5d28e56d4734d8b5b3620e72b5ca0b69b1ce1cb1ab94d5a35a99ad92366b53420e78af169d8a0e71e1ad358396b1d3874b1e2758bac4d4d69a3566b1aad4d56a34d439c6b4cd981acb64d9a66b4b6680dc747616d5631ae8d8d3571b2ec86cc2d6ab96921d2b51aba8dc6e0e6ba0b55d334d9a2356961cb46e565b2a30
  decide +kernel

theorem part_llllrlrllrrllrrl : start.l.l.l.l.r.l.r.l.l.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b4ce2ec4d996d68d1788d4da6716d631a8d4dad51356c969d299b4cd371ae86c2dd544d96cc96358746c8
  decide +kernel

theorem part_llllrlrllrrllrrrll : start.l.l.l.l.r.l.r.l.l.r.r.l.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1ace3b1356cc5e88d8d9c733986ce875a346a8d9a6ad46cd46b4d58d9a86b26cd89d8ad4b669b629aa3555ad354d50d3a51d4e2b1d2e93535a68da669ace51ad39986b4d5a8d9aa1ac9ab53630d59ac69a754ea8a0d5ac9ad590
  decide +kernel

theorem part_llllrlrllrrllrrrlrl : start.l.l.l.l.r.l.r.l.l.r.r.l.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1b4d4d8da69cd0
  decide +kernel

theorem part_llllrlrllrrllrrrlrrl : start.l.l.l.l.r.l.r.l.l.r.r.l.l.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x78af17626a36d86d8ec716d38bb1c41b3572b506b1aba6369ae43a6b98371a73836c6d872b356369c5e389acb641b3959ab0436c6b2d6d641cd85d338d69cb1d60d91b98f0b65b63b08e6673345ad996b634435a97a91b0e56e51b9c362d96cd98db086b4b6b2356c97a9036365ccd1d1b2d7135a35ab6493535729ad1ad2d6a744d686e4b420
  decide +kernel

theorem part_llllrlrllrrllrrrlrrr : start.l.l.l.l.r.l.r.l.l.r.r.l.l.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1b6369ccb65cc839b60d8da6d35c873686b4d69b8d2d9a4366b41cce23572b1ce2da785cc873636c2d5c96d8db08d96cd16d96cd106d8d5ccb50f1c5ce2f191ce636c2d5b25cd8db081ce3986bb18d7a236369b2eb186d30d5b30f19678cb1b4db0b64d745b21ab64b66d13a968dd246cd8f1c59e38b0da7178c9acb646ad92d6d13a96810e716e49b339a2db2d9a21cbc4d86d36716b6710d5d26b4bd205b2e9a36969b5a29aa6b6c4d68e56a0e91d4bd48d8d8e666e345ad996d344752f521b30d63a96ab6ad496920
  decide +kernel

theorem part_llllrlrllrrllrrrlrr : start.l.l.l.l.r.l.r.l.l.r.r.l.l.r.r.r.l.r.r.ok :=
  Work.join start.l.l.l.l.r.l.r.l.l.r.r.l.l.r.r.r.l.r.r (by decide +kernel) part_llllrlrllrrllrrrlrrl part_llllrlrllrrllrrrlrrr

theorem part_llllrlrllrrllrrrlr : start.l.l.l.l.r.l.r.l.l.r.r.l.l.r.r.r.l.r.ok :=
  Work.join start.l.l.l.l.r.l.r.l.l.r.r.l.l.r.r.r.l.r (by decide +kernel) part_llllrlrllrrllrrrlrl part_llllrlrllrrllrrrlrr

theorem part_llllrlrllrrllrrrl : start.l.l.l.l.r.l.r.l.l.r.r.l.l.r.r.r.l.ok :=
  Work.join start.l.l.l.l.r.l.r.l.l.r.r.l.l.r.r.r.l (by decide +kernel) part_llllrlrllrrllrrrll part_llllrlrllrrllrrrlr

theorem part_llllrlrllrrllrrrr : start.l.l.l.l.r.l.r.l.l.r.r.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b63a6ae4785b399c6b4d4e86a0f1b60e6d1ce1ce0e69a5b36366c69a3b341ab656a0
  decide +kernel

theorem part_llllrlrllrrllrrr : start.l.l.l.l.r.l.r.l.l.r.r.l.l.r.r.r.ok :=
  Work.join start.l.l.l.l.r.l.r.l.l.r.r.l.l.r.r.r (by decide +kernel) part_llllrlrllrrllrrrl part_llllrlrllrrllrrrr

theorem part_llllrlrllrrllrr : start.l.l.l.l.r.l.r.l.l.r.r.l.l.r.r.ok :=
  Work.join start.l.l.l.l.r.l.r.l.l.r.r.l.l.r.r (by decide +kernel) part_llllrlrllrrllrrl part_llllrlrllrrllrrr

theorem part_llllrlrllrrllr : start.l.l.l.l.r.l.r.l.l.r.r.l.l.r.ok :=
  Work.join start.l.l.l.l.r.l.r.l.l.r.r.l.l.r (by decide +kernel) part_llllrlrllrrllrl part_llllrlrllrrllrr

theorem part_llllrlrllrrll : start.l.l.l.l.r.l.r.l.l.r.r.l.l.ok :=
  Work.join start.l.l.l.l.r.l.r.l.l.r.r.l.l (by decide +kernel) part_llllrlrllrrlll part_llllrlrllrrllr

theorem part_llllrlrllrrlr : start.l.l.l.l.r.l.r.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1b94ae65b3636c26cb62ea4738b656cb6c21356b16ae59236cc9c5aba4d35623969cb90
  decide +kernel

theorem part_llllrlrllrrl : start.l.l.l.l.r.l.r.l.l.r.r.l.ok :=
  Work.join start.l.l.l.l.r.l.r.l.l.r.r.l (by decide +kernel) part_llllrlrllrrll part_llllrlrllrrlr

theorem part_llllrlrllrrrllll : start.l.l.l.l.r.l.r.l.l.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1b3369b1c9cd8e43c785ce3989ada3636635a69a9ad036ce3666cd81b335a6cd8399ad35a06dacd8356b26ad641bb30eb1d60dad1ab507335358e71ad31b30758d8d9c6cd86ad94eb036c6b4e3643b31b1ad360da9b1b2ad693655c86cd8d9a1b536366c0d99acd1ab55a0359c6cd8732d9634738e393968d5ac369b469b6346b4d4d4d69a1d20
  decide +kernel

theorem part_llllrlrllrrrlllr : start.l.l.l.l.r.l.r.l.l.r.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x6e71c6b35a0d6cd6875ac0e751b3560dd61d3a1cd8399b31a9cf23668d90e9cb5a1ce38d68d6986d9365a1d63636c1b3635566ab0d9a6b4366c6cd81ab69a635ad320dce370e7835b06e6731ad06cd8d9b0d9b1ad8359ac746b3588764dad235a5ad26b4b5a41b999b360dccd8d9b03671b361ccd9b06cd8d6c366c740ea6d6986b4b5935a5ad206acd9a6a1ce38e70e8e6ad44e67317a88e5a6a3999b2e46b538733635b0d69b34cd9861ab4d6c5a0d9b19b31749aad929aad9a68ae946ad46cb2d64d965c8d9b1c6cd1749acb6628d9a6b40ea60dc59cb1ad1b2da635a96c8c7335a34e71b1c8e8d6b275510
  decide +kernel

theorem part_llllrlrllrrrlll : start.l.l.l.l.r.l.r.l.l.r.r.r.l.l.l.ok :=
  Work.join start.l.l.l.l.r.l.r.l.l.r.r.r.l.l.l (by decide +kernel) part_llllrlrllrrrllll part_llllrlrllrrrlllr

theorem part_llllrlrllrrrllrl : start.l.l.l.l.r.l.r.l.l.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1de8d870de3c9b5a0ce71b536a1839d3a617a36369ad836c1e9b0bb36135a6b636356c3c6d8366c6e361ce35a00
  decide +kernel
