module

public import PeakReview.Proofs.MixM2.Part0029

/-! Mixed root 2, leaves 528807 through 546165 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M2

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrlllllrrlrrrrrllrl : start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.r.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1bd83e0e6c79c1ce3ce035b636c365ada760c6cb66b460db1b61be386365ada760c07638d9b46cd86cd8e700d9e31cf1e0738dcc3c71b9c0763b0dd8c6ec61cb998db06d8dd8c365b35a31cb9980e6cc6d9b06d368d9a369b46cd8036c71b8f0dc6e07638dc786e3701cd8db26c3b1d360e71ce1ce39c0d9a6c9b2d91ad6a4d86e3639c4d9c6c8d86cb66356c8d96cb99a26ea43c7a1a738f426e363711b06cd2d535b174836731ccd998733639c73072d93636365c9ca4d96c9ad91b31b3364d972343595ad280
  decide +kernel

theorem part_llrlrlllllrrlrrrrrllrr : start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.r.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6ce639e3c0e71b986ce37380ec761bb18ddc30d96ccc6b960db1bb186cb66b46365b3301b670db360da6d1b346cd8e700db1ad8738d6c39c6cd81b636c378c6d86d3686ec6378c36b1b40d9b1b3986d34d8da6d1b00db1b1b398dd81d8e366b1ba06d35b0d9b1b3b035b1cd86cd8d981cce66399b330e71b1ce3983b19b29b33946ce53651dc33658d99b28d966ca6cce506b2b5a50d6c6cd86cd366c1ccd36358d99ca72d1cad0ea80
  decide +kernel

theorem part_llrlrlllllrrlrrrrrllr : start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.r.r.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.r.r.r.r.l.l.r (by decide +kernel) part_llrlrlllllrrlrrrrrllrl part_llrlrlllllrrlrrrrrllrr

theorem part_llrlrlllllrrlrrrrrll : start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.r.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.r.r.r.r.l.l (by decide +kernel) part_llrlrlllllrrlrrrrrlll part_llrlrlllllrrlrrrrrllr

theorem part_llrlrlllllrrlrrrrrlr : start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x79c3b836cd9d874ec06d9ae367403ce1bcf0dc1b39c73c00e738dc783c71cdc0738d9c3c71b360d9ccd86ba61ccd8e71b01cd9ce1ccf1c0d9ce1cce706cd8d9b30d96cd01b63635ce3639c6c0e71b361ccd8e66c365acc0da6b61b3635369b41b4db0d66cd0d9a6cd1b501f1b9878f03ce1e361e3d0762dc71ce1b3c39c039ce36783c71b360738d9c3c71b383673361b3a61ccd8e71b00e5f1c7387b0ec074f1c731e38e706d34d366c6b01b63635ce3639c6c0e71b361ccd8e66c365acc00
  decide +kernel

theorem part_llrlrlllllrrlrrrrrl : start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.r.r.r.r.l (by decide +kernel) part_llrlrlllllrrlrrrrrll part_llrlrlllllrrlrrrrrlr

theorem part_llrlrlllllrrlrrrrrrll : start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1e716e26c39b362d6c48dce1d86cd3668738ce7135874e8d8d696cd243699b1b2738e39c633a4e669ce3850f2d361d9b16c91d39c67389ac3a6cd8cd9b13079c71cc6b1ad26cd8d8e71c3a35a40
  decide +kernel

theorem part_llrlrlllllrrlrrrrrrlrl : start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.r.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1bce8f0766e1cc0f3d839e07a6d86f318df1c30763a6f3103b3639c366c73803e71c3f14dce70dc21db4d89ad5b241f8a3e536cd881b360e75878738e70e7381b2cdce36371b09b2d9733443c66f071e3c39e09b4d0ed9cc6ec13738d8dc6c21e32f1935ab649b40d969b00
  decide +kernel

theorem part_llrlrlllllrrlrrrrrrlrr : start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.r.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1e787c0f368de626f8e183a74de620766c738738d80de1f07363ce0ec79c06b6c6d86cb6d3b06365b35a306d36c37c70c6cb5b4ec180ec71b3639c366c7380397631aec61ceb0f0e71ce1ce703c99e71b1b8d847670cdb2e6688769b0ce568eb466d8e2873ce63708f319e71b1b8d843c99d5b24766c3395a06acd839b1b64d873a9b0738e70e71ce0766d0cd96ad923b866cb0d9d466cda29b2cd943b63866d97334479b0cd96ad486b65b2336c714d9d19b68a0d6969d2d00
  decide +kernel

theorem part_llrlrlllllrrlrrrrrrlr : start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.r.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.r.r.r.r.r.l.r (by decide +kernel) part_llrlrlllllrrlrrrrrrlrl part_llrlrlllllrrlrrrrrrlrr

theorem part_llrlrlllllrrlrrrrrrl : start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.r.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.r.r.r.r.r.l (by decide +kernel) part_llrlrlllllrrlrrrrrrll part_llrlrlllllrrlrrrrrrlr

theorem part_llrlrlllllrrlrrrrrrr : start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1d3e78780cde2f38d8e607d86e1e3c0f3878d878f0762d9c731ce3601f8e30f8ec39c366c6c736360397c71ce1e3b01cf1c731ce39c1b4d34d9b1b0074de179c63bb0e3c700f5b3b0e701f8f0c3e3b0e70d9b1ad1b3639800
  decide +kernel

theorem part_llrlrlllllrrlrrrrrr : start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.r.r.r.r.r (by decide +kernel) part_llrlrlllllrrlrrrrrrl part_llrlrlllllrrlrrrrrrr

theorem part_llrlrlllllrrlrrrrr : start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.r.r.r.r (by decide +kernel) part_llrlrlllllrrlrrrrrl part_llrlrlllllrrlrrrrrr

theorem part_llrlrlllllrrlrrrr : start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.r.r.r (by decide +kernel) part_llrlrlllllrrlrrrrl part_llrlrlllllrrlrrrrr

theorem part_llrlrlllllrrlrrr : start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.r.r (by decide +kernel) part_llrlrlllllrrlrrrl part_llrlrlllllrrlrrrr

theorem part_llrlrlllllrrlrr : start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.r (by decide +kernel) part_llrlrlllllrrlrrl part_llrlrlllllrrlrrr

theorem part_llrlrlllllrrlr : start.l.l.r.l.r.l.l.l.l.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.l.r (by decide +kernel) part_llrlrlllllrrlrl part_llrlrlllllrrlrr

theorem part_llrlrlllllrrl : start.l.l.r.l.r.l.l.l.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.l (by decide +kernel) part_llrlrlllllrrll part_llrlrlllllrrlr

theorem part_llrlrlllllrrrlll : start.l.l.r.l.r.l.l.l.l.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x72acdd459ca74ad0
  decide +kernel

theorem part_llrlrlllllrrrllrl : start.l.l.r.l.r.l.l.l.l.l.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6e6731cce70366c6d86c763b0ec760ec761d8ec0dc6e06d362ec674c763a3b186c1ccd8d9cc3c36c761dc8e8763b0ec7606d36c0ea5ad3a66886cd8d8ecd8d9b07671b36078f03997671b343ce3670360d9b1b61ce1b66c6cd836cd8d9b036c6d81b4d8bb2d47669b21b01cb4e6722d5ad14d35ac5a939731cb986c74d2c6cb1cb4e6722d5ad14d03c6ea4b536ea269b9230f2d399a1acd9a2ec71cc763a3986d437523a5ace6689a399b1b361ad8766c6cd0db36366c0e69cd81d4b75446b36633ac7669a1b50dc8355b52d4b506ea90
  decide +kernel

theorem part_llrlrlllllrrrllrr : start.l.l.r.l.r.l.l.l.l.l.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x7572e43669ccd85b8d8e68dd91b1b8d8361ba91ad62d69ccd134738e636730e371b86ec8d86e370dc6e06cdc0d5a96ad3666a236673345b8d8e63791b1b8d0d86ea41ab4d5ad1696a0dab548f51b5a933535a5ad399a269ba923a18
  decide +kernel

theorem part_llrlrlllllrrrllr : start.l.l.r.l.r.l.l.l.l.l.r.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.r.l.l.r (by decide +kernel) part_llrlrlllllrrrllrl part_llrlrlllllrrrllrr

theorem part_llrlrlllllrrrll : start.l.l.r.l.r.l.l.l.l.l.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.r.l.l (by decide +kernel) part_llrlrlllllrrrlll part_llrlrlllllrrrllr

theorem part_llrlrlllllrrrlrllll : start.l.l.r.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1dc39d1368e9b61c9b529ad43c6b4d9b06b98e66d38391d8dd11cb698e71b4da0d6b1359a6b4d6163a761c9b4a0d5ab354355a9b52ad5395684
  decide +kernel

theorem part_llrlrlllllrrrlrlllr : start.l.l.r.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x74ec3666d31b36369b40d9b4da1ce39c9b41ab59a88f1ad366c1ae6366d38390e71ce4da1ba3639d89ce41acd359a72b0c6cd36568f19b1ad350e3a47336639c6d360d6b1359a6b4d6160f387c706e3639a6ca6d0f1e46e1d8d6366c88738e7627390e71cec4e7620d9a72b46d3963659ca11d3cc3666d31b36369b40e71b4da1ce39c9b41ab59a8874e3790e731cec4371d8e1ce39d30359ac6cb3946cd36686ad983b1c78c6ce4d686d9b0da371b1ae41aad5a6a1ccb648d9c7393686f23639d89ce41acd4d669cad0c6cd3568f1c9b1ad350e3a903956a6b26ad668ad3958e56a435a6a9b34d69169b54a6d52ad51b668dccd82e4d94da9b35a15a8d69a9acd917549a9b562b070
  decide +kernel

theorem part_llrlrlllllrrrlrlll : start.l.l.r.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.r.l.r.l.l.l (by decide +kernel) part_llrlrlllllrrrlrllll part_llrlrlllllrrrlrlllr

theorem part_llrlrlllllrrrlrllr : start.l.l.r.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x7cec1eb1da681bba03f3879c0eda6d0d9e33620f4f3076b1ada6803745c9b1ad6a2ce51d8f30b7544dc5c8d99ac9b4d8d691729ab66a2c0de3361bad9aa19b8c1b560ee38776d06e06b353669cad075a39cb39430
  decide +kernel

theorem part_llrlrlllllrrrlrll : start.l.l.r.l.r.l.l.l.l.l.r.r.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.r.l.r.l.l (by decide +kernel) part_llrlrlllllrrrlrlll part_llrlrlllllrrrlrllr

theorem part_llrlrlllllrrrlrlr : start.l.l.r.l.r.l.l.l.l.l.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1de1c3bba0dc0d66a6cd395a0eb4766863cc79c1b51ba88ee874ec27391d35b0e35ac4e5c878d6c6cd836cc6cda70723ba1d36c2399b31ce366c1ad626b34d69ac2c74d6c3636a506b55a1aad36a95a9aad09b33668da6c72d4d838d90
  decide +kernel

theorem part_llrlrlllllrrrlrl : start.l.l.r.l.r.l.l.l.l.l.r.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.r.l.r.l (by decide +kernel) part_llrlrlllllrrrlrll part_llrlrlllllrrrlrlr

theorem part_llrlrlllllrrrlrrll : start.l.l.r.l.r.l.l.l.l.l.r.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1dce1ce39c0f8dcd99b360373d03ce8768d6c733939c681e373666b401ad3d0eb61bc38e71b83666cc0de36731ad40e6766c1e673836c6d86d8db06cd8e66c06ceb60eb61e38db1e0d69b3600e6cb991cce9c26cb64da4d6c51e8e935a961b398e717388ec74738750d97331acda689cce70d8c3a6ae647339c26cb663a4d6c500
  decide +kernel

theorem part_llrlrlllllrrrlrrlr : start.l.l.r.l.r.l.l.l.l.l.r.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x7e9d83ae61ae639b1ce1e39a39b00ee1e39b8dc39a6d00f987c71e3c0e71b8d3c7343673807a760eb986b98f1b1cd86d8d39800f38e70e71ce07ce39c0d9b386dc36e0e6e1b7035b19ad8c0f99ce0738cd9b0db86dc1b70db81b3366700fc71ec06e39c39d873b0766c1cccd607ce39c0d9b361b6c3760e761b6c0d9b1b1ad8d80366cd8b99b11b362d9b13671cc6e36366c11ce39c39c73835a5ad2366c733616ad5a21b36716cd88d96cc9ad399a239c731ce39c1ad51b34d9b0d341b639c7385ce39c239c5b31b8d8dc6c39ce1ce608e71ce1ce39c1ad2d724738e639c34d99a9b363610db1b362e71b11b363366c63671cc6e36366c11ce39c39c73835a5ccd2366c738d86c6ad5a200
  decide +kernel

theorem part_llrlrlllllrrrlrrl : start.l.l.r.l.r.l.l.l.l.l.r.r.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.r.l.r.r.l (by decide +kernel) part_llrlrlllllrrrlrrll part_llrlrlllllrrrlrrlr

theorem part_llrlrlllllrrrlrrr : start.l.l.r.l.r.l.l.l.l.l.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1f386e703e39cd9c6cd80dceb603ce8768d6c738dc39b1ce01e373666cd801ae63c3b39873c370e7873c0d96cc0e5da399b8e1ad40e71e1d86e673839e1cf073c39e073339c606b98f0ecd86f0d8e786f03666cc03ad39687339c26cd8d68d6b1356c91ea35b13666b46686ce717388ec71d8ec1d43997389b34da6c27339c2c3b2e64733a709ad364d6935b1403d3ce0771c6dd6837036d69b06d86bd1ccf1c35a836da701b3a535a3c749ad4b1ae500
  decide +kernel

theorem part_llrlrlllllrrrlrr : start.l.l.r.l.r.l.l.l.l.l.r.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.r.l.r.r (by decide +kernel) part_llrlrlllllrrrlrrl part_llrlrlllllrrrlrrr

theorem part_llrlrlllllrrrlr : start.l.l.r.l.r.l.l.l.l.l.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.r.l.r (by decide +kernel) part_llrlrlllllrrrlrl part_llrlrlllllrrrlrr

theorem part_llrlrlllllrrrl : start.l.l.r.l.r.l.l.l.l.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.r.l (by decide +kernel) part_llrlrlllllrrrll part_llrlrlllllrrrlr

theorem part_llrlrlllllrrrrll : start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1d68ecd0b937514d56cad4c5728f8cd87b3861ad5a61ce89d68f3360e391b2cda535a369a748b93955ab54d450
  decide +kernel

theorem part_llrlrlllllrrrrlrl : start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x753738b61b56c176636c3ac6c3a6c736036e362d99b303ae4d7306af1e1e3c1e3c1b0de3c3c783c78360d9b1a763b0ec760f1e1d8ec0e70734bb1e1d8e878f0ec781b0359e70ece0f38366c1bce1e7079c1b360366c6c6d1ae4d68d8d53586d8d8ec68d69d1b1b46d01d8dcb939386c6d69cb44d1ba74746b83686ad5a80
  decide +kernel

theorem part_llrlrlllllrrrrlrr : start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x7730d6ec3760f1e0d86dd87c1e31b06cd2dc6e1b8dc1b8dc371b81b0d96e3c371b0f1e1b8f03606adc6e1e3706e3c1b360de3c3c783c78366c075a6cd0d98dc8d9d46c9a3b1b1cd1b6363680db99634dab5a268dccd3586c356ad03ad35c86b6368cdc6e1b8dc1b8dc371b81ce0da716e34d98dc6c6e34360e71cc6ce7066e370dd91b0dc6e1b8dc0d9b06ad68b65a6ccd44366c5b8dc371b8371b86e370361b4b71e1b8d86e3c371e06c1b3636c36371b86e3706e370dc6e0738369b16e34d98dc6c6e34360365ad269ab5a2d26ce3553635a6b916e8a681cdc96a6d69ad134dd4910
  decide +kernel

theorem part_llrlrlllllrrrrlr : start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.l.r (by decide +kernel) part_llrlrlllllrrrrlrl part_llrlrlllllrrrrlrr

theorem part_llrlrlllllrrrrl : start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.l (by decide +kernel) part_llrlrlllllrrrrll part_llrlrlllllrrrrlr

theorem part_llrlrlllllrrrrrlllll : start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1b36399b1366c74c8d5a935a6a6cd351366c6cd26cd8e66c4726d5235a666b4b649a9ad34d6a2ea9350d5aa6ad1ec71b0f30b55ad13a9d147366c5b3624dd235a666b4b66926a0daa8
  decide +kernel

theorem part_llrlrlllllrrrrrllllr : start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1e38ec71e3c8734d9a6874e3b1d0e66cd039c7339a1ce399cd06cd8d966ca399b2c23cc79c1b36399b29b43c791b1b34d4e66ca0738e7627390e71cec4e7620d69ab1b363656a10dd8739c1e3c1b362d99a6cd8c1d3398b5a6b4365a61ce370e731cec4371ce1ce39cc0d66b1ab351ad36586ad90ec678c738cd937168766c3a366c6b41ad661b2d20f8ec70cd98739b0e70d9b1478f0ec7478f21b34d9a6a1ce3b1d43a6439c734e7621ce399ce41ccd8d969b2c3a66ccd087c2ecda39c371d80e738b4d0dce1e39c1e3c1b3633666c6cd8d81d38d9a33569ad0e716c9c0359a6b45d49ca6b59a2b46cb3949acccd97324d94d69ac6b3645d49ca36969aa0
  decide +kernel

theorem part_llrlrlllllrrrrrllll : start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.r.l.l.l.l (by decide +kernel) part_llrlrlllllrrrrrlllll part_llrlrlllllrrrrrllllr

theorem part_llrlrlllllrrrrrlllr : start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x7c4d63ce70d9cc3c7307398e70ec50f961d46bcd8d8e60ecb20f8c9ac7ce30eb303732e49ba91acb365b24d46b3a56879693ab48e738b9c49baa43acb35b2503667319ace31b363366c63535b19ad8c61d64ea3b4b927906d8db0ead9691d5ab206b53366a60
  decide +kernel

theorem part_llrlrlllllrrrrrlll : start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.r.l.l.l (by decide +kernel) part_llrlrlllllrrrrrllll part_llrlrlllllrrrrrlllr

theorem part_llrlrlllllrrrrrllrl : start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x7d8ee07cd39a1e673407b1e703da6d0dcd36803f8783b99cd0e683e70f381dcd39a1b3673100f3879c1b51d63b342763cc2dd446d368d9a4e69b46d36234d56b2d44d66a9b4d35a45c879c3ce0d69ab43b361d9b070f3879c1c75a3b3508e69cd1b49cd39a3646c9b2d4d68a6d368d669369b46b4d6239356b34503eb51d9a83c3baa186f64e879c1dad26d9a43c072b4d4e7585a729cab40
  decide +kernel

theorem part_llrlrlllllrrrrrllrr : start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x79ec781e70f99cc3b39803d3e730e03b1c6b3535366b46876c3b60daa1e70f383599acd43b361d9b061cce633998d93566c639a7346c9cce68d91b26b4b5365a8873359b0ec71b360f387b06b2d35a1d9b0ecd835b039999b1cce633998d935603ecd8760f5a3a0f66c3b36077501f38e7079c7380768ec2d93751635b16728e9c746c9d68ecd82d91ad35680
  decide +kernel

theorem part_llrlrlllllrrrrrllr : start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.r.l.l.r (by decide +kernel) part_llrlrlllllrrrrrllrl part_llrlrlllllrrrrrllrr

theorem part_llrlrlllllrrrrrll : start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.r.l.l (by decide +kernel) part_llrlrlllllrrrrrlll part_llrlrlllllrrrrrllr

theorem part_llrlrlllllrrrrrlrll : start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x78d99b4d1b36369b40db361b9a6c1ab55a0dad8d9ac1e636cd83839c739a361bb0e3b1b34739a06b4b5359a5ab21b4d8d95a4f19b16e2d3652391ccd98e71b360d5aad0d66a6b4b5910e9e706cd8e6729b43c791b1ad34e66ca06ce69cd0d9cd39a0d69a9b34d95a8473b0d99b4d1b36369b40d6d3686ce69b41ad66886e370e71d8e4371ce1ce39c0d69b1acd46b36586ad90ec786c6ccd93716876339c6c6c86d51ac8e71cd9a361b8e39c9ce41acd359a6ac31b34d95a3c66c6e2d3650e390355a6a9b52b4e54e55a835a6a9b34d69169b54a6d4ab546cd8d9a4d9b1b3623936a935a6a9b34d69168d666b45d49a6d52a18
  decide +kernel

theorem part_llrlrlllllrrrrrlrlr : start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6dc6e1cce686e370e673037339c1b67306cd8b5c9a4e65b2c839e1b3639a9b4371b1cd39a81b9c730dcd39a0d696a9b34b95a40f1d31e3874b997321ad968d691bce0dd83ce1ccc7636683c6e1cce60d969ac5ab526ccd2d643b19e316ccd365a2766c38b66691b5483b9c39b0f1c1b98dc3a51ccdc73a1ccd9a1b8e70e67340d9cce686ce67306cd8d59b28d9b2c21af362e43b23761ce1e3874b6667388798b56a35903599ac56a6d4ac6ab546cad5b24d4d669ad1749a8d66cac0d9b1b26cd8d46c9b3626cd8d69366c6cd88d36a91ad32cd4d65ad4561b36336c635366b18d9b1b26cd8d91b26b4cd6988eb2746b2cd9693506d50
  decide +kernel

theorem part_llrlrlllllrrrrrlrl : start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.r.l.r.l (by decide +kernel) part_llrlrlllllrrrrrlrll part_llrlrlllllrrrrrlrlr

theorem part_llrlrlllllrrrrrlrr : start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1e7b361d9b01bd9a3b3600f98f66c3b3603cec1ecd8799cc00e761c74ed09ce8b646cd8d9a369b1ad3582daa9359a9b34d685a1d8ec355ab4d0ed1db063b1e7074753ad08e66d1b27339a364726ad4d35689b4da35a4da6d1b362335aac40fa9d683c3ba187d9a3b36077507ad1d9a0f01cad353716729cad03bd8eb0377407ce1ed3479a6d01f0f58ecd0078b4d8da966a3b1e616e26e8b46b354da69ad22e4dad1607c66c3dd433c60daa0
  decide +kernel

theorem part_llrlrlllllrrrrrlr : start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.r.l.r (by decide +kernel) part_llrlrlllllrrrrrlrl part_llrlrlllllrrrrrlrr

theorem part_llrlrlllllrrrrrl : start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.r.l (by decide +kernel) part_llrlrlllllrrrrrll part_llrlrlllllrrrrrlr

theorem part_llrlrlllllrrrrrrl : start.l.l.r.l.r.l.l.l.l.l.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x7fc423ce387760bb31ad86ad98db074e3a6c03fc70f98f1cc381ec3ce3c70738f1cc78e6878e6371cc01be3c1b9e31e0079c738738e703f11d36ec1f06c1f8f0f035b1cdc39b836e1cdc0e66701f88e9f0de0f83673806b958d9e38a399ce1cce61b1ae650d9cce62e67384732d9371b1b8d86db0dd04738e70e71ce0d68e66c7385b2d4db1883b1b31ce34d8d86ce71728d9e38a39c738738e706ac6ab99400
  decide +kernel
