module

public import PeakReview.Proofs.MixZ30.Part0018

/-! Mixed root zero, proposed leaf ranks 27918756 through 27940706. Every instruction is checked by kernel reduction. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M0

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrrllrlrrllllrlrl : start.l.r.r.r.r.l.l.r.l.r.r.l.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x73399a36731ba3741b4f1e06e370e6e0db0e71b86d80d99b36361cce4e71cc35a6e360dc6d86e36c1d1ce39c3b00d9da3b41b9c1ce3da1bb40de3c06cdb360d9b6703669a74d9b073363663a6cd80db686db41aba6cd8359d366c039b8733353999ccd06ccd9cc6b41b8d6c369b46cd9ac366ce006ced1da0dce0e71bb437606f1e0366e61b3687336366c369b360e66c73361b366c06db436d83569d366c1ab539b3601b8dc399a73347334e668366cc39c6cda1b336731b400
  decide +kernel

theorem part_lrrrrllrlrrllllrlrr : start.l.r.r.r.r.l.l.r.l.r.r.l.l.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x738dd1e0dc6ce0d6e1b436c76c1b5a39b3581d335b0d6c71b6c06f0dda0dd1b380db19b36361ae61ad6c63686ce63399ce1a396b630d6c66cd8c6b903b19e67239c1d6b0ead60db61cd6b01ba3c7a1e3c076363cb472e4d8369ab4e666a1ad8d96a6ce339981ad6359b3435ac6b4d6680e6d1d72c3b365839ad61d356b401b36368d9b0d9b1ad87339c0d9b19acd98d683666d1b3638d9b074cd9b1b0366c6cd61b361b363666cd839c7381b398cd9c6d386b06cda358d9b1ad87339c0d9b19b398d8036c71b31ccd6d0da35b1b072e4da6721ada3a67835b0d9b1b0db19b361b358d8e6b606d38e66b606b68da66e0d6b80d6d31c6d386cb66c6368d6d8c700
  decide +kernel

theorem part_lrrrrllrlrrllllrlr : start.l.r.r.r.r.l.l.r.l.r.r.l.l.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.r.r.l.l.l.l.r.l.r (by decide +kernel) part_lrrrrllrlrrllllrlrl part_lrrrrllrlrrllllrlrr

theorem part_lrrrrllrlrrllllrl : start.l.r.r.r.r.l.l.r.l.r.r.l.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.r.r.l.l.l.l.r.l (by decide +kernel) part_lrrrrllrlrrllllrll part_lrrrrllrlrrllllrlr

theorem part_lrrrrllrlrrllllrrl : start.l.r.r.r.r.l.l.r.l.r.r.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x79359cb436c71db0f035b631b33937271b306db1c6d8d80e9cf0e7a0d9c3c7875ce0dae701ce3c7a01ae663d1e1d730f6c0738de81b339e1b6730dcce6035b3d1d6800
  decide +kernel

theorem part_lrrrrllrlrrllllrrr : start.l.r.r.r.r.l.l.r.l.r.r.l.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1b4e3939b86d86cd8369c6cc6b698e369c0f26cdd1b68373c0e6c78de0739c035b1b61b361bc376837473c0d69cd81cb5b1c368dcc6c35b19acd9a35a1ada61cb5b1c3681d9366c6d68dad06cf1e073398e761cec0d69b8dc00e719cd8f1e0e706db360db66c0e9ace706b98d5ad80fa1eb41d730ece700d9b46d9b0db360d6c73366c1ad8e66cd80738eb475b074d9cc3a6ce6006d3639c366c6c6d38366731b4e3660db86738eb475a0db06b35b0d5a6b60d9a69ad86cd8d98d9b036ce61b673074d9ce0e9ace700d9b5b06cdb606cd8d4e9b360e71b1b3474d9b01b5b0dad8356ce61b333673000
  decide +kernel

theorem part_lrrrrllrlrrllllrr : start.l.r.r.r.r.l.l.r.l.r.r.l.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.r.r.l.l.l.l.r.r (by decide +kernel) part_lrrrrllrlrrllllrrl part_lrrrrllrlrrllllrrr

theorem part_lrrrrllrlrrllllr : start.l.r.r.r.r.l.l.r.l.r.r.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.r.r.l.l.l.l.r (by decide +kernel) part_lrrrrllrlrrllllrl part_lrrrrllrlrrllllrr

theorem part_lrrrrllrlrrllll : start.l.r.r.r.r.l.l.r.l.r.r.l.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.r.r.l.l.l.l (by decide +kernel) part_lrrrrllrlrrlllll part_lrrrrllrlrrllllr

theorem part_lrrrrllrlrrlllrll : start.l.r.r.r.r.l.l.r.l.r.r.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1cce6b4370d9358da71b56a1b38db06d3363969b06cd8399d346cd336c68733a686ba49b31b3666b0db1b31b58d9836ccd91d8d98ec6cc0e6b1d33a61b4e9d1c0d6c6c0e666a6e3391b358da39369c635b1b361d361b4da3a036746c6c9ac76639d1ad83a730dc93661cb366366c71b26d38d40
  decide +kernel

theorem part_lrrrrllrlrrlllrlrl : start.l.r.r.r.r.l.l.r.l.r.r.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6e367343639399a36c734e7078e706cd68dcc1b36360db19c9b4cd1b4e36c6d0e6c730369d3874db607386b6356c26b4d68d9ad0d69b0da711ad4d9b0e9ad876360d9ce1e8ed80d69ad46cd8db1b606b9366c6cd80d69ad91ad35a86b4d68e5b21b636c36c6d00
  decide +kernel

theorem part_lrrrrllrlrrlllrlrr : start.l.r.r.r.r.l.l.r.l.r.r.l.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1d8ec39b3478e0f1d873639c0e9b4734ec706d3b1c0e71b8730db1b1ad8e86d368e60dcc6d9a1d8e36cd81d8db0e71b9a06cd8ec71b660d9b1ccea07368db0d9b06d8da366c6d8369b61ce036699b1b363361ad8d9b0d9cc6d81b4d8d96d0e6b476366c06cd2d9b18d5b362369b1cd68e6b6035a99b31b36366c06ad365b348d5c9ab66435a6b51ad90d6b1b61b63681ad8d8d9a5b360d9ce1b361b36c366c0f1b1aadb06b6366c36731b36036c71ad69a1b366c366c366cd86cd81d8e36cd0db46cd86cda366c035a9ad1ad35a1ce3670366c6b61b3668d9cc1ad635ad0db1b600
  decide +kernel

theorem part_lrrrrllrlrrlllrlr : start.l.r.r.r.r.l.l.r.l.r.r.l.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.r.r.l.l.l.r.l.r (by decide +kernel) part_lrrrrllrlrrlllrlrl part_lrrrrllrlrrlllrlrr

theorem part_lrrrrllrlrrlllrl : start.l.r.r.r.r.l.l.r.l.r.r.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.r.r.l.l.l.r.l (by decide +kernel) part_lrrrrllrlrrlllrll part_lrrrrllrlrrlllrlr

theorem part_lrrrrllrlrrlllrrl : start.l.r.r.r.r.l.l.r.l.r.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b2e34d9b13671a6b23666d1cb686ce70e70dc6b0f1c6c1ae636369b0da66b631ae46e38d0369b3c783c3711ae63678f06e706ccd9b0d9b8039ce1c6b709b3636b1b66c1b35a369b3580f46db0369b4d66ac11b4dc370da6c6b0d9c731b4e35836c66ced1da0db06d8e6c366c6cd361b36366c6c0eb475a1b4d9b0d69b360359b31b34d9a363669b3461b36366c6cd800d99ac9b33591b9686b64dd8d9acd681b86b9b5820
  decide +kernel

theorem part_lrrrrllrlrrlllrrr : start.l.r.r.r.r.l.l.r.l.r.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6b9639c78f06dc1ccd9cec0d6e03966cce346ce398da6c6ce0d9ce1b61b3c78373803b27b0eb9837a0dc70dd86dad81d36730e9b39c0770f35a01ae6c70ece7073b607b0dae607a3ae437a06db360db66c0d731ad6c1aae9b3603da1eb41b67383a76c003cb91d3719af0d81d5ce236ce33c71e8eb41ce00
  decide +kernel

theorem part_lrrrrllrlrrlllrr : start.l.r.r.r.r.l.l.r.l.r.r.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.r.r.l.l.l.r.r (by decide +kernel) part_lrrrrllrlrrlllrrl part_lrrrrllrlrrlllrrr

theorem part_lrrrrllrlrrlllr : start.l.r.r.r.r.l.l.r.l.r.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.r.r.l.l.l.r (by decide +kernel) part_lrrrrllrlrrlllrl part_lrrrrllrlrrlllrr

theorem part_lrrrrllrlrrlll : start.l.r.r.r.r.l.l.r.l.r.r.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.r.r.l.l.l (by decide +kernel) part_lrrrrllrlrrllll part_lrrrrllrlrrlllr

theorem part_lrrrrllrlrrllrlll : start.l.r.r.r.r.l.l.r.l.r.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6b4e5c8d69ad0d5a9ab51ad35a0d9b1b0da366c73619b370c6b4d68b69ad186cd8e70d0e5c9b3986b4d9b06ad9356c8d69ae41b36366c1b36367072d9399cc35c9b390d96c9b2d91cb64e5c8371b61b360d9cc0e9d1b1ad35a3a61b36361b1b363364d9b19b3630d9b1b361a1b63635a6b46c366c6cd8369b30d69ad1b1ad35c8d69ad06d8db0d9b06cd980d5ab51ad35a87361c99b58b66b44f2351ab5356a356a6ad436ad46b5356a0d9c358d5a9ab51ab5356a1b54d56ad41b8c61ad35a3a6b43746c36636366c66cd8c6d8b66c46ccc35a6b46b4d686b4d6a396c86cd86cd1ad4d6a35a6b4356a6ad46b4d6839c6c3580
  decide +kernel

theorem part_lrrrrllrlrrllrllr : start.l.r.r.r.r.l.l.r.l.r.r.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1d99ad3a360ece399ae46c0db3366c1cd99ad35a3603c9b661dc4d6e303d3396d0dc6b0d9ac6ce5b4075cb1b39741b536b01ad6c70e71ce1c6b4d686cd8d9b60ce6c73860d6e70d1cb68e5e239746b90d967362da46cb68d96c807666cd74383b6335ac6e03b3371b19ad06e66c72e8e5c8d67400
  decide +kernel

theorem part_lrrrrllrlrrllrll : start.l.r.r.r.r.l.l.r.l.r.r.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.r.r.l.l.r.l.l (by decide +kernel) part_lrrrrllrlrrllrlll part_lrrrrllrlrrllrllr

theorem part_lrrrrllrlrrllrlrll : start.l.r.r.r.r.l.l.r.l.r.r.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x764da8d9733623a9d986cb66c436d47335a8364dca6e51b662d5b321b598db33436cc66b66c606d63674ba81b235b2746b64e874cda61cb935a36b4d68359cb4d68335a6b46d69ad06cd69ad063a5d1b645b33b30db30839d86ad646d39a8738d6a36c1b38763ac3b16d6c60f1e1cbb039d1d2ec873939d035a706b53a369c3a672c359ac6d9b06cd9b066b4db436c31b36c36c336761b6180
  decide +kernel

theorem part_lrrrrllrlrrllrlrlr : start.l.r.r.r.r.l.l.r.l.r.r.l.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1b398d6d35835b19b363435c6ec1cb5b1836cc6d9b1a1b362e673861d3730d96cd8c0d69ad0d5b36366c1acd9b31b3606cd368d6366c5b36366c06e9b3435ad366c0d9c6c6b4b69ad806b66c6c35ccd8d98366cd866cd8b66c6c0dad8d86d9b1ac1ada3356cd8d01cce635a0e5ad89b46d9386cb66c4da35b2741ad35a359ac6cd60d9b1acd6834d9ac6b4d6c1b366c1b0d69cb46ccd69ad06cd8d69ad069ad35a366cd60d9acd68340e6e1b986cd873c396d30dc6d06b4d86ec375b035b1adb03c6f06cdc0db46e6c1b8cdb4d078f60d9b80e6731ad06d38e637271b4e0d6c6ce1b686c73638d1b358d9b4366cd834d69b86d8680
  decide +kernel

theorem part_lrrrrllrlrrllrlrl : start.l.r.r.r.r.l.l.r.l.r.r.l.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.r.r.l.l.r.l.r.l (by decide +kernel) part_lrrrrllrlrrllrlrll part_lrrrrllrlrrllrlrlr

theorem part_lrrrrllrlrrllrlrrll : start.l.r.r.r.r.l.l.r.l.r.r.l.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1f23c7c1b1ed0f5a0ee06d39c39b0da6dcc1b3700f64f1e1b1eb43d6839c1cec369d8371b839b6706d39b4d81bb0dd800
  decide +kernel

theorem part_lrrrrllrlrrllrlrrlrl : start.l.r.r.r.r.l.l.r.l.r.r.l.l.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x7eccd837366c6cd80f666c1ce9b36366c03e9b41ed35b00f4d96c6c876cb8e41db360ed9c7003ce8e790e70e6d69d078db2d93b207381cd6c3a6b4c3672c7334d9b06b365c8d9cc1b37163666c9b363660d969b2d91b34dc6c036d1cd66b4369b360e9b2d3666c86b6359ad00d6d46ccd3666c366c6e0d99b26cd8d987638e7039c6726cb61b398e86b4cd98d6a6c6d3836c6d873806d8d6c6cce7072cd968e67381ad8e66c6cd83659b3391b34e7000
  decide +kernel

theorem part_lrrrrllrlrrllrlrrlrr : start.l.r.r.r.r.l.l.r.l.r.r.l.l.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x7eb43766c0f5a1b6ccd9c03e87b40f46da6cc1e8db4d981eb43d6803ce339b98736d307381ae9ad83666c366b93666ce06cd8e367303786b86ed0e66b60373366c366c1b35cc361ad9b1b361b38d8366c73366c1ce39c06e6b4371b0dd9366c1b68d9cc00
  decide +kernel

theorem part_lrrrrllrlrrllrlrrlr : start.l.r.r.r.r.l.l.r.l.r.r.l.l.r.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.r.r.l.l.r.l.r.r.l.r (by decide +kernel) part_lrrrrllrlrrllrlrrlrl part_lrrrrllrlrrllrlrrlrr

theorem part_lrrrrllrlrrllrlrrl : start.l.r.r.r.r.l.l.r.l.r.r.l.l.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.r.r.l.l.r.l.r.r.l (by decide +kernel) part_lrrrrllrlrrllrlrrll part_lrrrrllrlrrllrlrrlr

theorem part_lrrrrllrlrrllrlrrr : start.l.r.r.r.r.l.l.r.l.r.r.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x7b371ce0d68f1bb41e39da07380f9e1cf43ac7681b1f439e5b380f721d3b3366c03c7c00f91b8f1e0d9ada0d6c6d8367686d8dad81ae3699b3606e378366da01d7388db1b6721ad8e7075ac3ab5a0db4735b01ae63c7873c074d9b0eb472d30e9ad35a1b4d5a6b3506d4d9ac35cb1acd680db475b0eb5836d1cd6c003b398735a6c6cd8d607b3366c1d6c6c7363a6c35a00
  decide +kernel

theorem part_lrrrrllrlrrllrlrr : start.l.r.r.r.r.l.l.r.l.r.r.l.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.r.r.l.l.r.l.r.r (by decide +kernel) part_lrrrrllrlrrllrlrrl part_lrrrrllrlrrllrlrrr

theorem part_lrrrrllrlrrllrlr : start.l.r.r.r.r.l.l.r.l.r.r.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.r.r.l.l.r.l.r (by decide +kernel) part_lrrrrllrlrrllrlrl part_lrrrrllrlrrllrlrr

theorem part_lrrrrllrlrrllrl : start.l.r.r.r.r.l.l.r.l.r.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.r.r.l.l.r.l (by decide +kernel) part_lrrrrllrlrrllrll part_lrrrrllrlrrllrlr

theorem part_lrrrrllrlrrllrrl : start.l.r.r.r.r.l.l.r.l.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b4e363671a369c6d86b38366c365ad26b646cd86b64da361ab5935a8d9b0d6c9b46cd81b36360da6c74c6d363586cd86b5368d69b4359ac6b586b5368366c6c0d69b31ad8d986b636c36c70e6731ac36c6d86d8db072e4d680e6669ac9ac6d38cd9c635a71b1cb30d9b06ccd4d63971ac72d8d61b3606d39b0e5a6ccc73398d71b00e99b1b1a9a6b4e8db0d69c6e0d9c6b4e8391b368d8d34e9b1ad87335a1b36359b06cc1ad353966a738e39072d3636364d4d669a69a8d66b340
  decide +kernel

theorem part_lrrrrllrlrrllrrr : start.l.r.r.r.r.l.l.r.l.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1dc6c6d8733a6c383d68f839b6836730eb1b87ad0dad074dac036c9cb4d99a1b2d99c3731b1b3872d6c6368db1b00db4da1b65b8c6ccd980ee35b238e647a7961ad339b0736c1d34eb1ac36d01ce8cdac4da71a6b23cf067d3687a6d80f606cb66c635c8e5b4c6d0d697339c26b646b5a336406d36c6726ccd40eb3a661d9b1ad35a360799b30db33a746c074f2369ae60739c6e19b26d8a39ce39c3371b18d9b3617636c3035a9ba36335a6b44d6872dc6c639c73871b3631b398d9b60cdb1b6180ed2da46d699b280
  decide +kernel

theorem part_lrrrrllrlrrllrr : start.l.r.r.r.r.l.l.r.l.r.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.r.r.l.l.r.r (by decide +kernel) part_lrrrrllrlrrllrrl part_lrrrrllrlrrllrrr

theorem part_lrrrrllrlrrllr : start.l.r.r.r.r.l.l.r.l.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.r.r.l.l.r (by decide +kernel) part_lrrrrllrlrrllrl part_lrrrrllrlrrllrr

theorem part_lrrrrllrlrrll : start.l.r.r.r.r.l.l.r.l.r.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.r.r.l.l (by decide +kernel) part_lrrrrllrlrrlll part_lrrrrllrlrrllr

theorem part_lrrrrllrlrrlrllll : start.l.r.r.r.r.l.l.r.l.r.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1d4cdac35ca6d1ad5a0d6ce0d36a671cad9935a8dac1ab661a356b1b2d646cd35a35c9a6b4e41b35a359ad0726acd5355ab0d5a6b2c6b4d9356836b1b358390d6738cb50d6b26d1b356a1ad9368d9ab06cda369c6b606cc6ccb71b135b2366ad0d65ce3626b646cd68399c6b94da36b03711b4e4d6b0db31a6b663660ecc6c9ad991d9b0d36cd86cc0d6c72e46b58e97483670d6b1b2d1ae63663572c1ae64d9728db386cd86ad9981b34d6c359ac6ccd681ad381e2b4db1ad873872e49ce8e3a40
  decide +kernel

theorem part_lrrrrllrlrrlrlllrll : start.l.r.r.r.r.l.l.r.l.r.r.l.r.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1ad8d9ac369ad8396d86b90da6d873a1ad8e8369a73670e6c1b3636c6d81b35a68d66ce4d681ad68b5a6ad436c5b621b369a359b360d6c6cd60db16cd5a1cb640
  decide +kernel

theorem part_lrrrrllrlrrlrlllrlrl : start.l.r.r.r.r.l.l.r.l.r.r.l.r.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1b34d9b0d9b0d9a6cd873360e71ce1b361b36366c366c0d6cd86cd86ad9b0d9b0738e70d9a35a6cd86cd80db361b31b66c366c1ce39c34d99b361b30766c3663b361b360e71ce1a6ad9b0d980d9b1b0d9b1b361d986cd8b66c6cd81b36366c366c366c6cd8738e701ab66c3ac3665b36366c0d9b1b361b361b36366c39c73806b66c38d65b36343669b361b361b36366c366c0db361c6b66c6c1b3366c366c3666cd86cd8074cda70d6c0
  decide +kernel

theorem part_lrrrrllrlrrlrlllrlrr : start.l.r.r.r.r.l.l.r.l.r.r.l.r.l.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x72d9b1a35a5b363436cd8746b66c6cc0d6cd3472d9a68766c3a36cd8d980d966cb46d9c335b38c1acd963b3466b6640e67386cd8366c5b3626b5a46cd8d9366c68d69ad1b361ad35a366c06d2d9b18d723669a6ccd1ad36366c35a6c6cd806cd8b99ce135b235a6cd8d4d9b1a0d65b3626b646b4d9b1a6ccd01b35a366b4366c0
  decide +kernel

theorem part_lrrrrllrlrrlrlllrlr : start.l.r.r.r.r.l.l.r.l.r.r.l.r.l.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.r.r.l.r.l.l.l.r.l.r (by decide +kernel) part_lrrrrllrlrrlrlllrlrl part_lrrrrllrlrrlrlllrlrr

theorem part_lrrrrllrlrrlrlllrl : start.l.r.r.r.r.l.l.r.l.r.r.l.r.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.r.r.l.r.l.l.l.r.l (by decide +kernel) part_lrrrrllrlrrlrlllrll part_lrrrrllrlrrlrlllrlr

theorem part_lrrrrllrlrrlrlllrrl : start.l.r.r.r.r.l.l.r.l.r.r.l.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x74db0f0d724f19a366cc6cda6c1b6366c1b62dac4e5b486d8d9b0e6d0e5b49e40
  decide +kernel

theorem part_lrrrrllrlrrlrlllrrrl : start.l.r.r.r.r.l.l.r.l.r.r.l.r.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b0d9b1b361b360d9b1b361b361b36366c366c0d9b1b361b361b36366c39c6c1b36366c366c366c6cd86cd80d96cc6cc6ccd98d9c1b3639c34d9c6ce1b306b66c366c3666ce1b360d9b1ce1cc6cd8d9b0d9c0366c6c35a6c5b3636706cd8d68b66c6cc1b36366c371b0d69ad1b361ce3606b362d9b1b360d69b16cd8d9b0366c6cd8738d86cd8d9b0e71b806ccb968d9b16a366c6ce1b386cd8d98d9b03665b38d1b362d99a1b36366c366c366c6cd86cd806cd8da0
  decide +kernel

theorem part_lrrrrllrlrrlrlllrrrr : start.l.r.r.r.r.l.l.r.l.r.r.l.r.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b2d9b135ac8d69b1a6b4cd1ad35a366c35a6b46cc0d96cd89b46b3636359b1a35a6b46cd86b4d68d9b00d5b3626b51ab4d69c69ad3306cb66c4d68d5a9ad3634d69c680d9b1b60e67385ce39c26cb66c46b38d3968d69ad1b361ad35a36606cd8b99ce1365b362366c69b38d1ad35a366c35a6b46cd806ce2e71b1356cc8d66b4cb50d9b1738e709ab6691ab4d9b1a6ccd01b36b436c0
  decide +kernel

theorem part_lrrrrllrlrrlrlllrrr : start.l.r.r.r.r.l.l.r.l.r.r.l.r.l.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.r.r.l.r.l.l.l.r.r.r (by decide +kernel) part_lrrrrllrlrrlrlllrrrl part_lrrrrllrlrrlrlllrrrr

theorem part_lrrrrllrlrrlrlllrr : start.l.r.r.r.r.l.l.r.l.r.r.l.r.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.r.r.l.r.l.l.l.r.r (by decide +kernel) part_lrrrrllrlrrlrlllrrl part_lrrrrllrlrrlrlllrrr

theorem part_lrrrrllrlrrlrlllr : start.l.r.r.r.r.l.l.r.l.r.r.l.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.r.r.l.r.l.l.l.r (by decide +kernel) part_lrrrrllrlrrlrlllrl part_lrrrrllrlrrlrlllrr

theorem part_lrrrrllrlrrlrlll : start.l.r.r.r.r.l.l.r.l.r.r.l.r.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.r.r.l.r.l.l.l (by decide +kernel) part_lrrrrllrlrrlrllll part_lrrrrllrlrrlrlllr

theorem part_lrrrrllrlrrlrllrllll : start.l.r.r.r.r.l.l.r.l.r.r.l.r.l.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x75b0eb60da6d8d8d9c1b4db1b1b380e71b99cc3733980d9b1b363669a366c6cd3078f0db706db00e71cc738e70738d8e71ce06ce39c39c738366c6ce1ce39c0733731b41acd98da359b31b0db1b1ce1acd87366c1b6363c70d9b1b38366cc06cd8d9b0d9b1b35839c738738dc1b38d8e71b035b0d6a6b58738e70e71ce0e71ce1ce39c06cd980eb61d6c1b4da6c6b8369b363581ce3733986e67301b4da366c6cd31b3636690e71b68dac0738d8e71b0d9b1b360d9b1b361ce39c1ccd8d9b0d9b1ce0366cc3666cd19b33668c6d8d8ec70dc6c6e3837236c6c6d8e1b63636c706d0366c6b35a1b36359ad06b4d8d9b0d69ac6b3581d1ab58d5ac39c6e1ce361b8d8dc6c0db00
  decide +kernel

theorem part_lrrrrllrlrrlrllrlllr : start.l.r.r.r.r.l.l.r.l.r.r.l.r.l.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1b9c38e9d1ce86cd839b86d3686d8733936730734da36d473740cdc6e1b8dc1c0dce1b1cce9d0d9b06e370db1b60e3972733983669cd58e685b4d8dc6d820
  decide +kernel

theorem part_lrrrrllrlrrlrllrlll : start.l.r.r.r.r.l.l.r.l.r.r.l.r.l.l.r.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.r.r.l.r.l.l.r.l.l.l (by decide +kernel) part_lrrrrllrlrrlrllrllll part_lrrrrllrlrrlrllrlllr

theorem part_lrrrrllrlrrlrllrllrll : start.l.r.r.r.r.l.l.r.l.r.r.l.r.l.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6cd8e66c4d9b1ccd88d9b1b3635b0db1b60c6cd8da6c6d8db0439b8d86dc6c1b36396b61cb90d9b1cb639720366733616cd989b33670d9b1b61b636c0cd9ce1b636c369b411ad364d66c8d9ac6d8e39c26cd636c71ce1039c731738d89ce398b9c6c46cda366c366d1b60d366c6c68d9ad1b361b358db066cd8e70c1b34cd9a636697336236c6e1b8e1b31b363661b636c36c70d366c731a06cd8b94d996a36c6e1b8e1729b636c369c2d9436c5b389ad8b664738e63366639c7316ce2073a3c0
  decide +kernel

theorem part_lrrrrllrlrrlrllrllrlr : start.l.r.r.r.r.l.l.r.l.r.r.l.r.l.l.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1b36399b18d9b1ccd88d9b1b36366c36c6d8361b36366c6cd86e636c1a0e738d87371b06cd8e66cd872e60d9b1cb66c397203669ccd85b34e66c26cd8d9c366c6d86d8db03366c6ce1b3636c36c6d8186b4d4d69a8d9ac6d8e39c31b358db1c73840e71cc69b34d1ce398cd9b187336366c366c366c738dc0d9b1ce1cd8dc1b31acd8e6606cd398d5b30d9a69b34d0d9c731b361b34d9b06cd8d9c366c366c6cd806b62d4d9b16ca3666c69ad1b3636633960da66cc6d2d9c46cd8e63730e66c69acd01b635b0e740
  decide +kernel

theorem part_lrrrrllrlrrlrllrllrl : start.l.r.r.r.r.l.l.r.l.r.r.l.r.l.l.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.r.r.l.r.l.l.r.l.l.r.l (by decide +kernel) part_lrrrrllrlrrlrllrllrll part_lrrrrllrlrrlrllrllrlr

theorem part_lrrrrllrlrrlrllrllrr : start.l.r.r.r.r.l.l.r.l.r.r.l.r.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1d3a369b43675a3ad03a746d8b6c874e8da6e40d9ab1b3a46cd8d66b4366b1ad35a071b6a36c3669b346cd366a0e86b4d699d274cd0b5a69ad4d698d66b484399b4e8738eb47606cda9d0e66e4e81ad36366b1ad3a1b335a60b9b1b46cd366b0d99b3a0635ab45acd9a6b420
  decide +kernel

theorem part_lrrrrllrlrrlrllrllr : start.l.r.r.r.r.l.l.r.l.r.r.l.r.l.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.r.r.l.r.l.l.r.l.l.r (by decide +kernel) part_lrrrrllrlrrlrllrllrl part_lrrrrllrlrrlrllrllrr

theorem part_lrrrrllrlrrlrllrll : start.l.r.r.r.r.l.l.r.l.r.r.l.r.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.r.r.l.r.l.l.r.l.l (by decide +kernel) part_lrrrrllrlrrlrllrlll part_lrrrrllrlrrlrllrllr

theorem part_lrrrrllrlrrlrllrlrlll : start.l.r.r.r.r.l.l.r.l.r.r.l.r.l.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x74e8d731ae60dad0dae61b5cc1d3671b360e9b38d9b01ce367386ce700e66ce1b3635b0733670e6731ad81b3636c6c366c6cd8366c6d8d86b358d9b01b363671b360d9b1b38d9b0366cc6cd8d9b06cd9c366c6cd80738e63671ce0da39c731b38e706c36c6c6d8d86cd8d9b07366c1b3636c6c366c6cd839b303669b347361b34d9a3686ce3670d9b0e9b360d9c6ce1b34d9a1d366c00
  decide +kernel

theorem part_lrrrrllrlrrlrllrlrllr : start.l.r.r.r.r.l.l.r.l.r.r.l.r.l.l.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1d3a3b1ad83743ae61d73074d99b360e9b38d9b01ce35ce1b39c0399b386cd8d9b0733670d9b1b3606ccdc6c366c6cd83666d8d86cd8d9b01b3639c738366c6ce367035b1cd36706cd98d9b1b3601ce398d66c39b3839c731b38e61cd98366c6cd86cd876366c1b8d8dc6c359ac39b3603669b31cdb06cd3668e6d06b358d9b0e9b360d9c6ce1b361d366c00
  decide +kernel

theorem part_lrrrrllrlrrlrllrlrll : start.l.r.r.r.r.l.l.r.l.r.r.l.r.l.l.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.r.r.l.r.l.l.r.l.r.l.l (by decide +kernel) part_lrrrrllrlrrlrllrlrlll part_lrrrrllrlrrlrllrlrllr

theorem part_lrrrrllrlrrlrllrlrlr : start.l.r.r.r.r.l.l.r.l.r.r.l.r.l.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1ccdce1c3786e1ad3666d0d69b33681ce36cd86d9b01b3635a6d1ad4d83c71b6c39b40399b9c386e3635b1b3361ad8d9a6c0e71b66c36cd80d726b5335a98734e6c7300
  decide +kernel

theorem part_lrrrrllrlrrlrllrlrl : start.l.r.r.r.r.l.l.r.l.r.r.l.r.l.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.r.r.l.r.l.l.r.l.r.l (by decide +kernel) part_lrrrrllrlrrlrllrlrll part_lrrrrllrlrrlrllrlrlr

theorem part_lrrrrllrlrrlrllrlrrlll : start.l.r.r.r.r.l.l.r.l.r.r.l.r.l.l.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1ad8db0d99b30d9b1b61b3636c1b30db1b1b2d986cd8db0d9b1b60d0d9b1b361b333661b363670d9b1b38366c1b36366c35b19b8c366c6cd86cd8d9b06cd80d9b1b6361b36366c366c1b36369b0d9b1b361b381b3636c366c6cd8366c6cd86cd835b1b61b36366c1ccd8e66c366c0366c6cd86cd8d9b06cd8d9b0d9b1b36066cd8db0d9b1b360d9b1b361b36366c0c6cd8d9b0da6c6cd8366c6cd86cd8d9b0368d66d1b361ad368d9b06cd8d9b0d9b1b36061b63636c6c366c6d86d8db038d9b1b6361ad8db0db1b606366c6cd86cd8d9b06cd8d9b0d9b1b3606e61b36366c366c6cd8366c6cd86cd8d9b03680
  decide +kernel

theorem part_lrrrrllrlrrlrllrlrrllr : start.l.r.r.r.r.l.l.r.l.r.r.l.r.l.l.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6cd9c366ce0e66e361b366c0d6c6b61ad98d9cc0e9b36366c1d366c6cd81ad8d9b1b360db1b36366c06e673836ce60db1b36366c1b63671b3600
  decide +kernel

theorem part_lrrrrllrlrrlrllrlrrll : start.l.r.r.r.r.l.l.r.l.r.r.l.r.l.l.r.l.r.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.r.r.l.r.l.l.r.l.r.r.l.l (by decide +kernel) part_lrrrrllrlrrlrllrlrrlll part_lrrrrllrlrrlrllrlrrllr
