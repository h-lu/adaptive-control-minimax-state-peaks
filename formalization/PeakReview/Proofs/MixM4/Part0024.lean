module

public import PeakReview.Proofs.MixM4.Part0023

/-! Mixed root 4, leaves 470020 through 489420 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrllrlrrrrlrlllr : start.l.l.r.l.l.r.l.r.r.r.r.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x756f226d5c0d56cd8cd61b3634d5ad86b607664e596e35a339d180f387a383d8e35b18ea760ea768636c69b1b31d33a3a67074d3a3a670d5ad86d8c07b50d69a9d4d5ca036da169bc8e371874e8ea742d9b19b31b39c38d6c61ad70db0eb47601ea750d69a6cb64d56cb406b6b61ad8c6ea1ea30f32d68d6980
  decide +kernel

theorem part_llrllrlrrrrlrlll : start.l.l.r.l.l.r.l.r.r.r.r.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.r.r.l.r.l.l.l (by decide +kernel) part_llrllrlrrrrlrllll part_llrllrlrrrrlrlllr

theorem part_llrllrlrrrrlrllrlll : start.l.l.r.l.l.r.l.r.r.r.r.l.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6cb66c6cd8366c69b38d9b03b331d9b1b303a9d9918eccc6d8e1ce36c6d81b66c6c371c39c6d8da074d9b1b361b36c366b603b38d86cd8d86d335b1ad806cd365b0e5b6383ccc6d361cb6c6d03665b335b0d86cd8d3699ad1b3600d9a6b61ae70764d98dcc1ab66c6cc3599b33506d66c365b3343a9d906d998d6b3660e9d90d69d1ae4e86b4d68d66b40da6d1ab4738d686cd8d9b0da59b58e0d6c6b472ce40ec9b4d87671b0d9b06ea61b4d8e66b60e66b6835a69b3366c1b3365ad800
  decide +kernel

theorem part_llrllrlrrrrlrllrllr : start.l.l.r.l.l.r.l.r.r.r.r.l.r.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x774663a726d874e4db06cdc35b0e9b31ad81ad8e8d9b1b60d6cd8d86cb99b3601b362d9b135b866cd370c366c6c6ce3568e71ad036c69ab63474d36cc721b3635b0d9c6b61ce35b400d6e8de0e9b5837461ad8cd9b18e96d8d0e72763661ba60e5729b32d991b38b67135b16cd8c06cd8d9b0da6c6b4738d68366c6d872db1b0d6cd80d99729ad8e4e36c661b3633998e71cb91b1b8d68e00
  decide +kernel

theorem part_llrllrlrrrrlrllrll : start.l.l.r.l.l.r.l.r.r.r.r.l.r.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.r.r.l.r.l.l.r.l.l (by decide +kernel) part_llrllrlrrrrlrllrlll part_llrllrlrrrrlrllrllr

theorem part_llrllrlrrrrlrllrlrll : start.l.l.r.l.l.r.l.r.r.r.r.l.r.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1d36c6c6d836b346cc6ce7039b36366c371b360766371c367380d9a6b1b39c1d4dc70d9ce06ccd366c6ce60d9b1b31ace366c03599cd9b06cd6366c1b666c35b3636701b4ba4d69d1ad3a06d3635a8e71b0d9b1b361ce36961ad8d6c367281b6668d6b3660e9d9835a746b4e86b4d68d6a6b40da6d1ab5b0738d5b606cd6366b0db171b356a0d9b1ad872cd9ac00ecc6b66c1ba1ad3a35a7435a6b46b4d681d39b1b0dacc6d8d839b4d875369b01b36366c36746ce0d999cd9b0736636703674b43666cd61b4d8d6c1b6668d6cd8d981ad33698d726d1ad3a01b638e71b4da1b39c0db1b1cb69b43730399b1b635c36c6c1ce35a366c35b1ad872b986d368d5a00
  decide +kernel

theorem part_llrllrlrrrrlrllrlrlr : start.l.l.r.l.l.r.l.r.r.r.r.l.r.l.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6b58d9b1c3a9b5b039726d33a43a6d8786b38d9c371b46b3680e5b1ad1cd8d6366c7381b1b38d8d99b60d5cd86cd366c0d9ad03666cdc35b06ccd9cc6d81ad369c730d969b35a339c6039696cd6c35a1ad61b638d63b31ad9c0e9726b4e35a701bb14d8e5a6c6cd8e6c3671b381b606b66c68d66cd8dc0db26ad395a80
  decide +kernel

theorem part_llrllrlrrrrlrllrlrl : start.l.l.r.l.l.r.l.r.r.r.r.l.r.l.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.r.r.l.r.l.l.r.l.r.l (by decide +kernel) part_llrllrlrrrrlrllrlrll part_llrllrlrrrrlrllrlrlr

theorem part_llrllrlrrrrlrllrlrr : start.l.l.r.l.l.r.l.r.r.r.r.l.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1b70f30e760
  decide +kernel

theorem part_llrllrlrrrrlrllrlr : start.l.l.r.l.l.r.l.r.r.r.r.l.r.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.r.r.l.r.l.l.r.l.r (by decide +kernel) part_llrllrlrrrrlrllrlrl part_llrllrlrrrrlrllrlrr

theorem part_llrllrlrrrrlrllrl : start.l.l.r.l.l.r.l.r.r.r.r.l.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.r.r.l.r.l.l.r.l (by decide +kernel) part_llrllrlrrrrlrllrll part_llrllrlrrrrlrllrlr

theorem part_llrllrlrrrrlrllrr : start.l.l.r.l.l.r.l.r.r.r.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1ad6c35b1c3a6d9839d9863a69b61d34db0766c6d0e9c9b606cd8da39c9b0d6b4d86cce66c039e471cd9b0c73972790dc9ce46d06d38d7386b60e71d3a0d99a6cd6339986cd8db0e71ada1b3700356b366c6b4366c6cd9b03acc6b66c6b03b2759b070753b34334e726d874e4db06cb66c6cd8359a6cd41ab66cc35b61d0ea76668035b66356b60e9d983d1873b232d9b1b61d3936c1ad9b0d731d0766356cc37501d4f53b32320
  decide +kernel

theorem part_llrllrlrrrrlrllr : start.l.l.r.l.l.r.l.r.r.r.r.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.r.r.l.r.l.l.r (by decide +kernel) part_llrllrlrrrrlrllrl part_llrllrlrrrrlrllrr

theorem part_llrllrlrrrrlrll : start.l.l.r.l.l.r.l.r.r.r.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.r.r.l.r.l.l (by decide +kernel) part_llrllrlrrrrlrlll part_llrllrlrrrrlrllr

theorem part_llrllrlrrrrlrlrl : start.l.l.r.l.l.r.l.r.r.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x79392ef48f06ea3c1cc39cbcc7073741cdb0dd072d1e4b79c0eb876706db03b586e59b6700d5ad8dc1ce3a741b9c668d5a6cd8cd980dcb91f41b5a3d40366eb614dca1ce70e70d98ec7653656e34d9837941d535ab437541ce70e700
  decide +kernel

theorem part_llrllrlrrrrlrlrrl : start.l.l.r.l.l.r.l.r.r.r.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1ec633cc7b183674c6b475b09ad9c638d9c71d8d6c1b0e99b97230d9ba4d86ce606e8d68e4d572b51ab539672874e6356cb4706daa369cc03b26da366c39b06d8db0da6d074e6b5c86e0e71b81ad9b1b0daa6e46cd86e39b5035a6ccd986d36366c6cd81ab536966ca356a72ce580db1cae4d6c5ce23a5c9ccdb1a0db46d395b281ab4e59a8d69b3364356ab51ace59ca00
  decide +kernel

theorem part_llrllrlrrrrlrlrrr : start.l.l.r.l.l.r.l.r.r.r.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x74d6c6cd8736c0d6b46cda6c1d535ab503ba386e8e0ec6e4ce4e71b4c1ad8dc399b1b360e9b1e636c0d5a9ccce586ccd366c673301d71b8e1d4d5b40d5cccd1b8d366e1b360754d57333500e669b4e61b3a6c36366b46cd9b01add0dd1b0db1b60d6cd1b986d4d6b4074db0dd0d8dc72d86d8e3a6c1b3670e9b580dd1c7a2739c3734707363a760d8d99a6cd8ce661b6368d6e1ad800
  decide +kernel

theorem part_llrllrlrrrrlrlrr : start.l.l.r.l.l.r.l.r.r.r.r.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.r.r.l.r.l.r.r (by decide +kernel) part_llrllrlrrrrlrlrrl part_llrllrlrrrrlrlrrr

theorem part_llrllrlrrrrlrlr : start.l.l.r.l.l.r.l.r.r.r.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.r.r.l.r.l.r (by decide +kernel) part_llrllrlrrrrlrlrl part_llrllrlrrrrlrlrr

theorem part_llrllrlrrrrlrl : start.l.l.r.l.l.r.l.r.r.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.r.r.l.r.l (by decide +kernel) part_llrllrlrrrrlrll part_llrllrlrrrrlrlr

theorem part_llrllrlrrrrlrr : start.l.l.r.l.l.r.l.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x7c70bd9ad904
  decide +kernel

theorem part_llrllrlrrrrlr : start.l.l.r.l.l.r.l.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.r.r.l.r (by decide +kernel) part_llrllrlrrrrlrl part_llrllrlrrrrlrr

theorem part_llrllrlrrrrl : start.l.l.r.l.l.r.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.r.r.l (by decide +kernel) part_llrllrlrrrrll part_llrllrlrrrrlr

theorem part_llrllrlrrrrr : start.l.l.r.l.l.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x753b0dd0e366c733d0cd69b33661d363a6d8079b0de26e4799356b33601ab6c6d8c73b307a30e99ba1cc78b719ad8d70371b8e1d36c01add198d99b38db8367039dd4640f671b386c6d9a764d6bc30361adb478b780e3b8e3a635840f5374d6b43d0d0cc7b8e63b318ec9987a1d49d4a0f1ecc5a44
  decide +kernel

theorem part_llrllrlrrrr : start.l.l.r.l.l.r.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.r.r (by decide +kernel) part_llrllrlrrrrl part_llrllrlrrrrr

theorem part_llrllrlrrr : start.l.l.r.l.l.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.r (by decide +kernel) part_llrllrlrrrl part_llrllrlrrrr

theorem part_llrllrlrr : start.l.l.r.l.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r (by decide +kernel) part_llrllrlrrl part_llrllrlrrr

theorem part_llrllrlr : start.l.l.r.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.l.r.l.r (by decide +kernel) part_llrllrlrl part_llrllrlrr

theorem part_llrllrl : start.l.l.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.l.r.l (by decide +kernel) part_llrllrll part_llrllrlr

theorem part_llrllrrll : start.l.l.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1accd35a9c6b4c359a6b4d3560ea635ab47518d6a746b53a1ad4e8ea741cad4d68d5a6a365ad626b45b8ae94d5a06b4d9b0d66d33541ad353598ea746b2d43599a74ad4d635a60d6a75035ad1a69ac6acd636656ac8d3ac6356acd1d1a0
  decide +kernel

theorem part_llrllrrlrll : start.l.l.r.l.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1ab999c8ce36ad9a1359ab61a731b58dc386cd8d9b0b93668d9b1b2d874eb09cdac06c79639c1b8b9359b346b365a86e1d36b08d5a6b1ab53a568375a039c3635a6ad5a466cd5ac8c56ad64d5a96ad22d359ab51689ad2b56a4d695b2d928cd695ab49ad2b969470ae56a5cae526d8b6c4ad9b169b62c46e1ab2d64d9695cad237051b86cd63398adac5a6a4d56a6cad651c6b365a3856b4d5a8e36a70a3c0d669acd36616cd5a89b568e46acd968db139872e4d8d66c35ab46d89b466d4b93582d669cb534da619359a6cd3585b4d5a23665ac9cb4d8b59a46ad365a89ab56a36a41c78ad4e58f4656a6b568b5390c6b4cb5935ad16d26b174b4c8d69ab3610
  decide +kernel

theorem part_llrllrrlrlr : start.l.l.r.l.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6d62d3639a68d669b34d616a6d2d1ab3596a36c4e68334d669ad33585a39a66b1b5a2da4d68e9a616cd3566b09ab4d5a8e90
  decide +kernel

theorem part_llrllrrlrl : start.l.l.r.l.l.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.l.r.r.l.r.l (by decide +kernel) part_llrllrrlrll part_llrllrrlrlr

theorem part_llrllrrlrrlll : start.l.l.r.l.l.r.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6d38ad69d33614d57528d6a57529ab50d5b398d6c29ad69d146cd66ad342b9d450d5accd15b58a72b51d2b94d86b363663a9d1acd682b59a6b3536614d674cd15b58a359acd35856ad668a752b940
  decide +kernel

theorem part_llrllrrlrrllrl : start.l.l.r.l.l.r.r.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1d2b94d68d69b0d66cd856b668a74ae51ad58b694d682d665acd1b4b9358b5a644d99a6ad358d985acd3669ac22d9a6c6ad4d8d9a16ccd8d665b3426ad668b56cd1136c656cd8d9cc29cab5b3451ab4d96c8b569acb5136b16d486ad9b1ad8535b638a3b15733663673829cab59b361416b359a2d6c4e9a2dac5b49b44e66b1cce616ad8d96a26b3668b5ac46b1acd3669ac2d66ad84dab1d2309ab94d68d69b0daa751ab6a535a0b569b1b346d2b94d5a395a9b045b58ada94d5a8e5a6c399a6ce615b334d9b1b30a6b5a2b6b146b662b6b14e56a0b695ca6ac6ad4d86b359a2d6d13968b6a574a6ad413669ac72b5396366c16ccd8d59ac6cd088
  decide +kernel

theorem part_llrllrrlrrllrr : start.l.l.r.l.l.r.r.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1b39c366c2b56b58a6b51cae53586e953aa356ad68a6b9414d9b1b615b363663a9d1b4e0a3a9c6cd86cd5856b4d8d98e574a6ad1ab4d829ccd3668ad669b363661435574e3ca9d4399cc29ab99d4e1b36146cd58cdae15e29cb92d46ad4d595a82b699ab358d5a9ab050
  decide +kernel

theorem part_llrllrrlrrllr : start.l.l.r.l.l.r.r.l.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.l.r.r.l.r.r.l.l.r (by decide +kernel) part_llrllrrlrrllrl part_llrllrrlrrllrr

theorem part_llrllrrlrrll : start.l.l.r.l.l.r.r.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.l.r.r.l.r.r.l.l (by decide +kernel) part_llrllrrlrrlll part_llrllrrlrrllr

theorem part_llrllrrlrrlrl : start.l.l.r.l.l.r.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6cad9b1b3614d5b28d56cd8d9b0a6ad9d14365b34d9689ad916ad6c6b4535aa0e6731cce615ab358d666b3429ad35b0ad6b451accd63671acc2b5a6acd614d6cd15d286cd8d96c3599ace1b2b64369ad1b34d96c0ae67386ce985acd4d98d6a6d1ab35826b4d6c2d66cd110
  decide +kernel

theorem part_llrllrrlrrlrrll : start.l.l.r.l.l.r.r.l.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6b4d8d5a9aad50
  decide +kernel

theorem part_llrllrrlrrlrrlrl : start.l.l.r.l.l.r.r.l.r.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6ad94da8d6c9b435b2746c6ad4da82d96d8da26d91b36366c6cd84db81b62e6c535b2365ad8d689b641b35a366c13666cc6ce36616ad4da35729b50da666ad536a08d7326d1ab5b1ad84d7321ab54da8d7326d05ad8d6c2d9a6ad84d9b588d6365a9b2d916b359a29ad5a2da4369b16cb98d5b226cd69ad11b1b3635b0b666b1b2d984da71ad9a235a09b4e3731c399d382d5a9ab1ad361ab6535a8d95ca6ad410
  decide +kernel

theorem part_llrllrrlrrlrrlrr : start.l.l.r.l.l.r.r.l.r.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1ad9368d5b4d89ad4356ca6d46b993682db16d27345b4b93627362d9ad136c8d8d69b45b35b09b39184d99b4e1b336705ab34d9a356a6b1ab53608e65ad5a2738e46b3568e935b1b41ab5a9ad44d6c8e65acd96c26ce3a4172b5358e5a6c359b3456d629cad46d62ba5396a09b8d2d99369c5ada3623666b1ab3536610
  decide +kernel

theorem part_llrllrrlrrlrrlr : start.l.l.r.l.l.r.r.l.r.r.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.l.r.r.l.r.r.l.r.r.l.r (by decide +kernel) part_llrllrrlrrlrrlrl part_llrllrrlrrlrrlrr

theorem part_llrllrrlrrlrrl : start.l.l.r.l.l.r.r.l.r.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.l.r.r.l.r.r.l.r.r.l (by decide +kernel) part_llrllrrlrrlrrll part_llrllrrlrrlrrlr

theorem part_llrllrrlrrlrrr : start.l.l.r.l.l.r.r.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x7336399b0ada9b1b5361b5358da6c14d69b34573398da6730a366c6cd856d4da37329b50da9c6d4e0a6b4d2b9c74e1d339850e66c6cb61ad4d68d69d0e656b4da06ad63a66c732e606c5acd4b671ce1ce3984d5b36366c2360
  decide +kernel

theorem part_llrllrrlrrlrr : start.l.l.r.l.l.r.r.l.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.l.r.r.l.r.r.l.r.r (by decide +kernel) part_llrllrrlrrlrrl part_llrllrrlrrlrrr

theorem part_llrllrrlrrlr : start.l.l.r.l.l.r.r.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.l.r.r.l.r.r.l.r (by decide +kernel) part_llrllrrlrrlrl part_llrllrrlrrlrr

theorem part_llrllrrlrrl : start.l.l.r.l.l.r.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.l.r.r.l.r.r.l (by decide +kernel) part_llrllrrlrrll part_llrllrrlrrlr

theorem part_llrllrrlrrrl : start.l.l.r.l.l.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b34d9a6b0ad66ccd14ea574a36a574a6ad0da71b3474e36a7056cd8d98e5729b1acd829b34e6730ad66ccd851b334d9ac6cc2b59b33614dac57528356ccd15b5a29cad474ae5361b3363569b1b30b59a6cb66135ac5b588b56ccd15ab59a29d2b940d669ac6d62ba53568d5a6a1b334e56a6c6cc0
  decide +kernel

theorem part_llrllrrlrrrr : start.l.l.r.l.l.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x738d9c399cc2b56a6c6b4d86ad94da8d5ca6d05366c6cd856ccd636746cc28d9c6cc74e367056cd8d98d5a9b1b360a6b366c2b59b33450e6731ccd856d4da35b29b50da9b46d536829b36366c2b671b386d339c147339c36730ad5b4a6d46ad4d86b994da8d5b58a6b505366c6cd856ce366369d1b38283669ac6acd8d6685ad356a26b59a2dac45acd3669b30b59ad84dac5c89cad4d63969ac355b8a6ad46cada535a82d65ac9cb4d2d69a44d9a6b1b4e36685acd3669ac22e5a9b1b346d62b94d5a3a5a6c16cb6635996b226b34d9a6b0b59acd110d9c56b668a6ad474ae535a1b2b66c6cd85356e28da7456b3668a6ae5074ad4d58d5a68d9a7335856d68a752b51ad668ae535680
  decide +kernel

theorem part_llrllrrlrrr : start.l.l.r.l.l.r.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.l.r.r.l.r.r.r (by decide +kernel) part_llrllrrlrrrl part_llrllrrlrrrr

theorem part_llrllrrlrr : start.l.l.r.l.l.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.l.r.r.l.r.r (by decide +kernel) part_llrllrrlrrl part_llrllrrlrrr

theorem part_llrllrrlr : start.l.l.r.l.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.l.r.r.l.r (by decide +kernel) part_llrllrrlrl part_llrllrrlrr

theorem part_llrllrrl : start.l.l.r.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.l.r.r.l (by decide +kernel) part_llrllrrll part_llrllrrlr

theorem part_llrllrrrl : start.l.l.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1ad4d8d698d726c5ab536835a6c5ab4d472e4d8b5a6c435a6cd1b34d65b035a66b4c6b538d6a61ab4d356356a6b46ad3506b35a35ad036c5ad6274d1ae9361b34d996c2d96c6b2d913a5b588d6b16b36689ad05ad8b6b44d68da5b26b4359b3615b366c29b58ba46cd5a2d66ad135a09b32d8e9d865b323665ac9acd2d9906b4d8b5a9d0d6d49b45ad362396c9b172e4d89ad62d6b44d68b65b589ad10d9a6ccb61acd8d996cc80d66b1ab4d6856b668b46ad3595a8d3a61ab4e5a36b15a9b2b98366c398d669b33585a359a6cd1b6334b99a466a6b359a8b40
  decide +kernel

theorem part_llrllrrrrl : start.l.l.r.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x7d1f21ce196ad4d69ad0e3273a2b65366cd15c8e5cf096ad63596a8ad6cd1432d59ac6d8b4b969a147c8f90de839c4b6a79396874d68ea6ad41b4da1365dc275728d9b4d682d66b1ab4d6846cbce1378a74e56874d5a8e9ab505d5a366b46cd821b35a366b41b5a1734db0b6935b3466c3ad474e175a29acd63566b0cd6b460ec39c3640
  decide +kernel

theorem part_llrllrrrrrllll : start.l.l.r.l.l.r.r.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6cd366c2d9b1b33613a5b35a235a96cd8d9b09ada43699b1ad38e616b4cd98d9b16b4d09ab668b669acd846b3668b66c6ccd84e5ad620cd9b1b3361b2d63656c86cd8d9ad05b36366c3666b1b2d9839b1b35a09b3363669b30cd96cc6cb646359b2d1ab4d96c83366c6d3361b2d98d95b21b358d69b36061b4e0
  decide +kernel

theorem part_llrllrrrrrlllrl : start.l.l.r.l.l.r.r.r.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6b4da35a6c395b29ad46b64da0cd69c6e4e1b2b68e5b89b41b36366c1366731b336616cd3668d69ac6d3608d69b1ad361ad4da35a6c19ad9368cd96d89ad0d973626d1b1b366c4db0d826cd8d99cc2d9a6cc6d36369b04366d89c6d8c6d2d66c4dc8d9b49c1ad366c356b1b3606d8ada3969d0e5b269b358e39b0d0d69ad1ad4d681b4d8d9b0d5a9ad1b5360d6999b4cc6b4d8d8d699b01b1ad9368d726d0d5b4a6ad46b64da0cd96cd89b46cd9b1386b62e94d6c8d96b3689b906cd68d9ad06366731b3636616b536369b0d5a9ac6b5360835a96ab561ab52d66b10
  decide +kernel

theorem part_llrllrrrrrlllrr : start.l.l.r.l.l.r.r.r.r.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1b4d63670d6a6b46d360b56a6b46b5361ab6535a8d5a9ad04e66c6b33985b34d98d66c6cd823666c6ce3985b4d8da6c35a9b1b4d826cd3668b666c6cce610d5a9ad46b535a1ad935a2d6a6b41cb6c4da3635b26c6c369b3586d86c66b69368d81ad38e635a6d1b4c35a6b46b4da1ad362d69ad01b1b36398d69b46ce0d69c66d4d86b64da38da660d9a73361b3398d66d1b30360d9b1b60
  decide +kernel

theorem part_llrllrrrrrlllr : start.l.l.r.l.l.r.r.r.r.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.l.r.r.r.r.r.l.l.l.r (by decide +kernel) part_llrllrrrrrlllrl part_llrllrrrrrlllrr

theorem part_llrllrrrrrlll : start.l.l.r.l.l.r.r.r.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.l.r.r.r.r.r.l.l.l (by decide +kernel) part_llrllrrrrrllll part_llrllrrrrrlllr

theorem part_llrllrrrrrllrl : start.l.l.r.l.l.r.r.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6b4d3698d69ad1ad360b5a69ad31b362d9a44d9a6b3616cd8d66c2366c6d33616ccd8d69a6cc26b58b59b344399b1b31ad35a369b0726d363668d726c66b4d831b34d99b30b59b1b34d98471ad363698d9b16b4d8366c5ad361ad362d9b10d66cd1b363596c0c33669b34d619acd8d96b0c6b668b66cd11acd8d996cc355ac6cad990d9ac6cd681acb66c359a66d323366b1cd6193669b33585acd8d69b308d99b1b363668726b4d98d65b231ab66c2d9a6b3610739c1c8
  decide +kernel

theorem part_llrllrrrrrllrrl : start.l.l.r.l.l.r.r.r.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6cb6335a70d9c5cc5b633630d9b1b3683635a6c6b361ad36335a9ad06d4f2370363699c9cb6c4da39b2706d35a35a9ad074d63a66b4c39b1cd81b34d98d69b46cd83596c9acb5906c395a96d3634da68c6b4b67173311b4d6a365ad41b1cb4d68cd69b18d9a6c5b34d8d8c3c9d1ce066cd634e6c34e96cd89b436c6c72c6d6366c19acd9a3b18d9b60d0d5a9ab51ad4d5a835ad931ae5a61b636d0356a6b46b535a1cb64d68d35a6c686b4b58d6972d236c7360360d96d26d2d690
  decide +kernel

theorem part_llrllrrrrrllrrrl : start.l.l.r.l.l.r.r.r.r.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x72
  decide +kernel

theorem part_llrllrrrrrllrrrrl : start.l.l.r.l.l.r.r.r.r.r.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b4d8d6a6b50
  decide +kernel

theorem part_llrllrrrrrllrrrrrl : start.l.l.r.l.l.r.r.r.r.r.l.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6e62d96b6135d88d6c366ac5acd9689b2da439b1b85b4d89ad8b669b611ad986b9c2d9a6b44e5ad6235b036c6c35b1b45ca9ad8b66c47662d5ac4d7486ce2d936c6c5b388d66d173326b58b66c41b4da369b41b4e0e5b49ad1ad39c1b62b5ac539728d96d26b41b31cba4d8d8d726b4366c5b389ae46c72db1368d8390d96d26b46d34dc1ad63566b50e6d0d68d96d26b41b3635b06b58d66b436c366d86c35b45ad8c9cb6b11ad63569ad0db0366c6d360d9b1ad81ccd8d98d69b31b4d8364d69b1b361cb94d68d69b06cc0
  decide +kernel

theorem part_llrllrrrrrllrrrrrr : start.l.l.r.l.l.r.r.r.r.r.l.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1cb939b439b470d9ac5b35689cb6472da4da68366b1b360d96d26b46b4e6874b5b1372368db1ad686c6c1b3635b0366c69ad398e66c1b4e1b3636635a6b46b4d8398356a6b46b535a1cb6935a2d5a9ad072d935a335729ad4369b3586c6c67368d8d8c1ad3398d69b46d30d69b46b4d1b4d8b5a6d00
  decide +kernel

theorem part_llrllrrrrrllrrrrr : start.l.l.r.l.l.r.r.r.r.r.l.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.l.r.r.r.r.r.l.l.r.r.r.r.r (by decide +kernel) part_llrllrrrrrllrrrrrl part_llrllrrrrrllrrrrrr

theorem part_llrllrrrrrllrrrr : start.l.l.r.l.l.r.r.r.r.r.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.l.r.r.r.r.r.l.l.r.r.r.r (by decide +kernel) part_llrllrrrrrllrrrrl part_llrllrrrrrllrrrrr

theorem part_llrllrrrrrllrrr : start.l.l.r.l.l.r.r.r.r.r.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.l.r.r.r.r.r.l.l.r.r.r (by decide +kernel) part_llrllrrrrrllrrrl part_llrllrrrrrllrrrr

theorem part_llrllrrrrrllrr : start.l.l.r.l.l.r.r.r.r.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.l.r.r.r.r.r.l.l.r.r (by decide +kernel) part_llrllrrrrrllrrl part_llrllrrrrrllrrr

theorem part_llrllrrrrrllr : start.l.l.r.l.l.r.r.r.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.l.r.r.r.r.r.l.l.r (by decide +kernel) part_llrllrrrrrllrl part_llrllrrrrrllrr

theorem part_llrllrrrrrll : start.l.l.r.l.l.r.r.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.l.r.r.r.r.r.l.l (by decide +kernel) part_llrllrrrrrlll part_llrllrrrrrllr

theorem part_llrllrrrrrlrll : start.l.l.r.l.l.r.r.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1ad8ad9b1b3614d5b28d95b34d9b0a6ae50d66b456cd8d9b0a6adb146d2b66c6cd85356ca0d69b3615b58a74ad46b668ae535686cd8d9b0d9b1aad436c6d82b66c6cd85acd66b09b8b910
  decide +kernel
