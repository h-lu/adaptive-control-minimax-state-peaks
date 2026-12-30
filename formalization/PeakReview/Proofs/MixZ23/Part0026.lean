module

public import PeakReview.Proofs.MixZ23.Part0025

/-! Mixed root zero, proposed leaf ranks 21656945 through 21679418. Every instruction is checked by kernel reduction. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M0

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrrlrllllrrrrll : start.l.l.r.r.l.r.l.l.l.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x74cce4e71ce1ce3703599ad3686b359c1ce369b40d69b1b398d9b06cda39b0e0f2c6b6366c35b1ada06ae671b235a6b46cd9c0395ce370e9c61accda6359ad30d9c6b635a06cd36731b34366c6cd86d81d99b26cd8d9c0ecb1ad35a35cc039c738738dc1cce3666cc39b1b1e381cce6366c359ad1b336701b2d3b26e30e671b31b670e71b01b363366c6c35b19b3630e746e83666b4c72d98636666cccd1b3336718738da6b41accd998d99acc366e01ce370e9c639b1b1e3c1d8d8e780d69ad1ad399686b4d68d69ad06d368d6c6b6036731b361b33670d9c7381ad4d66b0da6ad437035b8ce46b4e369c35a66b4e0d9c6b635a06cb4e71b8738e0d99ad31b35987335a6b400
  decide +kernel

theorem part_llrrlrllllrrrrlr : start.l.l.r.r.l.r.l.l.l.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x76cb435cb919b8b4e786e1ce380e39d396b8e830e5bc2e46e3366366e61c78dc381e2e4f1788d9b0e59ce8dc3a7461b358dc371ac6c35a6b46cd86b635a39c01ba733a74074e59bc33660e59e2e46b7073b0dc3718e9d866dc36370770e9b0dc03e980e5c9d2e91acda36760d9d1acd6c0ce91ab97239e1b86b36c366d819ad35a072e939748d746b3686b35d06b9c13a5e49d2ea46b35b0d66b60d66b46b35b037383a700
  decide +kernel

theorem part_llrrlrllllrrrrl : start.l.l.r.r.l.r.l.l.l.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.l.r.r.r.r.l (by decide +kernel) part_llrrlrllllrrrrll part_llrrlrllllrrrrlr

theorem part_llrrlrllllrrrrrll : start.l.l.r.r.l.r.l.l.l.l.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1e3b60e36636c74ba1e3d81d6c374370395a6b46cd8b93686b4d68e65a6b41ae635b0d9b1b3603c6b1b87370dc1b335a39b0dc6ad873a06ccd698d9b306cd98d9b30d69b46b635b00e9e38d8ec71cec0d5a9b1ccd4e701ab716c8d96c6b539c1b33635a66b40357a3ad838dd861e2d9c4e399b6383966d8b1d6c383996ce26b46ccd986cd8b66c4dc8db1c6cd8db007a370e3718db361cb86f075b0db60d835a66b5386d335a703666ce1cce706cd399b0d9b1ccd8079c71bb0c770d4e70ed86c74ec03e8b1ad3639a6c35a5ae46b3539a00
  decide +kernel

theorem part_llrrlrllllrrrrrlr : start.l.l.r.r.l.r.l.l.l.l.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1d4e69ce1d8d361ad38d9cc3672c76380e59e3638de861ad38da70d699ad38369b1ad8d7300eadc66ec306d99b26cd8d9b00f34cdd1366c738770d8dd01d99a35a6c6d361ad2d9cc3696cd8075356e33c40
  decide +kernel

theorem part_llrrlrllllrrrrrl : start.l.l.r.r.l.r.l.l.l.l.r.r.r.r.r.l.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.l.r.r.r.r.r.l (by decide +kernel) part_llrrlrllllrrrrrll part_llrrlrllllrrrrrlr

theorem part_llrrlrllllrrrrrr : start.l.l.r.r.l.r.l.l.l.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6f91d396b936831f20
  decide +kernel

theorem part_llrrlrllllrrrrr : start.l.l.r.r.l.r.l.l.l.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.l.r.r.r.r.r (by decide +kernel) part_llrrlrllllrrrrrl part_llrrlrllllrrrrrr

theorem part_llrrlrllllrrrr : start.l.l.r.r.l.r.l.l.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.l.r.r.r.r (by decide +kernel) part_llrrlrllllrrrrl part_llrrlrllllrrrrr

theorem part_llrrlrllllrrr : start.l.l.r.r.l.r.l.l.l.l.r.r.r.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.l.r.r.r (by decide +kernel) part_llrrlrllllrrrl part_llrrlrllllrrrr

theorem part_llrrlrllllrr : start.l.l.r.r.l.r.l.l.l.l.r.r.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.l.r.r (by decide +kernel) part_llrrlrllllrrl part_llrrlrllllrrr

theorem part_llrrlrllllr : start.l.l.r.r.l.r.l.l.l.l.r.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.l.r (by decide +kernel) part_llrrlrllllrl part_llrrlrllllrr

theorem part_llrrlrllll : start.l.l.r.r.l.r.l.l.l.l.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.l (by decide +kernel) part_llrrlrlllll part_llrrlrllllr

theorem part_llrrlrlllrlllll : start.l.l.r.r.l.r.l.l.l.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x6d8cd6c5363a67631b0d9b15b38a6cd1ad35a2b66c5366a0cd9c56a6d1d8ad4da1ccb4d8cd9b16a6c686365b26ccd986cd86cb64d99b308d9a9d8c6b4e706b5b0ad9b14d9cc3b15d8a6cd419ab536356a6c366c5a9ad1c72d368c31b2d36676330b65a6ccd984399729b1d1ad368b66c4d68d686cd8e36717326b46d066acd8d9c5a6b0d99ab360de0c6d3369a35a66b4d82d666b4c6ad9446b635b0b66c4d5a399a366c6cd85b3626d8b6711ae60d9b16cd89ad1ad8738e70b66c4d9c5b388d9b03366c5a6b46cd8b4d9c5a86ce2d35a366c5a732d06cd69ad06399b1ccd86b4d8d5a6c16b4d8d69b0d996cc882
  decide +kernel

theorem part_llrrlrlllrllllrl : start.l.l.r.r.l.r.l.l.l.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_llrrlrlllrllllrrll : start.l.l.r.r.l.r.l.l.l.r.l.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6ccd98d99b360d35ad60d99b31b3366c19d683b1b34c76360d669b36366c1aecc1b334d9b1b360cecc1d8d8dad1b03666cd86ccd9b066ad6359ac31b4d8cd9c61ad63639b0e6c6e06b36366c366c73360d359ad1b66c0d9b1b361b36366c19b360d69ad91b361b61ad35b233c0366c3666cc6ccd985d86ccd98d96cc2e1b634dc51b336366c6cd82e8d99b1b36366c1636c66d8c1b3366365b30b5b1b6139c5cc8e6c71b638366c6cd86cd8d9b05b3639d09b4da2da6d11b363b0d9b1d806cd839c6c6b5368d66d0d86d363636a6d1b06b358d66a1ce3639b1b0d9a6c6cd4d8366c0
  decide +kernel

theorem part_llrrlrlllrllllrrlr : start.l.l.r.r.l.r.l.l.l.r.l.l.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1b4da34cda6c58da6c365b31b2d986c9b61b2d98d6cc33c1ce64e6836716ce26b46b61ad98db0d35a6d13666a39c678c0d9b0da6c56ce29ab51ad98d6c8b8d6a6b458e69a8732e5363a369b16cd89ad1ad81b38366738c6cd8e71b06ad98d6a1b3399a35a6c6b4d8366c0
  decide +kernel

theorem part_llrrlrlllrllllrrl : start.l.l.r.r.l.r.l.l.l.r.l.l.l.l.r.r.l.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.l.l.l.l.r.r.l (by decide +kernel) part_llrrlrlllrllllrrll part_llrrlrlllrllllrrlr

theorem part_llrrlrlllrllllrrr : start.l.l.r.r.l.r.l.l.l.r.l.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x735a6c3b1b360d9b46cd83669ac6b351b58d6a1b35a366b50366b46ce31b35a346e70d86d68d6366b46c36cd86e700d69b0e66d8c731d3b0ec6366c6b3606cda2cda6c5366c366b6471acd6a2c6cd81b360d96c9b336c6d861acd6356b06cb64d99b30d9b03666b661b33561d63ac1b6635b0e70765a3635b3361c3666cc7346b3683ac6cd87662c6b36358d66c6ac06b4d86cd4eb1d835b1ad8730d6ad19ad66c31b5b0e61d8ceb14d9d20d9b0763a3366369b46cda1a6b36366c360d69b0e9d19b31b34da9a10
  decide +kernel

theorem part_llrrlrlllrllllrr : start.l.l.r.r.l.r.l.l.l.r.l.l.l.l.r.r.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.l.l.l.l.r.r (by decide +kernel) part_llrrlrlllrllllrrl part_llrrlrlllrllllrrr

theorem part_llrrlrlllrllllr : start.l.l.r.r.l.r.l.l.l.r.l.l.l.l.r.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.l.l.l.l.r (by decide +kernel) part_llrrlrlllrllllrl part_llrrlrlllrllllrr

theorem part_llrrlrlllrllll : start.l.l.r.r.l.r.l.l.l.r.l.l.l.l.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.l.l.l.l (by decide +kernel) part_llrrlrlllrlllll part_llrrlrlllrllllr

theorem part_llrrlrlllrlllrll : start.l.l.r.r.l.r.l.l.l.r.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_llrrlrlllrlllrlrl : start.l.l.r.r.l.r.l.l.l.r.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6b35a359ad0d9acd682d9b86b61395a72b946cd8b4d9b16cd886d3569cad416b358d69b38b4366b508dc785a6b6366b0e6ad682f4710e59b2e46e4b5a8db385b21acd68d672d05b36a366ad5a0dc6cda09b362d9366c5b362366c5b26cd8b66c4367169b362d9c46cd8b9366c5b3620b5a6cd8b472d366c5a1ad3568d69cad0474e8e9b582de1359ad1acd61acdc5a3b85a6b66c2f105b4e8da6b5820
  decide +kernel

theorem part_llrrlrlllrlllrlrr : start.l.l.r.r.l.r.l.l.l.r.l.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6cb68d96c8dc5ad1ae2dc4359ad1cb8da5c82d9ad586b4cd66e2d06b8d9b504d9b16c9b34d68b66c46d362d9366b45b3621b362d366c5b362366c5b26b4d8b66c416cb4d9b168d969b362d0d69b38b472d366c5a08ec5a6d38d6c6b60bc435c5ab91b2d91accd968d9b16c86e62d6a36b85b48d6b616b5c46e8b7105ad363969d2d0d69b46b4d683666ab665a1ad3367169b362d026b362d9b13b16d88dac5ad89ae90d9cc5b26b4d8b66c46cd8b64d9b16cd882d5a6b62db11b362d3a5c86cb4d9b168d969b362d04798b4e66b63685d20
  decide +kernel

theorem part_llrrlrlllrlllrlr : start.l.l.r.r.l.r.l.l.l.r.l.l.l.r.l.r.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.l.l.l.r.l.r (by decide +kernel) part_llrrlrlllrlllrlrl part_llrrlrlllrlllrlrr

theorem part_llrrlrlllrlllrl : start.l.l.r.r.l.r.l.l.l.r.l.l.l.r.l.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.l.l.l.r.l (by decide +kernel) part_llrrlrlllrlllrll part_llrrlrlllrlllrlr

theorem part_llrrlrlllrlllrrl : start.l.l.r.r.l.r.l.l.l.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_llrrlrlllrlllrrrllll : start.l.l.r.r.l.r.l.l.l.r.l.l.l.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6e3639b82e66cd84d9b1b361b36366c1738e708d9b1b63705acd9cc26cd8d9b0d9b1b360b6738439c6e16d989ad8d9b0d9b60b9c6e11b8db0e782db361366c6cd86cd8d9a1738e708399b6386bb186b3968f85a766c2f1034
  decide +kernel

theorem part_llrrlrlllrlllrrrlllr : start.l.l.r.r.l.r.l.l.l.r.l.l.l.r.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1b36366c366c6cd83371b86e36d04d9b1b361ad3635a6c19b36366c366c6cd8236c6d1ae473361b36366c356c8d6c6d1b40d9b1b361b358d9b066cd8db1b609b363668d66c6cd83366c6cd1b36366c11b4e35a8db0d9b1ad1b2d46ccd6036d1b6c1e36c178db439e09ce3639c6b4366c738d68336d1b66c1b636d811bc2d36d869c86d9ac36cd836d46d6b40cdb61b66c1b8db504e71ad1b35a1d3a35a3a746b419ccd8d9b0e6731d3398235b636c19e709b366c6cd8336cda180d8
  decide +kernel

theorem part_llrrlrlllrlllrrrlll : start.l.l.r.r.l.r.l.l.l.r.l.l.l.r.r.r.l.l.l.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.l.l.l.r.r.r.l.l.l (by decide +kernel) part_llrrlrlllrlllrrrllll part_llrrlrlllrlllrrrlllr

theorem part_llrrlrlllrlllrrrllr : start.l.l.r.r.l.r.l.l.l.r.l.l.l.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1cb99b82d5b362366c738d9b419b38e71cd830d9c6cd9b066ccb673846d8d8e66d8db034d9b1b369b41836ce16e51adc6c2db3611b71b0b5b8e23666d36c39b05cb9b46e0833a6d86b58d72d04d6ce26b946b71b0b6cd8472b66c4d5b3623671cce6c19b3399b821d33725c8d6cc9b51b66c2db384173a3a6d608
  decide +kernel

theorem part_llrrlrlllrlllrrrll : start.l.l.r.r.l.r.l.l.l.r.l.l.l.r.r.r.l.l.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.l.l.l.r.r.r.l.l (by decide +kernel) part_llrrlrlllrlllrrrlll part_llrrlrlllrlllrrrllr

theorem part_llrrlrlllrlllrrrlr : start.l.l.r.r.l.r.l.l.l.r.l.l.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x764ba36ce16d9c236cd85ad991cb9c6e0b5b8d84359cb474ba36ce17920b74736c1399cb46e53a36ce16e486cd68d9cb4173d08d9b86e172f189b3366c35b30b5b1b446d8db436c6db033671ce39c1366c6cd86cd8d9b066cda366d8306cd8b4da716ce23c6e1b85b989b3366c366cd82d6d1b106b663667368d8dc0d6c6b35a069b92d366c5b362396e3616d9c26cd8e6e0b9c6e10d69cae51b92d371b16cd883a6b7186d366b030
  decide +kernel

theorem part_llrrlrlllrlllrrrl : start.l.l.r.r.l.r.l.l.l.r.l.l.l.r.r.r.l.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.l.l.l.r.r.r.l (by decide +kernel) part_llrrlrlllrlllrrrll part_llrrlrlllrlllrrrlr

theorem part_llrrlrlllrlllrrrrl : start.l.l.r.r.l.r.l.l.l.r.l.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6cd3635a38d9b1b85b360d66cd8d61b361b3366c6cc38359b36361c6ccd9b0b6c1d98d9b0d6cc60d9c6d866cd8b6c46cd9b0d9b0d9c366c6d861b3636c38da6c5d88d9b1b31b361b361ad98d9b0c0d399d2e4369b1726cd8b46cd8d6336c6c61acd8bb0d9b17435b3619acd8c1b32db1395b62366c6d866ce3b0c366c5d89b38bb11b363a3366746066d60ecc6c6b668b1d366c3b14762cec53666b1d21b36366366c6cd8336d8d8366c6cc6cd8d9b05e9c0d66cd8d986e86ccd9b1b30ce83666cd8d9867661b3366c6cc2e8759a3635b3361606ccc6b59a2cd9b36163a67628ec57629d2e50d9a6cc6cd616ce626ccd9b0b66c6cd8476335b1d81acd366c2db1b135b316b5a23a676380d0
  decide +kernel

theorem part_llrrlrlllrlllrrrrrl : start.l.l.r.r.l.r.l.l.l.r.l.l.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b336366c6cd833ce0d9a6cc6b6366c1760d6ccd61b1acd99b30d8359b34d61b1b3366c6cc2e87663635b3460d9b1b361ad8d9b05ce1ad8d9b0d9b42dc1b36366c3666cd83370d9b1b361b3366c19c1b36366c366c6cd83399d8db0366c6cd86b6366c16dd0366c6cc6cd8d9b066d69b41b36366366c6cd833b300d9635b1b31b3685c6cd8db0b1b33666cc38d99b36161b34d66cc2cd9b1b361635b319ad9a286cd8dc2dc6c4d9ac6d85b3636c23719b36370369b361b3617339c26b358d9b0b66c6cd846d8e399b1d8068
  decide +kernel

theorem part_llrrlrlllrlllrrrrrr : start.l.l.r.r.l.r.l.l.l.r.l.l.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6cce8cd9c5c8d9b1b361b361b386d6c368c35b361cd866cd8b91b34d8d9b1b360d9b0d9b1b31b361835b616b6c46ce35b0ce66d846ccdb0ce65b62366c6d8726ce36c30336e1395c9ab47338cd711b38b93665a36cc6d19b338c1ae5368db3616d62356d89adc47336c2e5b6106788
  decide +kernel

theorem part_llrrlrlllrlllrrrrr : start.l.l.r.r.l.r.l.l.l.r.l.l.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.l.l.l.r.r.r.r.r (by decide +kernel) part_llrrlrlllrlllrrrrrl part_llrrlrlllrlllrrrrrr

theorem part_llrrlrlllrlllrrrr : start.l.l.r.r.l.r.l.l.l.r.l.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.l.l.l.r.r.r.r (by decide +kernel) part_llrrlrlllrlllrrrrl part_llrrlrlllrlllrrrrr

theorem part_llrrlrlllrlllrrr : start.l.l.r.r.l.r.l.l.l.r.l.l.l.r.r.r.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.l.l.l.r.r.r (by decide +kernel) part_llrrlrlllrlllrrrl part_llrrlrlllrlllrrrr

theorem part_llrrlrlllrlllrr : start.l.l.r.r.l.r.l.l.l.r.l.l.l.r.r.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.l.l.l.r.r (by decide +kernel) part_llrrlrlllrlllrrl part_llrrlrlllrlllrrr

theorem part_llrrlrlllrlllr : start.l.l.r.r.l.r.l.l.l.r.l.l.l.r.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.l.l.l.r (by decide +kernel) part_llrrlrlllrlllrl part_llrrlrlllrlllrr

theorem part_llrrlrlllrlll : start.l.l.r.r.l.r.l.l.l.r.l.l.l.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.l.l.l (by decide +kernel) part_llrrlrlllrllll part_llrrlrlllrlllr

theorem part_llrrlrlllrllrl : start.l.l.r.r.l.r.l.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6cd8d9a6c369b1b4d83a6369b1ad361acd8d69b07235a6ad91b4e1ad4d6c8e436731b1cd9b0e68e61acd4e6366c69b38c73606b4d8733636399e31cc356a6c6ce2b994e70366c1ad365b30d5b31ad4356a6ccd986cd80d66c6b4da1ad916ad64d6a26b64da8b5b26d11ab4da3995ca9b360d9b16b4d8e0e4d9b16ad36386b2d9b11a3666cc6ccd9a1d31b33663666b4c3902d66c6b4d86ad645ab5935a89ad935b22d69ad11ab5363656a9b0d9b1732b54da0cd9a5ab53686b2d9b118d96c9b2d986cc6cb64d96c886d38ae54da6d16d388d99acd86b5865ad98da29b2d98d5b30b65b26d104
  decide +kernel

theorem part_llrrlrlllrllrrl : start.l.l.r.r.l.r.l.l.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6b36359ad0d9ac2d6c6d13669ab4d86cd685b35a35b08d6b0d66b46b39686b35a359ad05b8d9b0d9b09b38b4e5728d9b169b6362d9b10d59b1b38b4e57282d69ab1ad3671686b4d69ab046b3c6e85a0db1b16ce26d8e2d9c46d1b3668db0b6c6c4d9acd86d85b3636235e2b02
  decide +kernel

theorem part_llrrlrlllrllrrrl : start.l.l.r.r.l.r.l.l.l.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_llrrlrlllrllrrrrl : start.l.l.r.r.l.r.l.l.l.r.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6cd8d66b4366b60b366cd86d858d9a6cd86b5865b3668db0a359ad1cb369686b358d66b4169b35a366b4369b35a0b1b32d395a8d9b16a6d362d9c4366c72b4e5683c7683359b1ad3997286cd359b0690
  decide +kernel

theorem part_llrrlrlllrllrrrrr : start.l.l.r.r.l.r.l.l.l.r.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1acd68d96c6cb50d66b46b35a0b366b47335a1b36366b4163956a9ab46d362b69c539c673286cd8b95ca6b1c19b362e65ca6b1c3665b36230dc5ad1cb8b5c46ba3395c8dad873869cb8c1d2e3696a36ce16b9472e70b6e105a6d38d96a35c9ad1ae2dc4366b474cdc9682d1b366c35b0b366c6d85366d1a6d368c366c6cd86d8d9b05b86d366c366c2e1ad359b30d635a6b661a0d6c6c5b389ce2e646d86cd6c366c2d9b135b31b45b63688d99cd8d80e5366c5b3626ce2d9c46e46cd8dc2d9b135b1b616b6362399b6381b32e5395a3a366c5b3626d38b6711ad81a0
  decide +kernel

theorem part_llrrlrlllrllrrrr : start.l.l.r.r.l.r.l.l.l.r.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.l.l.r.r.r.r (by decide +kernel) part_llrrlrlllrllrrrrl part_llrrlrlllrllrrrrr

theorem part_llrrlrlllrllrrr : start.l.l.r.r.l.r.l.l.l.r.l.l.r.r.r.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.l.l.r.r.r (by decide +kernel) part_llrrlrlllrllrrrl part_llrrlrlllrllrrrr

theorem part_llrrlrlllrllrr : start.l.l.r.r.l.r.l.l.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.l.l.r.r (by decide +kernel) part_llrrlrlllrllrrl part_llrrlrlllrllrrr

theorem part_llrrlrlllrllr : start.l.l.r.r.l.r.l.l.l.r.l.l.r.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.l.l.r (by decide +kernel) part_llrrlrlllrllrl part_llrrlrlllrllrr

theorem part_llrrlrlllrll : start.l.l.r.r.l.r.l.l.l.r.l.l.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.l.l (by decide +kernel) part_llrrlrlllrlll part_llrrlrlllrllr

theorem part_llrrlrlllrlrll : start.l.l.r.r.l.r.l.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1b2d9b0d995ad32365a9b32b594359a6cd3661acd3666cc0d9a6b1b2d46b365a86cd668d6b340e9d86c6cc6b3635a366b435ad1ad68366c6cd874e81b361d8ec36366399d26b635b06b53a740d9b06b536366c3c7865d8ec323556a738cb99906ccd35b1ad874e874e8d8366c3666c6cd8e99a14d9a6cc6b4d8d9b06b4d996a80b569b32d645acd99b0a6b4d6366ac1ad968b59b2d44d6c6b6073a3358da763b06d360d3669b31ad4d8da9b0635ab516cd96a23669b3636619acd366c6cc29d62eb104
  decide +kernel

theorem part_llrrlrlllrlrlrl : start.l.l.r.r.l.r.l.l.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6b5368d69b836c66b629ce4733a5368335a6c71ad4d86b4da368d69b46c18d99a6cd8dc616ccd98da6c6cd8235a399b1b31ad4e98d69b0726b4d8d9b0d7271b1ad4d8391ab666c2d669b336611b4366c6732c6b63366c46cd8cd9b163a66d8c1b2d68d96c8d66732d1acd8b6416b4d68d6c35a6b46b435a6c6b35a1ad368d66b0272e936369b0d9b45b362762ec46d8b5b135c82e9726d1ad361ab4db1748d9b169cb411cb5ac61d8cd6c539c8d5d29b43666cd8b1ad8cd9b11ad8cd9b163a676303365a9ad1ad1cb5c4da361ad35a359ac356c9ad1ad063a6d86c6cc72e936369b05b4d8d9b0ec5d26d1ad3608d76302
  decide +kernel

theorem part_llrrlrlllrlrlrrl : start.l.l.r.r.l.r.l.l.l.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_llrrlrlllrlrlrrrl : start.l.l.r.r.l.r.l.l.l.r.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1d8d8d6cc58e9b361d8a3b16762c6ccd63a4366c6d871b6362db06cd9b0d9b0d99b361c1b366c363666cd85d83b31b361ad9a380d9c38d9b6166cd8b1d8cdac61b58b35ac58d9d286cd8b6367168d9b1b619b363630e6c6c5c6d362e1b366c3359b618198d9b61b3358763b06d635b0d87663635b3463a6cd874e83a6cd87629b36c3666b01b3626ce94db1ad835b1a74e835b319b366c29d366c3b1874cec539a83650e96d626b635b06b634e741d98d8d6cd163a6cd87630e96762c72e906cd8674ae94d68d6a7634366b459acda2c74cdac61d8b36b16367283931d3b0d8d98ea5d29adb0d6c1ad8d3a7603664db1a6c73a34733a5368d6a6d8c190
  decide +kernel

theorem part_llrrlrlllrlrlrrrr : start.l.l.r.r.l.r.l.l.l.r.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1ad8d9b0e7439d1b0e95d8a6cd8e472e936c6b60392d69d3a1d36c361d2bb14e6a3574a6d8d06c936669b635b0dc39d1a1b361b8cd635a9d3a1d8cd828e746c6cc6b4ec68d69b065d336366356a6b46b4e60c9b4cd8e99b16b4c2d996b1b362d9910
  decide +kernel

theorem part_llrrlrlllrlrlrrr : start.l.l.r.r.l.r.l.l.l.r.l.r.l.r.r.r.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.l.r.l.r.r.r (by decide +kernel) part_llrrlrlllrlrlrrrl part_llrrlrlllrlrlrrrr

theorem part_llrrlrlllrlrlrr : start.l.l.r.r.l.r.l.l.l.r.l.r.l.r.r.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.l.r.l.r.r (by decide +kernel) part_llrrlrlllrlrlrrl part_llrrlrlllrlrlrrr

theorem part_llrrlrlllrlrlr : start.l.l.r.r.l.r.l.l.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.l.r.l.r (by decide +kernel) part_llrrlrlllrlrlrl part_llrrlrlllrlrlrr

theorem part_llrrlrlllrlrl : start.l.l.r.r.l.r.l.l.l.r.l.r.l.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.l.r.l (by decide +kernel) part_llrrlrlllrlrll part_llrrlrlllrlrlr

theorem part_llrrlrlllrlrrl : start.l.l.r.r.l.r.l.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b8cd98d9b1b361a6b58d6c3436c6c39d19b31b3635b1ad86c1b360d9a6cd1ab66c1b34d9a35a835a65ac9ad8d6c362ec761b146ccad6536c6d86c5d3a34a1b3366366c6cd83666cc6ad9a036c6cd866d8d9b431b3639a6c1ad35a1b36366c366c734d8366c1b35a369b0d9ad1c86cd68d9ad0d8ec761b0dce1b47386ccd8d8db1b0e780d69ad0d9b1b361b1b58db0d86e70d8d8d9cc6d8db01b360d69ab646d361ad365b220b666b1b33b1d861a6ccd98d9b1b3431d8b6c46cce9d1a6cc3359a6cd36618dac6b51b35a81b36366c369b1ad360cda6c6d361b3635a6c18d9ad1b386cd688d9b1b636c361b363636731b066d36366c356a6c72d4d831b35a364d9ab5104
  decide +kernel

theorem part_llrrlrlllrlrrrl : start.l.l.r.r.l.r.l.l.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6e2d4dc5b2366c66a72f10d66cd8b46b5366c5b3620b66d1b33686cda366d04d726c6d361ad8b64d723b16d89b416b4da35a6c35a6b472d35a08d7630db19b29ce4733a53986cd8b535b16cd88d9b19cca74cec419ad363635a6d1b0d671ad1ad3635a09b363718d749b1b4d82d9b1b361cb4da35a6c11ae90d66b46b35686b35a359ad05b8d9d0d9b826ce2d3568d9b16cd89b62d9c43569b1b38b4e65ca0b5a6b1ad365a1b3635a6b046b586cb58d9b16a3666b1b362d9b10d66cb46cb5a365b20b66b586b4d8d6b06cda366b581366c5b36274bb11b62d6c4d686cd8b5366c5b362369b16c9ad68b66c416cd8b4e968db169cb435a6ce2d1ab4d9b1682359dc2d02
  decide +kernel

theorem part_llrrlrlllrlrrrrl : start.l.l.r.r.l.r.l.l.l.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_llrrlrlllrlrrrrrll : start.l.l.r.r.l.r.l.l.l.r.l.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1b3366c3366c58d6cc6cd86cd9b0c366cd86c7336c2c76366c35cc60d9b19b32d1b3636c364d9b1b186cd8d8cd9b16c366c6d361b361b3636c303938d9c59ccb1b36c3366c61b362cd9b16366ce19b36c306ad358d9b16c8d9969cad1b363633598198ec6cd86b6366c1b36358db1ac1d366c3b1b60d9acd86cdb01b3359ac34d9b1b3618ec6cd86b63435b361b1b366c361d6366c3ac6cd806cd89b63366c639b61d30e99d8c7360d9b1b6166e3629b368cd9b461b3366c2cd9b1b6163ac66b58c0d0
  decide +kernel

theorem part_llrrlrlllrlrrrrrlr : start.l.l.r.r.l.r.l.l.l.r.l.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1b3633958dc7361c9b3630dc6c66ce2c6cd9b0d9c366d860d96b1b362d46cb56366c6c66cd8833359ac6cd8b51cacd6366c66cd886ccd5a35a6c6cb5058d9b19b3631e4d876366c35ac636ce1ce606cd8ad9c5366c35b1ad866b6368a6e337181b326cd8cd9c53672366e19b3629cd9c36c60d995ca9ad46e362b66c536719b38a0d0
  decide +kernel

theorem part_llrrlrlllrlrrrrrl : start.l.l.r.r.l.r.l.l.l.r.l.r.r.r.r.r.l.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.l.r.r.r.r.r.l (by decide +kernel) part_llrrlrlllrlrrrrrll part_llrrlrlllrlrrrrrlr

theorem part_llrrlrlllrlrrrrrr : start.l.l.r.r.l.r.l.l.l.r.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1d336c63ce1ce0e6cd87631b36c366c0d9b166cd8a6d8cd9b186b63366c58e9b361b630366c4d6c67329ce70e9876336c53b87306cd8cd4d9b19b362366c67329ad8e6366c6066366ce1b36c1d3a1d8db0d874d9b0ec6c366d86b360dad874e1ad9a366cd806b4d89cd8ec6d835b1b361b83b19b631cd1d366c3b18e60d943b8729ad98d6c1ada366c3a741d8d35b18db361d8d9b03a6cd8762c6ccd6369ab01b363689ccec539a8e5ca6d8d6c0d9b19b362c76366c36c61d8cd6c536b61d283649d3b0d8d98d99b1b3586d635b306b66366c39d0366c4db1b61b1ce8d1cce98d6c6cd839a9d3b01a0
  decide +kernel

theorem part_llrrlrlllrlrrrrr : start.l.l.r.r.l.r.l.l.l.r.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.l.r.r.r.r.r (by decide +kernel) part_llrrlrlllrlrrrrrl part_llrrlrlllrlrrrrrr

theorem part_llrrlrlllrlrrrr : start.l.l.r.r.l.r.l.l.l.r.l.r.r.r.r.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.l.r.r.r.r (by decide +kernel) part_llrrlrlllrlrrrrl part_llrrlrlllrlrrrrr

theorem part_llrrlrlllrlrrr : start.l.l.r.r.l.r.l.l.l.r.l.r.r.r.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.l.r.r.r (by decide +kernel) part_llrrlrlllrlrrrl part_llrrlrlllrlrrrr

theorem part_llrrlrlllrlrr : start.l.l.r.r.l.r.l.l.l.r.l.r.r.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.l.r.r (by decide +kernel) part_llrrlrlllrlrrl part_llrrlrlllrlrrr

theorem part_llrrlrlllrlr : start.l.l.r.r.l.r.l.l.l.r.l.r.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.l.r (by decide +kernel) part_llrrlrlllrlrl part_llrrlrlllrlrr

theorem part_llrrlrlllrl : start.l.l.r.r.l.r.l.l.l.r.l.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.l (by decide +kernel) part_llrrlrlllrll part_llrrlrlllrlr

theorem part_llrrlrlllrrlll : start.l.l.r.r.l.r.l.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6b5cb6c63b16d8866b93a399cc6cdb0cd9b1831d97388e750b5b66c3366cd863b316d9b0860e9d69d099e36c33a7613b1d1b1d9c3b38360e719e3c31ad69b0f389b991b0370dd16766c3b360d8d6cb646b4e6cc187635b433a7584ed361b9c61b1d69b436cd83701c0
  decide +kernel
