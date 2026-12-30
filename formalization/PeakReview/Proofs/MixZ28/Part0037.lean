module

public import PeakReview.Proofs.MixZ28.Part0036

/-! Mixed root zero, proposed leaf ranks 26484848 through 26507275. Every instruction is checked by kernel reduction. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M0

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrlllllrrlrrll : start.l.r.r.r.l.l.l.l.l.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6ce71c6d30dc5a766c38ec761b0366c6cd86d363961cd8d9b1b3606b34d69ad0d9b1a6cd8e7039b61ad34d6c6d01ae6336366c3665b1ad606cd8d9b0d66c366c6cd8d9b035b1ad1ad8d686ce370d99b81b639b0d6c6d1b63680e67316c6cb61b4d8da6c3366c7360e67386b3580366d68ec3b1b986cdb036c71b4e0dad1d86cd9c7383b06d8e367339c1b600dd859b66c3c3561b33635a36c731ce0d99b361ad986cc6cd6366c6cd80d9b1b33635a1b4da3666cd86cd80d9b1b1b361b5b0dc3b1e06b35a366c731b36035a6c69b361b334d986acd4d5a6a06b6cd87369b41b36366b41b36398d9c359ac1b366368d6a6d00
  decide +kernel

theorem part_lrrrlllllrrlrrlrl : start.l.r.r.r.l.l.l.l.l.r.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6b66c6cd8399b366c0eb1d9683a7661ba0e746c6b626ce8dc366731b3606ccd8d9366cd8733981b36364d9b1b20d99b361b38d9b06d99b30d6ccd981ad69b0d6cd8d83a766076668d9b61b37036ccd86cd8d9b0366cd8733b1c1b398da7380dc6c6cd8dc1b8dc366c6b606cd8d9b0db1d86e0d9b86cd86d8ec3b1d800dad366b4370da61b8b366b661b4d6c1ce1b3666c35a6cce71c0e700
  decide +kernel

theorem part_lrrrlllllrrlrrlrr : start.l.r.r.r.l.l.l.l.l.r.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6cd98d9b0d9b1cd8366c6cda0d66c6cd86cd8d8d9b06d68d6b640ec6d86cd8d6c366c6d81da6d1b4d81d8d9b61b360db46cd8d9b0366c7361b3639c0366c6cda1b36366d06cd68d9ad81b358d9b0d9b1b8dc0d9b2d986d366cc06d8db0d9b1ad1b3635a0ed368da6d036c6d686cd8d9b0d9b1b3606d9b1ad86cd8d6c00d969b636c3639b1b361b06e2e7139b1b361b1b368d9ad0d80
  decide +kernel

theorem part_lrrrlllllrrlrrlr : start.l.r.r.r.l.l.l.l.l.r.r.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.r.l.r.r.l.r (by decide +kernel) part_lrrrlllllrrlrrlrl part_lrrrlllllrrlrrlrr

theorem part_lrrrlllllrrlrrl : start.l.r.r.r.l.l.l.l.l.r.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.r.l.r.r.l (by decide +kernel) part_lrrrlllllrrlrrll part_lrrrlllllrrlrrlr

theorem part_lrrrlllllrrlrrr : start.l.r.r.r.l.l.l.l.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1acd4d69b360e760d6c9c39b347584d99b31b361b366366c1b636c1b3366c3666cd9b03b1da073b0d6c6b46b635b03b36366c0ec6cd8d8d9a1d69b00da9b366e19b4c0d6cc7469b2b549b50d67326ccd9b0d6cc356a6d4359a46e9c6ac6c84
  decide +kernel

theorem part_lrrrlllllrrlrr : start.l.r.r.r.l.l.l.l.l.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.r.l.r.r (by decide +kernel) part_lrrrlllllrrlrrl part_lrrrlllllrrlrrr

theorem part_lrrrlllllrrlr : start.l.r.r.r.l.l.l.l.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.r.l.r (by decide +kernel) part_lrrrlllllrrlrl part_lrrrlllllrrlrr

theorem part_lrrrlllllrrl : start.l.r.r.r.l.l.l.l.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.r.l (by decide +kernel) part_lrrrlllllrrll part_lrrrlllllrrlr

theorem part_lrrrlllllrrr : start.l.r.r.r.l.l.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6ed14bd98bb3618dc8676cd8e6c1c72d9b1b360f3076633ce361c0e1add160c
  decide +kernel

theorem part_lrrrlllllrr : start.l.r.r.r.l.l.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.r (by decide +kernel) part_lrrrlllllrrl part_lrrrlllllrrr

theorem part_lrrrlllllr : start.l.r.r.r.l.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r (by decide +kernel) part_lrrrlllllrl part_lrrrlllllrr

theorem part_lrrrlllll : start.l.r.r.r.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l (by decide +kernel) part_lrrrllllll part_lrrrlllllr

theorem part_lrrrllllrlllllll : start.l.r.r.r.l.l.l.l.r.l.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrllllrllllllrl : start.l.r.r.r.l.l.l.l.r.l.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6cd63672e0db1b582d9b84d9b1b361b36c17388e9746d9b0b6ce11b662d728d738d85b71b086b3a5c8e5c7662f24173a36c6d609ccf25c8e9d1b670b6cc4366b46ce5a0b71d3a10e674ba1d3a37316b506cd63672e05b8e7426ce9c399b536836c6cd82d9b846d9b0b5b388e5cce6c19ae66e08d6cd866ad9b11b38d9b360d3666ce7060e9746dc6c2db3846d98b728dce3616e71b0833a6d86b58d6b4135cc9ad46dc6c2db3611ad9b135b388e5b39c19ad9b821ccec9748ea746d9b0b6ce105ce8db1b5820
  decide +kernel

theorem part_lrrrllllrllllllrrl : start.l.r.r.r.l.l.l.l.r.l.l.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1ab4d5a35c6732e4395b1cad1ccd8e36716cd80d69ad1b62d6c86b4d68dc66ae40d39b135a6b46ae4d5a1ab4d5a3665c9b32e41b4d8d6a6b50d69ad1ad935b2069b62366c6c746e362d9b073366c6c366e0d9b1b36366c1b606cd9b0db0e66e16cd835b387339c1b366c36d806b6c33665b62366c6cd86cc6ce36c30d99d871b38bb11b363668d9b0dc6c366cd86cd87406ce1b636c3a5b621b362e4d9b172366c6b471ad8da3839c6c5b361b6362d9b06ccd9b1b0db0d9b1ad9b06d0356d89ab646ccdb0ce66d861b32db13665b48d9c6d871b38db0c0d98d6d1cba40
  decide +kernel

theorem part_lrrrllllrllllllrrr : start.l.r.r.r.l.l.l.l.r.l.l.l.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1ad35a3716b435a6b46e33568399d2da1b4d8db16b502dc4d69b1ad35a1ad35a35c9ad06ce6366d36817235d19b32e46d8db0e70d98d9ce186d8d8e366c5c8d9b1ad9b06cd86d8d8da381b6c2d6e2399ad866b5b08d6d866adb11b336c34d99b6181a6ce709ab93568e5d19ae8c3665c9b32e46db0d8cd99c60d6a6b46d9b0b6ce11adc4d6c8e5b616b6c20cdb10
  decide +kernel

theorem part_lrrrllllrllllllrr : start.l.r.r.r.l.l.l.l.r.l.l.l.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.l.l.l.l.r.r (by decide +kernel) part_lrrrllllrllllllrrl part_lrrrllllrllllllrrr

theorem part_lrrrllllrllllllr : start.l.r.r.r.l.l.l.l.r.l.l.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.l.l.l.l.r (by decide +kernel) part_lrrrllllrllllllrl part_lrrrllllrllllllrr

theorem part_lrrrllllrllllll : start.l.r.r.r.l.l.l.l.r.l.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.l.l.l.l (by decide +kernel) part_lrrrllllrlllllll part_lrrrllllrllllllr

theorem part_lrrrllllrlllllrl : start.l.r.r.r.l.l.l.l.r.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrllllrlllllrrl : start.l.r.r.r.l.l.l.l.r.l.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6b3a5d23a7523a70b99a4d9cb4733a5c86d68d6b416ce74239c696d9b09e38e62f1e1ce11b6662db1c738474b999396a86cd9a7360dad0d6c9b41b1d98bc939c7385ce39c236cd85b6709e3c39c2e7873843969b8e2d9c474b939c69738d883672d1b366c6e06b37168d69b2e40d0e9b5274dcc46d4dac46e4e85b33989b6662e71c7384db363617636c3b1d8235b3345ce3639c343a96ce349cb5436b346d9b06d686b64da0d60
  decide +kernel

theorem part_lrrrllllrlllllrrrl : start.l.r.r.r.l.l.l.l.r.l.l.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1ad38e65b0d69a9b370e8355a6d36835a6b8c6d350d3a71ac356c6ad1ccd8e371b1c1acb63665b0d731c6cdc381ad35a3745b88d69ad1ae337181c9ae8e5c835a66b46cd9c3366c1b4d5b435b3619b39c06b4cd63a733981ce38d8b58d9b1b1b3869b33983559ab341b3a33a7186cd9b0cd9b0d99b3619b60d6ce1b336c1b3666c3367380d6cc66b61ad9c335b06b670cd73835b3619ae700d9b1b85b39c26d8d9a366d0cdb1b361b3611b36370db1b61ad4738d6a06ce362db1b13666cc66cd8d8db1ad830d9a7361b638d63a6d1ad00e6c6c6e380
  decide +kernel

theorem part_lrrrllllrlllllrrrr : start.l.r.r.r.l.l.l.l.r.l.l.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6e2d68e71b1a6cd8c366c66ad1ccdc36639c6c70365b46db0b6d846cb5a3716da20cd9b84d69ad1b8cdc61ad35a371b19b8c1d3a36c5b48d69b46da2db1066d88d9b1b3616cd86cd8e6c2db06ce366c6cd0e5ad8366c6cd8d9b066ce701b366c3366c3666cd866cd835b361b335cc1ccd9b1b0e5b601b36362e71ce136c6cd86cd85b4db0e6c2366c6c6d8db0d68e9d1ad03671a5cce709b3636363366c6cd86cdb046b4db0db1c6b1b4da35a01b8e3c46cd8dc2d8d9b1b170d99b1b6366c19b39c1b6358d9b60b66c0d9b1b3616d86cd8e6c2d86ccd9b1b0cd9ce0d9b1b6366c19b39c039c6c5ce3626cd8dc2e6c6c46b4db1721b39c2e66e1366d873616cdb0e6c236c71b4da35a39c6b4036660
  decide +kernel

theorem part_lrrrllllrlllllrrr : start.l.r.r.r.l.l.l.l.r.l.l.l.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.l.l.l.r.r.r (by decide +kernel) part_lrrrllllrlllllrrrl part_lrrrllllrlllllrrrr

theorem part_lrrrllllrlllllrr : start.l.r.r.r.l.l.l.l.r.l.l.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.l.l.l.r.r (by decide +kernel) part_lrrrllllrlllllrrl part_lrrrllllrlllllrrr

theorem part_lrrrllllrlllllr : start.l.r.r.r.l.l.l.l.r.l.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.l.l.l.r (by decide +kernel) part_lrrrllllrlllllrl part_lrrrllllrlllllrr

theorem part_lrrrllllrlllll : start.l.r.r.r.l.l.l.l.r.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.l.l.l (by decide +kernel) part_lrrrllllrllllll part_lrrrllllrlllllr

theorem part_lrrrllllrllllr : start.l.r.r.r.l.l.l.l.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1b358d9ac366c2d9c6cd86cd84d69cb91cb939721b35a35a72e416ce5c8e9c72e4366b46cd6823969b39c2db10d9ae1b87316cdb0d9b58371b8272e4d96c8e5ac8d72742da6d1b2d91b4da365b21b397239c72e411ad39696cd883656cd89b38d2d9b61b846ad39996ce21b32ba746d1a4d5acd20b5c6ce1b3616ccd9c366c26b35a359cb90d9ad1b35a0b66c6ce706cd8d9b0472d366e16e21b368d9b58371b82d9b1b36c1b39c13971cb91cb68d96c86b35a359cb905b34da6d0da6b46b4d68366c6ce9c08e5a6e39c2e6c41b362d9b1366c6e16cd8dc2359b38b50e71b16cd8d89b636b439b0b6c6cd86cd846ad39c6e16ce204
  decide +kernel

theorem part_lrrrllllrllll : start.l.r.r.r.l.l.l.l.r.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.l.l (by decide +kernel) part_lrrrllllrlllll part_lrrrllllrllllr

theorem part_lrrrllllrlllrll : start.l.r.r.r.l.l.l.l.r.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6cd63672c35ac6cd60b4d9b1b361b4d6c168e5c6d8b691b62d68d6d85b7086b35a359e4ba4169b3968da66d8ba4366b46cd682d0e672da1b4d8dc5ad06cd63672e05c9b398d9b4d8366c6cd82d1b6c2d72396d85adb08dd19ab91b39c34e5d860e9746d9b0b6cc46d98b5a8d6cd85b66c20b7135a6b46db0b711ae4d68d7616e886cf25c8e9c6d9c2dc905c8366d1b859cd8d8b1acd68d66b4369b5a0b4dac6cd68736161b58d9ac39b0b94d9b61cd85a359d2e472cecc5e486cd68d672d05e3d09b35a3672d0dac6b5a0b502
  decide +kernel

theorem part_lrrrllllrlllrlrl : start.l.r.r.r.l.l.l.l.r.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrllllrlllrlrrl : start.l.r.r.r.l.l.l.l.r.l.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b5a366b439b0b5369b587385a35a6ce2d9c474b9371b16e3621acd8d69cae5074db0f416b4e5728d69b38b6710db1b35a0f462359ad1ace5c86d8dad05b39d09b35a366b4366d82d9c4738d8bc939c7385ce3708e71ce1766278f0e70b9e1ce10d5a6ccb6646ab939996e3620d9ac6b39686b6359ab40ce5a6e362d9b11e4b939c6e1738d886b4d5a8d69b32d941ad8d6b0da6b6060
  decide +kernel

theorem part_lrrrllllrlllrlrrrl : start.l.r.r.r.l.l.l.l.r.l.l.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6cb5a3745ba23716b46e337460e5c7662e91cba36b85b620b6c4da6c6e2d91ad35a3716e21b3968e674b905c8d9b1b85b1cd8d8b86cd8d9b0da6d82d9ce0db1b361b3616cdc06cd8e6c2db0d9b1b85b0d9b1b1b36366c1adb06cd8d9a369b60cd9ce01ce362dc6c4e6c6c5cd8d88d69b62e4371b1738dc26cda39c2d9b1b846b4db19d881cb1b362d9b139b1b16e362399b36366c0dc6c5b3626cd8dc2d9b1b846cce71b1b360366c5b3626cd8b66c46b39686e362d9b1371b16e362359d8b90350
  decide +kernel

theorem part_lrrrllllrlllrlrrrr : start.l.r.r.r.l.l.l.l.r.l.l.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x72e36c5d2396d1b6c2db10d672d1ace9720b93672d1ccda5c86cd68d9ad05c8d9b16cd89cd8d8b71b11acd68736362e371b1636c6cd86cd85b361b36c39b0b6c06cd8b671366c5b362366b0d9b16cd89b8d8b66c46b39681a6cd8b66c4d9b16cd88d9ac366c5b3626cd8b66c46b3968365729b38b6646b61b38b664d9b16cd88d9ac0d0
  decide +kernel

theorem part_lrrrllllrlllrlrrr : start.l.r.r.r.l.l.l.l.r.l.l.l.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.l.r.l.r.r.r (by decide +kernel) part_lrrrllllrlllrlrrrl part_lrrrllllrlllrlrrrr

theorem part_lrrrllllrlllrlrr : start.l.r.r.r.l.l.l.l.r.l.l.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.l.r.l.r.r (by decide +kernel) part_lrrrllllrlllrlrrl part_lrrrllllrlllrlrrr

theorem part_lrrrllllrlllrlr : start.l.r.r.r.l.l.l.l.r.l.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.l.r.l.r (by decide +kernel) part_lrrrllllrlllrlrl part_lrrrllllrlllrlrr

theorem part_lrrrllllrlllrl : start.l.r.r.r.l.l.l.l.r.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.l.r.l (by decide +kernel) part_lrrrllllrlllrll part_lrrrllllrlllrlr

theorem part_lrrrllllrlllrr : start.l.r.r.r.l.l.l.l.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x6cd8dc2d6c6d1366b46b4d686cda16cd68d9ad0d9b08d69b362d90db1b5873616cd8d6c26b4e5a35a72e436b1b5a0b66b46cd686d8dad046b4d9ce16d883665b326e362dc6c46cd586ccb67139b1b173636235a6ce2e502d6c6c5ad3689b6366b439b0b66d873611b395a1b3635a2d9ac6b44d66b46b35a1b36c16cd8d9b0d9b608d66ce2d06cad9936716ce236c36716cd89ce362dc6c46cd5a04
  decide +kernel

theorem part_lrrrllllrlllr : start.l.r.r.r.l.l.l.l.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.l.r (by decide +kernel) part_lrrrllllrlllrl part_lrrrllllrlllrr

theorem part_lrrrllllrlll : start.l.r.r.r.l.l.l.l.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.l (by decide +kernel) part_lrrrllllrllll part_lrrrllllrlllr

theorem part_lrrrllllrllrllll : start.l.r.r.r.l.l.l.l.r.l.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6
  decide +kernel

theorem part_lrrrllllrllrlllrll : start.l.r.r.r.l.l.l.l.r.l.l.r.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x74b36c58e96762e0e59d2c6d335ac60d9c5c6ce2e1ae638d9b16c1b62d8d9b170ec6c6b62d80e6c6c36738366c59b362c6d8b635b16c1d8b8d6c5c3a5c762e06ccb63665a366c5b1b362d8366c5b1b362d86cd8b6366c5b01b6361b7035ac66cd68c6ccd6b0d99ac1b36366b0dac6b606d8dc35cc66d83b1b361ae63703b19d1ad8ce86b5a38d6b4701b3636c1ba70762e36c670dac66b58c3699ad631ad8d9b0366e16d86ccdc2e6c1b98dc35b361b81ad8cdb0d6cc66d83a6cd8762e0366c6c3cc0
  decide +kernel

theorem part_lrrrllllrllrlllrlr : start.l.r.r.r.l.l.l.l.r.l.l.r.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1b362cd9b16366c71b362d835b166cd8b1d8d8d6c5c0d5a6ad1b3633665a1b32e3665a366c71b362d80d98e6c367166ce2d1b362d8d9b16c1b362cd9b16366c5b1b362d81ad35a3569ab43569ab46ccb4d99681b26e0ec6c6b98b874dc6c36c670762e36c5c366c6c6ad1b35a381b38db0e371b16d8366cd86cd86ccd9b0d8366ce1b873370b9b06e6366c35b386e01cd8d86ce706cd8b63666c5b0ec6c6b66360db171ad98b874d9b0db170366c5b61b362d1b3636c38d9b1b186e362db0d9b16e0d9b361b1b336c3603670db80
  decide +kernel

theorem part_lrrrllllrllrlllrl : start.l.r.r.r.l.l.l.l.r.l.l.r.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.r.l.l.l.r.l (by decide +kernel) part_lrrrllllrllrlllrll part_lrrrllllrllrlllrlr

theorem part_lrrrllllrllrlllrr : start.l.r.r.r.l.l.l.l.r.l.l.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1b3396366d86cd8366c6cc6b6366c0ec59ad8b1cd8ec5872ce963699b358c0d9b361b60f0e966d8b1b633a586d8ce96366c6d8c1b362cd9b1636c6c6b62c36c59ad8b1d2cdb1606cd8db070d9b61b3586d8d6cc1b635b0e741d8b36c58d6c6ad1b35a30db19b35a31b36c3666b01b363619b358d6b18d6cc6cd835b1b361d3a0ec59ad8b1cd9b0ec586cd68cec58d99ac6d620d9b1b430d9b1b31b635b074db0dc1cb3a58da66b58c3666d8c6b63906cd8da1c6ccd6b18d6c7235b1a73a0e966b62c74b3b161ad8ce96399b4c0d9b1ad831b636c370d9b0da5b589b36346b634e9b60364cd6c69ce873a361d2ba535c8d726d8d6c06cc60
  decide +kernel

theorem part_lrrrllllrllrlllr : start.l.r.r.r.l.l.l.l.r.l.l.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.r.l.l.l.r (by decide +kernel) part_lrrrllllrllrlllrl part_lrrrllllrllrlllrr

theorem part_lrrrllllrllrlll : start.l.r.r.r.l.l.l.l.r.l.l.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.r.l.l.l (by decide +kernel) part_lrrrllllrllrllll part_lrrrllllrllrlllr

theorem part_lrrrllllrllrllrl : start.l.r.r.r.l.l.l.l.r.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6
  decide +kernel

theorem part_lrrrllllrllrllrrll : start.l.r.r.r.l.l.l.l.r.l.l.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1ccd98d9b61b3360d6c6cd86b635b3039c6d8b1cd9b0e9b3606b396359b6380d9b46e0e71d3a0e59d2c6ccdb1873366366e1ccd81b62e35b163a6c6d8d83966d8b1cb8ec5c06cd8dc1ce39d0399b361b335b06b6635b33606e635b30e9d06b35a3a36c674366c6cd872ce61ad9b0e59ac0d66c6cd68e1b3363666c6b406b4d68d69ad0dac6b3583a1b63568d9ad18d99b36361b335835b61acd86d8db3036c6e1ad8b6c1d8d9b0d731b3606b35a3b0db1760d6c6ad1ad68e0366c6d0d6d3680
  decide +kernel

theorem part_lrrrllllrllrllrrlr : start.l.r.r.r.l.l.l.l.r.l.l.r.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1ce36c58e6cd874b839672c6ce358db18366c66ccb86b98d9b0d9ce1c1b638d6c58ec6cd86d8e0371c371ce0db166cd8b1d3636c6c1d2cdb1639b361d8b0732e3996366e1c6cd8c367171b38b1ae638d9ce1c06ce1b370366c6ad1ad8d5a86cd8d9b1b360d9b1b36366c073366c6c3671ad0e66cd873366c6c06d8dc35b31b83b1b368e706b66366c0ec6cd86d8ce86cd8d9b0e59cc35b361cb35806b395ca395a6ce2d990d9b5a0db074d9b0db170d9b1b1ab46b66c356a0d9b1ab46cd68c6ce366c6cd8366c6b66c0366ce19b61b366c2d86e635c35b386e06d8dc35b319b60ec6cd86b66336c036b1ad35687361c0
  decide +kernel

theorem part_lrrrllllrllrllrrl : start.l.r.r.r.l.l.l.l.r.l.l.r.l.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.r.l.l.r.r.l (by decide +kernel) part_lrrrllllrllrllrrll part_lrrrllllrllrllrrlr

theorem part_lrrrllllrllrllrrr : start.l.r.r.r.l.l.l.l.r.l.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1b36366c36c6ce60db1ad874db039672c6d8d636c61ccd98d9b61b3360366c6e0db0d9b1b31b398d9b06b6366c36c6b6074b36c58db361d2c36672c6ccd8da606cd8dc1e0d9b386cd9b06d8d6cc1d36c3706d8d5a366b46366c6b66c1b36363568366c6b1b635a1b3669b0d99b3635806cd8d8746cd9b0d99b0db31ad9836c6b661ce8366b466d8b1b34d8d5a35b31ab506d8d68d6b18d66cd8d86ccd6035b1b0c36c6b61d3a1ce8d86ccd98d99b1b30d9b1cc6d8d6c06cd871ad8d9b0db1b60e9b61b0da672c6ccdb187336635b1b36035a6c31ad8b5b13b16d88e97626b90da6b1b49b3666c359b05ad8b66c4d6c5ad88335b16a6d8b6c474b6c4d74874b6b1366c6cd82d69b635b0460
  decide +kernel

theorem part_lrrrllllrllrllrr : start.l.r.r.r.l.l.l.l.r.l.l.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.r.l.l.r.r (by decide +kernel) part_lrrrllllrllrllrrl part_lrrrllllrllrllrrr

theorem part_lrrrllllrllrllr : start.l.r.r.r.l.l.l.l.r.l.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.r.l.l.r (by decide +kernel) part_lrrrllllrllrllrl part_lrrrllllrllrllrr

theorem part_lrrrllllrllrll : start.l.r.r.r.l.l.l.l.r.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.r.l.l (by decide +kernel) part_lrrrllllrllrlll part_lrrrllllrllrllr

theorem part_lrrrllllrllrlrll : start.l.r.r.r.l.l.l.l.r.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6
  decide +kernel

theorem part_lrrrllllrllrlrlrl : start.l.r.r.r.l.l.l.l.r.l.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1b4d8d9ad0d69b46cd68366d1ce36b0335a6d1ad61ad35a366b41ccd8da71b606365ad1b2d91b335a366c66cc1cb63972396b46cb6419ad35a35a6b435a6ad1ab4d5a0d9a6d35a1ad358d69ad030d69cd8b90d69ad1b35a1ad35a366c1b3635ad0da6c6cd681c9ad4d68d9ad0d6a6b51b35a0da6d1ad686b4da366b40e46b6335636c66cd8d0e99b2c734e9c8365ad1b2d91b2d68d6c66cc0e4d5a6ad1ccb8d99686ccb36658d966cd8b606b4d68d69ad0d69ad1ab4d5a06cc1b363635726ae51ad35a80
  decide +kernel

theorem part_lrrrllllrllrlrlrrl : start.l.r.r.r.l.l.l.l.r.l.l.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1ae9368d9cc3672c6b660d6a6b51b3661ad9368d9ac0d9b1b0d6c5b36272d6c46cd9b072d6c4dc8d9b3606ad99356cc8d9b360d996cd89b2d9c46cd9b01b36370366cc6cd8e61b634da6b607398e58e9ce4366b1b3636606cd8d872cec58d99d2c36672c733660d6c59b362c74e35b161cb35b1639674b0366c6d80d9b1b1cb93972366b40
  decide +kernel

theorem part_lrrrllllrllrlrlrrr : start.l.r.r.r.l.l.l.l.r.l.l.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1ab664d5cc8d9b30d96ce26b646cd9835a6b46cd686b535a366b40d9c3665b3626ad991b35a1b38b66c4d65b362366cd81ad4d68d9ad0d5b326b51b35a06ce0e9b31ad8b1b93a6cc1ace58e9ac1b3633568d6c66cd8c36c69acb1d34db1c81b386cd8b366c58d6c66cd8b0db166cd8b1cb36c583569ccb46ccd99686ccb36658d9b19b38b80d9c0db19ae4d5a8d9b40
  decide +kernel

theorem part_lrrrllllrllrlrlrr : start.l.r.r.r.l.l.l.l.r.l.l.r.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.r.l.r.l.r.r (by decide +kernel) part_lrrrllllrllrlrlrrl part_lrrrllllrllrlrlrrr

theorem part_lrrrllllrllrlrlr : start.l.r.r.r.l.l.l.l.r.l.l.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.r.l.r.l.r (by decide +kernel) part_lrrrllllrllrlrlrl part_lrrrllllrllrlrlrr

theorem part_lrrrllllrllrlrl : start.l.r.r.r.l.l.l.l.r.l.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.r.l.r.l (by decide +kernel) part_lrrrllllrllrlrll part_lrrrllllrllrlrlr

theorem part_lrrrllllrllrlrrl : start.l.r.r.r.l.l.l.l.r.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6
  decide +kernel

theorem part_lrrrllllrllrlrrrl : start.l.r.r.r.l.l.l.l.r.l.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1ad4d6b0d5a9cb58366b61b35b03369b46d61ad35a36b06cdb0e71b5818da66b631b4cd6c61ccd98d9d3072e4d9b16c8e5c9ad8b66c419ad35a366c66cd8c3566ac6d8d35b1835a6b46cb646b4d68d96c83436c71ab935a369b0356a6cd61ad4d6a1ad35b0d69ad41a6b4d68db0d69ad1b60d9b1b586d368db0391b398e6c35b1b36366c0d96c9d336c61b398d9cc0e4d66ac7393a706b358d9ac1ad35a35b19b3630d66b1d336c606cc1b3636397272e51ad35a80
  decide +kernel

theorem part_lrrrllllrllrlrrrr : start.l.r.r.r.l.l.l.l.r.l.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1ab94d9ac35a6b4356a733586ad4e6b0366365ac9ad91ad86b3963672c1ad35a35b0d6a6b51ad81b3835a6d8d9b06d35b0e6d06ce68e730e6b1b36366c06e386b396366b0d6cc6b6343699acb1ce636c706ce58f272c0db1b0371c74da3972371b40da73686e361ad4d68d69ad0736361ad4d68d69b3435a9b46b61ad4d6c0d9b1b07368e70d9b0d9b1a6b6366c1b4d366d80e6c6c35a6d8d6c1b36c39c1acd63a6b0d6c6b63606cd8d81b363636c6d1cb91ce35c80
  decide +kernel

theorem part_lrrrllllrllrlrrr : start.l.r.r.r.l.l.l.l.r.l.l.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.r.l.r.r.r (by decide +kernel) part_lrrrllllrllrlrrrl part_lrrrllllrllrlrrrr

theorem part_lrrrllllrllrlrr : start.l.r.r.r.l.l.l.l.r.l.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.r.l.r.r (by decide +kernel) part_lrrrllllrllrlrrl part_lrrrllllrllrlrrr

theorem part_lrrrllllrllrlr : start.l.r.r.r.l.l.l.l.r.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.r.l.r (by decide +kernel) part_lrrrllllrllrlrl part_lrrrllllrllrlrr

theorem part_lrrrllllrllrl : start.l.r.r.r.l.l.l.l.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.r.l (by decide +kernel) part_lrrrllllrllrll part_lrrrllllrllrlr

theorem part_lrrrllllrllrrlll : start.l.r.r.r.l.l.l.l.r.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrllllrllrrllrll : start.l.r.r.r.l.l.l.l.r.l.l.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1cad3568d9b19b32d0d9966ccb1b363366c5b035a6b46e2d686b4d68d99ab40d363569ac6ad356872b4e568d9969b32d06b34d69ad0d69ac6b4d6819c399b361c6cd8b61b366366c366cd8706cd98d8d9b16c3b1b361ad98d81b3633665a366c6d86cc6cd8d8c366c6c66cd8b6c1b36366c366c366c6d8701b31cd86cd8b6367163666cd866cd8d8c366c5b1b362e1b3670e399b361c0d5a6ad1b36337186ccb4d9968d9b1b19b363039360
  decide +kernel

theorem part_lrrrllllrllrrllrlr : start.l.r.r.r.l.l.l.l.r.l.l.r.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1ad358d96b43569ac6ccd5a0d9b2da1ad36365ad02d359a6b4d61ad358d69ad06cd8d9b4d8168dc6c66ccb1b36366c366366c6c61ce363366c5c3666cd86cd86cd8d9b0c1b8b5a366c5b88dc66ad1b363634d9b1819b1ab4d58dc6c66c8d9969ccb1b3636336c6c60d69b1b8b646b4d68dc5b882e0
  decide +kernel

theorem part_lrrrllllrllrrllrl : start.l.r.r.r.l.l.l.l.r.l.l.r.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.r.r.l.l.r.l (by decide +kernel) part_lrrrllllrllrrllrll part_lrrrllllrllrrllrlr

theorem part_lrrrllllrllrrllrrl : start.l.r.r.r.l.l.l.l.r.l.l.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6d8b35b1639b361d8b0e59d8b1d9b0e58366c59b362c6cd8e366c61b362cd9b163b1b1ad8e036c6c38d9b166cd8b1b63366c586b62cd9b163a59b62c1b32cd996366c66ce2c366c59b362c6cd8cd9b1606ce18d9c6b1ad631b366c399b606cd9b0d99b0d6c6cd981d8d8d6c68e6cd876366c0e9b361d8b1b363568d6c6ad406d635a6ad0d9b0c74d9b0db163b361d2c36c674b1b36c3666b0366c66cd8b1d8d9b0d6c61d8d8d6c58e9b361b62c0db1b0e0
  decide +kernel
