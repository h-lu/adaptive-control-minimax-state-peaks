module

public import PeakReview.Proofs.MixZ31.Part0003

/-! Mixed root zero, proposed leaf ranks 28502952 through 28525128. Every instruction is checked by kernel reduction. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M0

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrrlrrrlrlrllrr : start.l.r.r.r.r.l.r.r.r.l.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x764db31c6d386b698da36cc703669acd61ad366c1cb9359cc35a6b360365b4da361cccda66c35b3630d66ccd86b69836671b3638db06cb66c61b33699b0d6b6301ad359a366b343969ccd1ad36680e6b39686ce3998dc74ce0e66b4c6b63a60e671cd31d33635b1b1b06e366371d3380732da6c743727661b386b64ed0dc9d80e666cc74d8cda6c61ad335a6366c66cd8c1b4cda635b1b319ad36630d99b31d34e39a600e669ec4e61b39b0e66e835a6cd86cd81e4da72761cce1b3636636b60da6760366cd86cda6c1ad3668d9b01d3b1adc1e869b8d9c39d383a6b61b6c03999f1391ce3663c6b630d69ad874d6c0dc6b1b8e6706cd8f1b3800
  decide +kernel

theorem part_lrrrrlrrrlrlrllr : start.l.r.r.r.r.l.r.r.r.l.r.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.l.r.l.r.l.l.r (by decide +kernel) part_lrrrrlrrrlrlrllrl part_lrrrrlrrrlrlrllrr

theorem part_lrrrrlrrrlrlrll : start.l.r.r.r.r.l.r.r.r.l.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.l.r.l.r.l.l (by decide +kernel) part_lrrrrlrrrlrlrlll part_lrrrrlrrrlrlrllr

theorem part_lrrrrlrrrlrlrlrlll : start.l.r.r.r.r.l.r.r.r.l.r.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1f687b07387ad0f60f1e03599b35a360fb0f0e70f61e1ce06ccd9a0f63b360ecd1d9b03ad1d9b0766c3b3603761d8ec1ceb60ecd87680dd9b074ecd81d8ecd83b361d9b01ed0dda0dd9b07663b36006cd8d69ad1b35a07b361d8766c3b0766c3b60ed368760758ec3b31e0eb4d68761d9b1b360ec074f30e9d83b361d9b0766c3b039d873b0759b0eb60eb361d80366c6ad4d80
  decide +kernel

theorem part_lrrrrlrrrlrlrlrllr : start.l.r.r.r.r.l.r.r.r.l.r.l.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x7d8786d99b3836ccd81ec3d83acd9b0759cc07b0f0db61b60f66ce07ad806cd8d69ad40f8e36cc6d43c7875b0eb0399b6361ec3c0e6c73603d9b0ecd83b361d835b1b361cd9b06ccd98d9b0db380ed368766c1d9b1ad83b360766c3b360db361d9b00ecd86e70766c3a1b33670da6cd8366c7386ce607668ecd83b361d9c0ecd8766c1ab66c3b3600d5a9b1ad8d69ad01ecd871d9c31cccd98d9b0db0d99b1b386c1d9b1b60ec3b637070db4da1dc1b6c6c3a07670e3cc63669ce1b31b3398d0ecd8761d98e1ad9b0ec35b361c06cd8d9b00
  decide +kernel

theorem part_lrrrrlrrrlrlrlrll : start.l.r.r.r.r.l.r.r.r.l.r.l.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.l.r.l.r.l.r.l.l (by decide +kernel) part_lrrrrlrrrlrlrlrlll part_lrrrrlrrrlrlrlrllr

theorem part_lrrrrlrrrlrlrlrlrl : start.l.r.r.r.r.l.r.r.r.l.r.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x76e1bb1c1b1bc39e0d8365b3630eec70dd6383639c7386c1b2d983ad3b0eb4760d9e1b363b03c73878d69e036761d9a3b41b3b0d9b1d81b8e70dd86b4ec01b3635a6b46c1ecd8761d9b0ec1d9b0ec3b361d81d8e3b1c3b4761d9b0f01d9b0ec3b361d83b361d8766c3b03b1c763875b0ec3b361d80366c6cd80
  decide +kernel

theorem part_lrrrrlrrrlrlrlrlrr : start.l.r.r.r.r.l.r.r.r.l.r.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1eb1dc1d8ec1d9b0eb60ecd876074ec3a70ecd876875b1b0ec073ce0e760ecc766c1d98ec0f61e1d63b360ecc7700366c6ad4d6a0f638e63b361c766c383a71d38766c6c3b0f36361c0dc6c76638f31878e3b31d87663806cd8d9b036d9b0ecd8366cd876839b1b5b06b58d9b0dad80ecd876c1d9b0ec1d8ec36cd87680d9b386d9b06cd9c3ce06d36366cd83666cc731cd9b01d9b0ecd83b361d6c0ed1d9b07366c3b36006cd8d69ad1ab506d9b361d87366c386ccd98d9b0db0d6c6ce1c1da6c3b0ed3687439b361d86d9b0ec06cd9c3b0d9cc70d99b361ce1b61b3366398d83b361d8766c386cd9b0ed0d9b361d80366c6cd80
  decide +kernel

theorem part_lrrrrlrrrlrlrlrlr : start.l.r.r.r.r.l.r.r.r.l.r.l.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.l.r.l.r.l.r.l.r (by decide +kernel) part_lrrrrlrrrlrlrlrlrl part_lrrrrlrrrlrlrlrlrr

theorem part_lrrrrlrrrlrlrlrl : start.l.r.r.r.r.l.r.r.r.l.r.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.l.r.l.r.l.r.l (by decide +kernel) part_lrrrrlrrrlrlrlrll part_lrrrrlrrrlrlrlrlr

theorem part_lrrrrlrrrlrlrlrrll : start.l.r.r.r.r.l.r.r.r.l.r.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1f61ed073875a3d68360d9b19b3972360fad0f6839c3d687ad078f01b3633672e46c0f63b360e6d839d873c0ed1b66c1b8db41ced0e7601ad35a36397272e46b4d681f66c1bb3606d9b0d9d9b01ec3d83b47b407b360f66b036cd86ecd80f687ad0766c3d9b0035a6b46c72d3968d69ad00
  decide +kernel

theorem part_lrrrrlrrrlrlrlrrlr : start.l.r.r.r.r.l.r.r.r.l.r.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x7d9b1b3607b339b01ecd366c0dd9b1b3601eb643d683d9ac1ecd9807b36366c0f6c6c0f5b1ad81ecd8e6c03d99b1b38d9b01eccd8d9b1b36006b4d68d9ad0e9d1d3a1cb9397203ecd83d9b039d9b07663b3603d687ad06ecd83a766c03d9b07cc1bb360e766c07ab6359ad80dd66cd8035a6b46b51b3635a6b403b66c3759b40e66cd86b4cd9b036cd86ecd81b5b0db36037339c1b6d3681b3366c35a6c6ce606d9b0f5a6b6036cd86b66c035a6b46b4d6874e8e9d0e5c9cb901ecc766d81d9b0ecd81da39b360e6cd87366c073b360ecd1d9b039d9b0766c3b3601cdb8d83b31b66c0eb1ad366c1ad9b0da6cd80dd9b1b36073b3701bb3683b34766d006b4d68d5a8e99d31ad35a00
  decide +kernel

theorem part_lrrrrlrrrlrlrlrrl : start.l.r.r.r.r.l.r.r.r.l.r.l.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.l.r.l.r.l.r.r.l (by decide +kernel) part_lrrrrlrrrlrlrlrrll part_lrrrrlrrrlrlrlrrlr

theorem part_lrrrrlrrrlrlrlrrr : start.l.r.r.r.r.l.r.r.r.l.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x7d9b07b3606d6c3766c07b0f60ec7b407b360f66c0db361ecd80f61ed075b0f66c00d69ad1b1cb93972366b40eecd83b1d9b039d9b0766c3b3603d873b06eb60ec75b00f66c1bb3606ecd83b1d9b01ed0f60dd9b073b36006ad4d8d69ad1b35a036d8d6b60d99b38366d86d836c6b66c1b4cd99b06d8dad8366e01ad35a36c397272e46b4d681b66c75b0768ecd81b4cda366c6da06ec39da0db1b363b01b3636cd83b386d9b035a71b361b36366cd80dd6c1e3b3606b68d9b1d6c00d5ac6d1ad35a35a6b403b370d8d9b86c1b2d9ad187786f06c78f0d8365b363075a71d6873c1ad38db360d9da036c6c6b4d68d83e3d839b839e1b83b1ec1b36c1cf0e7806cd8d69ad1b00
  decide +kernel

theorem part_lrrrrlrrrlrlrlrr : start.l.r.r.r.r.l.r.r.r.l.r.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.l.r.l.r.l.r.r (by decide +kernel) part_lrrrrlrrrlrlrlrrl part_lrrrrlrrrlrlrlrrr

theorem part_lrrrrlrrrlrlrlr : start.l.r.r.r.r.l.r.r.r.l.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.l.r.l.r.l.r (by decide +kernel) part_lrrrrlrrrlrlrlrl part_lrrrrlrrrlrlrlrr

theorem part_lrrrrlrrrlrlrl : start.l.r.r.r.r.l.r.r.r.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.l.r.l.r.l (by decide +kernel) part_lrrrrlrrrlrlrll part_lrrrrlrrrlrlrlr

theorem part_lrrrrlrrrlrlrrllllll : start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x6b635b0e6c9b60d9b1b4d8399b5361ce36a6d06d8da6369b3581ad8d9cc39a73680
  decide +kernel

theorem part_lrrrrlrrrlrlrrlllllrl : start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1b358d9b0d66b1b360d9b19b3636c0e71e3835b1b61ad8d9b06d3366c6c1ce39c0d66cd1b361ad366c366c1b363635a6b47381b6370db1b606cd8d9b0d9b1b360d9b1c6cd635b03c71e380d9a6cd1b2d86cd8d9c6c365b306d368e65b43669ccd1b62d680d66b1b4d86b35a369b06cd6366c359ad1b3607339c1ad8d69ad0d6c6b4d68366c6cd86cd6366c0e67306b4d9a39c6e0d69ad1b8dc0d69b346cd86b4d68d9b039c738366c6b4d9b06cd8d9a73606b35a366c359ad1b360738e701b4d8d69b2d0e67389b61ccd399a0da66ad5a1ad4d8d969b2d00
  decide +kernel

theorem part_lrrrrlrrrlrlrrlllllrr : start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.l.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x6cd9b1b360e6cd8d9b0366c6cd86cd8d69b36039c7383acd8759b07366b439ad35a0738e7035a738e706b4e71ce06cd8d9b0d9b1cd8e701d8e36c6e0799cc3cce60d69ad3686d366c6cd80f1c78e0369d1b1b4e347334e6686b4d68e635a6b46c366c6c6b4d68d81b34d9a35a6b435a6d1b31ad368d86ce398da71a039ad35b06d69ad06b63669cd835b1ad3681b398759ac3acd60dad36686d69ad0366c1ad366c36738366b1cd8e706cd8d9b036730f3398766c1b4d9b1b360da6b4d6c07339c0732d4e66a35a8d9b16ce26b4da36711acd9a0d5a6d1b51ce2e64e9c6c8d5ad00
  decide +kernel

theorem part_lrrrrlrrrlrlrrlllllr : start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.l.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.l.l.l.l.l.r (by decide +kernel) part_lrrrrlrrrlrlrrlllllrl part_lrrrrlrrrlrlrrlllllrr

theorem part_lrrrrlrrrlrlrrlllll : start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.l.l.l.l.l (by decide +kernel) part_lrrrrlrrrlrlrrllllll part_lrrrrlrrrlrlrrlllllr

theorem part_lrrrrlrrrlrlrrllllrl : start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1b3639b1ad0dc8da6c6d3686d35ac396c86cd8dc6b40
  decide +kernel

theorem part_lrrrrlrrrlrlrrllllrrl : start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6b4d9b0e70d69b361b360d9b19ad368d8371c6d8e0d69ad1b361ad35a366c1b3636359ad1cc1ce3c70366c6cd86c6cd8d9b0e61b39c339b1cd861b63636d1b606cd8d9b0d9b0d9b1b361b360d69ad1b1ad366c360db1b1b636c03a66cb86d368d9c5b41b356369b1ccba035a6b46ce1ad35a3986b4d68e70d69ad1cc1ae61ad35a366c35a6b46cd835a6b46cd86b4d68d9b0399cc1ad368e6369d1a39b1cd869b4d8c35b30d69b361b361ad35a36706b4d9b0d9c35a6b47381cce606cda3699ab58366c6cda80
  decide +kernel

theorem part_lrrrrlrrrlrlrrllllrrr : start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.l.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6cd366371b835a6c6cd83669b361b8d86b4d9a366c0d99b38366c6cd8e6c1b3639b1b606b3668e673835a6b473639c0738e7039c7386cd86cd8e706cd8d9b0d9c366c6cd86ce06ccd9b06cd8e71ce0d9b1b8d83669b361b8dc1b34d9b0dc6c0d9b1b63603699ad46b536359b2d06cda3699ab580d9b1b1b31ad35a3670e9d1a1b46cd8da6c35b1b0d69ab46e361acd68d9c0d68738cb5a6b46c6cc368d9b1ce1ccc6b4d68d9b0d69b1b06b41b38d69ad1b0d99ab4d80
  decide +kernel

theorem part_lrrrrlrrrlrlrrllllrr : start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.l.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.l.l.l.l.r.r (by decide +kernel) part_lrrrrlrrrlrlrrllllrrl part_lrrrrlrrrlrlrrllllrrr

theorem part_lrrrrlrrrlrlrrllllr : start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.l.l.l.l.r (by decide +kernel) part_lrrrrlrrrlrlrrllllrl part_lrrrrlrrrlrlrrllllrr

theorem part_lrrrrlrrrlrlrrllll : start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.l.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.l.l.l.l (by decide +kernel) part_lrrrrlrrrlrlrrlllll part_lrrrrlrrrlrlrrllllr

theorem part_lrrrrlrrrlrlrrlllrll : start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6ce3369ad86396cd1b3360d99b689b58d9b0366c6c71b36366c386cce35b1b1c1ce38d9b361c3971b3380d96ce1ad91b2d98d6c86b62d9a35b23699b361ad90365b27362d91b4b939a5b21b4e367326d90d969b398b6c40da6cd866cd9b09b368cda6cd861b5b0b6cd84e6c66cda306cd8d9b0e35b1b3618d9b1b361c6cd8d9b0c366cd867366c31b4db0cda6cd860738d8d9c68d99b34366c6c6b35a361b33671c0d9a73346b35a1b3636369b46c366733406b4d968d69b2d0e66d31acd9680
  decide +kernel

theorem part_lrrrrlrrrlrlrrlllrlr : start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x766c33b358636cd866d9b0c3ad85d6c275b0cecd843acd6c1c7669b360e1b4d9b0e369b361c1d9ac38ecd9b070ecd871d9b0e0366c6c6b4d68d8738d8d9b1b06cd8d8d69ad1b60da71b363606cd8e635a746cc3669ce34366c6d1ad35a39a1b38d8d9b1b00d66b46cd686ce70d69ad03b3619d9b09b66c336cd8475b0bad13b361766c21d9c6cd838ecd86369b36871b366c30ecd9a19d9b0c766c33b36181b362d8d9c58d69b46c6ce2d0d9b19b61b363361ad35a370d9b16c0e7169ccb1d38d365a1b362d8d9b168d69ad1b1b362d806d8db0da6d80
  decide +kernel

theorem part_lrrrrlrrrlrlrrlllrl : start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.l.l.l.r.l (by decide +kernel) part_lrrrrlrrrlrlrrlllrll part_lrrrrlrrrlrlrrlllrlr

theorem part_lrrrrlrrrlrlrrlllrrl : start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b363638d9b1b361c35b19b46cd8d8e0d9b1b1c6cd8d9b0c6cce8d6c6c70366b46c786b3668d9b0e1b3633c366c6c706cd8d6c38d9ac6cd870d6c671b3636380d5b46cb991ab668e5b621b2e8d96c8d96b46cb67103666d361b4cda6d06b635ac3699b53680d9b1b3619b36366c31b363670cd9b1b36186cd8d9b0cdb1b361366c6cd866b6366c306ce6366c38d9b1b386366c731c6cd8d9c38366c6cd871b36366c31b36366c38d9b1b36181b4d366c3669ccd1acd60d9cc6d36369b406b635b0e71ad80
  decide +kernel

theorem part_lrrrrlrrrlrlrrlllrrr : start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1b36366c38d9b1b4d86366b1b361c6cd8d9b0e0da6b35a1c6cd9a6b60c6cd8d9b0e366c6cd860d9b1b361b361c6cd9b0d9b0e1b34d9b0d9b0f0e66cd86cd8706b64d69b438d6a6b635b070d9b346cd871b36366c380d9a6b46b4d686d363635a746c3669ce341b4d369b4399a73346cd35a035b1b39873636730366c6cd866e3989b36366c335b1b3611cd9b8339b36135b1b36866d366c21b363670cd99366c6cd866cd8e6235a6cd866d39c26cd8d9b0e366c6cd8606ad4d9a8e659b29ce34d58359ac6ab535a6a06cd8d9b40
  decide +kernel

theorem part_lrrrrlrrrlrlrrlllrr : start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.l.l.l.r.r (by decide +kernel) part_lrrrrlrrrlrlrrlllrrl part_lrrrrlrrrlrlrrlllrrr

theorem part_lrrrrlrrrlrlrrlllr : start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.l.l.l.r (by decide +kernel) part_lrrrrlrrrlrlrrlllrl part_lrrrrlrrrlrlrrlllrr

theorem part_lrrrrlrrrlrlrrlll : start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.l.l.l (by decide +kernel) part_lrrrrlrrrlrlrrllll part_lrrrrlrrrlrlrrlllr

theorem part_lrrrrlrrrlrlrrllr : start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1ce2e7473873839c5ce39c360e9c793b21b361da4ed23b362766c439c74e81ce3b2790d9b0ed2791d9b13b621ce3a7403ce27643b3b45e2363ad1d9b0768ecd81b1ce21d9e2e46c78eb60e760d39c41ecd985d9b09d9ac2ecd8478b93ad85d6c21d66ccd0eb365a0da6b4d9a1d35a6b40d9a3ad875a1d9ac3b3581ac0f66c2eb613b361766c2397275a2ed10eb365a1d66b0735a6ad0e6b4d681b1d68eb43acd61d9ac0d80738b9c4e71ce8731d6a4eb48e703997389ce8e70d8ed27691ce00
  decide +kernel

theorem part_lrrrrlrrrlrlrrll : start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.l.l (by decide +kernel) part_lrrrrlrrrlrlrrlll part_lrrrrlrrrlrlrrllr

theorem part_lrrrrlrrrlrlrrlrllll : start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1d38da7439c7638366ce6361b35a6b40e67387339c1b3698d9ab580d9b3631b6646cd8d9b18d6c6cd8c1b66636b0d9b1b3631ad8d9b181b366c6b436669ad35a35a6c1ad8366b4da1acd35a6c66cd8c06d4da366cd89cd90da746cd9b18e6c835b31b366c730e1b98d66ccb500
  decide +kernel

theorem part_lrrrrlrrrlrlrrlrlllrl : start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1b4cd9b1c366c6cd0db361c399b3631b36361b5b0e0d9b1b1b358d86cd8d6c706cd9b0e1b4cd9b1c366c6cc39b361c0d9b1b36361b66c1e3c36781b3635a70db360e71ce06b35a359ad1b0d9b35836d1b61b636c0d9b1b36361cd9b06d8f0dc7601b2d9b13668e5b4c6cd0d96cd89b3646cb66c4d9c80
  decide +kernel

theorem part_lrrrrlrrrlrlrrlrlllrr : start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.l.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x6cd8db60da6cd83b1d86d8ec0d9b1d86d9b078e3c70366c6cd9b06cd8d66b06d6c36d836b61b6c06cd8eb439b360ec761d8ec036c66cd8c6cd8d91b3366c635b1b21b362d9b1366c6b6235b19b3631b363690366cd86d3669b381ad8d8d9b1b36078f0f1e075b0ecd836c6d9b039c7381ad366c35a738e70366c6cd86cd8d9b03b51d86da36c0ecd8799cc1cda369b360763b0ec7601ce398da71cc366c66cd0d9b1b1acd68d86b6339c6c0d9b2733646cd8b5b21b36398d69b46cc366c6733900
  decide +kernel

theorem part_lrrrrlrrrlrlrrlrlllr : start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.l.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.l.r.l.l.l.r (by decide +kernel) part_lrrrrlrrrlrlrrlrlllrl part_lrrrrlrrrlrlrrlrlllrr

theorem part_lrrrrlrrrlrlrrlrlll : start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.l.r.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.l.r.l.l.l (by decide +kernel) part_lrrrrlrrrlrlrrlrllll part_lrrrrlrrrlrlrrlrlllr

theorem part_lrrrrlrrrlrlrrlrllrl : start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1b38da6c359ab46b4e5a1ad8cd9b18399b386d35b0d96cc0e66d386b661ce3b1d8366b63681b34b64e66c5b348d9b16c9b38d8cd9b10d666cd8d3661c6cd366c6c6cd0d81ad8db0d7386e60d66cb51ab4d96a1b58cd6cd180
  decide +kernel

theorem part_lrrrrlrrrlrlrrlrllrrl : start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b3638d9b19e0d9a6cd8e0d9b1c6d338734d9b1a0d66b46e1b36336c1b3638d9b1b06cd8e366c71b60da66cd8e0366c9c6ce4e1b536366c9b035a6b46b4d9a361b3635a6b41b636c36d1b606b4d68d66b46c369b35836c786d8ec06b4d68d9b1b361a366c6b4d6839b361cdb07366c39ad80d69ad1ad366c361b3635a6b41b6c36c36d86da01b2e4d6c8d96c9ad90d9726b46cb64d6c80
  decide +kernel

theorem part_lrrrrlrrrlrlrrlrllrrr : start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6b35a36366731b360d9b1b36360dad86da1b5b0db6035a9b1b36366c1b36366c706d8db0db46d80d69ad1b1ce3a7836706cd8da6d1a1b359ad0d9ad35a0d9b361b366b01acd98d8d9b1b360d9b1b35a360e6cd61cd6b41cd9b0e6b600d9b16d1b2d9c46cd8b668d96cd886ce2da365cc8d9b16d91b2d9b10366731b361b34d98e71b81b34d9b0d8d9b1b361b3606d8db0db1b606cd8d9b0d9b1b3639b0359ac6b61acd9a366c0db1e1b63c0738e9d8366c39c73b06cd8366c6cd86c6cd8d9b0e7039ba1b61cd9ad0e6c0d9b1b361b3639c7381b34d9c3670d9b1b361b3606da8db0db61b601b4da369b43669b346b4d68369a74e86d368da6d00
  decide +kernel

theorem part_lrrrrlrrrlrlrrlrllrr : start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.l.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.l.r.l.l.r.r (by decide +kernel) part_lrrrrlrrrlrlrrlrllrrl part_lrrrrlrrrlrlrrlrllrrr

theorem part_lrrrrlrrrlrlrrlrllr : start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.l.r.l.l.r (by decide +kernel) part_lrrrrlrrrlrlrrlrllrl part_lrrrrlrrrlrlrrlrllrr

theorem part_lrrrrlrrrlrlrrlrll : start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.l.r.l.l (by decide +kernel) part_lrrrrlrrrlrlrrlrlll part_lrrrrlrrrlrlrrlrllr

theorem part_lrrrrlrrrlrlrrlrlrll : start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x73a70d6c783731d0d9e86d98e0e66cd8c6cd8db06d6c31cda635b1c36c7036699cc9b4ccda661b363366c6366c66cd8c1b4d9c6367388d6c7331b63660d9a6734c6d363369b180d9b1a6ccc7635b1b36074cd8e7606cd8e3699c399b3630d9b19b38735b1a06cd3c39a74366c9d86cd3c06ce62e6c4d6c6c66cd88d9a66d26d3633669839b326d46cd8d9b18da6cd886e6336935b1b3619b4d9c300
  decide +kernel

theorem part_lrrrrlrrrlrlrrlrlrlr : start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1b36339c399b3630e66c6e90d9b1c78f06d3366c706d339c399b363035b1b26d86ce4ec1b363698dad835b1b26d80e669cd336986cd3666cc1d8e8db31b58399c9b336603b1c766c31b38db18733ad18d9e3075b0f0ecd870d99e1b4da383b471d9b0e1ce3b1c06cd8cd9b1b0e5ad8c3699b36361ad98366c6738e61b2d9b186cd8cd9b1b0d96b6301ad36972359b2d0e9c74e1ad39680
  decide +kernel

theorem part_lrrrrlrrrlrlrrlrlrl : start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.l.r.l.r.l (by decide +kernel) part_lrrrrlrrrlrlrrlrlrll part_lrrrrlrrrlrlrrlrlrlr

theorem part_lrrrrlrrrlrlrrlrlrrl : start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1ad8d9b0e5d0ecd86d399b039ad86b66875b0e6cd80d9b1c6cce1ce6366c6d06cd8e3970db361b4d9b00d9a6d986cd35b3606cd38d9a740e6c9b46cd98e6c8734da366c7341b39c4db236c6cd8c6ce710d9b26d91b4d98d9b2036671b363386b6368e5b41cb8db19c369b361ad9b01ad8cf0d9b1b1d8366c6c6d3383699c6cd8e3c1b3636365c06b64db30d6c9b66c0d96c9b61ad937301cd9368d9b362736439b26d1b364e6c8399b4e1ccb4d9b16c87364da8da6cd89cd900
  decide +kernel

theorem part_lrrrrlrrrlrlrrlrlrrr : start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1ad8cf0d9b1b1e0d9b1c6d3383671ce386cd8cd99c0d9b1b1b61ad35a370db06cd8e366c71d81ce3c35c9b1d8366c71ad8cf00d96cd89b391cb5b18d9a1b8b66c4d9b2365b3626cd9036a746cd9b139b21d38d9b326d906e635a6cd8b990e9d1b664da80d9ac6cd871b366366c386cd8d8f0d9b1b361c1b4d9b0e369b361c35b19c6cd8da381b36366c366c36c366c6cd86cd878366b46c6d86b4d9b0d9b0db035b31b361e1ad98d9b0e1b36363c366b1b361e01b34d9a35b16b4366c6ce361b2d9a0da6d1b38b686cd399c8d9b16cd01ccda9b0e71b53a0da6b58733a700
  decide +kernel

theorem part_lrrrrlrrrlrlrrlrlrr : start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.l.r.l.r.r (by decide +kernel) part_lrrrrlrrrlrlrrlrlrrl part_lrrrrlrrrlrlrrlrlrrr

theorem part_lrrrrlrrrlrlrrlrlr : start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.l.r.l.r (by decide +kernel) part_lrrrrlrrrlrlrrlrlrl part_lrrrrlrrrlrlrrlrlrr

theorem part_lrrrrlrrrlrlrrlrl : start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.l.r.l (by decide +kernel) part_lrrrrlrrrlrlrrlrll part_lrrrrlrrrlrlrrlrlr

theorem part_lrrrrlrrrlrlrrlrr : start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1ce2e71ce873839c5ce8e7439c0f1c6c71e4ed239e439c6f01ce39d0d6e0ed27691d6c4ecd88738e7403a7710ece5da2363ad1d6c1d68ecd81ac6e3076768bb446c75a3b360eb4766c0d8f1e181f19d6c31ccf186b4d68766c3b358371b4d6c0e71ce0e7721cec1b3603d9ac33b36684eb619d9b08e5c9d8bb443ace661d66ccc1b4d9ad0da6b4d9a073361d6c3ad83b361d9ac0d9b006e2e71399ce174f239c0e717389ce39c38ed27691ce00
  decide +kernel

theorem part_lrrrrlrrrlrlrrlr : start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.l.r (by decide +kernel) part_lrrrrlrrrlrlrrlrl part_lrrrrlrrrlrlrrlrr

theorem part_lrrrrlrrrlrlrrl : start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.l (by decide +kernel) part_lrrrrlrrrlrlrrll part_lrrrrlrrrlrlrrlr

theorem part_lrrrrlrrrlrlrrrlll : start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1ae8f30de43a96b65a387a50e693b31d86cd8dc6c3667381b3661d9b0d9ce39c0ec6cd9b0399cc1d3673836b435b30eb1ad9b074db0733981ad368d8e65b26cd46b50d59c6ad368da81ad6638e9b61b61b4395ce38e8396ad4e1ea40e56cd67434399cc735368d5a8e6a7361b3668369c751ce359ad01b36395b38e1d41d9b0ecd83b31d9b0399ce0ecd875b07383cce61d9b0738e707668ecc39c6c0d9b16ce26b4da36711acd99a1ce36339c6c635a6b46e36236669b34d81ccb99399b2356b43596c9ad35a366c46ccd366680e9e707386b475b0eb0e61d63a35a3b1d1cc1b2d39968d8d999b26e362e711ad4356cb471ab4d9c5b236a01cd8dc3366c6d361b3700
  decide +kernel
