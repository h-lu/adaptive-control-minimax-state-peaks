module

public import PeakReview.Proofs.MixZ21.Part0006

/-! Mixed root zero, proposed leaf ranks 19403253 through 19425283. Every instruction is checked by kernel reduction. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M0

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrllllrrlrllllrl : start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1eb3661c7631b39b0d8d9876638ecd870e99cc1d66c38e98d6d35a1b1b8c3b361d876380eb473347568e983ab539698d5a9ccd06c35a6725d33926d368cd35369ad1a6a3569ce1b1b31b2d4d968d93664366c71c9b3346b535a8d351ae70d8d98d5a6b46cc6ccc06cb4d6a8d5ac733581ab53569ab51aad359a8360eccd8761d631b4d687669b0ec89d9b0d5ce0e6c3b1b86c399a6ce61b9a37360f3586ec6cd806b9b0d7360dd36686b6c6cd80ea751d53b2c03b36366c399b079c73861acdcd86d839cd8739c1d63b006b3568d64d59d3a3a750cd91ad3a9d19b2072d359a39936669d4ea3b29d960d9c36711d33b347986c6c8366c0
  decide +kernel

theorem part_llrlrllllrrlrllllrr : start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1db1b618f23666cda26b43b358d9a1c78c6b6c6d8363660ece70d8db135a6b19c8759a6b1a3b30ecd8d9ac31d90356a6ad1ad359a835a6b351d68e99b06366cc71ce26cb1b36334d46b358e70e4d998d9ad19a7286b4cd69cd1c365b2369b4669b8b0d699b4da31ad1b34d69a36364da5a06b4d68d5a9ab41ad3568d966ad50c366726c6ccda39b0da1ad3366c46cd3b18ec66c1d99b0d68ec63569ad06cb658d5ab06b4ce65a359acd0e1b34d730d8d6c4d6a71b236e87663b360766c36cd60e741ce9d83a7661b0356d3686cd86dc31b34d6c36c36661ae398db1b68373986b9b3074e836c76636cd81b66c37398d83a75a00d66cad46b4dc5a6e2c0d5a758ec8b4dd146ad4ea7519c9d63cad0cd060
  decide +kernel

theorem part_llrlrllllrrlrllllr : start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.l.l.l.r (by decide +kernel) part_llrlrllllrrlrllllrl part_llrlrllllrrlrllllrr

theorem part_llrlrllllrrlrllll : start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.l.l.l (by decide +kernel) part_llrlrllllrrlrlllll part_llrlrllllrrlrllllr

theorem part_llrlrllllrrlrlllrlll : start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6ddb398d9c07359ab5a6b601bcce47a78763807e671cc0ddb398d9c03e67203672e4e65cc9cb8e5c0d69ad369ad806e6775c3733506fb075c00e738d9bb1ce364738d9ce036d9a8e66ce700076738bb1367473a06ae64d6a72cd9603dbec0e7c01b99dd7836cd41bec1d7000756a35a3ad8d9b06d3683b19e70e0f86768c7668ce983b34d8d9c1d9a1d9a386b4d6839c73873a273711bd83c35ccd9a86b99cd035cce70e6738399ce1b0d1ab99ce1ce31b0756a3ab508f31e70769b0ed3606e9d1a74e8a6b50d738d39c64d6a0eb4756841d3639b4369b4639ce2366ce6c366d81ada6b1b0de60eb1d461e38ed361b66c0d7334e71936678a1b366cc9b336641d5a3ab4200
  decide +kernel

theorem part_llrlrllllrrlrlllrllr : start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x777334e71cc071f9608db966ce6399c0e65c9acd9b1b36036d99cfa0e7c00ee99b06b36cd8d981ec0e66c6cd86b3636346cd8d98d9b0da6d186de1b835a763c3a760366f30de81bb30de703a9d47806ad9b0d69b1c8e669b361b363643a9e67636c06dc6e0e79c1cf06ce9d000
  decide +kernel

theorem part_llrlrllllrrlrlllrll : start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.l.l.r.l.l (by decide +kernel) part_llrlrllllrrlrlllrlll part_llrlrllllrrlrlllrllr

theorem part_llrlrllllrrlrlllrlrll : start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1bc38e746cd9b41c366d871b34d9b4da0e0d9b1b4da3706e1b8e74366cc6cd986d35a8369b46ce701b3635a6b61cda0d9b839d1ce1b3663673835b26b506d368e71cd806cb2d5369b46699b8b30dc599aa6d8db0cd938e716980
  decide +kernel

theorem part_llrlrllllrrlrlllrlrlr : start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.l.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x733638d66c6ad8d5b06cd9b036e71cc35ad8d700d99b3571ae0da6b6366c06f33986e71d3803673398e67606b2d68d96d0d9a6cd186cd69ad0d9b1b3661b4d6c21e668e9d876386b4d69b36036ce3661b36366c366c73835a6cd1b806e71c7638365d1aba1acd63c0d9ad8d9b06ccd98da66cd8366c6cd460e7638f18db36367301d9a366c738738e1acd8da6b401ad8d6c39c37135a6b51b1a363a71d386cd86e36386b4d68e70e6c61b3835c6b87387389ab4d968e70d91b1ce398d9b0d9b1a359b386cd86cdc30da700
  decide +kernel

theorem part_llrlrllllrrlrlllrlrl : start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.l.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.l.l.r.l.r.l (by decide +kernel) part_llrlrllllrrlrlllrlrll part_llrlrllllrrlrlllrlrlr

theorem part_llrlrllllrrlrlllrlrrl : start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x7c71e274e391d3a3a4e6682f2e4e5c8e5c9ad04eb34d8766175a6c6cc23d3b0e9e0e9d61d8ec0db1d86d8ec1ace359c0e9d61d3ac1b8e706b3a359d8366c076732d91acd99c6ce380f32d93568e717389ad8d6807a71d8c763b0ec706d8f3836c78359e1b3b01d4e8eb1d0e6730d69d86d3ac1b8dc03b39c71b8e07b1d17389ccd3668075b1ad86c6d35a383b3390eb3471d6cc6b43b0733b183ce398d68dc6e1b835a6c6cc1d99a6cd1ac3b300
  decide +kernel

theorem part_llrlrllllrrlrlllrlrrr : start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x7d60bc4ed9c6c8799b1b26b3505f2d1cb935a08df8ce47a38f46071ee59ccd031d9b36366c1acda6b1b3603b39c366e0d6c6b60d69b31ad3661ad35b00f99c87ce39c07671c8eb343b4ec369c1d6b1ad00ee71ce0dacd8d66c0e71e38738e61b38d9c371b807d8ce60ed8e39c36669b3400
  decide +kernel

theorem part_llrlrllllrrlrlllrlrr : start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.l.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.l.l.r.l.r.r (by decide +kernel) part_llrlrllllrrlrlllrlrrl part_llrlrllllrrlrlllrlrrr

theorem part_llrlrllllrrlrlllrlr : start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.l.l.r.l.r (by decide +kernel) part_llrlrllllrrlrlllrlrl part_llrlrllllrrlrlllrlrr

theorem part_llrlrllllrrlrlllrl : start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.l.l.r.l (by decide +kernel) part_llrlrllllrrlrlllrll part_llrlrllllrrlrlllrlr

theorem part_llrlrllllrrlrlllrrlll : start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1d7236b4d6c6cd80de3cda039ba3770ec63c6ce41cf387398770ec601b37c6378e68f003d68756a6ce6367301d7236b4d6c6b601cf1c6cdd8e71b23c6ce701b73351d3673800e6cddc3b18f1cd06ec71b1d8f1800e9b1d8dc1b361b3631b4d6c3636c47d0f6c0db51b9a0f38e639c4766c6c873a0e9d1d98ecd81d9b0f3364d8374076731b35a0da6d0f3870dad35b06cda1b630f6c1f06d9c8db3607b8636db1e03733961ad9b1c6cce601d9b1b23b360e9d43b8d8e6365c86e71b1b8d8738cdc60753ad201b4e3a74763b3075a6d0dad4da0e744738ec761837271d3c8ed31da60dcb53686e66738a6d0758eb08e787663b30e7400
  decide +kernel

theorem part_llrlrllllrrlrlllrrllr : start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.l.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6e5a72b9c4d5a6b981e9ab5606de4de380d8739726ada6d039cae53569ae603b6786cf01b79373800
  decide +kernel

theorem part_llrlrllllrrlrlllrrll : start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.l.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.l.l.r.r.l.l (by decide +kernel) part_llrlrllllrrlrlllrrlll part_llrlrllllrrlrlllrrllr

theorem part_llrlrllllrrlrlllrrlr : start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1b6bb398d9c074e5a6ad6c6b601bcce47a7b0763c01f99c73036bb398d9c03e67203672d39c5ce26cb8d5c0d5a9ad35b1ad806e6775c373341be1d600e9e3c366ec738d91d8e71d380db99a8e9cce700075ce2f1367473a0732e7135a6b4d8da6c03bbb839e01b99dd70dccd41be1d6001d2e4d68e6c74d86cd835a66cda30d9b1b360eccd8d98761d8c6cd839c6e1ce27391bd0f0d733686b99cd80d7339c399ce0e673868d1ae66c7331b0756a3ad223cc798766c3b3606e9d1a74e8a6b435ce34e714d6a0eb1d61074d8e70e9c639ce2366ce6d8366db01b9a9b0dd83a9d461e38ed361b69b035ccce664d97286cd9aa6ccd941d5a3ab4200
  decide +kernel

theorem part_llrlrllllrrlrlllrrl : start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.l.l.r.r.l (by decide +kernel) part_llrlrllllrrlrlllrrll part_llrlrllllrrlrlllrrlr

theorem part_llrlrllllrrlrlllrrrl : start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b8dc2d69ad1ad4d5a86e6c0e66c6c73336356b1ab60e71b4db00e674c66b4d6356a6ab436cd81b3366b8d706cd36c6d80369ad1b36367306cb59365ac8d9b461b9d0d6c6b61b21b3671ce1ce3c7036699d1b33a1ad68d6a39c0d9ad8d6c1b339c3666ce0db1b6181acd8d9cc6ce60d96b31acb6686b4d6c30db4d686cd8d9b0e6c43738f0e71c1b34e8d69d0d69ac6cda06cd6c6ce60d9c6ce1b4e366c1b58d6b0e01b4d68cd39c58d356c6b61b86e31ad935b238e4730d69ab46e1c9b4da33469ae39c39b0d9b18d6a6ad1b1b23980f19b8dce0e1b8ce71ce7070738e718e366e1ad8d6c39b41b360d9b1cda386c6e370d6c6ce61b4da0e746d80d56a738b33546ab539b1699cb300
  decide +kernel

theorem part_llrlrllllrrlrlllrrrrll : start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.l.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1d9c731b38f1c1ad3668d69b340ecd8d66b439b40dacd98d6b1b3581b69ad61b80f272ec47939721e5d239ad03d3cc3a7983b1d61d8eb03a758763ad06e370399c9b38e61b33a3599d06ce8d6760d9b01d68f32d90eb475683d1d999b33075a3b3600f361c726cdc34d46b33a68da369367361c721db1ad61b0f235b368c6d0e9a7346b46b4c735a3a6b436c35b180
  decide +kernel

theorem part_llrlrllllrrlrlllrrrrlr : start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.l.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x7e672738ec03ead603c63f38e3c71c07e669ce380783c9c798e1b66c6cd981d9b31acd9a0dcd81cb8e718d65b31b4da0d6a6b4d6c1b3701d9b1c6cd8e0d9b1c766386b34d69a0eae587333a72369b3601e669b34d9b0d9b1b3603b34d9b0d9b1b360dac6b580d9ccd6c6b606cd9b31b3661b3680ee38f1c1d8e3b1c399a7341d9c7274e703a7387639c1acd63a6b400
  decide +kernel

theorem part_llrlrllllrrlrlllrrrrl : start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.l.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.l.l.r.r.r.r.l (by decide +kernel) part_llrlrllllrrlrlllrrrrll part_llrlrllllrrlrlllrrrrlr

theorem part_llrlrllllrrlrlllrrrrr : start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6ef19c9cf0f1c038fcce418f638e61d9a6a6cd8d9b01d669a9b39a366c0ece701d972365c9ad0759b3636703ce36366c359b0360f38b7139c78738f0399a6c9b398d9cc0756a6b98d9cc1ace6c07387b47878e1d3a3a70753a3a70d9b0361d9ce0e8ec635a668eb36361d986c0
  decide +kernel

theorem part_llrlrllllrrlrlllrrrr : start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.l.l.r.r.r.r (by decide +kernel) part_llrlrllllrrlrlllrrrrl part_llrlrllllrrlrlllrrrrr

theorem part_llrlrllllrrlrlllrrr : start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.l.l.r.r.r (by decide +kernel) part_llrlrllllrrlrlllrrrl part_llrlrllllrrlrlllrrrr

theorem part_llrlrllllrrlrlllrr : start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.l.l.r.r (by decide +kernel) part_llrlrllllrrlrlllrrl part_llrlrllllrrlrlllrrr

theorem part_llrlrllllrrlrlllr : start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.l.l.r (by decide +kernel) part_llrlrllllrrlrlllrl part_llrlrllllrrlrlllrr

theorem part_llrlrllllrrlrlll : start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.l.l (by decide +kernel) part_llrlrllllrrlrllll part_llrlrllllrrlrlllr

theorem part_llrlrllllrrlrllrlll : start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x7d87c1ecd83c1cf98f8e01dd86f03ec037ac6cd81c7d609ad3364ad69b1b9c3c7863673a1e63d08739363cc6b1bb1c39c600db8d59b360ecd36c1b2e4d8c399a6f4e81b398d9b69b436cda00eb361d9b0766c35a71b3606ee360d9a6f31e401cdda6c0d9b5a7380dd9a371ce037acd81cdda6b01ecd039a7346c6b49ad8d6b0e36c46b8dc3a760ec761b076633b3618e6730dc69d8c7633606ce39c6e1d8ec2738e43671b39c3b1e8639c73a200
  decide +kernel

theorem part_llrlrllllrrlrllrllrl : start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x7d9a0f99cc0e3766b063669a6cd8e6c366c1b339a7346c1cd8d698766cc367343ad986d835b1b306e370d9b468da6d1b0d9c7386b635b0e711ad35a39c6e0371b86d368d1b4da361ce39c359ac6c8d69ad1ce39c00e7666cc1d9b1b1ae383b3606b4db398d9b03b398e67306da6d01b99c9b38e70399c9b8e706cd35a734076b360ecce636683adc6e1b8d81e71ce1ce39c1b368d9b00f66c1e66c3acd807636393cd86c72359b361b1ce30ec6731dc6c38e61ccd3635a6078e39cdc1e7036e1c6cd9ce0f360359a6ad3586acd36569ad00
  decide +kernel

theorem part_llrlrllllrrlrllrllrr : start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1b3ccd8766c1ad8d9b0d69b1b4d88763cc6e706cd8d6660759ac37386ce706cd8d69839d8ecd8366c6b00ed687569b05e8ead09cb4ba711acd63566b4d6836e0db5b1b306dcd80d66cd9b1b3606cd9b607b360ed9b00db15a9cb46b33394d9b16a1b398ad4db16a36666ca6d368ce500
  decide +kernel

theorem part_llrlrllllrrlrllrllr : start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.l.r.l.l.r (by decide +kernel) part_llrlrllllrrlrllrllrl part_llrlrllllrrlrllrllrr

theorem part_llrlrllllrrlrllrll : start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.l.r.l.l (by decide +kernel) part_llrlrllllrrlrllrlll part_llrlrllllrrlrllrllr

theorem part_llrlrllllrrlrllrlrl : start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6db6361ab39b07669b60d96c9987334db66c360d71cce1b3b4da1b66d00759b0e36d8d86acd9b037c70733936d9b0d8039bb4d81cb4d9ad63581bccd1dc6e01bd66c0e6ed3603e6681b4e68e36936c6d619b2398d9e1b86c9da3b43631ad9c366e60e9d13b361d99ac1c60da69b6361b86cda31b386cf0dc3ac75836cd1b61b0dc69c0367346e536c4753c1b39d3cc0eda07669ae60e5a6ccd630e59cd1d4db10d674e1b36d3686d9b406cdcc6d9c01d4e6cd35b03e83b7218e5a6d731ac1cdb335a06dba35c0eda0359ab619c9b52d1b1d3730eb1d684ecc766c1939ba874ec306b636b0e36935a6cb466c8e635ce1b373074ec2766c36ccd683631b723ac75a13b31d9b07100
  decide +kernel

theorem part_llrlrllllrrlrllrlrrl : start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x7ab660f433799d307974e070e71a6b61b39c1ad368e6d0d86ad6366b43669cb5870731ad356c72d90d669b363661b470eb586ad63906cd8e6e0d9b0e6c78d86c399a6b46cd8d9b06cd68e6b60db039c677035726b3706d8d8db18d68d9b074e673136669b363986d8700e717389ad369b41b34da6b60d9b81d365a6cb660d99b31b86d8c1d99a6ce3983671c9b39c1ad359ac0d5a6b94d9b406d9a6b635b036ce636730da6d0395c9ad369b41acd636369b47380ecd8ec3a7074ec3a70d69b31cd81e59cce4399c9ce706cd8d9ad006cd8ce4db168d9b169b62d0dce1c69b38cd46cd3663364d9b3619c81cb939730d6b1b35680
  decide +kernel

theorem part_llrlrllllrrlrllrlrrr : start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1f66c0de9c74c0e37a3d9a06359a66b3639b0d61accd6731b06b4d8d698766cc36c3ad986d0d59a86ce718e6c68d9ce1b4d68d1b363660d9ce346cd8d1b9c359ac68d9b1b8c03a7666b07669b1b38e0ecd073398db36366c0ecd98d9cc1b9c06d99a6ce36703671c9b38e706b4d69ad01db343b334d60ecd9b86cd81d9c738738db06d8da03cce4799a399a06cd3364da6c66c8d66cd866c8e99cc79c3346cd33641ce36c79c0db871b6c3ce035a6b346ad359b00
  decide +kernel

theorem part_llrlrllllrrlrllrlrr : start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.l.r.l.r.r (by decide +kernel) part_llrlrllllrrlrllrlrrl part_llrlrllllrrlrllrlrrr

theorem part_llrlrllllrrlrllrlr : start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.l.r.l.r (by decide +kernel) part_llrlrllllrrlrllrlrl part_llrlrllllrrlrllrlrr

theorem part_llrlrllllrrlrllrl : start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.l.r.l (by decide +kernel) part_llrlrllllrrlrllrll part_llrlrllllrrlrllrlr

theorem part_llrlrllllrrlrllrr : start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1fd9833c43ecce60fa833eb0f4e83033d63ec19e218
  decide +kernel

theorem part_llrlrllllrrlrllr : start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.l.r (by decide +kernel) part_llrlrllllrrlrllrl part_llrlrllllrrlrllrr

theorem part_llrlrllllrrlrll : start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.l (by decide +kernel) part_llrlrllllrrlrlll part_llrlrllllrrlrllr

theorem part_llrlrllllrrlrlrll : start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1d9a6c6b4d68d83b2da43b3471cc3d3398d68d9a61d63a0d969b34399cb1d4e986366c3d68e398ba99a46b4755a8c4e656ca6d8e713671ce21ab54e6c9b639c41e1d3a89ad3699b89b90d5a6cce71399b20ce9d11d358eb46b4c36e83a73561e0d5aa6ac3655ab35a1aaeb418db1cd8c6cdc4798d998ddb0f06dcc35c39c0758d5a63c738c36c7c63719ce01acb657293596b8a872b4b9c5a738b1b0d95a97339c33536086b5367364366d0e70e9c4d5a6d8e713673886b4e6c9b39c41ce1d4ec88f169b8dc1ceb4370c74d58ec6ad30e6dce03b1cd9c1f303656ca9ab560d5b25732d3586cacd5a6b0680
  decide +kernel

theorem part_llrlrllllrrlrlrlrl : start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x7eb0a7743ea0b5669ac79ad074ed01adad9b06ce66c6cd81db341bb31ab66c0f03cb1ce370dce06e71c73835746ba1acd8c1dd9c6c0e78e3c4ecd8d9cc01e5a35791b8d9c35837ad0d771b006cd8d34d71b8738723639c7386cd86cd8c6d383669b361b1b26c72b53563726c00e76eb43e83e10f73390cf13d86b66c1e713569b88753b66c1e673601d9a3ac7660f6b36000
  decide +kernel

theorem part_llrlrllllrrlrlrlrrl : start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x73f3390b91ea6e34c6d99b0dd1b86874de61ce34f380758eb1b8d8c3bcc00fb99a738e6038fa847aba7876381ae71726ba37403bccdf07c00ef3391cb39e1ce01f6036cd369ad8366e1a366b1ce1ce343b8d86ed839e0d7381b367361b360dd86f30753a8c0db3361ba370d1ace6b4366c6875371a7a703b38d86f30de0d9800
  decide +kernel

theorem part_llrlrllllrrlrlrlrrrll : start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1b34d8cd93b346ce366366c1ce398d69b361b3581b56ce60d66ccd8d9b01d399a6cd8399b1b38d98d66c0dd9a359b3600d66cd8e70d9b1c1acdb0d6760d99ac706b3636731cce60d65acc6b2d686d8db0c1e6723cc7a1e6386ad9b1b3603738f0e71c1ad3a35a760d69b1b35a01b9c71ce0e761cec1ace70367339c39c7606b2d68d96d0d69ac60de38e4ece636740799a3a761d8e1ad35b1ad801ae8dd0e70e4d69ab61c68d8ec71ce1b346cd8c6e39d0e6c366c61b38371b8731b26b635c370d1b1ce3935a39c7386cd836699b3630da700
  decide +kernel

theorem part_llrlrllllrrlrlrlrrrlr : start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1bbcc1d39679c07d9a06f1b66c0e0f29d9b0f381ba71cc3b398d9d06b9c07771b03799c8ece6367600794e9d1ce39c3ce03cece3601b34dc6e0d8d9358e56a6ac734da0d9a669ac79a6d00
  decide +kernel

theorem part_llrlrllllrrlrlrlrrrl : start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.r.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.r.l.r.r.r.l (by decide +kernel) part_llrlrllllrrlrlrlrrrll part_llrlrllllrrlrlrlrrrlr

theorem part_llrlrllllrrlrlrlrrrr : start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6cd8
  decide +kernel

theorem part_llrlrllllrrlrlrlrrr : start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.r.l.r.r.r (by decide +kernel) part_llrlrllllrrlrlrlrrrl part_llrlrllllrrlrlrlrrrr

theorem part_llrlrllllrrlrlrlrr : start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.r.l.r.r (by decide +kernel) part_llrlrllllrrlrlrlrrl part_llrlrllllrrlrlrlrrr

theorem part_llrlrllllrrlrlrlr : start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.r.l.r (by decide +kernel) part_llrlrllllrrlrlrlrl part_llrlrllllrrlrlrlrr

theorem part_llrlrllllrrlrlrl : start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.r.l (by decide +kernel) part_llrlrllllrrlrlrll part_llrlrllllrrlrlrlr

theorem part_llrlrllllrrlrlrrll : start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x7d39c3d0dc47ac2cd599d61cec076366c69ce370d90daf30d9a6c0db34cd9b1a875cc0dd9b06b35b36366c06ecd06bb31dc6c0f41b2b5366c5a39a9b3634d9435a6cd8b47335a66a803dd0cf847cd38e4379c6cb64798e6b07635b239c00
  decide +kernel

theorem part_llrlrllllrrlrlrrlr : start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6f6635636cd86ccd8c371d6360e9c7663587380eece0d66b6c6c0f5a0db99ce070e716738b1ab3366c66a1b2ce716399accd403e85a6b4ad6cd86cd8d98d91ce39b1a1d9b0d998dce1acd6341b66c3666c68d9b61ad358d90eb1b1e6c359806eb0ead1d0bc761396972d2359a6b369b41b6c1b6b35836e701b36d8db0366cdc0f5a1f340738b4e58e6c66ca6e2d0e7169b8b1b363354e6c672803f0b91bb4db23b1b50d9b46c07c787b30e1be63ce01d8f1e0fb00decce6071f426ab4ad9b1e70e7136763886d9363b1a9b39c400
  decide +kernel

theorem part_llrlrllllrrlrlrrl : start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.r.r.l (by decide +kernel) part_llrlrllllrrlrlrrll part_llrlrllllrrlrlrrlr

theorem part_llrlrllllrrlrlrrr : start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x7a2c
  decide +kernel

theorem part_llrlrllllrrlrlrr : start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.r.r (by decide +kernel) part_llrlrllllrrlrlrrl part_llrlrllllrrlrlrrr

theorem part_llrlrllllrrlrlr : start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.r (by decide +kernel) part_llrlrllllrrlrlrl part_llrlrllllrrlrlrr

theorem part_llrlrllllrrlrl : start.l.l.r.l.r.l.l.l.l.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.r.r.l.r.l (by decide +kernel) part_llrlrllllrrlrll part_llrlrllllrrlrlr

theorem part_llrlrllllrrlrrlll : start.l.l.r.l.r.l.l.l.l.r.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1ab54e99732356a9cccf1983ac75834d355aa6ccb561aad536666cccc1d3a1a68ec71c9ac7638e4d86cab54d69c69a9b8ccd439c55aa6b4dc34d4e6c71a6a06e31b8c9e334d99a35a669b63343b1c726ccd1ad334d9b1c6c83569ab3586ab53659a6cb036d8639d6190d5a9ccf18da1ab53b19a1d63ad069a9aad536669b334d0d56a9b8cd36669a0ec760d351d8e392e71c939c566e2b1b39c34d4d9ac6e1c9ca1b2b39c563ce19a6cd8e70d9365035a7383673863ad1c726d8e347638f361c399c875a38e4db361c723ad1e1d8e06ab539b169a9ce2d0e55ca6cd68ce4d4da6d1a6a06b4d356a6a3706d6936a3c30374e8ad46ec7615e8a0
  decide +kernel

theorem part_llrlrllllrrlrrllrlll : start.l.l.r.l.r.l.l.l.l.r.r.l.r.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6b58dc6e16b4d68daa6b5437380d6b1b8d8b5cc6b86b535a1b9c0399a74e8d9b1b39835ac9ad6468f3a1d8ec341ccd399b398d7306b54d6a347a7436c6d8681ae9d15e2935d38ae7453035cc6b986cdc69c36738e71383ab475680
  decide +kernel

theorem part_llrlrllllrrlrrllrllrll : start.l.l.r.l.r.l.l.l.l.r.r.l.r.r.l.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1cb935a3a7474e8738e7035a6c6e39c39b0365ac9acb6646b58d6cc1d4ec8c6b4d6c369b43a74439726b46b386cd3668d9a6d0d69b61b636c0da6d1b4db06cd8366d31ccda706b66356cc1ad6359ac3700eb1d1d63a1d38e9c1ce398d9b06ccb66c4d9a5cd2356b1ab5a0ea7518d9b1b3986b535b21d3a886cd8d9a746cd3cc1b63b0db1d81b63ac36c758371ba06ccda70da66ce0d66b31b34d68359ad1b34d6c1b4da00d99b36361b1b8ad46ccd366e1b869cda3341b363634e715ca3669b8dd0e70dc4d69ad86c680
  decide +kernel
