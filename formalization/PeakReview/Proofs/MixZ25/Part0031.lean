module

public import PeakReview.Proofs.MixZ25.Part0030

/-! Mixed root zero, proposed leaf ranks 23600400 through 23622761. Every instruction is checked by kernel reduction. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M0

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrrrlrrlrrllrrl : start.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6b746bc87375067670b5cc790dc5ad836cd89b38d98d9b1b3606cd8b6c0da6cd8b59b0762d69b90d9b1733603979926d40fb09e89ada3b235ad987435d91aec8371c356cd89b36366c366c6cd81b4e3706b366c3366c6cd86cd8d9b03671b0766c2e5cd872d9b0366c69b360d6b619b3366366c6cd81b63639b01b66c4ce65b36263ce15b66c4c03cf0dc2d6b62ec6c1b366c5b3360799763435b362f1b01b381af647b21e8f641a72b5a366c5b3360d9c5ad8d6c1b3636399b036cd8b666c1acd9b1a6ce36035762c6d00
  decide +kernel

theorem part_llrrrlrrlrrllrrrlll : start.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x7a9c74e1d9c6cc6ce3661b3636366c6c0e6b366c359b360d9b1b1ad8d80eb358d9c6c6ce36075a6b46cd8d8d9b1b801ad353ccd366c366c6cd81d99b1b361b8d8d9b01da6b4da0eb98e66c6b6006e3b46c78f039d1e36360d9d9b0d9b0d9ad87681eb46c768ec035b1b362d6c6396c86cda3696d387906d9b19b36386cb64366cd8cd9b1b0d96d880d9e4733a1aed23d906cd8db1b1b8d86ccd98366b51b36366c399cc0e6cd8d8e71b0d99b306cd9b1b1ad8d86ccd9800
  decide +kernel

theorem part_llrrrlrrlrrllrrrllr : start.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1f89d647993b21d69ad1b33660eccd399a3719b380e71d63ac1d9cccd9a01aec6763835d9b1a6cd80d6ce1ae9d86ec01b3b1b47363c0e71d8d8f1c0d9d8e70d9ce1d81b3b86d86cdb0ec036cb64d686b6365b31ae41d93a3a743b2d98d96c80d791b4e86bb235e41b666c6b4366c6ccd98d683a7c1cf06d99ac6b400
  decide +kernel

theorem part_llrrrlrrlrrllrrrll : start.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.ok :=
  Work.join start.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l (by decide +kernel) part_llrrrlrrlrrllrrrlll part_llrrrlrrlrrllrrrllr

theorem part_llrrrlrrlrrllrrrlrl : start.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1d3a3a71d64e1b36369b1b361cce6c0d9ab51cd8d9b0de0366cd8dc366c7360d6c71b4d81b35a6cd86d366c1b38d9b006b4e5a366cd8d9b0e66e06cd8e6c6b61b8f01b5b1b1b361b36366c0d9b4d8d9b0d9b1cd801d98ecd83639d686c3ac7661ce361cec35835732764731b2d9c4f23986cd6a365b31c35a9ad91b98c0eb86b871d63b0e1d98e8e3b1c70733399a365cd8c366c6c3671c6ce361cd8b66c61b8e0d9cae661b38d9b0d6c1ab58d9c5b38c39b1b61b800
  decide +kernel

theorem part_llrrrlrrlrrllrrrlrr : start.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1e2f13d91f11ed84f886cd9b1b1b36361ad8cdb1b0366b63635b1b0da66cd80ecd8d8d9b1b0d9b19b363607366c6c6cd8d86cd8cd9b1b0078b939748db363670d99b06cd9b1b361b33660765ad83b36366c3671b360074ec39d983c71b0ecd8766cd81b34371da368db1e074e8ec6c7380d9d1b2d93c86b53a3972706d365b31ad90d9b1b62d98ec80dd986e871d9b0d6760e1b3c8e99d06cd5a8d99b31cb4356b1b2d91cce6360d726ccd98d96c86cd68d99b3872e400
  decide +kernel

theorem part_llrrrlrrlrrllrrrlr : start.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.ok :=
  Work.join start.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r (by decide +kernel) part_llrrrlrrlrrllrrrlrl part_llrrrlrrlrrllrrrlrr

theorem part_llrrrlrrlrrllrrrl : start.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.ok :=
  Work.join start.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l (by decide +kernel) part_llrrrlrrlrrllrrrll part_llrrrlrrlrrllrrrlr

theorem part_llrrrlrrlrrllrrrr : start.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_llrrrlrrlrrllrrr : start.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.ok :=
  Work.join start.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r (by decide +kernel) part_llrrrlrrlrrllrrrl part_llrrrlrrlrrllrrrr

theorem part_llrrrlrrlrrllrr : start.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.ok :=
  Work.join start.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r (by decide +kernel) part_llrrrlrrlrrllrrl part_llrrrlrrlrrllrrr

theorem part_llrrrlrrlrrllr : start.l.l.r.r.r.l.r.r.l.r.r.l.l.r.ok :=
  Work.join start.l.l.r.r.r.l.r.r.l.r.r.l.l.r (by decide +kernel) part_llrrrlrrlrrllrl part_llrrrlrrlrrllrr

theorem part_llrrrlrrlrrll : start.l.l.r.r.r.l.r.r.l.r.r.l.l.ok :=
  Work.join start.l.l.r.r.r.l.r.r.l.r.r.l.l (by decide +kernel) part_llrrrlrrlrrlll part_llrrrlrrlrrllr

theorem part_llrrrlrrlrrlrll : start.l.l.r.r.r.l.r.r.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6cd68d6c6d835a66b31b3c4cd9a61cf18cdb1366cda3619b36307356a6b4b6418d9b1ce1b2d4d699ac8da5b49cd8cdb10eb4d5a0c35a72d1d3a36a750d9c1ccce6d8638d67898d9b1cc6cd9b0f0746ce3636b61c360d9b36366c366c1a6ce6d1ce0c74d9b1b361b37036359ad8d9b0d9b06c0d569aad51ad335a6367266ce4c0d1acd68d9d31b360d9a66b4c7333938d9a61b363366c63673637066cd8c1b55a365a9ad335981a0d6c6c6ad8d685b1b398d69b3360b66c6cd846cd8d9b0b5b0d9b1acd685b34d9b086b6356c35cc6b9838d39c7386d336635a6c6b4d816d35a3a6b42369b1ad8d685cc6ce70e669b33660b66c6b4d840
  decide +kernel

theorem part_llrrrlrrlrrlrlr : start.l.l.r.r.r.l.r.r.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6cd8cd9b1371ac66cd8c3a6d1d368369b1b4da1ad35a3669ad06b68d6c365b46b681c8d9b16b626e362d9b11b4da35a6b41b369c359a9ad35a0d71ac6b635b030e6c6b9b071b8d63873636cd838db1adc1c1d53a3a7506b4da35a9ad4366731b346ccd98d99cc0e699adc46b686b35ad30da5af10366c46d8d6336c6c636c6cb1c6d8e58c35a6b474d68369b46b4da1b34d68d9b1b341ada356c35ad1acda06d883b2d93696c89b365b26cb64687c96d274bc9136cb64e5b220
  decide +kernel

theorem part_llrrrlrrlrrlrl : start.l.l.r.r.r.l.r.r.l.r.r.l.r.l.ok :=
  Work.join start.l.l.r.r.r.l.r.r.l.r.r.l.r.l (by decide +kernel) part_llrrrlrrlrrlrll part_llrrrlrrlrrlrlr

theorem part_llrrrlrrlrrlrrll : start.l.l.r.r.r.l.r.r.l.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6bab94d5d283a69ae5729cae503d6a6b41eae94d5a80ed174e8dd06cd63e1c6cf80e57326cd6079b47a06d359ad0eb435b1cb61ad8e5b0369b1cd8dc1b393635a6c0f15ad399ce0e6b601ad9ac3a35a9ad61d4d6a1acf8359ac366c6b43c71b3c1acf8359ac0396bc635b30d731af180d9ad1d2e639686b366b41ad35a35a6b0d66b46b4d68366b1b46d38736370d9ac6d01d35ac3b43a7474e87335c365c6cb64399ce1ace8d7001b38e6b61e0d39c6d35a1ad39c1ab6366c39ab5a072eb4703b174ea3a74366b1ce36706ae53666b01da6ba61b681b3359ad0ecc356c6b3586b6359ac1ad3639b1b0d9b1ad3680f45ba3635b1ccd874d9b000
  decide +kernel

theorem part_llrrrlrrlrrlrrlrll : start.l.l.r.r.r.l.r.r.l.r.r.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1d8b66c6cd86b36366c1b38d9b0d9b1b36036c71b4e1ccdb1c0ec5ad9356cc3a6b660733936730d6c6d0e7339367300d9cc786b4e8d698d69d1ad3a06b4da1b36743b0d66c6b361acd8d66b03699b386cda700ec5acd8d663659b2c366671b3386cb36660db31b1ab935a1b98dc365b1b330369c6cc74e35a701d8b599acd1b33364d59a86ccd668db19acd81ad8d68e6c6e0da6c6b635a01b36743b0d5ac66d94c6b358e356cb1c1b35a0d6c6d35c8761acd35a3569ad0d9b1cd1acd8d68369c731b3369c00
  decide +kernel

theorem part_llrrrlrrlrrlrrlrlr : start.l.l.r.r.r.l.r.r.l.r.r.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6cd9b0e3566b1acd61b2cd63966b06b358d66b0d966b1b2cd603671ce1ccda70366cd68761b33670d9a6ce0e66ce1b3336701ad8da39b86e0d9b1ad8da035ad31b9874ba4d69d1ad6306c6ccd69ad0d9b3a0d9b1b1b38e1b3635a366c6b0366731ccda603669e1b393b0733c936cc366b475a70d1b366d01b363371b0d96c8d98d6c66cd872e4730d999ccd1ccb6478e361b363366c6c35b16b630d9c0d69ad1b38d6836671b3391b1b3638e66c361b338d99a8e5a371b1c6ccd986b41d33670e66cc39b86d874cd9c03c95a9d92d3c9686c6b38d8d9c68d69ac6b1cb4e360d66b1b335a00
  decide +kernel

theorem part_llrrrlrrlrrlrrlrl : start.l.l.r.r.r.l.r.r.l.r.r.l.r.r.l.r.l.ok :=
  Work.join start.l.l.r.r.r.l.r.r.l.r.r.l.r.r.l.r.l (by decide +kernel) part_llrrrlrrlrrlrrlrll part_llrrrlrrlrrlrrlrlr

theorem part_llrrrlrrlrrlrrlrrl : start.l.l.r.r.r.l.r.r.l.r.r.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6ceb1ec4766723e21bdc236ed1072d3a1ce3a70d69b1b363366c6c1e38d8798f30d9b1b1b36360d986cd5a8e6d87878e0d9b33366686d8f0dc035a6b46b598e39cc6cd8d870d9c746d8e3a00f5a6c3c8e9d0eb1ec474f8835a6b436731d9c3b3835a71ad366c0d98ecd8766c1b6b606c3a746cd8d8d69b381e38d87663cc39b1b66c0d981b363c9b361b3639b071d9c35b0d9b86d8386e6399a6b0e39b361b39c36c1c00
  decide +kernel

theorem part_llrrrlrrlrrlrrlrrr : start.l.l.r.r.r.l.r.r.l.r.r.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1de13cec23ad366c359b6071d9cc6cd838766cd86b60f23b36366c1d074e4e5c86cd8d9b361b66c1cb9b06c75b0eb60f8346cd9c36ce0d9b19ad8d83663b361d9b074b69b81b035a6b4736370d9c38db1b1e3863669c9b33471d8d6c39b1c3803cce707b1e1e381d9b1ad0e3b31c3ad361c76383969ad0d9b1e3b60e34de198ecd8766c1b9b41a768eb60f0d06cd8f1c6c6733631dc368db1e0e3b1b1e38600
  decide +kernel

theorem part_llrrrlrrlrrlrrlrr : start.l.l.r.r.r.l.r.r.l.r.r.l.r.r.l.r.r.ok :=
  Work.join start.l.l.r.r.r.l.r.r.l.r.r.l.r.r.l.r.r (by decide +kernel) part_llrrrlrrlrrlrrlrrl part_llrrrlrrlrrlrrlrrr

theorem part_llrrrlrrlrrlrrlr : start.l.l.r.r.r.l.r.r.l.r.r.l.r.r.l.r.ok :=
  Work.join start.l.l.r.r.r.l.r.r.l.r.r.l.r.r.l.r (by decide +kernel) part_llrrrlrrlrrlrrlrl part_llrrrlrrlrrlrrlrr

theorem part_llrrrlrrlrrlrrl : start.l.l.r.r.r.l.r.r.l.r.r.l.r.r.l.ok :=
  Work.join start.l.l.r.r.r.l.r.r.l.r.r.l.r.r.l (by decide +kernel) part_llrrrlrrlrrlrrll part_llrrrlrrlrrlrrlr

theorem part_llrrrlrrlrrlrrrl : start.l.l.r.r.r.l.r.r.l.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6aed35d30db418f3370ba6b61d399ab07395b38d0e9ad81e303ca6aed8d7630e6d81c0
  decide +kernel

theorem part_llrrrlrrlrrlrrrrll : start.l.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6ea38d6b561c3d18ece2d99a1ec5b36363b01ae63b38b66c7301ad35b0d5a9ad0e6b4d6c074e38f29b3661f280ebb18d7630d96e30d9ad1ce3a741ad369b4075b1b36c61cb5d301db19b636c1b68cdc6d81d8cdb31b60f3871b98db01ad8d68e9c6e0d69ad1ad35a03ad4d6cc3a6b643666b61cf0e7072b99c8d99ad800
  decide +kernel

theorem part_llrrrlrrlrrlrrrrlr : start.l.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x7a6ad61d3c8359ad874f0e781cae672359ad80ed8d9b670c39ad80ec5b3638d4d5a6b8c366c6c6c9b2d369a0e5c66cd61b38e34d66ce301ad368e71b836731b986b4d681d2e9d9474ea0d9b31f0e371f01cad9c723666ce00eb6c635b8c35d8c6b6d183b31d9874e87663b30db26d9074f0e9d0ecc7661d93b3007a6cd874ec678ec074e56ce390e9d33980762de1b86ccd8e359b1874e398d9b19b36306ec36c36d86e0dd86e1ad3c36701d368dc369b46e0e71b874e8e9d00ec5ad696356d8b50d6cc6b6660d9f06cd61b4da359b078f4367c0e9e1b35800
  decide +kernel

theorem part_llrrrlrrlrrlrrrrl : start.l.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.l (by decide +kernel) part_llrrrlrrlrrlrrrrll part_llrrrlrrlrrlrrrrlr

theorem part_llrrrlrrlrrlrrrrr : start.l.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1d69ad0aea94
  decide +kernel

theorem part_llrrrlrrlrrlrrrr : start.l.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.ok :=
  Work.join start.l.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r (by decide +kernel) part_llrrrlrrlrrlrrrrl part_llrrrlrrlrrlrrrrr

theorem part_llrrrlrrlrrlrrr : start.l.l.r.r.r.l.r.r.l.r.r.l.r.r.r.ok :=
  Work.join start.l.l.r.r.r.l.r.r.l.r.r.l.r.r.r (by decide +kernel) part_llrrrlrrlrrlrrrl part_llrrrlrrlrrlrrrr

theorem part_llrrrlrrlrrlrr : start.l.l.r.r.r.l.r.r.l.r.r.l.r.r.ok :=
  Work.join start.l.l.r.r.r.l.r.r.l.r.r.l.r.r (by decide +kernel) part_llrrrlrrlrrlrrl part_llrrrlrrlrrlrrr

theorem part_llrrrlrrlrrlr : start.l.l.r.r.r.l.r.r.l.r.r.l.r.ok :=
  Work.join start.l.l.r.r.r.l.r.r.l.r.r.l.r (by decide +kernel) part_llrrrlrrlrrlrl part_llrrrlrrlrrlrr

theorem part_llrrrlrrlrrl : start.l.l.r.r.r.l.r.r.l.r.r.l.ok :=
  Work.join start.l.l.r.r.r.l.r.r.l.r.r.l (by decide +kernel) part_llrrrlrrlrrll part_llrrrlrrlrrlr

theorem part_llrrrlrrlrrrll : start.l.l.r.r.r.l.r.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6cd62d9ac36ce613a5ad87a2366c6e3616d36369b41ad8d6b0d9c6d360c6cd9a2d9b30e71b39843acd689b36986d35a6cb470e6b35a20f85726ce6ccd69ad0663cea146b62e635b48e974790d66cd171b4da2d9ac46cd8b9c3c5ad880
  decide +kernel

theorem part_llrrrlrrlrrrlrlllll : start.l.l.r.r.r.l.r.r.l.r.r.r.l.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x79d86ec0f5c3ac0ec7a740e71b8756b1d906e8e71ba03b627647993b3487339e83ad368d99b3603a6738e9da00d9b36c386cdd87079d1cb9839d8ec3b01cce8e67306cec6e1ce0d9e36360f4d36706cec6b61ce039e1e1d6e1c1b8e39e86e00d699acc78b98e3969872e4e3635a71b0d96cc6b4731b2d98da3607366c70d8e6cd8d86c3a6cd8db41b1cd9b1b83606ccd936669b30d66a6cd358396c9b2e46ccd8e668d99b1b33600
  decide +kernel

theorem part_llrrrlrrlrrrlrllllr : start.l.l.r.r.r.l.r.r.l.r.r.r.l.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x763b0e760dcce7070dd46c6dc70e0eb4e5a1d9c72c1d9ac3b365b206ce63cc1d6b0f2d83ad1d6b035c6e361b5a7403c5ce19cb638762dc6c33b178d8706b6c38d98d69c6c35b1b1b361cb66c36366074d9c5ae3670363a6d3639ad06c39cae6686b4764d9b16b4d9b03581b334d9a366c6c6ccd0d9a6b47334d9a0d96c9b4b646ec36363671b0d9b1b1bb0e3600
  decide +kernel

theorem part_llrrrlrrlrrrlrllll : start.l.l.r.r.r.l.r.r.l.r.r.r.l.r.l.l.l.l.ok :=
  Work.join start.l.l.r.r.r.l.r.r.l.r.r.r.l.r.l.l.l.l (by decide +kernel) part_llrrrlrrlrrrlrlllll part_llrrrlrrlrrrlrllllr

theorem part_llrrrlrrlrrrlrlllrl : start.l.l.r.r.r.l.r.r.l.r.r.r.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1ced1da1e3c0e763c360f58ec3a7607a7874e03b2d93a1cd96c9d0756a743b2dc63b2035e46e876c8f21d9b1ad9b072d9b0366e36366c6c365b303ad3c8d9b360766c6c738d686cb66c00d9c727a2d1ad8de1c35b1c874ce9cd06ce74358e9d1e3b06b0d9b1e36361b8dc3660d6cc6ccd98771c366d3803666c9b33661ccd3963671b1b3341cdb18d8e78c68e6cd8e1b1ce6c63606ab56a3aa365a72d91b3353669b300
  decide +kernel

theorem part_llrrrlrrlrrrlrlllrr : start.l.l.r.r.r.l.r.r.l.r.r.r.l.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1e9c763b039d70ec3b1d80ece9d07a6763b00dc71d3c8dc1b4e71b03d91aec87b23d6c41b363b3471e3d0397339c0366b8e1b38dc706d9731ac367336381ae4d6c1b396c366c738d8372d86ce66c0dc71bc3c1b4e371c03666cc6b4cd661b4e363671b0d6e1c6c6b4e3607366c760d8e6d8c6c39ad8d366b606c7366c783606ccd4d99b30d5a6b4d60e5c9cb91ccd3668de1c6c6ccd00
  decide +kernel

theorem part_llrrrlrrlrrrlrlllr : start.l.l.r.r.r.l.r.r.l.r.r.r.l.r.l.l.l.r.ok :=
  Work.join start.l.l.r.r.r.l.r.r.l.r.r.r.l.r.l.l.l.r (by decide +kernel) part_llrrrlrrlrrrlrlllrl part_llrrrlrrlrrrlrlllrr

theorem part_llrrrlrrlrrrlrlll : start.l.l.r.r.r.l.r.r.l.r.r.r.l.r.l.l.l.ok :=
  Work.join start.l.l.r.r.r.l.r.r.l.r.r.r.l.r.l.l.l (by decide +kernel) part_llrrrlrrlrrrlrllll part_llrrrlrrlrrrlrlllr

theorem part_llrrrlrrlrrrlrllr : start.l.l.r.r.r.l.r.r.l.r.r.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1e71ce0d9b0ecd83ad86cd87a0f38e46cd1ad59cad41ecd80
  decide +kernel

theorem part_llrrrlrrlrrrlrll : start.l.l.r.r.r.l.r.r.l.r.r.r.l.r.l.l.ok :=
  Work.join start.l.l.r.r.r.l.r.r.l.r.r.r.l.r.l.l (by decide +kernel) part_llrrrlrrlrrrlrlll part_llrrrlrrlrrrlrllr

theorem part_llrrrlrrlrrrlrlr : start.l.l.r.r.r.l.r.r.l.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1ceb43ad86b587ad5a03b345e30de6721d66cc359ac3d51d96a6ccd901eb46d1bad600f26764f41c7a791b8378ece0e0ecdd0799d3c0399b31ce6079a729ec93a1c1e5a62d999b31e38e36366686b353a669d2d03d521d2eed0e1f21e5d630fa074ce9e9035ac746748eacd99a8ea8478f0e783c63b1d878ec1b5cc3835d317698f23b3a1d98369d03ce19a72d1b2d9b0f2363786686ab59a87363b0dc363c7871b0d9cd86d873636c1b1db0ed0de0d83a67274cd1d3398ec99cc07966a78cd39686b580d78c6f21e9d60ee83b1dd03667a47371c072bc99e4f21b506ab969ca3a36669ccc763b0d8d8de1c68792d353b2669d93340f5480
  decide +kernel

theorem part_llrrrlrrlrrrlrl : start.l.l.r.r.r.l.r.r.l.r.r.r.l.r.l.ok :=
  Work.join start.l.l.r.r.r.l.r.r.l.r.r.r.l.r.l (by decide +kernel) part_llrrrlrrlrrrlrll part_llrrrlrrlrrrlrlr

theorem part_llrrrlrrlrrrlrrll : start.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1f384e4e9e472b5a6ce0dc86bb2366d906e386b66c5366c6ce1ad366c1b336c0d6b629b36366c366cd83671b035b3629cb399cc365b3606b66c5366c6ce1cd8d9b06cd8d9b00da5bb131cb6980f63b35a0f6072da6e986c1b38cd99b1b360da366c69b36366c1b0d6d986b6472b5a6cd835a0e751ce0d6d29b36366c36c6cd83661ad94d9b1b361cd8d9b06c1ad9b16366c6cd86cd8d9b06cd8dc0d6d8a6cd8d9b0d9b1b360e6606cbc4cd9b1762635d89c6ce2db1300
  decide +kernel

theorem part_llrrrlrrlrrrlrrlr : start.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x74f63b0ee58dcb40d9ce035d36e383740d9b16cd8d9b06c6cd8d9c366c6cd8361b38b66c738368d9b1a6cd8d9b06c1ce39c1ad94d9b1b361b361b0da9b36366c366c360d6b629b36366c366b4399c1ad94d9b1b361b361ac0dd899b2e49ba4cd78980f63b0f607acd9c635a6ce360766c6cd8c6b366366c6e01da9b583ad998d9b339801cecc8d8e7670ecd8379073b36366c399b3601bc98e7666cd8767001b36366c39b1b360e366c6cd86d8da1c366c6cc6d36366c1b1b36366c366c6cd8383ca7651d4eca0da6cd8d9b0d9b0d86cda6b61ce1b06b94d9b1b361b36c1b0da9b36366c366d0d81b2e4b65cd84d97266cb9b080
  decide +kernel

theorem part_llrrrlrrlrrrlrrl : start.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.ok :=
  Work.join start.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l (by decide +kernel) part_llrrrlrrlrrrlrrll part_llrrrlrrlrrrlrrlr

theorem part_llrrrlrrlrrrlrrrlll : start.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1de870ececd83b03a71d386b4d96ce30db61c39d1cb66986ce0d9ad1b36366c35ce06cd5b30dc7361c06b8d8d9cb39686d8da39c1b363671c6ce360e6c6c1b36366c6cd86ce60da6d873636c39c01ae6363c68e9d706c6ec360ec99a7929cb64e8e635b6266839c6c71ccc763a38ec74706cd8b66c6c365b236636c5b6361d91cc36666ccd86cb64738e1b363366c6c365b88d9c00
  decide +kernel

theorem part_llrrrlrrlrrrlrrrllr : start.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x74e8d6e4761db18f21b368da71b361cb98366ae51ce39b0db0366cd8d8d9b1b0dc5b306cd8db1b1b4d86cb6601acd4dc70d9b1b38d9b0e5cc1b4da39b1b361b3607366c6cd86ccd98366cd8d9b0d99b3007670ece0f1d9b0358ec6758ed06c3a761d3b381ce361d9c3acd835835b26731ad933986cce5b270d6a7474c0ecc6cd1d6c3b071d8ec36783873b0e5d838ecd86cf0706cb66396c8d69b0d9b16cd8d86cb646ce0d9b2d91b336635a1ab5a365b2366c6c00
  decide +kernel

theorem part_llrrrlrrlrrrlrrrll : start.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.r.l.l.ok :=
  Work.join start.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.r.l.l (by decide +kernel) part_llrrrlrrlrrrlrrrlll part_llrrrlrrlrrrlrrrllr

theorem part_llrrrlrrlrrrlrrrlrl : start.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x7b1d6c1cf037a33d1e80f63b360f1d81ce2eb5a8755ccb641d9b0ed36a00d99e386cb5a6c3b2398db8668d99b361cb5b11b31b6c3b48e606b34d9b0d6c6c6cd8d86ccd9b06b1b4d8da6c397360d87334e668e6c66cd8d8371c366c6cd986d3369b06cc072b35cc69c8ea8d666c9ccd8cd9872e638d3c668da5b4e1e46c72d9c38d00
  decide +kernel

theorem part_llrrrlrrlrrrlrrrlrr : start.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1f13c71c9b5cc383e709d8ec3b1371cce707700e9c6c6ce1ccd8db06ce2d9c6365b36237870d9b16cd8d86b5b11cc35a9b2d9c47339b0dc1cae668d96cd88de1c074e2e9b18e697323969ccd1b2d9b0736361b38d8d9c6c365b360dc706cd66b4399ad86c359ac6ccdc6c1cda3601e3b0e34d9c63ad875b06ed06c78ed0f0d83c99a6a764cd3b26683c6c731c733631da36c3b1e0e3b1b1e38706cb6635b2366365b31d1b0d96cc6b646ce1b62dc635b236600
  decide +kernel

theorem part_llrrrlrrlrrrlrrrlr : start.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.r.l.r.ok :=
  Work.join start.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.r.l.r (by decide +kernel) part_llrrrlrrlrrrlrrrlrl part_llrrrlrrlrrrlrrrlrr

theorem part_llrrrlrrlrrrlrrrl : start.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.r.l.ok :=
  Work.join start.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.r.l (by decide +kernel) part_llrrrlrrlrrrlrrrll part_llrrrlrrlrrrlrrrlr

theorem part_llrrrlrrlrrrlrrrr : start.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x75a2a
  decide +kernel

theorem part_llrrrlrrlrrrlrrr : start.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.r.ok :=
  Work.join start.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.r (by decide +kernel) part_llrrrlrrlrrrlrrrl part_llrrrlrrlrrrlrrrr

theorem part_llrrrlrrlrrrlrr : start.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.ok :=
  Work.join start.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r (by decide +kernel) part_llrrrlrrlrrrlrrl part_llrrrlrrlrrrlrrr

theorem part_llrrrlrrlrrrlr : start.l.l.r.r.r.l.r.r.l.r.r.r.l.r.ok :=
  Work.join start.l.l.r.r.r.l.r.r.l.r.r.r.l.r (by decide +kernel) part_llrrrlrrlrrrlrl part_llrrrlrrlrrrlrr

theorem part_llrrrlrrlrrrl : start.l.l.r.r.r.l.r.r.l.r.r.r.l.ok :=
  Work.join start.l.l.r.r.r.l.r.r.l.r.r.r.l (by decide +kernel) part_llrrrlrrlrrrll part_llrrrlrrlrrrlr

theorem part_llrrrlrrlrrrrl : start.l.l.r.r.r.l.r.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b2d4d96c8d99b4d836c6b61acd668635a6ad1b3661ce366c236c5b89b362d6c46d368da6d06ce63569acd4359ac6b68d7031b2d93716c8da6c6d36835b1b3561b3359ac1839ad35a2756b446b65a6cb644d9ad3568e0366d3699b4da0cc6cecd851ad8cd59ad351b5368db26d41d6c18e66b56369b46d4da0f0c1b3662e39b45b3588d6c572d6c4366c6cd85b1b36366b0b669b3611b3668b8da6d85b35880
  decide +kernel

theorem part_llrrrlrrlrrrrrllll : start.l.l.r.r.r.l.r.r.l.r.r.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1b4d9ac3b30ea6b51d4da8738d9c36671ad983666b46b3c36700d6b98d730da6b980d66b46b4d686b4d66b41acd8d98d66c6b360e6c71b5386b4da39b1b01cd6b0f43a71ce87336359c6b0d9b1ccdc00e71b879726b41ae706bc3a1d38dc3ce3639b0e60d9ad1ce3a7035cc7a6ad074d7301b8b92d9731395c96cd8b9a2366c6ce1ada363661b34d730de1b0d66c6ce0369b46e57334361d3788d749b40d99b1b3346cd8d8d9b1b07334e668e99cc73341cb93a5c8d9b1b31ba36361cad68d9c366c6c00
  decide +kernel

theorem part_llrrrlrrlrrrrrlllr : start.l.l.r.r.r.l.r.r.l.r.r.r.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x73398f2b64d5b40d99cce9c0dc7839c6e1e667306b35a39c6e06b63cd839ae6035a5ad274b65a4733936738366c371b1b0d5ad1bc361b3636701b4da35d26c39b91b4da06ccd98d99b1acd0ec669ccd1d3398e668397272e46cb68d98d9b1b0d5a6ce1b2d9b0e600eb59c1dce1b63b01d9c3b381b39c6c3ad06e3636b61d075a6c36cce0eb361d99cc6b035b1ad83ad1b5a1e8eb41acd9b0e6ae8072d2d663697385b2d23761c6c6dc38d86d8d8d98d6d871b036ce2d9c7306c735b1a6cd6c0d86bcc63639b362d6c6ce06c0d99b31b334d9872d358e669ad072e4e5c8dc6c6c6f0e346cd8d8dd86c6c00
  decide +kernel

theorem part_llrrrlrrlrrrrrlll : start.l.l.r.r.r.l.r.r.l.r.r.r.r.r.l.l.l.ok :=
  Work.join start.l.l.r.r.r.l.r.r.l.r.r.r.r.r.l.l.l (by decide +kernel) part_llrrrlrrlrrrrrllll part_llrrrlrrlrrrrrlllr

theorem part_llrrrlrrlrrrrrllr : start.l.l.r.r.r.l.r.r.l.r.r.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x7b1ec70763b0366c3ab5395ca0f638e9c1b361ad9ab40f4ec3c1c9e5729cae5079c738366c372b94e57280
  decide +kernel

theorem part_llrrrlrrlrrrrrll : start.l.l.r.r.r.l.r.r.l.r.r.r.r.r.l.l.ok :=
  Work.join start.l.l.r.r.r.l.r.r.l.r.r.r.r.r.l.l (by decide +kernel) part_llrrrlrrlrrrrrlll part_llrrrlrrlrrrrrllr

theorem part_llrrrlrrlrrrrrlrll : start.l.l.r.r.r.l.r.r.l.r.r.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6cd8da72e90db360d95cc9b51cad93a1b2cd998d95ac3659b331cae507339369c730366c6b4e97486d9b06ad35a3969ad0d5a6ad4732d356839ac6e1b6361ad6368e6b1b8035d26ba46aea5c8e1ad3a39726b43666b4e835a71ad31ad3a35a741cb4e5c80e71e91bb0738eb930e76072ce5d0e7471d9ce1c686ce3b301b62da6c3c8d8e5cd8668d9b19b36361cb5b11b31ad8cdb1b0ec8d835a6b1ad35a0d9b1d86cd86c7363b0e70d86b63639b0d99b30d8d9b1b61cd8db06c1cce63a6730ec66cc74cd980dab45ccd3963969c69b8cd0d69acd00
  decide +kernel
