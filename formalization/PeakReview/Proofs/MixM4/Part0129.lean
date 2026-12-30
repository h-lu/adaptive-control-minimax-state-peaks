module

public import PeakReview.Proofs.MixM4.Part0128

/-! Mixed root 4, leaves 2531003 through 2550929 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrrlrrlrlrlrl : start.l.r.r.r.r.l.r.r.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1ab539a35a6b4355b2d46ad4e6a0d98e9c6b6386ce9c1c8db1a6cda1cd8dc1cd398d69b635b01b6361ad39a35a734355cb46b539a0d9c0d99ce35a39835a6d36c1b36c39c1ae535a35a6d06d8d86b4d68d69b4356c71b3636836706b369b61cd86e30d9b61b60db1a6cda1cd8dc1ad39a35a6d8d6c06d8d81b38d369b46b61b8d80ea9aad5a86e85b363b09ab5396a396a9ce4356ad1ab4d96c834ea9aad96a1cdaa186b9986ab5356a8d6ca6b50d5ad1ab5356a0d3a9c6ada386cda7068e69cd1ad369ad81ad4dc8da9b06ce1ab54e728d729cd0d56cb51aad4e5aa0e4366cd8d80e4
  decide +kernel

theorem part_lrrrrlrrlrlrlrr : start.l.r.r.r.r.l.r.r.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1ad8d366d839b46e0d6a7346b4da683670d8d69cd1ad369ad81cad539ca35ca7341b3868db1b1cc6b6366c366d839b46e06cb6c4e5b21ad8d366d8366d1ce0d729cd1ad36c6cd80dc6c360db1b1b31b4d9a36c6c1b319b634d9b60db1b0d6a6b46b4d9a0dc6c361b38d8d9ad873686e360d93366d87361b386b4db1b360d9ad86cd81b3868356a9b51ad4da1acd68d69ad41a66ad4d56a8d56a9ab650d6b46b4d5a0cc6d3635b1a6cdb035aa6e46d4e60d98ce56ca73946b94e686ad4d96a8d5aa6e507261ad368d9b835a9b46b4da0d98cd6a6b46b4d686ad356a35a9ad0726366d1cd86ce1ad368d9b3606cc66b4da6cd8366d86d835ca7346b4da0dc70c0e4
  decide +kernel

theorem part_lrrrrlrrlrlrlr : start.l.r.r.r.r.l.r.r.l.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.r.l.r.l.r (by decide +kernel) part_lrrrrlrrlrlrlrl part_lrrrrlrrlrlrlrr

theorem part_lrrrrlrrlrlrl : start.l.r.r.r.r.l.r.r.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.r.l.r.l (by decide +kernel) part_lrrrrlrrlrlrll part_lrrrrlrrlrlrlr

theorem part_lrrrrlrrlrlrrll : start.l.r.r.r.r.l.r.r.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6b5398e69cc35a6b46ad4da0e4cd5ad1aada1d4d5ad064d9b4db06d8db0d9b0734e6399cc1ad935a1b36366c35a6d1b539836710da6d8d9b06d8d9b0d9b06cd4e639a7306ce1a6d4e6369b4355ad1cad4e60e4c6cd8d8d98d9b1b361b636c1b635b0d9b0365ad6272d90db1a6cd86cda39c1cd398da6d8d9b01cd8d8835ac6ad356a1d4d6b056ea38a6ad4e672399b27360d66cb46cb53716c834cd5ad1ad39686d6356b4146ab5396c8e56a9ce60d66cb46ad4dc5b20d3356b46ab65a87535ac1939cc738738d9b1b3606e2d5399cc399b8c74e606e36272d4e7239ca73835a6cb46cb5399b20e4c0c
  decide +kernel

theorem part_lrrrrlrrlrlrrlrl : start.l.r.r.r.r.l.r.r.l.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6
  decide +kernel

theorem part_lrrrrlrrlrlrrlrrl : start.l.r.r.r.r.l.r.r.l.r.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b62d939a7630e66d8c7398355a9b362e546ccb54db19ad88365356a6cb51b2d5399b21acd5a3569ccb506639cc6cdc399b06cd8d9b0d9b1b3981b6335b18dcc74d0da74c74d81cb64d6873398e70e731ce0d9c5aa6d8cd7186d8cd7139a74c0d726d039cc7386cd6c6cd81b2d6539d30e727381ce3627336539cc39cc7383996a6d8b6711b2d5399d303931ad8d9cc369b60d9b61b839cc6cdc399b06cd8e66c36c6ce60365b6272d90e71b36366c1b36366c36c6d81cd3b18e9cc39cc7381b2d935c80
  decide +kernel

theorem part_lrrrrlrrlrlrrlrrr : start.l.r.r.r.r.l.r.r.l.r.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6cd8d9b0db1b60db1b61cd839cc738738d9b1b360365b49ae4399cc6cdb1b6072d539c8e727381ae4d68366c6e1b31b36366c35b1b360db1b361b36c06cd6359ab4365b21b6366c366c366d1ce0e69cc6cd8d9b0d6c6cd80e5b26b90366d87386e386cd8d9b0d6c6cd836c6cd86cda06cb71396c86cd8d9b0da6d8369b61cd839c9ce1cd366c6cd80e5b26b906e334db1b361cdb07368d8366c6cd686d8d9b0366d8738738e1b36366c366c6cd8366c6cd86d36c06b6366c35c80
  decide +kernel

theorem part_lrrrrlrrlrlrrlrr : start.l.r.r.r.r.l.r.r.l.r.l.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.r.l.r.r.l.r.r (by decide +kernel) part_lrrrrlrrlrlrrlrrl part_lrrrrlrrlrlrrlrrr

theorem part_lrrrrlrrlrlrrlr : start.l.r.r.r.r.l.r.r.l.r.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.r.l.r.r.l.r (by decide +kernel) part_lrrrrlrrlrlrrlrl part_lrrrrlrrlrlrrlrr

theorem part_lrrrrlrrlrlrrl : start.l.r.r.r.r.l.r.r.l.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.r.l.r.r.l (by decide +kernel) part_lrrrrlrrlrlrrll part_lrrrrlrrlrlrrlr

theorem part_lrrrrlrrlrlrrrl : start.l.r.r.r.r.l.r.r.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6ce2d3a9ab6873a866e388d6b0ea6ab96a1ba86763b09b53639a730d5ad1ad4da0e4ea6ab6873a861ad9c60d5b8e2d1b46ce2d36a6ad5a1cda85b8e235ac0c
  decide +kernel

theorem part_lrrrrlrrlrlrrrr : start.l.r.r.r.r.l.r.r.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1ab5365a8d56a9ce50d5ad1ab4d96a0ccea6ab56a1ba864e727387339c1b2d4e5b2396a9ce606c99aad4d68e5a9cc356ad1ab5396a0d30e729ce1b4e686ab5396c8e56a9b941b266ab5396a8e5729cd0d56ad46ad4e5aa0e4c6cd8d9b0db1b60da6d87360e727386d35b1b360396c9ae439a9cc734db1b36072d539c8e729ce06ce183a6b5a1ba15b38a6ad365a8d56a6cb6435ad1b35683336a6ad5a1cda851ad356a356a6ad50d6b1b35a0ccea6ad5a86e85355aa733646b94e706b4d5a8d5a9cb641a66ad4d96a355aa72d9435ab46b4d96a0cc0c
  decide +kernel

theorem part_lrrrrlrrlrlrrr : start.l.r.r.r.r.l.r.r.l.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.r.l.r.r.r (by decide +kernel) part_lrrrrlrrlrlrrrl part_lrrrrlrrlrlrrrr

theorem part_lrrrrlrrlrlrr : start.l.r.r.r.r.l.r.r.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.r.l.r.r (by decide +kernel) part_lrrrrlrrlrlrrl part_lrrrrlrrlrlrrr

theorem part_lrrrrlrrlrlr : start.l.r.r.r.r.l.r.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.r.l.r (by decide +kernel) part_lrrrrlrrlrlrl part_lrrrrlrrlrlrr

theorem part_lrrrrlrrlrl : start.l.r.r.r.r.l.r.r.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.r.l (by decide +kernel) part_lrrrrlrrlrll part_lrrrrlrrlrlr

theorem part_lrrrrlrrlrrlll : start.l.r.r.r.r.l.r.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x7a6e9b619871a6e3743c63b1d1d8ec1ce3703b1d1ce86e39d0756cd8d0db366c6cd8035d35b0dc361ba333b1d1ce1d8d6c3740373a38d1e3339c6e1cdb0f01cf8cc03b33a71b874cdc0d9e8e5e380dac6b6c66e86e303a9ad66c1ba0eae6c39a7383aa6d681d9c3747079c74db073b0c734e70e71ce03cb9c39c74d6c0ec9b2e6c01e71cdb06e8c6ae68e69b80eb9c399d35c0ea6ad680d5b8dd0dd1874d70e363b31c78ec1ce39b6000
  decide +kernel

theorem part_lrrrrlrrlrrllr : start.l.r.r.r.r.l.r.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1f38d8d98d5cd1b3701f272d1bc81acdc73a1b8c371ba1b1d6b6390e71b01ad9e1a36672e70d9b03a6dc6607a9ab686ce703b386ce0f38e70e71b8355b351b539c07c9cb9c1ce3a80ed39c366c35ad1b3607a9ae706ce701e6d1c69b4dc366c0f34dc3678356b46b4e7000f99d838ecd8e6e9076703b39e41d9e07672d8e583b39b00e65d9c760e61f0dc70e63ba4e5ce0e71b907671d800
  decide +kernel

theorem part_lrrrrlrrlrrll : start.l.r.r.r.r.l.r.r.l.r.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.r.r.l.l (by decide +kernel) part_lrrrrlrrlrrlll part_lrrrrlrrlrrllr

theorem part_lrrrrlrrlrrlrll : start.l.r.r.r.r.l.r.r.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1ef2361c7a5b1d8cf06f31c3a5e3a03e4da37901e5e38738d1e4e5d8e03b8e0fa2ce71d36c1d35b0e0766c7939763007b12f937670e0dd90790ef2366c1c7c9766c3b21d98f23c7607c9c397663c80f93e48dc00
  decide +kernel

theorem part_lrrrrlrrlrrlrlr : start.l.r.r.r.r.l.r.r.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1f38e9b60e9ad870e69d38738e701e5ce1ce3b1ae079365ce01acdcc6cd86e86e8c3a6d8669d9b0f23e1d83c7473b006b39c73b06ec30db1ae1ba1e8c7938eb1e60e71b03a6e9d86681d978d8d86d38f31d81d9355b38cd80ef2366c0f66c3a6cc3ad87660ec761b635b0366c69cb1d366c35b1b3074d8d6c68ecd874d9b007a5d9b0ecc1d98e8ecd876606d9c69b0d697636636803d3a3b1d839c6e0d65d34d71873363b1d01e5d8e1d38ec760764de34d807b1ad86e87a31ce3b1d839c7635b00f4e39c36c6cd86e8399aa74e61ce63b1d000
  decide +kernel

theorem part_lrrrrlrrlrrlrl : start.l.r.r.r.r.l.r.r.l.r.r.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.r.r.l.r.l (by decide +kernel) part_lrrrrlrrlrrlrll part_lrrrrlrrlrrlrlr

theorem part_lrrrrlrrlrrlrr : start.l.r.r.r.r.l.r.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1ecec1cc779272ec741cf483b8e07c9cb9c1bc83b33b03ce363a6b870e5ce1ce39c07749cb70737201b32f1b38ec1b30f1b363b06cc7c9cb9c1ce3aa0ece3b003e4e65dc70e0e71b36c80
  decide +kernel

theorem part_lrrrrlrrlrrlr : start.l.r.r.r.r.l.r.r.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.r.r.l.r (by decide +kernel) part_lrrrrlrrlrrlrl part_lrrrrlrrlrrlrr

theorem part_lrrrrlrrlrrl : start.l.r.r.r.r.l.r.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.r.r.l (by decide +kernel) part_lrrrrlrrlrrll part_lrrrrlrrlrrlr

theorem part_lrrrrlrrlrrr : start.l.r.r.r.r.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x7b1d8726c7c9b1bc83b383b3396e1b8dd01d6737203672f1c37186ce781bc663672cd00f8e334e5d9c387670e3ad87c00d7d1635b8dd0d60dc3d186b3b39b075c1b663b0763b0e74035b58ec374391b3d87c1d8e874b073b8cc0
  decide +kernel

theorem part_lrrrrlrrlrr : start.l.r.r.r.r.l.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.r.r (by decide +kernel) part_lrrrrlrrlrrl part_lrrrrlrrlrrr

theorem part_lrrrrlrrlr : start.l.r.r.r.r.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.r (by decide +kernel) part_lrrrrlrrlrl part_lrrrrlrrlrr

theorem part_lrrrrlrrl : start.l.r.r.r.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l (by decide +kernel) part_lrrrrlrrll part_lrrrrlrrlr

theorem part_lrrrrlrrrl : start.l.r.r.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1e365d9d826e38ce69b721ce076b44f625b67386cd836035b389ab67146e38cec9b2d9c731b06db21ce0dc71a69d5355b2b50db543939c60753aa395b8d8c72adc6c6680
  decide +kernel

theorem part_lrrrrlrrrrll : start.l.r.r.r.r.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1b8e371c2e5c936a6d1ab67168da1ce36a6d05b8e371c2356a6ad93665a86d4d5ad06d36c366d05b6a370db46e0c6b4e2d39b1b85ad8e88db0d69ad16b4e89b36c39b0b99b31ad846b60d69b2b46d86ad4d996d3235b02da9aad9c5a1cd5aa1b4d6c39b410
  decide +kernel

theorem part_lrrrrlrrrrlrll : start.l.r.r.r.r.l.r.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6ab5a8d6a6b436a6ad6a0e4e71b4e1b39868d69b46cd39b41ad368d69b41b386ab5a8d6a6b436ad46ad4d6a0e4366ce360d69b46cd86b4d68d69b41b31ad8e35a6b436d1c6d36383661b33369cd86ce0db1b0d69b4d1b368db06b535a35a6d06cd81b3366c6cc0e66cc6cd85b363b09ad6369b436c6b60ce9ab5a1ba11ad61ada366b4369b60ce66e31b398635a6d1b4d86cd8d9b069ad35a8d6a6b435b1b35a0c366cc0d366c7619b31d4d5ad0dd50e4ec761874e35b1b0d9d383663671b38730d69ad1ad3686ab5a8d6a6b41b3874e35b1b0d9d383981ab67168d9b1d866c9d4d56b50dd0cd9b1d8606b58d9b30d6c6b581c8
  decide +kernel

theorem part_lrrrrlrrrrlrlr : start.l.r.r.r.r.l.r.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1b363a336639b51b869b363b0c399b31ad19b38d98c6b5a369b4369ad83939c6d386ce61c8356ce2d1ad3a2d6939b1b16cd8e8835b1b3586b635ac0d36c9ad2d9b1d8726c1cd5ac86d5356b439ad41c8
  decide +kernel

theorem part_lrrrrlrrrrlrl : start.l.r.r.r.r.l.r.r.r.r.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.l.r.l (by decide +kernel) part_lrrrrlrrrrlrll part_lrrrrlrrrrlrlr

theorem part_lrrrrlrrrrlrr : start.l.r.r.r.r.l.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1b5357333439b50da6b61cda0cdc6c6e3618e65a7536b43750ce711ad8736a8dc33b1d84d56b51ad4da1b58d5ad0727536ad43750c35b306ad9c5a368ec745a74dac370b6711b6067535738cd0db50e6d1b6830
  decide +kernel

theorem part_lrrrrlrrrrlr : start.l.r.r.r.r.l.r.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.l.r (by decide +kernel) part_lrrrrlrrrrlrl part_lrrrrlrrrrlrr

theorem part_lrrrrlrrrrl : start.l.r.r.r.r.l.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.l (by decide +kernel) part_lrrrrlrrrrll part_lrrrrlrrrrlr

theorem part_lrrrrlrrrrr : start.l.r.r.r.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1dd89d8bb1e079c3b641b8ec70798f0f61f03d87c1e8f40ecbe1b386c1f87386c7339e839c7803e272f1c1ced900fc38f478363b1799d83b076363ad875c01dc9cb1ce5d20766766e0ece0eb661d6c0ec79874e80ecce5d70e1f0e3d1e0039cd9c760dc8ec6d36c8d9975c3670e60e71b64db2078d9c7601f32d9939a71cb8d63a6836c9b91cccd6b01db991b35c074e71e1b386cc798e9b61b83e1b381d399b0f86ce0eb336c6e079a6e806ccd98d71b386ce1b30e6cc6c6b4d1d8d68e71b0f1b386ce00ea6e64e696d9c39839c6cb535a800
  decide +kernel

theorem part_lrrrrlrrrr : start.l.r.r.r.r.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r (by decide +kernel) part_lrrrrlrrrrl part_lrrrrlrrrrr

theorem part_lrrrrlrrr : start.l.r.r.r.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r (by decide +kernel) part_lrrrrlrrrl part_lrrrrlrrrr

theorem part_lrrrrlrr : start.l.r.r.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r (by decide +kernel) part_lrrrrlrrl part_lrrrrlrrr

theorem part_lrrrrlr : start.l.r.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r (by decide +kernel) part_lrrrrlrl part_lrrrrlrr

theorem part_lrrrrl : start.l.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.r.l (by decide +kernel) part_lrrrrll part_lrrrrlr

theorem part_lrrrrrll : start.l.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1e7514f33a28ad956cca94de53b2d0a76c9c515aad952ada71a59ab4d8da4b1528
  decide +kernel

theorem part_lrrrrrlrlll : start.l.r.r.r.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1ba2b5aa751acd9619355b58a8
  decide +kernel

theorem part_lrrrrrlrllr : start.l.r.r.r.r.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1ab35993566ce2c3559b332c356b1c2e71b46b16ad999356d388d5b33236a70c6b4e68d6b0b5aa6b51ab67135aa1b4e8da9b4186d38da8d62d5b326ad9b11ab56c46b536861ab2d69b1b1365aa84d5b32c6ae546acda716355b32c1b53a35ac6d416cd8da2cda9b46b536a1ad35a135b1b16738e9c366c2c367386cd859ad535a8d5b389ad50da69b539831b36368b369b46d4da1cce70583959ab663689ab69961b2b4d99cc6b13959b36362c08d566cccb1b32cd9b1b161ad2d365b345b06b365a36b05b4e368d8b355ac9ab66c472b5b11ad4da1a39c7386cd859ad9c4db32356cd89ad9c4369d1b53682c369c69b4da3985b1b2db135a369356b49ab661b64da83360d5c96c74cce71b0b586ab3999608
  decide +kernel

theorem part_lrrrrrlrll : start.l.r.r.r.r.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.r.r.l.r.l.l (by decide +kernel) part_lrrrrrlrlll part_lrrrrrlrllr

theorem part_lrrrrrlrlrl : start.l.r.r.r.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x75a6d0ba6cd874d9ac0bad1d685ad359b0d69acd604e6ccc79e1e1d3878f01b93b3635b01b666cc3b3c4d9bc01d5a8d9b1ab6506cccd998d68d66cccd91e5a1ab4d99b26ac1d38ea1d2e4da70d6839726d1b63b46365b360d9cc6b61c83666cc6ad986b4d9a1b2d6359b26ad90d9acd43ac4ecd86ad4d99c9b3381b3a760369c6c6a74da3636603ab1d61acd5a680e71d15b358d6b429d98eb42b666a6cd1ae359b30d9c3ac4da71b1a850
  decide +kernel

theorem part_lrrrrrlrlrrl : start.l.r.r.r.r.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6cbce1dd06365cc6d368da3661ae66371ab1b86b53606cd8d9cc366c6cd86b4d6836673c3c35a1ab4d5a8d71ab435a731b4e601ba3671a6cd8d60dd1b8d8d935c6e1ad4d806cce635cc369b0dc71a6f0d86ad987334dc6b0359a69b334d9980ec74e67386cd86cd8d83ba6339c6b4d6c1b380db3c6361ce3670e71ce0d5b1ad46b8d5b01b5b31d1cf072ec7074ecd0e69d9839d873ac00d999b89b39c398db35a1ce06d935ce39d0e603b1c6c6b89d8ee0f18d66d873a06ad6368d935a71ab51cce606b9c4e7466766c3d3a0f1c0d9a6e35a1ae1ad49b2cd9b1b0d99ce360d66cb46ad5806adc4d6a6c6a3a9b3a8dc36900
  decide +kernel

theorem part_lrrrrrlrlrrrlllll : start.l.r.r.r.r.r.l.r.l.r.r.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x763ad0e767039d1cf03596ad361acda0d6a6b51cb56a1b38d8367b0c6e8c7358f1b383ad1d9b03a9e06cd33666c723566cd8d0d66c9acd366c683666acd61ab5603e4673ac3e41b3b861b3635a9cc3669b360766c3d983b275b3603c675b0f40dc9d98d9b1b3606e39ad8e074d9b0ece60dc9d9ac0356cd8c6ae561aad9b1a356cd8c1ad6369c356ac6b500
  decide +kernel

theorem part_lrrrrrlrlrrrllllr : start.l.r.r.r.r.r.l.r.l.r.r.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1dc8ec36766c1f20d9dc30e6731ad4e61b3366c0ecd8d6c1e66cd81d6c70ecd8d9b01d6c3e43b361d6cd8074ba4e5b361b36366c0d9ace8d6c740e5ac6b3479366c6cc1cb93b386cd8d9b006ad9b1ad18d5b363630d59b36366c346ad9a6c60d5aa6b51ab56356b00d78c6cd1ae6368da7073b363683e90ecc7666cd81ceb63a03b19b8f46b63a0ec0d5ab1d46ad958d5ab07334da71ce00
  decide +kernel

theorem part_lrrrrrlrlrrrllll : start.l.r.r.r.r.r.l.r.l.r.r.r.l.l.l.l.ok :=
  Work.join start.l.r.r.r.r.r.l.r.l.r.r.r.l.l.l.l (by decide +kernel) part_lrrrrrlrlrrrlllll part_lrrrrrlrlrrrllllr

theorem part_lrrrrrlrlrrrlllrl : start.l.r.r.r.r.r.l.r.l.r.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1ad9e31b60e6746cce9a1ce8d9d06ad98d5b235cc6ad980e9d8eb60ec766c0d6cc7473c0ec69d366c1ad8d3b31b360763b343a69d9b003671cf43c3c673d01b2d698d5b3630e6746cb98356a751ab66356a075d8c70e9b31d9b076363b360763ad83b1d9b01b36335b1b38366c66cd8d90d6c69d366c1b3633b1b3800
  decide +kernel

theorem part_lrrrrrlrlrrrlllrr : start.l.r.r.r.r.r.l.r.l.r.r.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1e8ce7a0d63c9d6c1ec875c3d0e9ec03596cd8c6ad9b186ccec68d96b6306ad4ea356cc9ab5035b3d8637921ad8d9c3b3635a0d9b1b276635a6c0e6cd8766c6b41d8d9c3ad360366c66cd8d9b0d9c1b363366c6cd86c86cd8d36cd86cd8366c66ccd9b0d9c00e59b1e33e4781ab6718ea356cd8c7950e66c753981b38eb3a1ecc1ceb5b01e8cf87a0366c69ad9b0d9b06cd8cd9c6cd86ce06b63663a6cd8366c69d9c366c06ab66c6cd868d5ad3630d9b19b363668d91aad69b1a00
  decide +kernel

theorem part_lrrrrrlrlrrrlllr : start.l.r.r.r.r.r.l.r.l.r.r.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.r.r.l.r.l.r.r.r.l.l.l.r (by decide +kernel) part_lrrrrrlrlrrrlllrl part_lrrrrrlrlrrrlllrr

theorem part_lrrrrrlrlrrrlll : start.l.r.r.r.r.r.l.r.l.r.r.r.l.l.l.ok :=
  Work.join start.l.r.r.r.r.r.l.r.l.r.r.r.l.l.l (by decide +kernel) part_lrrrrrlrlrrrllll part_lrrrrrlrlrrrlllr

theorem part_lrrrrrlrlrrrllr : start.l.r.r.r.r.r.l.r.l.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1b33d9b07ac1ed0f41e8bd10
  decide +kernel

theorem part_lrrrrrlrlrrrll : start.l.r.r.r.r.r.l.r.l.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.r.r.l.r.l.r.r.r.l.l (by decide +kernel) part_lrrrrrlrlrrrlll part_lrrrrrlrlrrrllr

theorem part_lrrrrrlrlrrrlr : start.l.r.r.r.r.r.l.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1b3639c759d078758f60e71f40369c6d386d3b078ce78783678c3a9b1ad4ea1b36366c06cd8d6c746b4d9b0eb4078cd8d6c366c74d86b39839726c73a3c399ce06b4d6a35a6b4369b1b4d80da71b4e1b4ec1b363678c3a9b1ad4ea1b36366c01b3635b1d1ad8e1b38d983b1d83666cc6cd1d8cdce0d9b0d9b1a6cd06cd8d6c746e386ce8d9c00
  decide +kernel

theorem part_lrrrrrlrlrrrl : start.l.r.r.r.r.r.l.r.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.r.r.l.r.l.r.r.r.l (by decide +kernel) part_lrrrrrlrlrrrll part_lrrrrrlrlrrrlr

theorem part_lrrrrrlrlrrrrl : start.l.r.r.r.r.r.l.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6f587a1a35ccd1b3a36674d839d0d5acc6b41ba78763ad81ad8e86b4d4e9b33439d01bc933ad87a1d9c3d81b3c60d99d8d1accd6c68733b0d99d341ab66c6356cc8d5acc6ad6980ee931d9b0ecd8d9b03a6cd8766c6cd80ec7b0763b360366c72766c366c6b41b3634d96cd86b4d81d353b33435b1c9d935a6c00766639c6ce1b39c1b35a360db4e366cd86d983718e6c74ec1ce01ab536b4369d6366c0d9ad1d6c0d66b35875835a9ad46ad61ccd83ad1e87671b360f6701bc3741ad3670d5b30e761b34d9b039a9d606b3336669a8d9b19b36366c390d5b1a6b366c35a0d66cb46b540e715b4a6ab56ad140
  decide +kernel

theorem part_lrrrrrlrlrrrrr : start.l.r.r.r.r.r.l.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6cceb2765b0753839c787387631b4e368d986ce634e9d46c35a6b51ad86d4e078cf1e0d6c366c74d86b36683a7873c1b39873b0f0e71cec06b535a8d69ad4369b1b4da01b370d8f1c369b46d46cc3699d8f0d86b63568e5c35a9b01acb5356a3b19d686cd86ce34d660d59b1e2b540
  decide +kernel

theorem part_lrrrrrlrlrrrr : start.l.r.r.r.r.r.l.r.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.r.r.l.r.l.r.r.r.r (by decide +kernel) part_lrrrrrlrlrrrrl part_lrrrrrlrlrrrrr

theorem part_lrrrrrlrlrrr : start.l.r.r.r.r.r.l.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.r.r.l.r.l.r.r.r (by decide +kernel) part_lrrrrrlrlrrrl part_lrrrrrlrlrrrr

theorem part_lrrrrrlrlrr : start.l.r.r.r.r.r.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.r.r.l.r.l.r.r (by decide +kernel) part_lrrrrrlrlrrl part_lrrrrrlrlrrr

theorem part_lrrrrrlrlr : start.l.r.r.r.r.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.r.r.l.r.l.r (by decide +kernel) part_lrrrrrlrlrl part_lrrrrrlrlrr

theorem part_lrrrrrlrl : start.l.r.r.r.r.r.l.r.l.ok :=
  Work.join start.l.r.r.r.r.r.l.r.l (by decide +kernel) part_lrrrrrlrll part_lrrrrrlrlr

theorem part_lrrrrrlrr : start.l.r.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x7666359b34d9a3b3436c6b4c383a7873e07278e70dc1ad3636666b350d9b1b4e3670d66cc0d96a6c6ce34d98d99a0d9b1b361b363680e735d9b0c741b2e5c8d99bc3661cb670366731e2d9c1b336633666d38d9c36706ccd983b345b33668ecd003e66b4c733661ce363a71b06cd968f301f384d666b1b1b336358d9686b4d6c746ce0d9b36606d35b0dc39ad86d61ad81b36359b0d9b1b360d9ac6d803ad35a1e8e56ca0e69cc65b58da8d9ab0e626ad9a3a2e669b4e36986ad9a11b335a635a636668b5a6c6b4e1ae4da1ad38d8475356a0
  decide +kernel

theorem part_lrrrrrlr : start.l.r.r.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.r.r.l.r (by decide +kernel) part_lrrrrrlrl part_lrrrrrlrr

theorem part_lrrrrrl : start.l.r.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.r.r.l (by decide +kernel) part_lrrrrrll part_lrrrrrlr
