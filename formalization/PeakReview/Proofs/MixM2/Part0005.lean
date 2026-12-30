module

public import PeakReview.Proofs.MixM2.Part0004

/-! Mixed root 2, leaves 87575 through 105108 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M2

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llllllllrllrrlrlr : start.l.l.l.l.l.l.l.l.r.l.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x72fe48e5a6b3581e0dd3871e5c8ec35e3353a1b369c6cb39606cd8d60fc8d9036c76369b0d9b386c6cd9a381b9b1b636076c3c3b61e0e6d3661cd8736c6cc39b36035b26d1b4da1b4e356d0d9c6b40e5e364e1cce71b1b29b341d36a35b234dc6da1a8ec6699738d8e8c1b336356a35a6b43675460f62f311d38e70d9c6ce078d38f1a71b8e339c60d6c6cd86b3568e7401cb69c3a66c366b1b1ad26cd68b90d6c734db19c83b361d87663b0733669a35a8e5b349ad9073356366b4399b326cd9a68399673331aad365aa06cd8d635a7186ce71b1a66ccc366aad543565b2c9ad0d6686cd8e35b31e60d69c72cd61ad4e8d66b50366c6b435cb386b55ac1b34cb66635aa86ccd00
  decide +kernel

theorem part_llllllllrllrrlrl : start.l.l.l.l.l.l.l.l.r.l.l.r.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.r.l.l.r.r.l.r.l (by decide +kernel) part_llllllllrllrrlrll part_llllllllrllrrlrlr

theorem part_llllllllrllrrlrr : start.l.l.l.l.l.l.l.l.r.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x7e5c82fad04f9399ce70ec0d9b1b38d981ee46cd9b01e5c9b98f2372741b363660fa5d2366b00e6cd8d9b0d6687b1b341cd99b1a8f6341cd9b1a3b33436b27540
  decide +kernel

theorem part_llllllllrllrrlr : start.l.l.l.l.l.l.l.l.r.l.l.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.r.l.l.r.r.l.r (by decide +kernel) part_llllllllrllrrlrl part_llllllllrllrrlrr

theorem part_llllllllrllrrl : start.l.l.l.l.l.l.l.l.r.l.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.r.l.l.r.r.l (by decide +kernel) part_llllllllrllrrll part_llllllllrllrrlr

theorem part_llllllllrllrrrl : start.l.l.l.l.l.l.l.l.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6f16d98c73398356e546e6c71c8e9acd46b636719b86b381b372a873a8d86cd8d8e4d6a96c81cdad2c1cf50dc1b53636b4a6399c8d59aca9a6ad4cb531b335980
  decide +kernel

theorem part_llllllllrllrrrr : start.l.l.l.l.l.l.l.l.r.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b9c6f06bc1cdb19ce36366c0e6d8cd69ac07b630f983d991ea035fa1ce87606b665e35b0e6d0e70378dac3c6d83e1e07a3a35ae61ab50e760e6b473361e3c1b353653669a9acb0da6d1b35801e3e647b8da2074f85b4da35a366c0e9e62d5a60e9ce3359a1d39c6c66a0f471e8e0f1e1e3878f074e366c399cc3699ab51b34d69a07a36d0e7839c7360d566ad4473363c70d9b1ad1acd68399acd1ad61ad54d6a11b8e6369ce4366d1acd60d9b61b368366c6cc6b335a6836c71e38733a61d2369b46cd1b3635a1b33661acd63a1acd35a3666b0d66ac21cf0b5a6d361b0e71c6d323996ad31ad28e71b85b4d34c73a33551b362d5356a500
  decide +kernel

theorem part_llllllllrllrrr : start.l.l.l.l.l.l.l.l.r.l.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.r.l.l.r.r.r (by decide +kernel) part_llllllllrllrrrl part_llllllllrllrrrr

theorem part_llllllllrllrr : start.l.l.l.l.l.l.l.l.r.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.r.l.l.r.r (by decide +kernel) part_llllllllrllrrl part_llllllllrllrrr

theorem part_llllllllrllr : start.l.l.l.l.l.l.l.l.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.r.l.l.r (by decide +kernel) part_llllllllrllrl part_llllllllrllrr

theorem part_llllllllrll : start.l.l.l.l.l.l.l.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.r.l.l (by decide +kernel) part_llllllllrlll part_llllllllrllr

theorem part_llllllllrlr : start.l.l.l.l.l.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1adaf18e6d86c78c3d27279b24e981b9689d96a31cae718ec761ce1ce39c1d93a0d96c90
  decide +kernel

theorem part_llllllllrl : start.l.l.l.l.l.l.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.r.l (by decide +kernel) part_llllllllrll part_llllllllrlr

theorem part_llllllllrrlll : start.l.l.l.l.l.l.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1b5b13a536b4d86b4a365b334733637269b306a6b6370c76329b3636c9a6d34366c6d35369a83669b34366c6c730d66b46c710
  decide +kernel

theorem part_llllllllrrllrl : start.l.l.l.l.l.l.l.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6d6935ac64da9b34c8e5b4d27638d9ce1bc386d36072d3a668d9a1ab5a3556cad43586d5a3ab4356a274e8d9a6cc6ce626b63660e9c6b5935b20d66b26b51acd43666b4c68d5a746b531ad10
  decide +kernel

theorem part_llllllllrrllrrl : start.l.l.l.l.l.l.l.l.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6d358db1b3439ce361b347366c738366c6c0e9b1d35a1b3666c358d99b363661b34d0399cd86d9a36366cd86b306cda639a6b53580d999b2c738d8d3371b161accd58e66996cd8b06ad4d56ca35a9aad50356ca6d51b54ea86d4ea3a741b0db1b34d86d8e66c6c1b8d9b1ce0d9b1b361b0f1ce3706cd8e66c36076366c39acc366c6cd8d986cd8d9c361b34d9b30d9b1b346074d9b0e9acd8366cd86ce36346ccd9b0d99b1b1a0e6b1ad4d587358d6a733301b2cd4d9a5728d5a6b4ad0d5a9b2b546b34d56a06cd334d9a6cc58d95b3628d995ad29b32ba50d95b32c6ab9946b4d58d56aa08
  decide +kernel

theorem part_llllllllrrllrrr : start.l.l.l.l.l.l.l.l.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1ce39c371366b46e1d368e0da6b51b36a1b4e1ac3c787387389ad98d8d9c6c1b4da3666a6b2d90d9ac6cd4366d1b360e0
  decide +kernel

theorem part_llllllllrrllrr : start.l.l.l.l.l.l.l.l.r.r.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.r.r.l.l.r.r (by decide +kernel) part_llllllllrrllrrl part_llllllllrrllrrr

theorem part_llllllllrrllr : start.l.l.l.l.l.l.l.l.r.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.r.r.l.l.r (by decide +kernel) part_llllllllrrllrl part_llllllllrrllrr

theorem part_llllllllrrll : start.l.l.l.l.l.l.l.l.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.r.r.l.l (by decide +kernel) part_llllllllrrlll part_llllllllrrllr

theorem part_llllllllrrlr : start.l.l.l.l.l.l.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x7c79cc1cf0373c366e0db9c6c1dc4db363980f61ecc1e8f640ecc75ce39c07663ae6681f43e81e3c370dc730dc738db0d9b0d9ad46e35a0e71ce1b3603c786c73a361ce33c7878f035a6c6cc6ad4d68d69ad06b63a03999b66d1b1b8ce606cb65b38cd5a800ed9ce8c39e19ccc1e8db9d87039b69ad06ee075a6b436b4d683d8766c0768db35839d983b36686d98766c3ac0732db470d97330f1c731b361ce8db8760d99ac63b1d86ccd306cd35399cc69d34d400e5d96e7420
  decide +kernel

theorem part_llllllllrrl : start.l.l.l.l.l.l.l.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.r.r.l (by decide +kernel) part_llllllllrrll part_llllllllrrlr

theorem part_llllllllrrr : start.l.l.l.l.l.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1afcc707a85d8ec3d87ad03b26d68764dcce41e8f40e997326ec71b73036669ce39a6d0d9b1b3606b59ac6b40f38e86cd39c6ce1b34d6836d380d5d89b3636366c6c36b34d9a06e4d9c6c6cd875a036738d8d6c36666c1acd69ad1b30da1b669b46cb60d9ad363668741d2cd95b50e59b32e801e2bb1d87b43d81d36cd0e6d9a0f47a06ad3b1b366c6b360ec1cd9b3611d3666cc70dd21b59ab0d9acd618d66b1ad88d66ae1ad401d9765a38eca7508ecba9d46e1077631d1e70ec0dc5bb2383a7473876c3b360e70764e8d86b4cdb2c6d26b46d968d69359a86d303d8f0d872e4ec746c1db0ecd839d83c766c1ce0ec7474e1ce8e70359d58da4d66a8d69ad4366c6c00
  decide +kernel

theorem part_llllllllrr : start.l.l.l.l.l.l.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.r.r (by decide +kernel) part_llllllllrrl part_llllllllrrr

theorem part_llllllllr : start.l.l.l.l.l.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.r (by decide +kernel) part_llllllllrl part_llllllllrr

theorem part_llllllll : start.l.l.l.l.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l (by decide +kernel) part_lllllllll part_llllllllr

theorem part_lllllllrll : start.l.l.l.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1e6d642d8e9b978c6873363c5c9b68f18e788f1c9b035a6b46b5a07d11d356e4cd0d754436b46d3c5e271e2d3074e86b5a3578b34d0e61cf11e8cd1bc9b1e6360eb436b719ac370ecc706e5c83e1e1cf0f073363d9a0d9e835e86e0ea746d4ec1ce39c1d698dad30ea750e9d1ce00e669cd8dcc371b4371a73078ec393968e568f1e1e386cd636c36c6c39680f16b9721b66365cccd40db3173398d8d5aea1dc1e3c19ce8d8d98d075935cccb5035c99e4ce5c98d1ad4b973311ad2e5a66a4d56a866aae71a6a69a356cab0ea700e7165e668d5b8d398d60ecc9d943d13d1356aa9b5151b2ab56e363635646ab56a6a1d538754ea89ce26aa0
  decide +kernel

theorem part_lllllllrlrl : start.l.l.l.l.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1b2d359b18d56b4d30d4d6a9ad518ea7168dd3a1e706ce39b1a73631ab641ae4e1b9b1ce1b0d9a7370d39b1c8e666c8356cc6b5078ba7446d368b9d139c5a358d99b86b9866cd8d68c6b4d68b66b4472b4c369c5d326a99ad362d69c4d99728d0b65a696b4d68ba6d139c526aab6996a691355aa6ad45ca0d6cc76469753a29ac6b4ce96b6647435a5b22d699b370d997323986b5335a9ad4874e83d388d5b326b45ad4d89cca0
  decide +kernel

theorem part_lllllllrlrrlllll : start.l.l.l.l.l.l.l.r.l.r.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1b8d8e4d3564dad46cd6a1b35a35b06d8d6c369c1ce39346b58d6cc3a9d0e9c68e7198399696a9b39c356acd0e9c36c7468e563726d1c9cc9a8355b4e2d4cd546d50
  decide +kernel

theorem part_lllllllrlrrllllrl : start.l.l.l.l.l.l.l.r.l.r.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1ccb53359369b686d8731ad8dc391ab46ad69b436c34e9c4e560d56ae5335660
  decide +kernel

theorem part_lllllllrlrrllllrr : start.l.l.l.l.l.l.l.r.l.r.r.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1ce6c366d839b61ce0d68db1ad86d386d3a391ce334365e38b9b86d87306b5369b19b34e71c8d981ad4d699ce393668d9835a6cd59ac06b65b38d0da6b3399a6835a6b335a686cd6c06e39b4371c371ba1e381ab4e71ce8739c1b361cdc3636703666b473398e71ce0d9b0d9a731ad360365ac763b0ec70e71c8d9b0e71a69ccd06cccd5ca6cd1aad580d9b334d686b39a66c6b41ab659a6b4356d30366ad9986d4d9a6c6cd8d9a06d5acc3ab541b68dab543a700d9b46d5a8731b638d1ac6d58daa3939c4d46ad668db60d5a9369b18d6c6cdac1acb5935a6c6b4d606b636c0dd19a7a38c3669ac6b51ab6636b06ac9ace631aad733474355ab58e836c706b5356ac334ead47180
  decide +kernel

theorem part_lllllllrlrrllllr : start.l.l.l.l.l.l.l.r.l.r.r.l.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.r.l.r.r.l.l.l.l.r (by decide +kernel) part_lllllllrlrrllllrl part_lllllllrlrrllllrr

theorem part_lllllllrlrrllll : start.l.l.l.l.l.l.l.r.l.r.r.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.l.r.l.r.r.l.l.l.l (by decide +kernel) part_lllllllrlrrlllll part_lllllllrlrrllllr

theorem part_lllllllrlrrlllrl : start.l.l.l.l.l.l.l.r.l.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1e39b0dc39ad86d35a1b68e6c0d7334c36c6d1b36635a1ce35a741b4da7436730d99b386cd83731ad1ad8d81d2d69b1b4e1ac0dcb4735a1d8ec1b34d56b4c366d0d9ad1b06d4735a366b43b1d835a6b5335a986cd686cd68db035b330369b1a7331b32d46b46cd6368da70d69c6d30d6c6c69b3235ca86d8b9354cdb1726b460
  decide +kernel

theorem part_lllllllrlrrlllrrl : start.l.l.l.l.l.l.l.r.l.r.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6cd8d8da635b1b1b235b1b1cc6d8d8d0d996a6d38b990d66cd86cd86cd8da1acd998d6c35b1c1b366c39b0da6366c6c721ad3634d9935cc6b469b4d88366b466d68c6ce2d91b3951ad34e6c63596c8d9aac0
  decide +kernel

theorem part_lllllllrlrrlllrrrl : start.l.l.l.l.l.l.l.r.l.r.r.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1ad36675a3b0e9c1d1b3399cc38366b35a3366b18366b66336b186cd696d20d9ce1da38f18d6359ac3a67631cce61ace67206cd8d5a6b341b370f19a6676334d68da83671ab580e66b935d2369b4367473035a6d8c9b351b4db19d30da6cb906e36399b1b613666c8d9b87334e5a36b0d69ad1d606e359b01b4ce59a9acd1b4d68d980
  decide +kernel

theorem part_lllllllrlrrlllrrrr : start.l.l.l.l.l.l.l.r.l.r.r.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6e8e5cc369ad1b360e6b46d8d6837331b35b06b66c366e06d366b0d6b1b36036c9d1ad8d68d726b90da6d1b4e036c738da1ccd986ccd8d9b46d0d9ac1cd9c35b0d99b36361b3606cd371b0d9ce39c1acd8ec6d86d8d8738e6c036c6d686d68d6ad365035b1b35a1ad35a359b2cd41cd8d9b036731b3718d738e63681b3a369d06cd8d69b54366e01cb71b0db3835cc6c6b9c7386ce43b47074d3ab1c86d638d6cb3474399d3072ea68d7239731ad00
  decide +kernel

theorem part_lllllllrlrrlllrrr : start.l.l.l.l.l.l.l.r.l.r.r.l.l.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.r.l.r.r.l.l.l.r.r.r (by decide +kernel) part_lllllllrlrrlllrrrl part_lllllllrlrrlllrrrr

theorem part_lllllllrlrrlllrr : start.l.l.l.l.l.l.l.r.l.r.r.l.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.r.l.r.r.l.l.l.r.r (by decide +kernel) part_lllllllrlrrlllrrl part_lllllllrlrrlllrrr

theorem part_lllllllrlrrlllr : start.l.l.l.l.l.l.l.r.l.r.r.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.r.l.r.r.l.l.l.r (by decide +kernel) part_lllllllrlrrlllrl part_lllllllrlrrlllrr

theorem part_lllllllrlrrlll : start.l.l.l.l.l.l.l.r.l.r.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.l.r.l.r.r.l.l.l (by decide +kernel) part_lllllllrlrrllll part_lllllllrlrrlllr

theorem part_lllllllrlrrllrl : start.l.l.l.l.l.l.l.r.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1b3d1367a30cdd1b61ba36e06e47c4e666c73a39b50d7070369ace66474d6a0e67a31b5866e4dae0da6d8363c9c6dc2f11b35a366b54366c366a6cd686b60c1b2e719ce318d5d356a40
  decide +kernel

theorem part_lllllllrlrrllrrll : start.l.l.l.l.l.l.l.r.l.r.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x733636636b1b87369c1d8dc39b381cda39c8e747303761b65a1ce1e36b439874d8ce99878e34f1e1cc366d361b361b366c366c1b5a336d180
  decide +kernel

theorem part_lllllllrlrrllrrlr : start.l.l.l.l.l.l.l.r.l.r.r.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1b8dad1c74e1ec3c3d1e0768f0ecb6475a0ec71d96c8ec06cec760eb1d1d3a1d8e3a700f1b339e1b839731ae60d9d8e873398e67300e71cb92dd8786ec38733983cb1d46c76663a8e9c0d74e8c6cb6606cd65e38e70d9a1d333a71b07a71a35a039ad873706dc36cd836c6db01cb3968f59b2d0369f40e71c9ce346eccd36681ab4f5a03738d8d9b0d9b36306e669b346b5981b59ac6cd836b4d606d9b1b1b436b4d8e0db34d86d69b01b66c6b1b36361b2d91b3364d968366cd8d8d9b1b0d96c8d96c9b2d036b3346d99a0dad363598d968d61b5a69b31b2d1ad06d58dac00
  decide +kernel

theorem part_lllllllrlrrllrrl : start.l.l.l.l.l.l.l.r.l.r.r.l.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.r.l.r.r.l.l.r.r.l (by decide +kernel) part_lllllllrlrrllrrll part_lllllllrlrrllrrlr

theorem part_lllllllrlrrllrrrl : start.l.l.l.l.l.l.l.r.l.r.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1cd398d9b0db1b86da706da370e6d381b4dc3a369b879039d99a1b86e36ccd0e70770ce6e186b9636726c6cda70e6c1b4cdb180
  decide +kernel

theorem part_lllllllrlrrllrrrrl : start.l.l.l.l.l.l.l.r.l.r.r.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x78d6c3c6b60e7386b670739c366cd80dc71ad63e60de06e669b36399a0cdad5863738d8e71b0d9b1b474e3639c6c06d6c6d1ad366c6b406d5a9ab4d837335a039ce34cd9a6cc1a6d8c7366c6c6cd8d86ad91ccd3998d99b20e6ccd9b0d6c36c6366c6c6b630374b46d5a00
  decide +kernel

theorem part_lllllllrlrrllrrrrr : start.l.l.l.l.l.l.l.r.l.r.r.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1ce3719b63878e3d1e07b1d86e1cc6ce3983d8e398d8d9b1b03b8d8d9b0d9b1ac359b079c6c6cd86d386b4d80eb361d666b0759a6b0eccd8e63668073743ad31d698753a874ec3a74039c6d638dad1c3d8787b0f03b34b99a4756a1e66c6cd86c6b360ed36335981d5a8ed0eb36363661e65b20359d3b07563ab0ea743b1d61d3a00d9b1b92e67b0e1c3ad35a361d69d1a1d3875a63acd8d0f27903c9d3a3371c06cd8e97497ac38dd61e0d721d69c68f330e63acd8d1d9a61d3a06b7463999b3600
  decide +kernel

theorem part_lllllllrlrrllrrrr : start.l.l.l.l.l.l.l.r.l.r.r.l.l.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.r.l.r.r.l.l.r.r.r.r (by decide +kernel) part_lllllllrlrrllrrrrl part_lllllllrlrrllrrrrr

theorem part_lllllllrlrrllrrr : start.l.l.l.l.l.l.l.r.l.r.r.l.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.r.l.r.r.l.l.r.r.r (by decide +kernel) part_lllllllrlrrllrrrl part_lllllllrlrrllrrrr

theorem part_lllllllrlrrllrr : start.l.l.l.l.l.l.l.r.l.r.r.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.r.l.r.r.l.l.r.r (by decide +kernel) part_lllllllrlrrllrrl part_lllllllrlrrllrrr

theorem part_lllllllrlrrllr : start.l.l.l.l.l.l.l.r.l.r.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.r.l.r.r.l.l.r (by decide +kernel) part_lllllllrlrrllrl part_lllllllrlrrllrr

theorem part_lllllllrlrrll : start.l.l.l.l.l.l.l.r.l.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.l.r.l.r.r.l.l (by decide +kernel) part_lllllllrlrrlll part_lllllllrlrrllr

theorem part_lllllllrlrrlrl : start.l.l.l.l.l.l.l.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1b4b665e33623596ccd35351aad96983a9d1d48d6ad64754e86c8
  decide +kernel

theorem part_lllllllrlrrlrrl : start.l.l.l.l.l.l.l.r.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1ccdad26b991ce83672d0f19b8e1b8cd98eb935a1ec5d272e40e783b1c6c79726b472cd41ce0d74ecc1c6b3b3358383575a31b687a31e938e40d69ad6986b4d9ac0d65ccd3586e2e4cead6986e1c9d6c8cd1ab41ab59a356a0
  decide +kernel

theorem part_lllllllrlrrlrrrl : start.l.l.l.l.l.l.l.r.l.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1cce63639b1c6e386e3390e6b519cea31b1b5a5ad360d6b43c636cb5a61b58788d99a839966a6b1b32d358d5686acb55a6a0
  decide +kernel

theorem part_lllllllrlrrlrrrrl : start.l.l.l.l.l.l.l.r.l.r.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x79b0ec396a6b0e71ad361d9a1cd8ce713717320e66ce1c732cd1adc366d0e6c366d85cc9ccb40
  decide +kernel

theorem part_lllllllrlrrlrrrrr : start.l.l.l.l.l.l.l.r.l.r.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1b8f0f2d1d68768ed0f1e83c678c3a707568e3b5339871cc1d3a371c6cc63a6758cc0e672d968e35a9c0d9b61b707370e781d9b1b3670c3b3363666d1c0ecda61d9ad8c0ecb6587875ab0f03b8d39c3cc760dd1b835a75a1ce370366c763b07386b3ad0e701d6974e8d87633b1c1e635b06b4ba746c399ce0f31ad00dcb9363969b06d5a9b1b8b64e5c80ecb58e1d5ac7074e1dc7387346e39c398738ce7181b966c6b0dacd35680ed1da1e3d0768f0f1c1d9d8e1b1b3ac361b62dd10eae9c6c370f31b0dccd871e63806d9a36b660769c3d38398ece36398dc6723999ccc0dac6d6b00d697a667330e1b5936b35306b6c8d6d06b2ecd870da9b590f51d00
  decide +kernel

theorem part_lllllllrlrrlrrrr : start.l.l.l.l.l.l.l.r.l.r.r.l.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.r.l.r.r.l.r.r.r.r (by decide +kernel) part_lllllllrlrrlrrrrl part_lllllllrlrrlrrrrr

theorem part_lllllllrlrrlrrr : start.l.l.l.l.l.l.l.r.l.r.r.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.r.l.r.r.l.r.r.r (by decide +kernel) part_lllllllrlrrlrrrl part_lllllllrlrrlrrrr

theorem part_lllllllrlrrlrr : start.l.l.l.l.l.l.l.r.l.r.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.r.l.r.r.l.r.r (by decide +kernel) part_lllllllrlrrlrrl part_lllllllrlrrlrrr

theorem part_lllllllrlrrlr : start.l.l.l.l.l.l.l.r.l.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.r.l.r.r.l.r (by decide +kernel) part_lllllllrlrrlrl part_lllllllrlrrlrr

theorem part_lllllllrlrrl : start.l.l.l.l.l.l.l.r.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.r.l.r.r.l (by decide +kernel) part_lllllllrlrrll part_lllllllrlrrlr

theorem part_lllllllrlrrrlll : start.l.l.l.l.l.l.l.r.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6b9c98e8ed87874d6b5a3839d9836ce1ad69c1d381af19ca0d99e2b5ad87278c686b2ea569a355d4e2b4c0
  decide +kernel

theorem part_lllllllrlrrrllr : start.l.l.l.l.l.l.l.r.l.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x768f0e6c6d36c1b8e9c0d6e398e60da758cf47872f186e07396ce381be1e1a39c6c78f0f47873a39c0dad80db26ccf19e337186e0369c78cd8dc78730e6cd06b358d8e6d1ce1ce387368e70e7186cd8e678c07335ac6d0d99e334f19a35b007a3c3b91e86b935b8c369b40399b1b1ae8dd0cda66ccd36b1c1cd6b0733666ce0e6b41cb41d4dac3a7468dc68d639c674e7360e70e7073339b271b0d99a6e334d636606b3668d59ab0d691ab99b0d5b31ab59a0d69474e3343a71c99aa6b1b334db1d386c78e70c6cc3666b93364e668359a738cd358d986ae5669ab035a9c4d5cccd346b5686d668ea18e9d1d3a85a80
  decide +kernel

theorem part_lllllllrlrrrll : start.l.l.l.l.l.l.l.r.l.r.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.l.r.l.r.r.r.l.l (by decide +kernel) part_lllllllrlrrrlll part_lllllllrlrrrllr

theorem part_lllllllrlrrrlrl : start.l.l.l.l.l.l.l.r.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x7b4635cdb13c836db3986b60f8879cd43e0db46b98da6b581ce6d81bb0e6b583700e73a1b70738e1acdce0dd83761e8399b36359ac1b6c359b3341b366d0db1b3581b359ad0ec6b436d1e38078dc4e3c69a36b61c6cd68dc278b991ce66c3670d6a6d13a50e659a732b51b6362e53994e6b46c69a9b3280
  decide +kernel
