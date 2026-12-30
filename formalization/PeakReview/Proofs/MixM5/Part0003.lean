module

public import PeakReview.Proofs.MixM5.Part0002

/-! Mixed root 5, leaves 65415 through 87204 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M5

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrrlrllll : start.l.l.r.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1b3726d0d366cd84da6c763a363b1685ad35688d9b4d85b36689b34e969ad0b59ad10e9c6d8db8e06cda6d073363b17638366c6cd83569cda06b4da366c31b4da399cd36366c1cb66d361d80d99b4da0ec746c74bb11cb358d672c1ab4d9a8366c6cd860
  decide +kernel

theorem part_llrrlrlllrlll : start.l.l.r.r.l.r.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d69ad1acd68366c6b61b2d90d9b1b361acb591ad9b0d5b20d9b1ad86cd6366c1ad368d9b1b3606cd8d9b0d696cd8366c6b61b2d90369b478e366c7360e6cda1cdb06cdad0d9b01ad358d66c1b36366c6e3c36c760366c1b3636c761b1b63b0d8356cc6b50d9a6cd8ec761b06d3606e6368d66cd8d9b06cd9b1ad81ad3635a6c1ad9b1ad83b6368366c6cd8d9b06b36cd80366c3699da6d0ed0d9b1b360ecc761ad8ec04d69ac6cd8db0d8d9b3586da1b636c06b4d686cd8d9b1b63b0d820b5b1b46b46d8d68762ec46d3635ad8359b0db1ab46cd606cdb1ad8366c366cd84d9ad3586cd86cd688d6bb1c374c16b69b09ad35a6b42d9ad104
  decide +kernel

theorem part_llrrlrlllrllr : start.l.l.r.r.l.r.l.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x7336c6d836736835b1ad86cd6366c1b4d8d9b1b36035b4da1d986d36366c6cd8359ad8da035b1ad61ae91b636c35a1ccd731ae6da1b6c0366c366d378e061b358d9ac359ad1ad3b16835b1ad86b66b40d69d8b46b4d68770f0da69b36366c1b35b1ad80bb4da1d86cd9b1b360d6b635b011b358d9b0d769b43cc16bb31d8202ec761b335b1ad8366da074cd6d361d981d368d68dc6c3b85d88da6d1ad1ccda1d98bb104
  decide +kernel

theorem part_llrrlrlllrll : start.l.l.r.r.l.r.l.l.l.r.l.l.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.l.l (by decide +kernel) part_llrrlrlllrlll part_llrrlrlllrllr

theorem part_llrrlrlllrlr : start.l.l.r.r.l.r.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1b63b0da6d86b6366c1b368da6b6039b86d86b635d8ec0d9b1b360db1b46b635b00da6d1b635b06e361b4d1b4db0d6c6b60e71b636c0d9b1b3586b646cd8d9b0d680da70e66e366d0d9b681ccda6c6d8db06cda6d01b3636c36366da1cd86d341b2366c6cd86b66c1b36366c3686da3663b11b36366c366c6b360d9b1b361b36366c0d9b1b361ab51b36366c356a076393c68d9b3686d4e1b366d0e4366d36c1b366c36c1b366d0db1c1ad35b1ccd8356cc6d435a6b635b06d3805ad3c5c8d9b1ad86b46b4da368763390d9a6d8e4f11d8db1c3c72366cd86d386da208
  decide +kernel

theorem part_llrrlrlllrl : start.l.l.r.r.l.r.l.l.l.r.l.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r.l (by decide +kernel) part_llrrlrlllrll part_llrrlrlllrlr

theorem part_llrrlrlllrr : start.l.l.r.r.l.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x6b6cc760d74c367386d86d8d68d6cd8369b1b41b39b43b0da6c6cd8d6c1b335b1b402dd31b47638d9a6c6cd83b1c6cd8d6c04d66b63686cda6c1b36366c6b60d9a6c1ad9a3b0d66b4d86b6681b36366c35a8d66b43b176235b1ad1b2d1ad3635a1ad9b0d5a8d9ad016b636c366c760ec7476383969cb46b39608da6c6b69b0ecc3666b635a1b360ec746b668eb016d363b1d1ad8ec1ae9d02763a3ac7435a369b1ad1b35a1d62eb11b35b0d6c359ad1ad602d749ad1b3a58db1d86c10
  decide +kernel

theorem part_llrrlrlllr : start.l.l.r.r.l.r.l.l.l.r.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l.r (by decide +kernel) part_llrrlrlllrl part_llrrlrlllrr

theorem part_llrrlrlll : start.l.l.r.r.l.r.l.l.l.ok :=
  Work.join start.l.l.r.r.l.r.l.l.l (by decide +kernel) part_llrrlrllll part_llrrlrlllr

theorem part_llrrlrllr : start.l.l.r.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1cb935a35a6d0d9b4da19b39c30e5a72e46b4d686cdd8e1b42d6d3610da6c6cd86ec70db6383b1b582ec761d8ec11ad368da6c35cdc36c1ad74e87606adb61ad1b360d99b636c35a36d1ad016e63730ec6d608366c6cd86b634d6c6b4d81b36366c3b1b1d8d69ac06cd8d9b0e9d1d8ec1738dc34366c6cd874e8ec760ce9c74ec1b300
  decide +kernel

theorem part_llrrlrll : start.l.l.r.r.l.r.l.l.ok :=
  Work.join start.l.l.r.r.l.r.l.l (by decide +kernel) part_llrrlrlll part_llrrlrllr

theorem part_llrrlrlrl : start.l.l.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6e370db36359b3606d6c6cd607367386f0dc3735b06db4039b398d9b1b70dc00dc71b1b638d9b1b3606cd8d9b05b36399b0d69b3609b36366c359b360b59b346b5846d8e366d1b1b360db1e1b4d8d8d9b0366b1b36366c35a0b99b1ccd9b1ad81b36366b04d69cb1b35a366d0e5a1acd639b16e26ce2d05b36366c3669ab3421b34d9b0d6b0b5ac7135ac71728d9b1ad399686cd8d9b05b36366c366b426cd8e65a72b0d5b342d5b346d103e1d1e631b5b1d0d36cd8d66cd81b5a7806cd68da2d9c4da714d69b346b35a16d3626b535a28e5666d8d8b94e9940
  decide +kernel

theorem part_llrrlrlrr : start.l.l.r.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6d36366c367385b36235a6d1b4d86ce743366c4366c6cd8763ce0ec760ba74763b046cd8d9b0f6386ec70763b05d3a3b1d820d9b1b361b362d9b11b36366c366c69b363981b36366c3a746e16cd88d9b1b361d3a3a742dc6c40
  decide +kernel

theorem part_llrrlrlr : start.l.l.r.r.l.r.l.r.ok :=
  Work.join start.l.l.r.r.l.r.l.r (by decide +kernel) part_llrrlrlrl part_llrrlrlrr

theorem part_llrrlrl : start.l.l.r.r.l.r.l.ok :=
  Work.join start.l.l.r.r.l.r.l (by decide +kernel) part_llrrlrll part_llrrlrlr

theorem part_llrrlrrl : start.l.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b36366c366c6cd8366c6cd86b4366c6cd86b358d9b06cd8d9b0d68366c6cd86cd8d9b06cd8d9b0d9b1b3606cd8d9a366c6cd8366c6cd86cd8d9b00d69ad1ad35a1d8bb11ad9b0d68d69ad0d6cd86b46b4d680d9b1b361ad1b36366c36366c366c6cd86b46cd606cd8d9b0db1b5a6b40d9b1b361ad80d9a6cc6cd8d9b06cd36635a1ab568d5ab41acd3669b30d99b1b34d983a9b581acda6c2d9b4d84d9b1d8e8ec7435a16cd8d69ad08d6cd86cb646b4d96a1ab4d96c8d5a6cb64074ba4db1723666b1ad1b35875235cc5ad89b3668b66b11ad8b5b1366b45d880
  decide +kernel

theorem part_llrrlrrr : start.l.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1ad35a35a6b435a6b46b4d68366b1b361ad1ad35a1ad358d9b0d68d69ad035a6b46b4d8762e46b4d68d69ad0db17620d69b46cd86da70dad3681ad35a366c35b606cd8d9b0da73698369b1b361b670dad36803569b4b646b4d96c86cb535c96b48d96a6b4b641b36366c365a8d69ab43569b2d91ab4d96a06d368db1b71c0b69b1b637304d9ce1cb9c1b8dc366c7360d9b61b3686b4d8d9b016ce4d72366c73639b0d82366c6b6c760d74c16cd35ce1b426ba635a359ad361b361ad36366c1ad98ec35b46b602d69b46b636c363a746841d2ec4d9ad16b623a5d89ad62ec435b16b626b4d9b0b59ad11ae62d6c4d66d3616cd6880
  decide +kernel

theorem part_llrrlrr : start.l.l.r.r.l.r.r.ok :=
  Work.join start.l.l.r.r.l.r.r (by decide +kernel) part_llrrlrrl part_llrrlrrr

theorem part_llrrlr : start.l.l.r.r.l.r.ok :=
  Work.join start.l.l.r.r.l.r (by decide +kernel) part_llrrlrl part_llrrlrr

theorem part_llrrl : start.l.l.r.r.l.ok :=
  Work.join start.l.l.r.r.l (by decide +kernel) part_llrrll part_llrrlr

theorem part_llrrrlll : start.l.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1b2d365a366c6e1365a6cb46b636c30d66b1ccd89acd6366c6ce10d969ad1b8d89b2d35a36c6c46b3535a4d66b1cce620e66c56ce3629aab5a51b362b66c5ad2356b4a0d69ad1b636c361acd636c6d1ad06cd6366c6cd84d9b1b36366c306b4d68da6c6c35a6c6d38d6c0d66b1b36366c31b36366c6cd86c06b4db0ad9b45371749ad2e90db1b45ad26d362e91b362d9b139680
  decide +kernel

theorem part_llrrrllr : start.l.l.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1b4d8da6d0d9b1b4da0d9b1acd61b36366c0d9b1a6cd8d1b3634d9b1a0d6c9ad46b64d686b64d6a369c4366c6cd86cd8d9b06b6366c35a6b606cd8d9b0d9b1b360d9b1b361b36366c06b4d9b1a35a6b63435a6b46b4d680d9ad1b3686c6b4d3668d86b535a35a74369b16cd886d8d8d8d9b46b61b0d69b346c6b4d68da6d00d69ad1ad35a1b4d8d1ad4d6a39c4d69ad1ccd9b01b3634d9b1a366c69b3634366c6b4da0d69ad1cc9b3635a06b4d68d8e65a8da6c5ad89b362e90d9a6b4726d3626cd8b66c4d9c5b3880
  decide +kernel

theorem part_llrrrll : start.l.l.r.r.r.l.l.ok :=
  Work.join start.l.l.r.r.r.l.l (by decide +kernel) part_llrrrlll part_llrrrllr

theorem part_llrrrlrl : start.l.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6cb5365a366c6b6135a6ad1ad8d6c2359ac738d8d9b09b36366c6cd84365a6cb46b635b09ab4d968d6c6d846b358d9b1b384d9ac6cd8d9b083666cc56ccd98a6b4b5a4c6ccd98ad99b314d695ad28366c6b635b09b3635b1ad846cd8d9b1b361366c6b4d9a21acd68d6c6d86366b1ad8db0c366c6cd8d9b09b363669b3610738d6b15a9a9acd98ad6c53a5680
  decide +kernel

theorem part_llrrrlrr : start.l.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1ad35a356a6b50d69ad1ad35a0d5b26ad91b636c26ad4d5b2369b10da6d1a6d368d1ad35a35359ac686b4d68d69ad06ad9356c8d6c6d84d5b26b646d3688356c9ad46b4da1ad4d6a369d06cd8d9b0b5a4d6c6b617486b4d35a68e9c35a6b474c35b1b616b49ad8da2d6c40d69ad1b26b4d68db3606b4d5a39c70d66b1ce3a06b4d68e535a6b46d83569ad4738c6b4d68e71b3601b362d939c5369b456cd8a36716c9ce2e46d368ba4d9b140
  decide +kernel

theorem part_llrrrlr : start.l.l.r.r.r.l.r.ok :=
  Work.join start.l.l.r.r.r.l.r (by decide +kernel) part_llrrrlrl part_llrrrlrr

theorem part_llrrrl : start.l.l.r.r.r.l.ok :=
  Work.join start.l.l.r.r.r.l (by decide +kernel) part_llrrrll part_llrrrlr

theorem part_llrrrrl : start.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b8e3670d9ce39c39c7381ad39c738738e701b66c6ce0d9b36366c06ce71ce1ce39c0d9b1ce39c39c7380db38d9c1b371b1b3600db1ce3639c7381b399b1ce3981d3669b360e6ccd9b01cce639c738738e70371b86cd86cd8e6c366c6cd80d9b1b8d8e71b06ce3670e6c7361cd8e6c0366c738e70e71ce06cd8e70e71cd8738e701b3639c6c6e360d9c73873639b0e71ce0039c731d9b0dccd83ac6d9b03ad1b66c1d8eb01cd9b1ce360e6cd8e71b039acd9b06d6b0366cd8d9c1ce39c371b86e3701b39c73839c7386e370dc6e01b3671b38399cc6e370dc6e036cd86cd8d9b1b3800
  decide +kernel

theorem part_llrrrrrl : start.l.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6e36366c36ccd986cd9b1b3607668dcce606d99b0d6ce36703ad1b66c0366cc6d8db0ec760db1b61b636c06cd9b0db1b61b63b06d8db0db1b601b4e71ce1ce39c0db1d38e70f1c7380738dc371b1b8d836c6d86d8db06cd8d9b0e6c6cd80e6731b38d9b06d8db0db1b60db1b61cd8db00d9b1b36366c1b8db0d9b0e6c7361cd8e6c06cd8d9b1b3836c6e1b361cd8db0e6c6d800
  decide +kernel

theorem part_llrrrrrr : start.l.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6e370dc6c36738e70e71ce06cd8e71ce1ce39c06cd9b1b360d66cd8d9b01b39c738738e7035a738e70e71ce036cd8d9b06cd9b1b3600d9b361d8ec3b1d836c6d86d8db01b36636c6d8763b06d8db0ec6d806d639c738738e7036c738e70e71ce01ce39c39c738738e7036c6d86d8db06cd8d9b0d9b1b36039c6c738e70e71b81b636c36c6d8366c6cd86cd8e6c0399cc738e70e71ce06d8db0db1b8366c6cd86cd8e6c06cd8dc6e1b8d8371b86e361cd8e6c39b1cd800
  decide +kernel

theorem part_llrrrrr : start.l.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.r.r.r.r (by decide +kernel) part_llrrrrrl part_llrrrrrr

theorem part_llrrrr : start.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.r.r.r (by decide +kernel) part_llrrrrl part_llrrrrr

theorem part_llrrr : start.l.l.r.r.r.ok :=
  Work.join start.l.l.r.r.r (by decide +kernel) part_llrrrl part_llrrrr

theorem part_llrr : start.l.l.r.r.ok :=
  Work.join start.l.l.r.r (by decide +kernel) part_llrrl part_llrrr

theorem part_llr : start.l.l.r.ok :=
  Work.join start.l.l.r (by decide +kernel) part_llrl part_llrr

theorem part_ll : start.l.l.ok :=
  Work.join start.l.l (by decide +kernel) part_lll part_llr

theorem part_lrllll : start.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrlllrl : start.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrlllrrlll : start.l.r.l.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrlllrrllrl : start.l.r.l.l.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrlllrrllrrl : start.l.r.l.l.l.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6aec9d9b06cd366c1d3a0ec761d61d66c3b0371ce1b61b3639874e8ec8e9d035d9b38366c6cd83b361ad366c0f38c6b661d98ecd8073398ec71d8e06cd8dc6c366c73360ed3a03d35a273347b1d86b63b074e8366c1d2d9399c8e66cd8d8703e1f07387c386b8dc27668e8e91e38e63e1c7383678e1b3986b6b437039c7381b2d358d9a4d9a359ad1ad394d9a1873c36366c4e5366c734982d9b1b346cd8746b34c6b4d68d9a6cd833951acd364e8d69b3618d5672a1ad34cda6c6366c359a66c13a6a764c55ad933558a8da9b1b4d61cd89a9ad8d68da4c55ad2d8a92
  decide +kernel

theorem part_lrlllrrllrrr : start.l.r.l.l.l.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1cce8e70d9b1b361b360da6ce61b36366c366c6cd80e6726ce706cd8d8d9366c6b61b360371a6e361e4d4f4e1a1bc9a0d53c9b8d8d98d9d87306bc9e7072d35b06e839c6c6c74e8d81d366c6cd1ccd983d63b360e9d9b03766c1bb3601b33663666cc06cd8e5366c72d0d9b1ba326b63763b066e881d8e37135d46e868e9d8763b0e70dd81cd74360d69cd8736393673c0764d9c721e3709d5a3ab439c3711b63b0f61f03b61d86ce398dc6c0f8786e361ed839dd00e99cc6cd80d6d49cccd1d9c365b0d8f1e1366681a8e9b336455b3635366c6a2a35b3639255cf0de0da4cdc6e1b4d5a1ce26c8a92
  decide +kernel

theorem part_lrlllrrllrr : start.l.r.l.l.l.r.r.l.l.r.r.ok :=
  Work.join start.l.r.l.l.l.r.r.l.l.r.r (by decide +kernel) part_lrlllrrllrrl part_lrlllrrllrrr

theorem part_lrlllrrllr : start.l.r.l.l.l.r.r.l.l.r.ok :=
  Work.join start.l.r.l.l.l.r.r.l.l.r (by decide +kernel) part_lrlllrrllrl part_lrlllrrllrr

theorem part_lrlllrrll : start.l.r.l.l.l.r.r.l.l.ok :=
  Work.join start.l.r.l.l.l.r.r.l.l (by decide +kernel) part_lrlllrrlll part_lrlllrrllr

theorem part_lrlllrrlr : start.l.r.l.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x77a293b9d0c6ba75874eb41d381b47339c4d9b1ce22bb34d91cd6148a
  decide +kernel

theorem part_lrlllrrl : start.l.r.l.l.l.r.r.l.ok :=
  Work.join start.l.r.l.l.l.r.r.l (by decide +kernel) part_lrlllrrll part_lrlllrrlr

theorem part_lrlllrrr : start.l.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1b33599ace9c346b5479524a
  decide +kernel

theorem part_lrlllrr : start.l.r.l.l.l.r.r.ok :=
  Work.join start.l.r.l.l.l.r.r (by decide +kernel) part_lrlllrrl part_lrlllrrr

theorem part_lrlllr : start.l.r.l.l.l.r.ok :=
  Work.join start.l.r.l.l.l.r (by decide +kernel) part_lrlllrl part_lrlllrr

theorem part_lrlll : start.l.r.l.l.l.ok :=
  Work.join start.l.r.l.l.l (by decide +kernel) part_lrllll part_lrlllr

theorem part_lrllr : start.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1d4a
  decide +kernel

theorem part_lrll : start.l.r.l.l.ok :=
  Work.join start.l.r.l.l (by decide +kernel) part_lrlll part_lrllr

theorem part_lrlrll : start.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1ad4d636cae50e70db38c74b91da49ace719b8e0d69749ad2e9066ab4d69630ecc95b339b468e5d35a16b5a22b5a5650
  decide +kernel

theorem part_lrlrlrllll : start.l.r.l.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6cce62d9724d9b196cd8c8d93965cb26d8e371c2db1c6d8e11b35682d9725ad26cd8cb651a9aad36c66d316d8ce48d6c1366c6c73616cd8d5a8d6c26d2ad5a951ab525b36356a368b66c6b46c4d5a959ad2a35648
  decide +kernel

theorem part_lrlrlrlllrlll : start.l.r.l.r.l.r.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrlrlrlllrllrll : start.l.r.l.r.l.r.l.l.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x738e634db1c73863a6c6cd86db0d9b06d8ce46cd8d9b0d9b1b360d99c83965cb26d8cb664365ac9b8db0e70d636c6d86d8e1a86ad4ec71c9738e4836c67236c71ce19ce3989b3636c366c6c36366c6cd8686cb64d9686b2d936c6c6d8e1a6cc3569b2d9072c366c6b61b361b3368d86cd8e70d9b0d9b1b06ce366c366c6cd8366c760d9b1b361b36366c1ad8e81b3636d0d935b1cce61b3a7039b1b361a6d366c36d03b1d1d8e1b49ccecc70da73606b635a34d9ad1b806cd8d366c6d8358da69b4d86a366d1b26c9cd39b0d3906cd8d568d86cd8d8d6c35a3666c6366c6cd86cd9a19b30d9b1b49b36369b41b4c6cd363435a72d1a6cc9b4cd98ce4359a60
  decide +kernel

theorem part_lrlrlrlllrllrlrll : start.l.r.l.r.l.r.l.l.l.r.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1d8d69b0ec6cd83b1b874c366c6b361b6366c1cd8e70369b1b361b34d9b06ccec399e06b4d68d69ad0d86ccd9b0d666d0d66b460d9ad36366c1b3476366c3b1ce0e6686b4d9b0d66cd8366366b47361b0d9b361b366c1ce3c361acd68d9b43603566cb1b346cd635a0
  decide +kernel

theorem part_lrlrlrlllrllrlrlrl : start.l.r.l.r.l.r.l.l.l.r.l.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6e8dc371b0b66c6ce13b1d61d38738e705b8d8d9b08e5c972d26ccb6643671cc5aa6cd8cb67146ad36715aa0
  decide +kernel

theorem part_lrlrlrlllrllrlrlrr : start.l.r.l.r.l.r.l.l.l.r.l.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6cd8e9c730ec71d8db0366c6cd8738ec70399d31cd8d9b06cd8da6d0366c7386d8d873875a3a1e370f1c1ccd8d9c6c73361cc3cc6c7c70dd01d3398e6c730d9cc6d8db00e9e1ad366c35a6b60d69ad1ad9b3406cd9b0d9b3639c6c0d9a9b346d35b06b66a39b3601e70d9b1b361ab8d706cd8d9b03673361b34d93668d69ad00d9b361b3a706cd8db06cd8da6d0d9b1b3606cd8d9b1ad86c3b1c7638366c6cd87638ec70366c6d3686cd8d9b40738d9ad1ae61b35a36836d8d9b06db1ad81ad636d0da6d03cec1dd06b63578c6b4366cd86d4d9b035a6d34735366cd806cec761b1d3b0d83678f0d8ec761b0359b351ad366c1ad4da6b400
  decide +kernel

theorem part_lrlrlrlllrllrlrlr : start.l.r.l.r.l.r.l.l.l.r.l.l.r.l.r.l.r.ok :=
  Work.join start.l.r.l.r.l.r.l.l.l.r.l.l.r.l.r.l.r (by decide +kernel) part_lrlrlrlllrllrlrlrl part_lrlrlrlllrllrlrlrr

theorem part_lrlrlrlllrllrlrl : start.l.r.l.r.l.r.l.l.l.r.l.l.r.l.r.l.ok :=
  Work.join start.l.r.l.r.l.r.l.l.l.r.l.l.r.l.r.l (by decide +kernel) part_lrlrlrlllrllrlrll part_lrlrlrlllrllrlrlr

theorem part_lrlrlrlllrllrlrr : start.l.r.l.r.l.r.l.l.l.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6cd8d8d9b1b0dcc6c366cd86cd86cd8db06cd8d9b60db1ad80db638e4770f0e71c86b66b46cd86cd8d836d8db06da6d81b9370da6c036c6c6d8d86cd1b3636366c6c39d3873981b58f19a36d8e36c706db43b60d9c7380359cce4b9646cd61b3568db039c6b4d8da70763b0e61ce35b1b1ad360ec746e306da36c36c70d8da6d1b386c36c6d1b361b4d8d9b072cd1ad35b0da6b43607339c6358d9b4d8e6c1ccc39c69a6ccc6cd366c369b60d8d9b1b8681ad8da35a740
  decide +kernel

theorem part_lrlrlrlllrllrlr : start.l.r.l.r.l.r.l.l.l.r.l.l.r.l.r.ok :=
  Work.join start.l.r.l.r.l.r.l.l.l.r.l.l.r.l.r (by decide +kernel) part_lrlrlrlllrllrlrl part_lrlrlrlllrllrlrr

theorem part_lrlrlrlllrllrl : start.l.r.l.r.l.r.l.l.l.r.l.l.r.l.ok :=
  Work.join start.l.r.l.r.l.r.l.l.l.r.l.l.r.l (by decide +kernel) part_lrlrlrlllrllrll part_lrlrlrlllrllrlr

theorem part_lrlrlrlllrllrrl : start.l.r.l.r.l.r.l.l.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b38d8d3666c6c68e56a6cad4356a4da4d99b1b19b363631b2b36561ab49a2
  decide +kernel

theorem part_lrlrlrlllrllrrrl : start.l.r.l.r.l.r.l.l.l.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x798e8f270db1a6d8d874e0ec6d878dc0e6731d8c6d3636c0ecd1c57328dad29ab66944ec747586e85b3362762ad51ab523a6cd8d8d61d4d6686d5361b2b5635589acd6350
  decide +kernel

theorem part_lrlrlrlllrllrrrr : start.l.r.l.r.l.r.l.l.l.r.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6cd8d8d9366cd86cd8366c6a6cd8d9b40d9ce1b2738e636c436cd8d1b4d9b184d9b1b361b3636c1b3636c36c6d06cd8d9cc36738366cd86ce9d0399d8e1d3639b06ce98db1d3601b66c6d86b636c0f3876d06d36367039b3635a366c1b35b1b0d66cc6c036976316cb926ce632d991b272cb54db46c6ce16ce36708d9ab503c9b363476c6c366c6b607535a68eb346cd81d366c6c8ea6b06cd8d9366366c6c989ce366c6d1b36360eb475a1b363703b4c6cd8d8766c35a6c1d6366c3ac7380da6d86cd86cdb0d9b06cd8c6cd8d9b0d69ad8361b3635b0d9b0d699b0d9a6c6cd1c06b4b35635359ab1ad80
  decide +kernel

theorem part_lrlrlrlllrllrrr : start.l.r.l.r.l.r.l.l.l.r.l.l.r.r.r.ok :=
  Work.join start.l.r.l.r.l.r.l.l.l.r.l.l.r.r.r (by decide +kernel) part_lrlrlrlllrllrrrl part_lrlrlrlllrllrrrr

theorem part_lrlrlrlllrllrr : start.l.r.l.r.l.r.l.l.l.r.l.l.r.r.ok :=
  Work.join start.l.r.l.r.l.r.l.l.l.r.l.l.r.r (by decide +kernel) part_lrlrlrlllrllrrl part_lrlrlrlllrllrrr

theorem part_lrlrlrlllrllr : start.l.r.l.r.l.r.l.l.l.r.l.l.r.ok :=
  Work.join start.l.r.l.r.l.r.l.l.l.r.l.l.r (by decide +kernel) part_lrlrlrlllrllrl part_lrlrlrlllrllrr

theorem part_lrlrlrlllrll : start.l.r.l.r.l.r.l.l.l.r.l.l.ok :=
  Work.join start.l.r.l.r.l.r.l.l.l.r.l.l (by decide +kernel) part_lrlrlrlllrlll part_lrlrlrlllrllr

theorem part_lrlrlrlllrlrl : start.l.r.l.r.l.r.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrlrlrlllrlrrll : start.l.r.l.r.l.r.l.l.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x78e36366c6d8793836a6d8366c78e361b36a0e53a78e346db19d8c3b1dd06d8cec606b2e593665b6321b64f2c78f0e5835a9ce34bb1c7241b8ce436d7186dd21ad36c39b273906e71a8dd341ac9b66c6c6b60db6361b36370db036ccd9b0db30799b38359b361b66039c6ad4d6a364d9ab991b35a06d936d8d8356c6b61b2738ec6c3673803a71a6ec36c1ac6cd8d366c6d83586cd8d93718d9b1b26d30399c60
  decide +kernel

theorem part_lrlrlrlllrlrrlrlll : start.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1b3392d9b86e1b8e139b86c6e385d38e6366366c6d08dca9ad9435ca9cab6694736a0
  decide +kernel

theorem part_lrlrlrlllrlrrlrllr : start.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x74ec3b1d86c763b0e60dc78cd8ec786c0ec761b1cd8db0e9c1d38f331d81e3c363b1d86c36763b00f31c6e36a1d3a3b1d86c763b0d9b1b3601b36c36c366c7386d8dc0d6cd86cd8d8d83b3361b8753c0db1d878c76c3b60d9c6c6e360798f30f8f06f87c00399ce1cdb06ce7439b5a0763666d86cd83ba1b36366c0733c70e7836c6f40f386ce706f0e7606e39c3674e80366b6366c1b6c6d81ccd8ec761b0d9cc366c78e361b3606ce66c7638d8366b635b03b1d86c763b0d9b1b360763b0f31e60763c363b1d86c39d1d3a01b36370d9b1b0f1b3636c1cdb1d037473cc1b6c3a6ba701b370d9ba07b1b9c0d9e635e3074e3b1d80f4dcc1b39d0d9d8e800
  decide +kernel

theorem part_lrlrlrlllrlrrlrll : start.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.l.l.ok :=
  Work.join start.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.l.l (by decide +kernel) part_lrlrlrlllrlrrlrlll part_lrlrlrlllrlrrlrllr

theorem part_lrlrlrlllrlrrlrlr : start.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1ec70f4ec0e9c6cd8d8d9b0db1ad86cd81cd9b1b1b3603a7986b6c6d86cd873a366c0e66d8d6c366c3b1b61b3600da6b65a4738736360
  decide +kernel

theorem part_lrlrlrlllrlrrlrl : start.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.l.ok :=
  Work.join start.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.l (by decide +kernel) part_lrlrlrlllrlrrlrll part_lrlrlrlllrlrrlrlr

theorem part_lrlrlrlllrlrrlrr : start.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1cd6db0f06ce7986cd86e8d9b00db98dcdb0db8039b46c6e383c71cd9b0e6d81e9b983bb036c6f1c1b361cdb0d9b01ad8d8db1b0e6366c6d86cd8d86db361d0dd3806cdb61e0f8786da366c39b36039b1b61b1b363636c6c3c9c06b4d965b638e48d9b4366d51b80
  decide +kernel

theorem part_lrlrlrlllrlrrlr : start.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.ok :=
  Work.join start.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r (by decide +kernel) part_lrlrlrlllrlrrlrl part_lrlrlrlllrlrrlrr

theorem part_lrlrlrlllrlrrl : start.l.r.l.r.l.r.l.l.l.r.l.r.r.l.ok :=
  Work.join start.l.r.l.r.l.r.l.l.l.r.l.r.r.l (by decide +kernel) part_lrlrlrlllrlrrll part_lrlrlrlllrlrrlr
