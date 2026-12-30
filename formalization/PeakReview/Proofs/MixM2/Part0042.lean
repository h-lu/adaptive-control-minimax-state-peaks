module

public import PeakReview.Proofs.MixM2.Part0041

/-! Mixed root 2, leaves 739933 through 757412 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M2

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrrllllllr : start.l.l.r.l.r.r.l.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1e378c398d676c6e1b381cf671cc07a8c74db60e70e6d91d3738d80d9d86d986cec3b072d8db86c371cc734e0371b8731b33738399ce1b0d9b1b0767878f0366b4d93c66c74e26366700e719d3639c1d9c6ce0da71d8763e01d9c723d9c730ed36c36c7000
  decide +kernel

theorem part_llrlrrllllll : start.l.l.r.l.r.r.l.l.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.l.l.l (by decide +kernel) part_llrlrrlllllll part_llrlrrllllllr

theorem part_llrlrrlllllr : start.l.l.r.l.r.r.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1b36ccf1b81ccdb1b873607663a87a760e3c71e1b6399b0db1b8d839b67074db600dba370f1e07339e0db1b86ce1b6396c35b1b8d800d996cd89b362d6c9b446b35721aad535b1b16cb64d688d672c1b5356cc8e71371ab591b21b363366935a6b45ad35a2368d56a9ad358b5a6c46359a9b3634d9b11cc9b3599ac8c1b362d6c9b44d9b16d936c88d9726cb90d6cc6b645b2d9ac4d99ce309ad9b0db30b666b3631b339b1c11b2cd9683665b4d89b362da6c46cd8da6d09b362d6c6c4da6c5ad9c35b308d9b1b3610d6c9ad916d35a26ad9365b22da6d11ad1b2d9365b22d726b644d96b49b2db116b5396c88c6e4da2d69ad135b26d16b4d688e5c935a9ad16b4d89b2d9365b30b5b272d911b480
  decide +kernel

theorem part_llrlrrlllll : start.l.l.r.l.r.r.l.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.l.l (by decide +kernel) part_llrlrrllllll part_llrlrrlllllr

theorem part_llrlrrllllrll : start.l.l.r.l.r.r.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6cb9c4d5a8b96a6b44d996c9b62d9a45ad4d96c88b65b26a5acd26cb66b136696cd88b5b26ae51136696cd26cb6713996c8b65cc9ad116cd96c9ab16b535888d6966b62c5ab6526acd9b168b66cb10d5b26cb5a45b4d5a26b64d96c8b66d116cb9c5a738b44d696ad39c5b222d6c9ad691365ce2d39c5a26b4b9c5c9ce2e445ad4d6b2226ccb5a4d6c5b3588b65a9b4b591365ad26b4b59a916b4d5a22d696cd5a26cd8b66c45ad69365b3226ad4b9c5b274e8b9c44d66b16cb64ea75173888b5ab526cb59cb1111b62cdb14b695ca4d9ad169b362d16cd68b366d1620
  decide +kernel

theorem part_llrlrrllllrlrlll : start.l.l.r.l.r.r.l.l.l.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6e398da6b0e71ac738d683763873b06b4d63669359b46cd20e99ad3a1cd38d69ad06cd8f168d69dc335039b3474ea7473846d9b0ecc1e3e30e6359ce2e711b35a1acd41ad4e5a3d1e1b17670ec3709d3c8cbc9e6190d5ca6b46f19e8f03a71d4e1ce39c08f85e38d746e0e71e70f4079b0f0d71ce3746e01ace7172738b435a6b4d95a0c0
  decide +kernel

theorem part_llrlrrllllrlrllr : start.l.l.r.l.r.r.l.l.l.l.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1ccd9b0dc671b371835a770cd1e2d8f4e1c6c0d6c6ce98733670d9c6b03726b1e3c364ece1b61b23a79865e63b38306b64d68de33c781ab64e9d173881e7433c71bb361c1d3d0ece1bcc03b361dc1aece0f1c6ecd8700d66b1ce2e4e9c5a26b4b9c5b2738b9106d38f15d3c8a738b9435a6d1d3cc32f4c767064f15ce8a0d73a39e0ee81e2f31e70738ec9d078f31e01b35a4d5acd480
  decide +kernel

theorem part_llrlrrllllrlrll : start.l.l.r.l.r.r.l.l.l.l.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.l.r.l.r.l.l (by decide +kernel) part_llrlrrllllrlrlll part_llrlrrllllrlrllr

theorem part_llrlrrllllrlrlr : start.l.l.r.l.r.r.l.l.l.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1ba35cc7336e1c0f3a0d738ece1db039d3cc076335b638738ece1db00739b0f0da6c6cc9d69d0ec8e9d10e6c69ce706e4db26c6cd881f1373a7983c0d74f4c3cc9d0dd3a81e33ad3a1d91cea274f23b2766400dcc73a1d8cdc7361b7039ce1e1cccdc681e8d731b36e1c06d9c35b3836c74366c6736346cdd21b3636c0d738ece1d9b039d3cc078cd6ce1ce3b38766c01ce70e36c9b1b3627698eb239d10e6c69ce46e93b196e36200
  decide +kernel

theorem part_llrlrrllllrlrl : start.l.l.r.l.r.r.l.l.l.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.l.r.l.r.l (by decide +kernel) part_llrlrrllllrlrll part_llrlrrllllrlrlr

theorem part_llrlrrllllrlrr : start.l.l.r.l.r.r.l.l.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6ccd9b9c1b39d06cd83746e1d8f0dc66e703738761b38dc73600e667635b63c0e741b8e70f1c366c7361b1cd9b0e706d9b0e639ce00d99b38d35b8e1ccf06cd81adc73878f00e71ce1d9b0766c3b3606b59ad46cd686cd63a06cdc636c6c39c6c738da0d799e073cc1ad4d68d5a6b0d69ad46d35a01d9b1b361b383b33a3a740e6cd1cd9ab9906d9b0ecd81d8ef0c34d69b17339c2e673849acb996c980766c6ce0f4e8e7039c738766c1d9b0ecd81ad66b46c9b33603d8ccece60ecd871ce1b99b1b3400
  decide +kernel

theorem part_llrlrrllllrlr : start.l.l.r.l.r.r.l.l.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.l.r.l.r (by decide +kernel) part_llrlrrllllrlrl part_llrlrrllllrlrr

theorem part_llrlrrllllrl : start.l.l.r.l.r.r.l.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.l.r.l (by decide +kernel) part_llrlrrllllrll part_llrlrrllllrlr

theorem part_llrlrrllllrrl : start.l.l.r.l.r.r.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6b935a2d9b44d6c9ad916cd88b96c9ad916b4d689b2da4d96d22d69ae444da6c5b3626d362da6d11c6b4d62d9b1365b26cb645ad35c88c366c5a6cd8b45b362d366c5a26cd8b64d9b1722d9b169b362e4435b26b645b3689b36a2d9b116ad4d972c8b69ad135a6b516cd889b64da2da6b44da9b45b4d688d8d96d26cb7116b64d6c89ab64d97322d69b2d4461b362d36c52d9b166d8a4d9b16c9b362e45b368b9366c5a20
  decide +kernel

theorem part_llrlrrllllrrr : start.l.l.r.l.r.r.l.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x7c2d9b3b18e6d81db1ad80f387c1ce39d86e1cda39b6600d7386ce707338d9b0d9b1b3607636c399b361ce366c06ce366e30d9b1b8d8366cd8d9b0d9b1b3603b1e1b339873b0dc66cc1b36396b4366c72d9a01b39c366d8366c761b363b035cc6ce61b38d9b0d9b1b360366c6f06cf0766c6cd86cd8d9b01b38d9b30d9b1b8d8366cd8d9b0d9b1b36003f426ed8db07d01e8d731ae60ee835b1e339986ccd9c3671b3606e8da6b980e9b61ccd9c399b36078db1ae607638d99b0e71b3360d9b1ad61b3635b36035a733718733670d9c6cd800
  decide +kernel

theorem part_llrlrrllllrr : start.l.l.r.l.r.r.l.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.l.r.r (by decide +kernel) part_llrlrrllllrrl part_llrlrrllllrrr

theorem part_llrlrrllllr : start.l.l.r.l.r.r.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.l.r (by decide +kernel) part_llrlrrllllrl part_llrlrrllllrr

theorem part_llrlrrllll : start.l.l.r.l.r.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.l (by decide +kernel) part_llrlrrlllll part_llrlrrllllr

theorem part_llrlrrlllrl : start.l.l.r.l.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6b35c99a39c763cc1ce1b2d9365b48db16a0d59cb933651d38dd3879839c74e8365b26cb691b362e6c40d6ccc669ba5368d1ad9936d8c8d5ad3635ad0c8da4da96d49ab5946a0
  decide +kernel

theorem part_llrlrrlllrrlll : start.l.l.r.l.r.r.l.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x72e4d69b1365cba235972d26b4b787190e5a6cb646cb9c46cd8b66c4d9b16b620e6e172e45d8d8db26c393b3989b45d9b136cd8889ae70cd5b88b666cd86ce1d3369b0d611cdc2dc4ec9b1b4d8765c8ec8ed89d06b439b1cd8737071b3633b91b1b4d83672c09ad362ecb47645d993b3622753a8ba9d991135c9b45d68cec9b6434ea6764ec8688d6c75a3b3623b27642e9d91d4ec846e2e4ecd89d9b11d8ec269d993b3623b1db04c10d6b465b33738786c359ce3609ad9335c72e46ce66c11d33a6366731ad832dce1cdc1ace71b3606dcc31ad8d9b0d9b184e99c9b4ccec99865b8dc2e71369b1ce276713b23b61d846b3960da761b1b9c4d6c820d5a9ad46b2d64d5aa0
  decide +kernel

theorem part_llrlrrlllrrllr : start.l.l.r.l.r.r.l.l.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1ad6b47136d8c8e70e9749ccaec651972d3b195cca32635694
  decide +kernel

theorem part_llrlrrlllrrll : start.l.l.r.l.r.r.l.l.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.r.r.l.l (by decide +kernel) part_llrlrrlllrrlll part_llrlrrlllrrllr

theorem part_llrlrrlllrrlr : start.l.l.r.l.r.r.l.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1ad96c9b0d6cb593683a743955d33a4e6731b0c9c369939726d91b4d86ae5364d5a1b4e8d696d235a74ba4356c9b8cb9472b5399b8c41b336359b0d6972d926e639c6c2734bad11b62e6e12d9ce1b39c36136696e66c206cd8cd9a6c7362da4d720d9ae906ad3568d66ac3596ad26d640
  decide +kernel

theorem part_llrlrrlllrrl : start.l.l.r.l.r.r.l.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.r.r.l (by decide +kernel) part_llrlrrlllrrll part_llrlrrlllrrlr

theorem part_llrlrrlllrrr : start.l.l.r.l.r.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1d38d8f4c798738367386cda0e66ce9c366e06cd731b606ce70d6c369b46b4d6874e8d69ad036731b61b4e8d69ad0e9c6d36806b6c70dd8e0e99ce34d61cce67389ab901ad35a3569aad0d69ad1ad4d6a0399b1d8e8d86cd8d9b06cd731ad8374e835b1b61b4e8d9b1399738874e399cc9b2e71036b4da1ba7073367386cd1366ad935b2035a6b46b4d686b4d68d69ad00
  decide +kernel

theorem part_llrlrrlllrr : start.l.l.r.l.r.r.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.r.r (by decide +kernel) part_llrlrrlllrrl part_llrlrrlllrrr

theorem part_llrlrrlllr : start.l.l.r.l.r.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l.r (by decide +kernel) part_llrlrrlllrl part_llrlrrlllrr

theorem part_llrlrrlll : start.l.l.r.l.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.l.l.l (by decide +kernel) part_llrlrrllll part_llrlrrlllr

theorem part_llrlrrllrl : start.l.l.r.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6ba75874ec1b26cda39874ec3a760e70e71b8399cc1b363363b8d8366c6cd8738e1ae6c6e03b36361d9b06d8ecd83b1c35b2d3580e9d61b8d8f33607663b360e7035a6b46ad61ad68d9ad035b361b36393661b8e36726b43671b3661ce36c1b36074e7163b1b1cc6cc9b36366c36c6c3507638d6cd86cd8e70d439c6d3671981b336a701d38ad5a8ecd8766c1cea1ce70738e61b2d366839c6e1e26739c66a3959cd8dc3670c399ce0ea71ce1d4e0c1b58e9d87386cc6cd8d83656b1ce39b0ea760e71b8366c6c0e656cd3474e370cd680
  decide +kernel

theorem part_llrlrrllrr : start.l.l.r.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6ad9b1a35b368d6b4371c0e71b67306c6da3a7436741adc70d9b63b0399b8e1cd8dc36c6cd878dc036ce61adc7035a6ae51ab4d95a8735a366b500f36331d66b46b4686b666ce0d98d4d9b46c68db1b1cc738d39c7381ab9c721ae649b3568d9b0d80dad98d59ae8d81e660
  decide +kernel

theorem part_llrlrrllr : start.l.l.r.l.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.l.l.r (by decide +kernel) part_llrlrrllrl part_llrlrrllrr

theorem part_llrlrrll : start.l.l.r.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.l.l (by decide +kernel) part_llrlrrlll part_llrlrrllr

theorem part_llrlrrlrlll : start.l.l.r.l.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1af1c36763835a6b46b4d686cd8b66c4367386e706cd8ec39c706ce70dce0dd1cd8e06cd635a6b435b16cd883b1b61ad35a35a6b4366c5b3621d8e3666e7036c761b8e39835a6b46b4d686cd8b66c40edae63707a6d80e5b719e3c01f6277387601ad9356c8da35732732d9c46d8366c6c9cd8d8d90d9732732e711b1b38b64d9b16cd88d86cd8da6d1371b871ad620d97326cb991ad35a1b38b66c4d9b16cd88d69ad06ce68d936c6cdc1b36706c8738b9c4e717388d68d9b16cd89b362d9b11ac366b46d3689b370e71ce0d7235a6b100
  decide +kernel

theorem part_llrlrrlrllr : start.l.l.r.l.r.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1ae9c35ce0d9ad1ad35a1b35a35a6b40e73879d06d8db0ce71b3606ce70dce0db1b1c738c1b3635a6b4366c6b4d680e9d86b4d68d69ad0d69ad1ad35a07339cd8783b19b366c374e0366c6b351acd635a6b4039bc76373079d03c5ce35ce1b3703c74db007c4f9c606d368da6b4369b46d35a0d8d6a6b46b4d686b535a35a6b418d97326cb991b1ccb67136716cd88da0da6b46cd86d35a36c16b4d68d9b0d69ad1b609ccb64e716c8cd9b16c9b362d910d69ad1b4d6874e369b419ad35a35a6b43569ad1ad35a0c732e71365ce2358d9b16cd89b362d9b11ac1b4d68e366d12d69ad1c6cd68939c5c9ce2d16cd8b9366c5c880
  decide +kernel

theorem part_llrlrrlrll : start.l.l.r.l.r.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.l.r.l.l (by decide +kernel) part_llrlrrlrlll part_llrlrrlrllr

theorem part_llrlrrlrlr : start.l.l.r.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x76c3b60f35a1db40e71ad35a35a6b4369ad1ad35a03ad686d66c1d69ad0eb4d681ce35a6b46b4d686b4d68d69ad00d6d686ce706db4366d681b3cc760d9d3835a6b46b4d686b4d68d69ad01ad8d9b0dad35a1b366c0d9d8e1b3b1c1ad35a35a6b435a6b46b4d6803b35a39ad0db16d886cda6b46b4d686cd8b66c41d69b2d90eb4d96c83ce36c6d82766cd8439ad35a35a6b4366c5b36207336d1b686cb90ec71ad35a35a6b439b16d8836b4d96c86cd69ad0766b613b621b636c35a6b46b4d686ce62d9ce100
  decide +kernel

theorem part_llrlrrlrl : start.l.l.r.l.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.l.r.l (by decide +kernel) part_llrlrrlrll part_llrlrrlrlr

theorem part_llrlrrlrrll : start.l.l.r.l.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1d8dcc370db1b1b0e673361ce3666b0763a7606cd9c3706d8d8d9c0e679c3b06cec7606cd8d9ad0e5b21ce366c367383a761cec0d9b361b39c1cec39d80d9b1b35a1cb640f3b231b62e4e70d9b16c9d38369ad471b35a8e1b364db21ab4d96c8cd9b2d463674da26d900
  decide +kernel

theorem part_llrlrrlrrlr : start.l.l.r.l.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x763b0d9b398d61b6c6d80ec761b3671b360366c736873637035ce1b9c1b363367186e63cc3999b30763b360d9b1d6c06e63c3999b30ec761b33660ec7661d8ece01b36368d6c6d0399b9c3b0733ce1d81b3635a6b4366c6d35a0763b0d99b30dc6b360e719b1d86ce70d98e0ec746b358738d9b074ec3666c760366c6ad61b36359ad00dbb8d0d3bd1b878f01cdb8d371b801b3366c366c6cda0b66c6cd86b4d8d66c135b31b36616cd88d9b1b361b36366c16cd35a359b1b3609b34d9a366c6cd82d9b10d9b1b3686cda366d071ad35a35a6b435a9ad1ad4d683873366c3666d360e356b2732d9c4706cda366c366d1b3682d69ad1b361ad35a35a6d04da6c6cd86b4da366c19b2d4d9b16c880
  decide +kernel

theorem part_llrlrrlrrl : start.l.l.r.l.r.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.l.r.r.l (by decide +kernel) part_llrlrrlrrll part_llrlrrlrrlr

theorem part_llrlrrlrrr : start.l.l.r.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x766c6ce0ec71cd8dc371b036d8dc371b0738d9b1ad35a1b3639ad00d9ce361ccd9b1cd86e3701b638dc6e1b3836763b06cec1ad35a35a6b439ad1cd6803ccd1b3671b076c6c6b439c6cd8db0e5c81d63b8d8d83738d46e6b4736872d00
  decide +kernel

theorem part_llrlrrlrr : start.l.l.r.l.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.l.r.r (by decide +kernel) part_llrlrrlrrl part_llrlrrlrrr

theorem part_llrlrrlr : start.l.l.r.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.l.r (by decide +kernel) part_llrlrrlrl part_llrlrrlrr

theorem part_llrlrrl : start.l.l.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.l (by decide +kernel) part_llrlrrll part_llrlrrlr

theorem part_llrlrrrlllllll : start.l.l.r.l.r.r.r.l.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1ccd9c3666a369ae618da6b986cda8365e8dc389ccba7987386dc11b3719c366738e4dd18387335a6369c7328da6b6610d5a9ab9986bb86399b3839b06cda6399ad383a6d861ccf31e61cda1e3cc703b867670db3583a787383a7a61ce035a9ad90d9c7368e7463a798721ce338e71d3a1e63b383711cda39e4681b36b08d5737438a6cae7474e8774146cdd19c399ce3c4f460e40c
  decide +kernel

theorem part_llrlrrrllllllr : start.l.l.r.l.r.r.r.l.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1b369c3699ad36835aa6ad50da6b61ab5365cc835a6d1e2dd13689b362e9d91753b2278b7111b2b7474e878536574ec8e9d0f1ce8286ce64e65b388e65aa6ab9940d69b46cd89b362d9b11aad94d573286cd93996cc8e65a9ab541b4d8bcc75a61e64e86e8ea76414dc6575a6d0ec8e9b50e9e987993b320c8e67698ece23a6d43a761d3a06dc38e9b474f229e63b3239c41b84d9c5e2f13626cd8ba9d91753b2278bc446af1ba1c4d9753b239c4e6e8220c
  decide +kernel

theorem part_llrlrrrllllll : start.l.l.r.l.r.r.r.l.l.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.l (by decide +kernel) part_llrlrrrlllllll part_llrlrrrllllllr

theorem part_llrlrrrlllllrll : start.l.l.r.l.r.r.r.l.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6ccd69b0
  decide +kernel

theorem part_llrlrrrlllllrlrl : start.l.l.r.l.r.r.r.l.l.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6bcce0e760d9ac6b4d1b36366b40f38761bb0e6b3581e66e0dd8d9b01aad35a39669359b2c5ab4e588366c7c331b9363ce1c6c1cb6cd87703ce19ce33cd80d9a9accd40ec79869ad35a3a716c9365ab486ec6ce60d76703d1e8366c738e70b646b35a1879d0cf1c6bac3766c074f43b386d9b00ee361dc1af6383c71aeb0d9d68035a6cad395a1ad3659b2c4371acd879c1aeb0e760dd383b38766c1ce39d01ce3b0e6b360f8c766c1aece0e760dd4e01ad2e59cb135a5b8b4dc5880
  decide +kernel

theorem part_llrlrrrlllllrlrr : start.l.l.r.l.r.r.r.l.l.l.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1b363ce8668ec66c7a760f8360f19cd9b0ee06e9b0f0e9e1e1cd9b01acd635a66cc0d9c6cd86ce369b06f18d79b0f036c0f3687878e36761ba0e9e87670d701b71b0f3a0f1c7b1e0e751bb401ad395a72b0d9a6ab4d95a06e33ce0d761ba1bac707670ecd839c6e039c71b8d9b07c63ce0d761cec1b9c035a5ab49ad2e56a41b9363a79873873a7981ac3ce1c679c3b38369b6839d1d98ecd80e56a0f19e63b383d18dd1ce0733c366bb074f0dc1e63b383d181b4d6b480
  decide +kernel

theorem part_llrlrrrlllllrlr : start.l.l.r.l.r.r.r.l.l.l.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.r.l.r (by decide +kernel) part_llrlrrrlllllrlrl part_llrlrrrlllllrlrr

theorem part_llrlrrrlllllrl : start.l.l.r.l.r.r.r.l.l.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.r.l (by decide +kernel) part_llrlrrrlllllrll part_llrlrrrlllllrlr

theorem part_llrlrrrlllllrrl : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1ad698
  decide +kernel
