module

public import PeakReview.Proofs.MixZ21.Part0011

/-! Mixed root zero, proposed leaf ranks 19514519 through 19536665. Every instruction is checked by kernel reduction. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M0

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrllrllrlrlllllrll : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1ad9b386d6833b45ad36cc366d81e43a5cdcc3cc1e46cad4e5635a9aad0e6731ad874cce99d8365ccc1b34cd67b06ad601d69ccec3373186d3d19cc07a33a637867530d7273398366c6cd83671cce70dcc39873366c746c0ed16b4d9ad0d69b5803b1c67d1d831d66c6b46ce786e0ecd80f99b0ec835ccda61d1b36366c366ce1ad9c0769ad1d6803a7474e85b362762d9b11d38e9c2d9b13b16b621ce8e742d9c4ec5b388e9d1d3a16cd89d8b66c41b33a745ad635b09b643674e2ec744d680
  decide +kernel

theorem part_llrlrllrllrlrlllllrlr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x6cd8d6359b30f19ccd8e673035cc746cd8d9b0d9c6ad4da1b366c0371c78c6cd8d9c1ad86d8e35b06b4d9c8d96b98366c36ce1d86b4d680d9b1b1ad1b366c3b0d673341b34d68d7274ee81dc0d9ac6ba4e8f2635a7474e806cd399b0e399cc74e61b4359b1ad361b1bb0d8d6d86d50d6c73c3703669ccd803b3361ccec36c1d9b1b1b66c3c06cd8e366b0d6c6d8369c6cd86b670d6cc072d9b0f3363671cc0db336366c6ce86cd6c036731ce1ad1d8e359ad06b935a35a373a1e1ccd8e673003b26cd89b46d6c4da1b64e673137623c9b3626d0365d389d4738e676331aec660d9d3a0e46ae64e3a746ba6637306ce70720
  decide +kernel

theorem part_llrlrllrllrlrlllllrl : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.l.r.l (by decide +kernel) part_llrlrllrllrlrlllllrll part_llrlrllrllrlrlllllrlr

theorem part_llrlrllrllrlrlllllrrl : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1d8b7987833b37463a1f491dcc7986e70f606cd963b38771c1ad8d6e3700733727436763b0f31d803b94ece19f30c3d3b0c035d9b61d0f48366c6b53a9b21b36367306c763b09b636ab0db1b660d8e6c7611aec64d6a366732d4c6cd590e71b53a81b3997326cb9c4366b2d99365b3620d9b356a1b366ad90366c3657329b2b651ad535b284db2d9386ec986d96c9c36b64c1b1ab5356a355a6ad423a66b536c86b6706c732d4e66c6b9c1ccb0d59d8cd58366b0798e8b5b2cd1b66106ccd9cc35b0d6c3a743a9743669b346b4d9a1b1cc75a3b0c399cc7339a1cce61b361ad935a26d9c36b64c36ce1b660d8d69ab1ad35846d9c3c3635d3361d86cd83a716d63b080
  decide +kernel

theorem part_llrlrllrllrlrlllllrrr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1d97623ad8c3b36361b8d8f383676075ad35a1ae99d3b01b36c03ace71876731ad06b66c35e38e636787380e5b3746b50d9b36c836e86dc00e9d89d6741cec7671ce03b636c3603b1d1b98ec19b36359b09cd6c2e9d1d3a11cce9c2d9b1b3613c5ce3a70878f0d8d8e5b1ad1366cd6174e8ec74239c6c5b36362735a2e9c74e840d731b9866d8cd9b50e6cd83661ce2dcc6e618738e8e78371b876b4781ba3adb00d69ac6d4e8d73361cc3671d3980e5ab4d5a8d87641da3336b61c6c8e65d3a239c787336d06cec3b0d69b87366c06cb5a6b46c36c80
  decide +kernel

theorem part_llrlrllrllrlrlllllrr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.l.r.r (by decide +kernel) part_llrlrllrllrlrlllllrrl part_llrlrllrllrlrlllllrrr

theorem part_llrlrllrllrlrlllllr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.l.r (by decide +kernel) part_llrlrllrllrlrlllllrl part_llrlrllrllrlrlllllrr

theorem part_llrlrllrllrlrlllll : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.l (by decide +kernel) part_llrlrllrllrlrllllll part_llrlrllrllrlrlllllr

theorem part_llrlrllrllrlrllllrlllll : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1ba94cce56cd359b0a7a51e928
  decide +kernel

theorem part_llrlrllrllrlrllllrllllrlll : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x764e3c98f38746b59b44f20ea3a746d1d38d9ad06cb6706b399c8cd9b1acd9878396cd6886cd98d9b34366d1b36c0e9d1b4d6c0dc7386cdc7075386cd9b0dad83a9cda07339c2d9b1cd61e01accdad62c71ac0
  decide +kernel

theorem part_llrlrllrllrlrllllrllllrllrl : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x72d9b1b8e1b3639c6e03b34e668d9b1cce603b1c738d69b41cb66c6b3580d6c6cd86d9b06b35668d672e41b366c3ad0d5b31acd98d66cd806b635b0d9c6cd83a70d69b361b366c1d359ad00e746c7a7473b01b3b3a6072d8ece9835d9b01b3635b90d6c6dcc0d9b1d61ad8ecd01d8cd66b46c6cd6366a1b38d9c39b8d80e99b334d9b1ac369ce361bb19e380367339c1d9b073356a70d9ce81b5a3c8d66acd1b366366cd800d74c5cbb1c27a46b713875c933c91e38d371e1e382d9399a6c738e63c99a16d36b0e835cc59b3359b0b6435d3174cf2b1d09d7311cb66b913c80
  decide +kernel

theorem part_llrlrllrllrlrllllrllllrllrr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1ae3972d399cc0d5d38da0d5d16e3a70db383a7072d66cd10d9c738f30e7981b35c9ac1ae70f19cb399a36740d97398ee0e9c03599b69638d60
  decide +kernel

theorem part_llrlrllrllrlrllllrllllrllr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.l.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.l.l.r.l.l.r (by decide +kernel) part_llrlrllrllrlrllllrllllrllrl part_llrlrllrllrlrllllrllllrllrr

theorem part_llrlrllrllrlrllllrllllrll : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.l.l.r.l.l (by decide +kernel) part_llrlrllrllrlrllllrllllrlll part_llrlrllrllrlrllllrllllrllr

theorem part_llrlrllrllrlrllllrllllrlr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x6e64e8d9ad935c879c1cc3732746cd69ae60f383983b1d86b58763b0d71b81ce339c6e073366c366cd8359b61acdb0369b61ad8d6b0356ad1b1d4e6d06f01d8e8d9b43a71ce0e71c728d9cd86cd9b06b36b0d9b3606d8dad8366cd1b6681ad3568e70d5ad1ad4dac0e679d0035cc9ae646cb538e74738739c1c8d96674e8da760d9ce83980
  decide +kernel

theorem part_llrlrllrllrlrllllrllllrl : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.l.l.r.l (by decide +kernel) part_llrlrllrllrlrllllrllllrll part_llrlrllrllrlrllllrllllrlr

theorem part_llrlrllrllrlrllllrllllrr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1d8cdb89d0ec66ce97330ec0e5793390d99a74e35b0e66d83666b81cd36358e9b46cd68738ec1cb635b01cae38d98d9b466d8f072e474ae968d80e9b466cd670d9b363c0d5ccd0396cda2791da4c6e2ec786b5835b88e5cb399c8c7a41d26d8dac35ac3b1d86b8d9d0366c673a36c0e666ccda19b3b0d99d83d06d2d9ae843b1e1cce3671b9072d9d86ccec06d8ec35cc3b1c6b8d701b3635b0e66c6cd83a9c35a6e1b4d9b074d66cd0399ad3a19b3b0d66cc3c0356bd44cd1b606ae99a2e5b271b931ce8b9c6c35b23a5b35a279060
  decide +kernel

theorem part_llrlrllrllrlrllllrllllr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.l.l.r (by decide +kernel) part_llrlrllrllrlrllllrllllrl part_llrlrllrllrlrllllrllllrr

theorem part_llrlrllrllrlrllllrllll : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.l.l (by decide +kernel) part_llrlrllrllrlrllllrlllll part_llrlrllrllrlrllllrllllr

theorem part_llrlrllrllrlrllllrlllr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1ba7470e8eae6689c366d4da8761b2e674c76339c1d0ee883a8
  decide +kernel

theorem part_llrlrllrllrlrllllrlll : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.l (by decide +kernel) part_llrlrllrllrlrllllrllll part_llrlrllrllrlrllllrlllr

theorem part_llrlrllrllrlrllllrllrllll : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1accf26764c6b0b959d2d99b3a63613d21b472e62f24e94d699cce4d685ace5366d0d72366a6cd86b367026b4b5a66ace635a10d9d2d6b9313d204e96ccd9e92688e5b3c5e4c2790
  decide +kernel

theorem part_llrlrllrllrlrllllrllrlllr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x6d6b16c8f2c3b2d91c3966cd3668b9c46da5b21b5a96b588e82d9359b345ce3a70e71b38386b35a2d9a733361ace66c1acd681ad8b99ce13acd98d9b3421b4b99a738e613a5ce370dd1c3671ce1d4e8e7408e5ad89d99a6ce366106cd8d9b0b99b386d9b06c35a6b45b399b0ecd0d69ad0366c5ba374275ad1d684359b316d38f1c3671b8e09b362dcc791d8c738ea741cce63671ce06ad606d2e674e13b3639c70d9b1ce36081ab5a1adc98d6d9308e669cce456cb64eb4db08d8dea470d696c9e9d11cb31cb64ecd366c2360b710
  decide +kernel

theorem part_llrlrllrllrlrllllrllrlll : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.r.l.l.l (by decide +kernel) part_llrlrllrllrlrllllrllrllll part_llrlrllrllrlrllllrllrlllr

theorem part_llrlrllrllrlrllllrllrllr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1ccd36cb6471cc2d3b589d9a6b39846f521bd48e1ad62e672738e613a5b34d9c366c6cd83a0e5b627669acd9843b949e666e363911bd4816e88ea573337a91c730b43a5ad7a4989e91e48
  decide +kernel

theorem part_llrlrllrllrlrllllrllrll : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.r.l.l (by decide +kernel) part_llrlrllrllrlrllllrllrlll part_llrlrllrllrlrllllrllrllr

theorem part_llrlrllrllrlrllllrllrlrlllll : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.r.l.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x6b59ab43ac366cd86d9b035c8db351d86d9b0db341d0ec71b55ac3c17638dacd1d8239731b6706d46cd9b0dccd83966b38e606e2db31b661d03a71b69e43a17638ecd47609ae62e6763846b39722d9c6ce1b36366c1d4396ae5c8836738738e706ce706ccd9b06d730f0e669cce606ce70e673836738356cd0dd3c3987986e36371c359c6cb1b38dc01cce743974c39c7387339d40d6c3746e86c39c738733478e39c39c74e0751b366c373360e59b33901b66d0ecc36c760d7236cd8758763b06b90de51c6d6ad90f417958e8dacd9721d608e9b386d86d46cd8e71b83573b03999ab58e35a06ce742d9c6ce1b34f0de1b07500
  decide +kernel

theorem part_llrlrllrllrlrllllrllrlrllllr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.r.l.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1e71b1d83cce636c6d839c6e3700eb63b0799b1e31cb66c03b363668db87701d99b31b9c3c81b638d699b4da3586b635b0d9b3980e9c6b34d9a6c35a73361ae6730036761ec1bb0f41cecd8d9b0dba1d80e7669b347b1c3a00
  decide +kernel

theorem part_llrlrllrllrlrllllrllrlrllll : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.r.l.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.r.l.r.l.l.l.l (by decide +kernel) part_llrlrllrllrlrllllrllrlrlllll part_llrlrllrllrlrllllrllrlrllllr

theorem part_llrlrllrllrlrllllrllrlrlllr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.r.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x7718eb83b8d8ec1d731b686e35b803b361d9c7386e3c078ce70ec71cae71a359b900e71cf0f073b3439e71cc78e00da5ae6363746b909d6cc46dc4e875b24cf246b2d36787386ce1b1cce0e57334e668b64365b8e366275cc46b993c80
  decide +kernel

theorem part_llrlrllrllrlrllllrllrlrlll : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.r.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.r.l.r.l.l.l (by decide +kernel) part_llrlrllrllrlrllllrllrlrllll part_llrlrllrllrlrllllrllrlrlllr

theorem part_llrlrllrllrlrllllrllrlrllrl : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x79c2d9738e706b4b666b4d06d8ec3760e67383b1d1ba1ae981d6c6d1cce61b8db1b603b4e8db1d8359b8d83c7873c366e00dba1d86d335ad1b41ec70e8e71b1ae61b36365a3671b801b36399ce0d9b1ae60eb61d8763c1b91d9a3a3b1d0e83c5accd9c6c1dc2d99b386b91b36366c35a6b601b35b0e6c3723a71ce361ae706b3371c6b00766c730ecdb0ec0eb3587673c1d80d9b16d3635b1b41d6b46b661ad8d6b601ad8b59a6b4d60ed8e8db1d8366e1ce0e787386cf0d9b800f3361d9b06e36399e38371b1cb9c07669b30ecd8d9b0d983b16d4cd6b47381e70b66c6b8733986cd8d9b0d6c6b6000
  decide +kernel

theorem part_llrlrllrllrlrllllrllrlrllrr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x79c2d96c6cb99cc1b362dc6e1b86b41e3ccce7303578cda06b4b66c743696e33988d6ba1ad9074e8f3361dc60d59b38b59ccd0eb603c766c1acb66c6d073cce0dada00
  decide +kernel

theorem part_llrlrllrllrlrllllrllrlrllr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.r.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.r.l.r.l.l.r (by decide +kernel) part_llrlrllrllrlrllllrllrlrllrl part_llrlrllrllrlrllllrllrlrllrr

theorem part_llrlrllrllrlrllllrllrlrll : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.r.l.r.l.l (by decide +kernel) part_llrlrllrllrlrllllrllrlrlll part_llrlrllrllrlrllllrllrlrllr

theorem part_llrlrllrllrlrllllrllrlrlrl : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x74ce36ce1e1ace66c0d96e63b0d8371c6cecf40f81ce39c6d1b4f301b569ccb51ce0ecd80d6c72d9c6ce606cbb1c6d07339c3786738db0399b2d4d68e741da9b00db361d86ce3730d9c6d981d9b0ec35a76686b4dad01b5a36d0e786cf036cd1d61b3b0d9d806e3b3a740f60e6766c1ec0d9b1ba67306cd8f33a606cd8f3343671d9a03996c9b333647336c71399b638d06b2d4e6696c8d9b1cb361b34d99a73301ad3968da6e4355b2d46cd4d9b3401e2d99b661b39c6c0e96ceb0d9ad03b471b8db0758e35d1b6039d866cf3837381aec3367986e60733364d99cc39c6d4d1ce371b03596c9ab51b34d667633435a7a33980d69b2d1b93741b2d4d96c8d9acd86cd9b000
  decide +kernel

theorem part_llrlrllrllrlrllllrllrlrlrr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1e666c3b370db0d9e0396b61d8b671ae61b38d7300e5f09b3639c3b1b1ce1ce8dc0d69b1b62d9399c8d69ac03cc761e6783b3c39b01d69b2e46b363669b1b8f003b39c373a0d9b607719ba61adb01d8b6731b66c1b3636cd80e9733635b360d9a6cd9b007b0bd13b1b1ce1d4eb60ee8dd80d9dd01d34e70eb8747a74798ec0733d3806cd8cd693666cc36731b398dc86ce63a6ec6036666b26cd351e3363669d8e3983a66c6bcc761d8e001d99d83b36c35b03ace875d1b40ecbd84d97b08d9b1ce1b363ae740e6e06d36370d9b1e9d1e63a06bc7000
  decide +kernel

theorem part_llrlrllrllrlrllllrllrlrlr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.r.l.r.l.r (by decide +kernel) part_llrlrllrllrlrllllrllrlrlrl part_llrlrllrllrlrllllrllrlrlrr

theorem part_llrlrllrllrlrllllrllrlrl : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.r.l.r.l (by decide +kernel) part_llrlrllrllrlrllllrllrlrll part_llrlrllrllrlrllllrllrlrlr

theorem part_llrlrllrllrlrllllrllrlrrlll : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1d339c731b6707339c35b36035b363ad0d9b1b5a036ce1d86b4e366c6e81e38d6761b34eb00d9b1b361b361ad98e59b38e41ad358d68ea6cd36635a6cd806cd8db0d9b1b60e9d0d9b1e1ad358759acd00ece636738d839c6b9c0766c6cd68738da072e66c6d6c1cce635b3603b3636b4366c6b5a01b3b0d9a6cd8d86e363670dc6e36039d1b33666c35a73361ae67300e71b1b386cd9b06b663a66d3a06d358db360d6cc6cd36635a6cd800f5175b309af4474c6d4e669ad38e9833a6cd36366c6ac18e6e45d66b3423d175a89d06d933c935b49d1cb572d13c80
  decide +kernel

theorem part_llrlrllrllrlrllllrllrlrrllr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x7336b0ec67336371c6b9035e16e70ec35ac0d67319b36358d9a3a7072e59ce36183cce398766e1b3670738d9b01ada3973363671ae40738e9c367872b671a359cd0399b85b38e639b3a0e9c03a56ba9d44e8d1b60
  decide +kernel

theorem part_llrlrllrllrlrllllrllrlrrll : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.r.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.r.l.r.r.l.l (by decide +kernel) part_llrlrllrllrlrllllrllrlrrlll part_llrlrllrllrlrllllrllrlrrllr

theorem part_llrlrllrllrlrllllrllrlrrlrl : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x766d1c3ace0ee3635cce60d9b9c0766c6b5a1b3680eccd8d9b87701d9b1b9c3c81b34e3666b4c6ce635b0dc6ce603671ab59a35a73361cb99cc00ecda3875a7073b336639b87700e759b1b9c3c8035a9b35a36639c6c6cd681e874d9a6c6cd8d9a831d3699ab58e0bb33669b04756cd0bad984f45e886cd39c6c738d83acd99a0d69ccd8e66c1d6cc0d6cc6d39a356b4399ce1b4da07a1ad98d9b1acd4738e6366b03d036b638d9c1e1d99b30c796b68e0bb3359a1074f438db347661ab99a0d974e88d5ccd16cd8d98dc6c6cd831cb56ccd10f471ae5876634d9c726cd8de1c06e8b6cc72d86e581b398e6c339c6e361ae706ae998d83974e85b36366366c6cd8300
  decide +kernel

theorem part_llrlrllrllrlrllllrllrlrrlrr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x76670ecd8e0ed33661d9b86cd9c1b36c03b361e6731b8f01b38e70d9a71ab9c68d5cd00f338766c7073b360e7671cc6e3c00e9d16b663999b38e426e9d447c4c6cd62d9b1b38d9c1e83a745acd9a3999b38e42396cd689e7441d938f24da9d1ad93c80
  decide +kernel

theorem part_llrlrllrllrlrllllrllrlrrlr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.r.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.r.l.r.r.l.r (by decide +kernel) part_llrlrllrllrlrllllrllrlrrlrl part_llrlrllrllrlrllllrllrlrrlrr

theorem part_llrlrllrllrlrllllrllrlrrl : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.r.l.r.r.l (by decide +kernel) part_llrlrllrllrlrllllrllrlrrll part_llrlrllrllrlrllllrllrlrrlr

theorem part_llrlrllrllrlrllllrllrlrrrl : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x738db31d835d3a0e5ad61d3399c9b38dc701b2db1d86b580d678ce61d3c36d8e3d1c1e6b700d69d8d635b34035acd9a2e1e51ba58e1b2d9cc6ce61ce0db3588d6ae668b647940db1d874e1ce39c1cb666cc6cd8e71b03b358d66cd03b1c6cd9b072da6b601d8ce6c3c8ecd34e66c1d66cd81d66cd0ed981cd9b0db3583ad8766c01b3366c2e6d0d5b3173b035b171d2e7035b316c9d4b9c7074b3b20e66cc73366c1d35a6d81acd6359b343b4db01b636c3b0d69b361dc06cd39c6c6c2e9b4743666b345d3b0d6b40d6cc5b26b58b71c00
  decide +kernel

theorem part_llrlrllrllrlrllllrllrlrrrrl : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1d8cbb363b0766c738dc1ccdc6c075a743b2d9b0d6ce00f6c38f470366c6cc738dc6c1ad46ccd9b0d99ccd81ad399cc35ae60e9b358d9b3406b4d366c6b43a369b5b03669ad3616d35b3406cd36399ce1b30e8db361d66b072cd9c720d669b3936175a3a8d66b1b34e6680d99ad345b8db0e86ad668bb1d86b366806cd8ec3666cd86b638d9b0d9b8d80d699b66c3b360e6731b99b00d9b1d33a706cd9b81ad8d9ad1b5b01ad399b0d6ce60ea6cd6366cd00e71b361b361ab661d8b71c78e1bc3639d86e01b3535a35a8e96cd8e71cc399b1e63a3b1c01cce63639c7386cd8368dad86d5ac1ccdb1d03969b1cce63585b668eb0d66b1b34e66800
  decide +kernel

theorem part_llrlrllrllrlrllllrllrlrrrrr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1e8cecd870f363c1e9c73a0766e1d83b363973839c6e37003e38f361c0e669ce871b1b363670d9b37035ac397326b9c06b62cd99b1b33987473a06ad9a2d939c71b1b8dc367074793c3a0e59abc71a2d906e38da6c39b1d86b3668e6731b9c0399b866ce37470d9b360d6c7380e66c71a9b8d9b0d9b0d66cd0f16ae5a06b4b4dc71cc6e3c39c1d1d38e00
  decide +kernel

theorem part_llrlrllrllrlrllllrllrlrrrr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.r.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.r.l.r.r.r.r (by decide +kernel) part_llrlrllrllrlrllllrllrlrrrrl part_llrlrllrllrlrllllrllrlrrrrr

theorem part_llrlrllrllrlrllllrllrlrrr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.r.l.r.r.r (by decide +kernel) part_llrlrllrllrlrllllrllrlrrrl part_llrlrllrllrlrllllrllrlrrrr

theorem part_llrlrllrllrlrllllrllrlrr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.r.l.r.r (by decide +kernel) part_llrlrllrllrlrllllrllrlrrl part_llrlrllrllrlrllllrllrlrrr

theorem part_llrlrllrllrlrllllrllrlr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.r.l.r (by decide +kernel) part_llrlrllrllrlrllllrllrlrl part_llrlrllrllrlrllllrllrlrr

theorem part_llrlrllrllrlrllllrllrl : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.r.l (by decide +kernel) part_llrlrllrllrlrllllrllrll part_llrlrllrllrlrllllrllrlr

theorem part_llrlrllrllrlrllllrllrr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1e8cd6c3a6cec7607b076538e636a791d58e03996ba9c37638359ad0399cc73a1c9d3cc3760dc6b643761cce703574cd1b606ad68b6a791e4c6ec3a8db27907483671b86ec368e9d9a3836731e701d38e99e63b0d1ccea681e2d6b0ee174e8e63a67236c6d8738e60369e1c6ba6371b50e9b3983599ccd600f4a666d5b3453ca3d250
  decide +kernel

theorem part_llrlrllrllrlrllllrllr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.r (by decide +kernel) part_llrlrllrllrlrllllrllrl part_llrlrllrllrlrllllrllrr

theorem part_llrlrllrllrlrllllrll : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l (by decide +kernel) part_llrlrllrllrlrllllrlll part_llrlrllrllrlrllllrllr

theorem part_llrlrllrllrlrllllrlrlll : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1b335b15a9b0
  decide +kernel

theorem part_llrlrllrllrlrllllrlrllrll : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1b36366b46c3673361e1acd9b1b60eb581b4d6c2d6b1b3363671b307a07358b9b34d98635d5b3086ec373669b0366cc66ccd9ad86e0ecd603699b64eb581b362d67334e707803a71bc98e836761b872e9c1b4e3a1ad3669b1b38d683d0d66c6d35847638e70e3666c4eb6616b6621b38ec747383b3358366c73366c36c1d9b072d68da35b3039c6c6b986cba1cd699b360f0d669b2d841b33959a0d99b361e2e6b366863e88f898d9b45ad399b1ce3983b06b9ab5846bab6684f881ea1d9a6ccd833a678e84eb6626ba623d1749a35ac6cd8d98d9b1b36075b06cec35a6e0ea1cb699b4d870ec746d8ec11d99b3360ce99d8e13ad89ae620d6cc0
  decide +kernel

theorem part_llrlrllrllrlrllllrlrllrlrl : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6acd8e5b26b91b0d69ad19ad8d6c3ce06cb69b4781b4d8b5b1ad8db0760d6ce743074e3c36c71ce9d037174e8ec0d6c73866cd8dcc760eb581ce2da74e86035a6b4e99a0de1b61da741e9d81b362d9b0f381ad6366cc6d983ad60dac6d686b58396cdc3a1b8dd0e81d8e36763b03c8e71738790d66c6d70ec1d9a6cd81e8f0d9a6cd81ad8b71b61ad836b1d61cce7006acd8f15a6ac0
  decide +kernel

theorem part_llrlrllrllrlrllllrlrllrlrr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6cb3b16b235672d90d9ad46cd6a0e5ad3a741ad6c6e63b01e38d9b0ec71b4ec7601b38d8e6b50d9b1b1b366c6cd80e9b1d3619b38d6b83671b60eb36680771b0f38d835b361ad9d86cec035b3661ad9b363606cf0e6c39c761b3669b3600372d7313b21bb261b369733a709d7310dd693c80eb36cc359b5a07b4741d38da6d8db03d8ec06b4e3b1d86d98ec0ecd35a6c0d9b1e63a1d9cc1e3a359b340771d0cebb0d6d81e435b636d0f1c1d6a6b41ad8d8da6ce35a6c0eb36359ac01b398b5a4f14e563a71d385a9d8a6b98af140
  decide +kernel

theorem part_llrlrllrllrlrllllrlrllrlr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.r.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.r.l.l.r.l.r (by decide +kernel) part_llrlrllrllrlrllllrlrllrlrl part_llrlrllrllrlrllllrlrllrlrr

theorem part_llrlrllrllrlrllllrlrllrl : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.r.l.l.r.l (by decide +kernel) part_llrlrllrllrlrllllrlrllrll part_llrlrllrllrlrllllrlrllrlr

theorem part_llrlrllrllrlrllllrlrllrrl : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6cd98f175b309f4474c6d3573342e9b336366c6c1e0f1756cd08d75a89d035cc399d385d27a29cac763a36d1d83a399cd84ecd985ad988d74c5d278a1d0da6b3e899a19ab363ad45e49e49ab08
  decide +kernel

theorem part_llrlrllrllrlrllllrlrllrrr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x72e4d4d8d696a78b691cac36731b398761ccd9b0d9b360eccd9a06cdc3366c6cd875b01ad6359b34335a9acd8d9b307a0e717359b34306d98ec366b60db361d86d366c6b60371b8786cd8e6c3b3680d99b1b98f0761b33636b61d83acd9a06b639c2d6cc6ce636ce076803b1c6ec98e839ac6da1d33b1d071ae35d0eb438763b0dc760e8e784ecd985b36887a38db1d86b37303ceb035ac6b51cd9b079d0366d86b4d8733b1c1cb5a86b635b1b6703d0db1da1d01b33695a9b03666cd8762e73a18dd88d76a274366c5ae8d743b072dc6c61ce2e6b4d6863e2075a879c3c33b263ad85b6279390d9d1bb075b077074b670f0735a6cd83371b84ecd89b3708356cc0
  decide +kernel

theorem part_llrlrllrllrlrllllrlrllrr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.r.l.l.r.r (by decide +kernel) part_llrlrllrllrlrllllrlrllrrl part_llrlrllrllrlrllllrlrllrrr

theorem part_llrlrllrllrlrllllrlrllr : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.r.l.l.r (by decide +kernel) part_llrlrllrllrlrllllrlrllrl part_llrlrllrllrlrllllrlrllrr

theorem part_llrlrllrllrlrllllrlrll : start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.l.r.l.l (by decide +kernel) part_llrlrllrllrlrllllrlrlll part_llrlrllrllrlrllllrlrllr
