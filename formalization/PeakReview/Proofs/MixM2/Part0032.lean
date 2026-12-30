module

public import PeakReview.Proofs.MixM2.Part0031

/-! Mixed root 2, leaves 563888 through 581240 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M2

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrllllrrrllllrl : start.l.l.r.l.r.l.l.l.l.r.r.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1d38e66b3660f6c0eb66c37306ce730e6e83a9d46c1ced361d9b40f398d86b99ce6075a3ac8c0f1ad666cd8c1d38d9ad3660771b837871dc0eb66c37306b6730e6e83a9d46c036969cb1ce2e4e9d45a31ab58b4da58d8e719b274e33646c0d9b1b33469b29b4d6c3351ba35d8363713cb326d9661b1b23586cd8ce6c634d696366c6ccd1a6cb0dd46e8738738c6d5a35d8370e711b341ab66a2399e3d83ce1d9c1d93ac83d1e8dd407b60e39da6d0ecda079cc6c37339cc0eb4759861cf43cc7670764eb201ab4dd166ca4e59ac753a8b4e75163072d363ab475a467274ec8b1b0e9ad866a6b4795a4db2cc363713ac9d691c72360d90
  decide +kernel

theorem part_llrlrllllrrrllllrr : start.l.l.r.l.r.l.l.l.l.r.r.r.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x7e1e0e5eb635cc0f80f1b89b46da2e4d686e8da8d69b361a3c6e235b1b35869b4b1b68b503ba1d35cc36a1b61d3730d5b30d9a6b3518ec6b5886d6c733660e66cc738d9b06ccd65a83ba1d36c36a0e5ce1ce706cd359a1b4d8d64da6d1a8d91d3cc356cc3669b335181ab34d936966a5cac83ec46ccd68d9b1b4d0738e726c371c7636b139c8359aad40
  decide +kernel

theorem part_llrlrllllrrrllllr : start.l.l.r.l.r.l.l.l.l.r.r.r.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.r.r.r.l.l.l.l.r (by decide +kernel) part_llrlrllllrrrllllrl part_llrlrllllrrrllllrr

theorem part_llrlrllllrrrllll : start.l.l.r.l.r.l.l.l.l.r.r.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.r.r.r.l.l.l.l (by decide +kernel) part_llrlrllllrrrlllll part_llrlrllllrrrllllr

theorem part_llrlrllllrrrlllrl : start.l.l.r.l.r.l.l.l.l.r.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1d7e383e9d806fc7803ee6071cbdb1b9c07ce8037d0bbce33981b7669ccc07a3e3c366cd86cd9b00f3d83781cf31e61ad8d9b3006f9986f6339c03dce6c3701e8fb0f0d9b361b366c001f867c3e03e43fec1ec0fb00efb0e0df707b001ff383e701f9801e70ecd3660e71d69b340fcc19b366b1b0d9e607b1c758e0f63b303b347983a761ce81f9c1f03dcce700d73366337246b671b386c0f38e70e71b0e71b1ce360d879c738738dc1ce39c366c1cc1d66a8eb4d583603cc7b2d981e70ecd36607363a71e63ce0dad1ad680fc86766c3d81ec74766383d9b303b347a074ec371ba000
  decide +kernel

theorem part_llrlrllllrrrlllrrll : start.l.l.r.l.r.l.l.l.l.r.r.r.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1fd83c3e1f600ebf083df60f06fb07d801fd83c3e1f800f937b4701f21dbcd8e1e738074fb201ec38f8c7b1b61e079c696c8f3a374366339c641d968eccb6439d611e8ec76583a7586c83ce8d6b07b079b1cdb03ec39b03ce39c371b0dc6e1cc3479c738738d86c0ecd3661e66b41d5a3ad06c3cc7761879c65b23b8dc398e718d07663ad3583a7583600
  decide +kernel

theorem part_llrlrllllrrrlllrrlr : start.l.l.r.l.r.l.l.l.l.r.r.r.l.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x7f0c7d0fb00fa0ffb07d80fd803bec3c1fb07b001ff60fb01fb001e70eccd983e1d69b340fc866cec367981e5c9cb46cc3d9b03ac7586e07e707ba03dcce700d6ccd93399c91b3671b31b03ce39c39c6c39c6e1ce38361e71ce1ce361cc1d5a8eb350d80f31ecb66079c3b33a06ee70ec0f98f383b1b603f219b39b1b0ee60766c2ece1da6c0eb475a1ce800
  decide +kernel

theorem part_llrlrllllrrrlllrrl : start.l.l.r.l.r.l.l.l.l.r.r.r.l.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.r.r.r.l.l.l.r.r.l (by decide +kernel) part_llrlrllllrrrlllrrll part_llrlrllllrrrlllrrlr

theorem part_llrlrllllrrrlllrrr : start.l.l.r.l.r.l.l.l.l.r.r.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6fb1b607e0365eec37981dc6e80397e83c0
  decide +kernel

theorem part_llrlrllllrrrlllrr : start.l.l.r.l.r.l.l.l.l.r.r.r.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.r.r.r.l.l.l.r.r (by decide +kernel) part_llrlrllllrrrlllrrl part_llrlrllllrrrlllrrr

theorem part_llrlrllllrrrlllr : start.l.l.r.l.r.l.l.l.l.r.r.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.r.r.r.l.l.l.r (by decide +kernel) part_llrlrllllrrrlllrl part_llrlrllllrrrlllrr

theorem part_llrlrllllrrrlll : start.l.l.r.l.r.l.l.l.l.r.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.r.r.r.l.l.l (by decide +kernel) part_llrlrllllrrrllll part_llrlrllllrrrlllr

theorem part_llrlrllllrrrllr : start.l.l.r.l.r.l.l.l.l.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x7c8ee16e38e1cec3b836b4d6c35b306e3c03e4dcc0f16f66c3b037670f980799c37c70ddb06ec01f8cf4780fc60ec6e273631e38ea70ec76198f31ec1d64ea8758ecd0c875b30d69b18ec6e2371acc78e3a64ec761b1807cf213bb38771b03ba03671e9e0b9d1b89ce390738e38de8f66079d06d9a37348ea759139b6873a880366bad35b03d83b3879b1a6c1cd8db34d980dd9b1b06ed3681b5d9b06cd8d7007a3e16e38e1ce3738d9b07301d8fc60d8de66c358eb3661b36343e61d1bb0d69839f0735874f83e707600d6d766c1bb03e70ee3807937c70f686ec01f31e8f03f183b1b8c6e31e3c3a64ecd8761b18f27b07593b321d98ecd60d88766c3653c6e28f386b4c78f0e9d13b361d86e1b000
  decide +kernel

theorem part_llrlrllllrrrll : start.l.l.r.l.r.l.l.l.l.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.r.r.r.l.l (by decide +kernel) part_llrlrllllrrrlll part_llrlrllllrrrllr

theorem part_llrlrllllrrrlrlll : start.l.l.r.l.r.l.l.l.l.r.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x7d61db3a07ac3a1f583c0fce307e66c0675ad273362d691ab51b535ad2366a03e17b34d839c6e1c399ad5a86cd8e8db1d83643d5a1d691b8cf4359d483d61dab41eb4d83b34c1da6d6901f135d9b1cc6ce80ee70e6c3c707b0e743c783597334d99b00f9987999acb9a681bccd39839ccd8e6356c80ee27ce39c0d76c6d1b636c01f330f667307999accdb180366c66c9ad2d1b34e6686cb668b4ea535399b16b49ab64b46ad00f6a6c7381db46d1e386b2d6907d0fcc0cecd69365b52359a39a9b35a46cd80f8e16b49d68d9b18d9b336688db26c36e1d8d9b186d36835a80
  decide +kernel

theorem part_llrlrllllrrrlrllrl : start.l.l.r.l.r.l.l.l.l.r.r.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x7a3f3033b64d748d68da6d91ad03d98e6718d6cb61b3639b08e6b26cba43c766399c61b539ad206ab0f6673078d6ccd9a606de9c0ee386e38ec06f58d99cc0e6f38e7006b35356c5a8e719b26b0d6669b3872cd4d681cce63b4359b52366c673631a6ccd0dd1ba1b1ce26b3439a66c6cc6e8d9a7344db521ad35365d26b40d569ab510
  decide +kernel

theorem part_llrlrllllrrrlrllrrl : start.l.l.r.l.r.l.l.l.l.r.r.r.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6ce379c6e0ee39d00ec7cd8dc0371c6cd399873358d9c6cd0d91ba36a35a6cd86873398e70d36998d6c6cd869b4b072d9b0d9b1b361b6386c8db1b1b34d61ccd63671b343690d99c6cd1cce639c3935a66036cd8d9b0dc6c6cd81f0e371b0f61f06e39c0da69ac9b2d41b5b1ccd98399b38738d9b06ccd66a06e38d9a66cd8e0e66c6b473398ec1b30d73873b06ccd661b4d354da6d1a8d907746d878e0f61b878f072d9a6ccd036ce366c371b1b3607c38e71b0f1e1b8e703666b1b346ad40de669cc1e9b1cc6ad90738f0d9a674e0e96cd399b06cc06b359b0b9369634da59ca4d99ac6cd866c9ad359b0b91ac6b4b4da9620
  decide +kernel

theorem part_llrlrllllrrrlrllrrr : start.l.l.r.l.r.l.l.l.l.r.r.r.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1cbb361ce331cb999b0d9b1b361b8d86c878e8d99c6d07a8f83d968738ce0f1c7ad0eb203a6f36363981dd1b61e383d86e1e8f06cd353b1d01ec8f2765a0f3a39c1ce8ec3c783ad4074de71c3b336700f9987ad0ecb56a01b2cd99a6b44d5b235a35a5a63659a9b4d1b3580
  decide +kernel

theorem part_llrlrllllrrrlrllrr : start.l.l.r.l.r.l.l.l.l.r.r.r.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.r.r.r.l.r.l.l.r.r (by decide +kernel) part_llrlrllllrrrlrllrrl part_llrlrllllrrrlrllrrr

theorem part_llrlrllllrrrlrllr : start.l.l.r.l.r.l.l.l.l.r.r.r.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.r.r.r.l.r.l.l.r (by decide +kernel) part_llrlrllllrrrlrllrl part_llrlrllllrrrlrllrr

theorem part_llrlrllllrrrlrll : start.l.l.r.l.r.l.l.l.l.r.r.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.r.r.r.l.r.l.l (by decide +kernel) part_llrlrllllrrrlrlll part_llrlrllllrrrlrllr

theorem part_llrlrllllrrrlrlr : start.l.l.r.l.r.l.l.l.l.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1d7e383e9d806fc700dfb307b71c6d8dc01fe203e16dccdc1b667303cf0de07c786d4db03db3343b9a0766c036ecc799a074edb1b83c786d636d0003c9fd60f6d8dc03fc400
  decide +kernel

theorem part_llrlrllllrrrlrl : start.l.l.r.l.r.l.l.l.l.r.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.r.r.r.l.r.l (by decide +kernel) part_llrlrllllrrrlrll part_llrlrllllrrrlrlr

theorem part_llrlrllllrrrlrr : start.l.l.r.l.r.l.l.l.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1b3bb3366c0e9d99b3603d91ec81b33b3707703b386cd86d99b31ad36680d9e71b0ecdc07666cd8738e70da73003b1f8c1b1e9ecd81e3d07d0f80dd9b0ecd8359b3630f61f07366c6a0ecd87b0d61ec39d00377663b36074f587b01ec3e80779d66d03d3b3603eb07d800
  decide +kernel

theorem part_llrlrllllrrrlr : start.l.l.r.l.r.l.l.l.l.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.r.r.r.l.r (by decide +kernel) part_llrlrllllrrrlrl part_llrlrllllrrrlrr

theorem part_llrlrllllrrrl : start.l.l.r.l.r.l.l.l.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.r.r.r.l (by decide +kernel) part_llrlrllllrrrll part_llrlrllllrrrlr

theorem part_llrlrllllrrrrll : start.l.l.r.l.r.l.l.l.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1f12e9e8787c63ba07a43c9e706d99ad1b38d9a06ed681bce84d9b1b346d36399ca6d039c739361e8ec38db86da387341ab4e59a6ac0d71cceb079396ce0da07e1c3979d3a0e0f2e179e0eb81b3636ca6d0d9b1b2e714da80f279875ac6cd980fa7981dd06bd6c6c1e7a01d8dd1363a6d86c6b62c72d943b1d3a387391b34d9b0d9c6639c71b6281cf43d1d35ad03d1d83a7986b5399ad06b98d99cb4356b341b70db46c0f63730763b0e66b474e365c81cf0f47535ad01e38d9c6b46ce36836c6d86cd361ab668c3a7986b5399ad06b58d99b2d0d5ab500db45a5cb26cb2d51ad8d6c2da4cdc5c9366b45c96d2c81fa13666d346cd8dca6c0e71cd361e3b0e36e1b6a361b06acd4d65a6ab400
  decide +kernel

theorem part_llrlrllllrrrrlr : start.l.l.r.l.r.l.l.l.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x7b386e71d8703e43e26d3b1da733981e39c1ec3b36371b03b1d9ad801f279e1e00
  decide +kernel

theorem part_llrlrllllrrrrl : start.l.l.r.l.r.l.l.l.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.r.r.r.r.l (by decide +kernel) part_llrlrllllrrrrll part_llrlrllllrrrrlr

theorem part_llrlrllllrrrrrlllll : start.l.l.r.l.r.l.l.l.l.r.r.r.r.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1bad8d9b078e399b46cc1e9d0e9d86cd636681b666cc39b1ce1b30d9b363661ccd9c39c7360d9907670db33660ed8db0738d9a6cc0ecd86bad06d99b30e6c6e1b203e71e37073701bce366c39c6e3601dc4d73398ec39d1e80f38e6c39b81f6383ec0da6d1b2d91cce68d9a01bbc3e0f1cec1e37600ee31f1e1cf035d8e38e747a006cd8d9b4366c6cd835a4d9a6cc6cd1c752399b38738da6d06d26b3635a6b42c3669ad1b1b3626c6b4d68d9b1ad0e356cd134366c7386c9ad8d99cc91b38d9b439c6cd83993669ad1b361c7521b3635a366c366c68d96ad926d00
  decide +kernel

theorem part_llrlrllllrrrrrllllr : start.l.l.r.l.r.l.l.l.l.r.r.r.r.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1ecd8799b0ecccd981d9b0f586eb407b360fb00f7847ce3067ab43ac8dc6c7386ba1ad8d96c90ed691d335ab520f587c1bab43cb4879a9ab66900
  decide +kernel

theorem part_llrlrllllrrrrrllll : start.l.l.r.l.r.l.l.l.l.r.r.r.r.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.r.r.r.r.r.l.l.l.l (by decide +kernel) part_llrlrllllrrrrrlllll part_llrlrllllrrrrrllllr

theorem part_llrlrllllrrrrrlllr : start.l.l.r.l.r.l.l.l.l.r.r.r.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x79c7383ce371b1b8dc03ce1ecd80f66cd87360ecda36c8d9b1b40eb98d730799ad1b335a03b3633661ce63c35ac1e38d9b1ad1b36343c71ccda1e3c399cc1ab483b8c766c66cc1d9ce1bb03b335a366981e663d960ecd8cd878d8e70d600e5ce8eb635cc0f9d01e9c3399d9ce1b39c078f636c01bd3a1d69ad078f079c3ce0d9ad1b35a0e71b361ce369b41b48e9d86b4d686cd98e66d360e41ec6d83ad35a83b8760f1c6cd3661ce399b439c6cd83664763cc35a6b4399b4da1ce369b41b200
  decide +kernel

theorem part_llrlrllllrrrrrlll : start.l.l.r.l.r.l.l.l.l.r.r.r.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.r.r.r.r.r.l.l.l (by decide +kernel) part_llrlrllllrrrrrllll part_llrlrllllrrrrrlllr

theorem part_llrlrllllrrrrrllrll : start.l.l.r.l.r.l.l.l.l.r.r.r.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1ad3ba1e8dad0738f06e8d69b360d6c6ce61c36c6da3076c6d83b1e61b36366c0ee1e8d6b40e66cd8d9b07339c39c6cd83646e35a6cd835b1b3986d00eec6b607c1dcc72e703ce1be1c1b3366366c6d36039e874f235a6cd806ecd9b0d9b8d80eec6b603ce39b0e781f4e0f8369b1ab6473368e6a07731cb9c0dce1be1c1b3366369b1b2d401ad8d9cc3356b344dd172366a6ccd91729ad62d0e66ce1b38d9b06c9b34d9366c6b226b636730e356b3511acd8d68ccd6cc5366a6ccd917280
  decide +kernel

theorem part_llrlrllllrrrrrllrlr : start.l.l.r.l.r.l.l.l.l.r.r.r.r.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1bb398e760733671ad1b3636075b1b360e9e61b36399ac0799b1b30e71b86cd8366cd8e66c1ccd9c39c7360d66b01dc63b36363660ece639d078e3671b46cd8d80f331bad079c6c7630e6c7386b00f78dc1bd806ecd9b0d9b8d807936ce6c39b0d9c0f639b0e707d0f83731b1b3368733730e6cc01ef60ce6e86f00f89b9c787338e71c01b36366c39b1b360d6c366c6a6cda346399b386ce366c1b46b4d6366c6b22366c66cd8c69b2c6cd8d366c68cda9439b1ce1ac6b357246cd8d9b0e6c6cd8364d99b26cd19a1d6937523967526b4b00
  decide +kernel

theorem part_llrlrllllrrrrrllrl : start.l.l.r.l.r.l.l.l.l.r.r.r.r.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.r.r.r.r.r.l.l.r.l (by decide +kernel) part_llrlrllllrrrrrllrll part_llrlrllllrrrrrllrlr

theorem part_llrlrllllrrrrrllrr : start.l.l.r.l.r.l.l.l.l.r.r.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x7a742e9e1d9b3873366c078ed35b00f6387d0733ce366c39b03a71d9ce1b39c00f6c6cd983acd66b03ba1da83b1e1acd63669ad0738d9b0e71b360da1d3cc359b3435cc73366c183b3670d9b381d9a6ad1b4da356a076c6b983b34d9ac073366c6b46cd8da0e71ce361d8d9ce06acd583ce1e706ccd68d9c6b41ce366c39c6cd836a00fc3ce07e9d81f01f1c6c6da39ad84e721e743b50d8e9e61ad366b06cd98e66cd8386da3a6b6100
  decide +kernel

theorem part_llrlrllllrrrrrllr : start.l.l.r.l.r.l.l.l.l.r.r.r.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.r.r.r.r.r.l.l.r (by decide +kernel) part_llrlrllllrrrrrllrl part_llrlrllllrrrrrllrr

theorem part_llrlrllllrrrrrll : start.l.l.r.l.r.l.l.l.l.r.r.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.r.r.r.r.r.l.l (by decide +kernel) part_llrlrllllrrrrrlll part_llrlrllllrrrrrllr

theorem part_llrlrllllrrrrrlr : start.l.l.r.l.r.l.l.l.l.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6
  decide +kernel

theorem part_llrlrllllrrrrrl : start.l.l.r.l.r.l.l.l.l.r.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.r.r.r.r.r.l (by decide +kernel) part_llrlrllllrrrrrll part_llrlrllllrrrrrlr

theorem part_llrlrllllrrrrrr : start.l.l.r.l.r.l.l.l.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6cdd8f60eb1bb3603b1ec03e7387740f3a3ce0e738039ec7b0763d9b01d8f600
  decide +kernel

theorem part_llrlrllllrrrrr : start.l.l.r.l.r.l.l.l.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.r.r.r.r.r (by decide +kernel) part_llrlrllllrrrrrl part_llrlrllllrrrrrr

theorem part_llrlrllllrrrr : start.l.l.r.l.r.l.l.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.r.r.r.r (by decide +kernel) part_llrlrllllrrrrl part_llrlrllllrrrrr

theorem part_llrlrllllrrr : start.l.l.r.l.r.l.l.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.r.r.r (by decide +kernel) part_llrlrllllrrrl part_llrlrllllrrrr

theorem part_llrlrllllrr : start.l.l.r.l.r.l.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.r.r (by decide +kernel) part_llrlrllllrrl part_llrlrllllrrr

theorem part_llrlrllllr : start.l.l.r.l.r.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.r (by decide +kernel) part_llrlrllllrl part_llrlrllllrr

theorem part_llrlrllll : start.l.l.r.l.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l (by decide +kernel) part_llrlrlllll part_llrlrllllr

theorem part_llrlrlllrll : start.l.l.r.l.r.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1acd3668b4d4d9a2d5a935699acd4d685a6b5a62c72b51ccd3662da4d9a9ad1b3631748d66a17548d96d9493655ab666cc4d5ab523968e9727309aab695ac91ab28
  decide +kernel

theorem part_llrlrlllrlrl : start.l.l.r.l.r.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x7a7474e84f4e3a6235e8e39d09ad50
  decide +kernel

theorem part_llrlrlllrlrrll : start.l.l.r.l.r.l.l.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x759e4bc91d683b330ece53a8760f95a8eb4a3d0d68ecd8b673135a5ad21d697491d9b16b48ece2d6921ad0d65ad20f47a1ead4767161ec1b361ac8399d1e875b1333a99d40e566b1b0f558ccd4ea1c7acad519eaa257559aad50cd35431ad0d799a91ae1f2b2669d18d0d95ca5ca8
  decide +kernel

theorem part_llrlrlllrlrrlr : start.l.l.r.l.r.l.l.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1fcb07b9c7207e80f9d1e0f363607ce31e3d43e0d9b0e7c573a37087933ad2d6907ca39d5ad881b3601f43f1f287c1b3601cea3ab590f60eb31d59b2d44759cb91ac6b4d6887a3ab23acd68d9a403fc417a6ce361d6359b3621e3ac07e74631ceb35a187d303b34d4e6683e3d60f83a6cd83b5b0d6a3a6d6819d5ad26b651a9ab668d660e0f1c78676c38f1c3875a2d990f279d1e1b635a3a6d031e38f0ceb4675a301d69a9a9b3635a35900ebe3a9b087f08fe28e75690fa83669cd00f1e19d5a873338c7ac38f89d65a8750ecda0eda876d40f50e674c676a4e861d99cc3393aad653366a9a19a1f1b51e0ed2b50eb4d4e863b34e62740
  decide +kernel

theorem part_llrlrlllrlrrl : start.l.l.r.l.r.l.l.l.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.r.l.r.r.l (by decide +kernel) part_llrlrlllrlrrll part_llrlrlllrlrrlr

theorem part_llrlrlllrlrrrl : start.l.l.r.l.r.l.l.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1bd1e85d69a366c39b239c6c0dce2d5a8363b16ad46a766c3cc36a8d91ad2cd3656ca6a9b2cd168762d969ad0d6366999a0
  decide +kernel

theorem part_llrlrlllrlrrrrll : start.l.l.r.l.r.l.l.l.r.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x7d0bb33661ad99b30759ac39c6b3660739998d66cd8c1d9b0ecd839b03ec4e85d8e670da356cd89ad0ec66cd03c785dac8ead5a43b53439d4760738ea70ce999ccc0
  decide +kernel

theorem part_llrlrlllrlrrrrlr : start.l.l.r.l.r.l.l.l.r.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6bb3398d99b30756a6d41ce2d8d99b31b076663ab0e703cc5d3356a58e66c0f3e3c1ecd876c01fb1e01b35a66cd30dc70e786ad661cf08d9b1b361b361a6cd8cd9b189ccd8da6d0d9cc6cda0d35a66cd310d6cd8cd986cd56b078e366a69b358d0ec761b41ccccd99b18d9cc66cc69b36336207d8e8747b34766c0ee03ecd8760f4e80d9cb1b54ad4733716356c5a6b62c03c785b34e639c730738e62d5a6b41d38eec39b0f1c1d8f0d966c0f9474c6f38b90eb183a71f28e83669aab51ccd61d53a8ecb49d0e674c0e719ce31ccd98d4e7186cd36686ce3639c6c3a9c1aad6980
  decide +kernel

theorem part_llrlrlllrlrrrrl : start.l.l.r.l.r.l.l.l.r.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.r.l.r.r.r.r.l (by decide +kernel) part_llrlrlllrlrrrrll part_llrlrlllrlrrrrlr

theorem part_llrlrlllrlrrrrr : start.l.l.r.l.r.l.l.l.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x7c8e9f42f38e1cb61d9b1b0d9b07938e9c038
  decide +kernel

theorem part_llrlrlllrlrrrr : start.l.l.r.l.r.l.l.l.r.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.r.l.r.r.r.r (by decide +kernel) part_llrlrlllrlrrrrl part_llrlrlllrlrrrrr

theorem part_llrlrlllrlrrr : start.l.l.r.l.r.l.l.l.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.r.l.r.r.r (by decide +kernel) part_llrlrlllrlrrrl part_llrlrlllrlrrrr

theorem part_llrlrlllrlrr : start.l.l.r.l.r.l.l.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.r.l.r.r (by decide +kernel) part_llrlrlllrlrrl part_llrlrlllrlrrr

theorem part_llrlrlllrlr : start.l.l.r.l.r.l.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.r.l.r (by decide +kernel) part_llrlrlllrlrl part_llrlrlllrlrr

theorem part_llrlrlllrl : start.l.l.r.l.r.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.r.l (by decide +kernel) part_llrlrlllrll part_llrlrlllrlr

theorem part_llrlrlllrrll : start.l.l.r.l.r.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1ccad4e71ce7161cd61ce39c1b34d83655ace71e1b386359ce38d9c23b3467588e674c738239c73866754e8d8c8
  decide +kernel

theorem part_llrlrlllrrlrl : start.l.l.r.l.r.l.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x7358e63992e56739c39c39c7834763a3c70cec74751da3a186cec7478e18eb175a21cd6367666c30e9d504e969a9b25e8b5935a35a63ac5d5a26b47308
  decide +kernel
