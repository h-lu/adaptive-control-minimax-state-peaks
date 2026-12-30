module

public import PeakReview.Proofs.MixZ21.Part0015

/-! Mixed root zero, proposed leaf ranks 19603075 through 19625003. Every instruction is checked by kernel reduction. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M0

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrllrllrrllllrrll : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x764f233756a1c7948bcd87c1d38cda746b06d9b0eb439726b472d93b235c1d8b4d68d97872c6c0793ce0da8dacd61b66c1b4e35a35a6d1d334074cb671c8b35a6b46b363c1acd68d9a6d0732dc71a1ad5c83a95b4e3935a6d1e383a8c1cb69b47326cd8e710ec71ace968f1d86aec1b0d9ac7633c760c0e6733369c6a1d68ec35a6b472ce361acd68de1b1c039c731b39c16ba5386ce639c6b83667339c0e635b1ad1d31b3635b0d69d06e4dce01cae71a2b99b1ace1b398dc6c1ce1d2ba7468d6806e56e38d1748f4a3535ca57363c398d966e1b586e383a367446d5e3345c875a92c0e5b2d6ce1b6706ae660ef223ab998b1c39c7475b0ec369c6a6b4e8e5a072f31d86b941ae71a6ce3986c748ed4a0dca0
  decide +kernel

theorem part_llrlrllrllrrllllrrlrl : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1ccd34d6c99d6c926b0e8e969b2d7262db31d86d9b0eb06ad983a5d336c7421bcba627a41ae62d366c6d1ce3635cc1ad1b4d68db38366c6e66c0d9a6b3606ad698b59b31b61acd68dcc1ae980e9d2ec71d663a1d0f2e9881ab660
  decide +kernel

theorem part_llrlrllrllrrllllrrlrr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6b4b5ac4d6d23a5ad3399b43a1d6c90e99e930d9b1c6ccd8e1b4b99cc61ad8b5b1b1cb698396b3399b43a074b5a4e8eb989e40d666cd30d99b361b8dc39d0e71b8e06d3574cd06b9396b0dc9d2d90d9a6acd4d81b336639c69b8e3a60f50e5cc6b3472d4d99cc1b336681b4d5d33433959b1b2cd6361d0e7516ccd59b086b635a39b370760d6cc6d3a3a6371b874e80d6b91b91ad636396e26b50366c6b6361b8dc371d0e6c6e3701ad3a65d3a341cb5365cc35a9cb660d66a6c6b358d580e5b1b8e8d8d731d307a878b58e5636c5ab58365b306b4e9974e343359c9b1b3398d586b6406cd35d316b6626ba46c0
  decide +kernel

theorem part_llrlrllrllrrllllrrlr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.l.r.r.l.r (by decide +kernel) part_llrlrllrllrrllllrrlrl part_llrlrllrllrrllllrrlrr

theorem part_llrlrllrllrrllllrrl : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.l.r.r.l (by decide +kernel) part_llrlrllrllrrllllrrll part_llrlrllrllrrllllrrlr

theorem part_llrlrllrllrrllllrrrlll : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1e9d83d68ec0f1db1d80e66ae661d8ec371b1b361ce370d99ac06bb1d1cb399a03c71e38738f61d81e71c9ce3a7039738e70d69b436731ad35a03b51ccdc71cc6cd8da70035a96ce398dc6c6e3831d5cb4475a96387334d9c730ce71b1cb38dc1dc3ce0dd8366c6b381ab6636a0e973393671e30c3a57334dc71cc2dc47a940
  decide +kernel

theorem part_llrlrllrllrrllllrrrllr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.l.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6d3639b0ec70d9acc6ce3a6371b1ce03c786b4d8d69ad40d9b1acd86d1b3670db8359e3341cd68e6d0d59b1ad360399b31b8e398e71ce06d6a1ad35a8da6b43666cc1ad2e66738d135a6c72d3561ad980e6d1b8731b38da6b0dc6e1b8e1ce371b8072d726b46d35c81b4d8da6b4366cc3b1c6ce398d69b1e380ed1e1cb4d5a3969ae601b358da6c366e38739c0d69d334da7468369ae473721acd8d9ac6c0d99b31c6ce398e71ce0d5ac1cb4d730d69cb43669ab3600f516b5989ae91b1b4d674cd0e8d6672b3584f516ccd9a235d260
  decide +kernel

theorem part_llrlrllrllrrllllrrrll : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.l.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.l.r.r.r.l.l (by decide +kernel) part_llrlrllrllrrllllrrrlll part_llrlrllrllrrllllrrrllr

theorem part_llrlrllrllrrllllrrrlr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6b4b713669b38d86d1b63b0d5ccc0d9ad62e66d10d5b4b573311b60d66d1c6cd6a1b6398d9ae0d66cc39c738d3671cc06d2d9399a738d86d1d8e356b01b4b69359b319b8d36730ea0d6d2d5ac40e669b748e3983e1c7526e63b0fa8707d250
  decide +kernel

theorem part_llrlrllrllrrllllrrrl : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.l.r.r.r.l (by decide +kernel) part_llrlrllrllrrllllrrrll part_llrlrllrllrrllllrrrlr

theorem part_llrlrllrllrrllllrrrrlll : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.l.r.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x738d9c366ec383579330d69d70f383c7701b3ce1e4770f301b4b9b136c8dc70d9b1738f074b711b8e03969b391733637870d69bb8360d6793340e59ce8d16acd8e59b0f26730d7271b3386cb64ec8d9c0d6a741d2dc71a72d63a8d6860db37079c1b7138e4db31d91e58e06ec6798c3ae983b1c78733b06bc2e71c1ad4b35a58dd2c1ccda6c3d3439c66bb039a6d859ce2ec1ae4b35b1601ce70db3835ca36763a37606e99d8c1cb713c8e63717331cb646e963806e38eb1c3751b86d8ec0e93b89c793a1ccb398d966ac1d938ec9c35ad19d689b2cf4607c4ccf1749f11d2395b38e40e5738e45ab8d636cb1c39d1b86cb3636ac0ea700
  decide +kernel

theorem part_llrlrllrllrrllllrrrrllr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.l.r.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6cd5b3a1cb990dd693c8367a3ad836b5a07365ce275b103974c35ce2c6cae94762d9b463659ad8b06b660d6cc74cd35a7474c19acd4d8d99ac6ad43a0e99bd26385b3366c27a2d5b310d9ca75c3b360f4766c06cd5b35a1b2e71c06b563cc798770ecd80d9da3b360dad6c01bc98e8dd2d6c4f48760762ecd84f46738e30d76709d8b66b6183666d2ba53606ccd9b0d6f06b474e873636e0d6c740e6b50dd19b31ace586cb7618de19b306ccd9a06dac9e90e8d9ab670dac86ec9835c8d966d29b1ab366c58e56a1d0da6af26685ab363966a6c20
  decide +kernel

theorem part_llrlrllrllrrllllrrrrll : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.l.r.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.l.r.r.r.r.l.l (by decide +kernel) part_llrlrllrllrrllllrrrrlll part_llrlrllrllrrllllrrrrllr

theorem part_llrlrllrllrrllllrrrrlr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x738e5c9b3586e2e5cc1b66e0ee03ce5a8eb90366b46da1b358d8e5ac6b35079c6b93686cda6d01d72738d86d356a0369b46da1cc6b8cd9c6b0d99b381b38dcc399cdc0f1b873703a99d68e1b4cda6078cd69ae46ce361b368dd86c60ec71acec5c3b19ab1ad0d5ac762ec63603b1c6d38d68da6d1cce0768ec35a6b46cb39635b06b8e5a3c66ac6b400d6b93a3c61f2707335cc6cd61e2d6c0ecd9b0f380f35a8dad01ccb9b19ad3872da60d7361b478e1b98ea3738768369d1b8da03b363746ec18dc6e21d6a762ec4d872e581cb66d1ce31b370dd1c60f16b358ec678c6d0e5cc7633b18d800
  decide +kernel

theorem part_llrlrllrllrrllllrrrrl : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.l.r.r.r.r.l (by decide +kernel) part_llrlrllrllrrllllrrrrll part_llrlrllrllrrllllrrrrlr

theorem part_llrlrllrllrrllllrrrrr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6ccd9ac35ccce71a0da71a6ccd6c371b8738736371c0359cd1b1ce35a86b4d8d6b0d6cc36c71ce34da71cc0359b1b46ccda386ccd8d9ce1b6c0da6b399a06d2d6a4d66cc6738d39c730d6a03b4d879cc781b59c6e760f01ce35ac3cccd9a0da71b34d9b06b66d1b4e1b36366d007335b0e5ae60d9726ad8d9c6c6e39c0366c71b38e1b34d6c368d9ce1b706cce6680397274d5d330c6f446d386d2d5b3135b31b4e8d371b474c1e835d26d359d33430d5d6a26d03a7c706f4e06d738ce71a836b5a81b5c8eb8766c9b9b01bb33673006e66738e618f5239356cc5b8e3a70e6e1b4e83a9c1e59cce4475733172380
  decide +kernel

theorem part_llrlrllrllrrllllrrrr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.l.r.r.r.r (by decide +kernel) part_llrlrllrllrrllllrrrrl part_llrlrllrllrrllllrrrrr

theorem part_llrlrllrllrrllllrrr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.l.r.r.r (by decide +kernel) part_llrlrllrllrrllllrrrl part_llrlrllrllrrllllrrrr

theorem part_llrlrllrllrrllllrr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.l.r.r (by decide +kernel) part_llrlrllrllrrllllrrl part_llrlrllrllrrllllrrr

theorem part_llrlrllrllrrllllr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.l.r (by decide +kernel) part_llrlrllrllrrllllrl part_llrlrllrllrrllllrr

theorem part_llrlrllrllrrllll : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.l (by decide +kernel) part_llrlrllrllrrlllll part_llrlrllrllrrllllr

theorem part_llrlrllrllrrlllr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x74af252b5c66cda3c1ab66721cad7198f287633cc760d96cd8f03716b6346adc66074e33572c74721cae7223d4ad6cb4747523a8c3e4ab5ad89e469a894da74749b36741d4ad69d1a1a9b39c3a6798ec0e674e1cb5b1835cc6ce674e03656b33591ae51b94e1b8cdb1ae0d95acb590d5ab46b940ee61e1e4adb8747207a52b5ae387961ad94e8733b1d835ae30d6b8c7941d2b5a9c721bc887a52d6b61b5c4731d4cc734e9ae0db0d6b64721aaf266683d2aec9c66a23ba490e957572b44e2d0
  decide +kernel

theorem part_llrlrllrllrrlll : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.l (by decide +kernel) part_llrlrllrllrrllll part_llrlrllrllrrlllr

theorem part_llrlrllrllrrllrllll : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1d3335a6d1b0b59d2d1b1b5934d61356b4c5b335a5ad274ba46c23a55ce8e4c5ad2d9b1d0d6974e8ce7188d9d43ad27a4748e75a1ad2d9b1ad06ec361ad53ad88e740e872eb5a62679266b4b69d1b1ce3613ab972623a9e43d2510
  decide +kernel

theorem part_llrlrllrllrrllrlllrllll : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.r.l.l.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6bd254
  decide +kernel

theorem part_llrlrllrllrrllrlllrlllrl : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.r.l.l.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x73b0e67383ce0e999b4e8e46ae9c83b331d99873ad0e7541e706cba639c5ce99cc235c9d0d9b86cb6986b4d720d9b1b386ce6366c0375c1ad706b663b21d3b360dc6d981e949d9c66cc3b3634d9a0e672da61cb66c6c6cd8d603671ce1b38d99ac7306d8ce63366c69ac75380ecce3666cc1d99c6cd36681d68eca399b38733666cc7300d7a899a6ce2d69b4d366135d3ca23a61cae6720369d1b3873a3c19b4db8369cd0e71b8366ce61d83a56b4e8d1b941d2b69d1a3722d6b1ab5a691ae4c6cdc356ac35a6b906ce398d9c6ce07520
  decide +kernel

theorem part_llrlrllrllrrllrlllrlllrr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.r.l.l.l.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x6ec35b30dac758399cec1b3635ac0ea4eb4d875a687638d726c3a71ab6639c06b8f0e5ab4760e673166cd635b0e8f01ceb4d839d9a683a747531ae3c3a5ab587601f5133365ba5c89af511d30e56ce39036c9c726b58db23ac705b398db8336b475a1d360e5cc5b398dae0c35a966ccd35b1b0b1b5a960e66b94d874cd5acd1ce06e3b0cdad1da1d4d81d3362cd99ac6b61d47835c966b34d6c6c2c0ea70395b638d1726b3658e56ad2c37470d9b86b35961b3636b40e8e9c474af4b46672b56c58f4b0e45b20
  decide +kernel

theorem part_llrlrllrllrrllrlllrlllr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.r.l.l.l.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.r.l.l.l.r.l.l.l.r (by decide +kernel) part_llrlrllrllrrllrlllrlllrl part_llrlrllrllrrllrlllrlllrr

theorem part_llrlrllrllrrllrlllrlll : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.r.l.l.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.r.l.l.l.r.l.l.l (by decide +kernel) part_llrlrllrllrrllrlllrllll part_llrlrllrllrrllrlllrlllr

theorem part_llrlrllrllrrllrlllrllr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.r.l.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1b999ad8e44f5239365b36c3c3a91cb999b39847664e82
  decide +kernel

theorem part_llrlrllrllrrllrlllrll : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.r.l.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.r.l.l.l.r.l.l (by decide +kernel) part_llrlrllrllrrllrlllrlll part_llrlrllrllrrllrlllrllr

theorem part_llrlrllrllrrllrlllrlr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.r.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1acd6b4c365b36c3c3a435ab1d5a50e74758f2d3606e8d6cc0fa4a8d6d3a3670e74781ada6d86d368738dc1b8d9cc3b80738db1b60ec3a65b4e8e46ae9839c6e70dd30761cba6365e5c88d69d0d9b86cba61ad35c8366c7386ce6367006ce2d723c366c5b3c34dc6d81db19ce80d9b61cc6cd85a9b366e0e6c6cd8366cd8356e38c39794075a3b636c3670e74780eb476c6dc1b4e68738dc1ba36730ee00f2cd8766c678c1ad357270d69ad35a398d6c6b6835b1c9b3b001d2d6b9313d23c934d5ac5acd6c35a366c6e09d2d9733a6311ae5c4f21d69320
  decide +kernel

theorem part_llrlrllrllrrllrlllrl : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.r.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.r.l.l.l.r.l (by decide +kernel) part_llrlrllrllrrllrlllrll part_llrlrllrllrrllrlllrlr

theorem part_llrlrllrllrrllrlllrrl : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6ad35a5ae638e71b8275b4c4367a48d9674b691b362dc71b1ad9835b16b98e39b1ce8306b396b627a40e8d9b5c35b3486e9e41ad9ad7036b681ad91accd9b168d5ca396e866d930e86eb62790e8d9acb66c4eb621bd260e8eb45d27a29b1d633593ad85ab6623969a8741d33cc70b666b344d725ab6621b760db0d8e99a734da360ec5cc746ccd6a6c0d9ab65ad0d696cd8c1adb276906cb9a9d68d96b40d9b8d6b206ba61b8e3b38786b3588d6762d6439c6eb0d6b41cce99a8356cc0f1c78e1d1ad35a2793373a1d0b56a6c6b358d841ad90
  decide +kernel

theorem part_llrlrllrllrrllrlllrrr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6e3666b60d972d26b39c70f40d6cd26b6c43676706b5c36b5a06cec369d3035e4cc3acd61d1ce36635b0d99acd0d696b581ae335c6c6cc5ac86b599b336683b30ec6b2d68706cce574a60
  decide +kernel

theorem part_llrlrllrllrrllrlllrr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.r.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.r.l.l.l.r.r (by decide +kernel) part_llrlrllrllrrllrlllrrl part_llrlrllrllrrllrlllrrr

theorem part_llrlrllrllrrllrlllr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.r.l.l.l.r (by decide +kernel) part_llrlrllrllrrllrlllrl part_llrlrllrllrrllrlllrr

theorem part_llrlrllrllrrllrlll : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.r.l.l.l (by decide +kernel) part_llrlrllrllrrllrllll part_llrlrllrllrrllrlllr

theorem part_llrlrllrllrrllrllrl : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6b64b65acc4e96b523d6d24cd33a5ba337189d6b491d9387a4a276a90
  decide +kernel

theorem part_llrlrllrllrrllrllrrll : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x7d494b5d2974b666b313d48e63573316b4cd698c72d66b311b5a963831d5e933447a94e1b5a4e3935ccc6d64758e0b9c69cd19b4cd63b072e98b5a66b4c61b52cd99ad361636b52c1d8e36a6c3a746b539c0d9d1b5b067366c3ad0e9b0399cc59b3635a3a3c1b92cd669ad361607530d72972d66b313d2398d5b345ace6369b3831cb56cd11b5a963823a573336b4b1c722d91ea504
  decide +kernel

theorem part_llrlrllrllrrllrllrrlrll : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.r.l.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6bd254
  decide +kernel

theorem part_llrlrllrllrrllrllrrlrlrl : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.r.l.l.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1ce371b60ec3a56d3a346ba439c6e70dcc1d86ba4d75a23a6366c6ba46b4d68366c731b398d9c03786b9986d8eb07339d8366c6d60752759b0ecd0d9c6d361ce3a9ce035c7872e3b81cce4b366c6b45e039d69b073acd0738e98d71e1cb5a3b00f26672eb44fa23a472b671a03671c9b385a9b366e0dc738366e0d5cc8e5e5072b6c71a2e4d69ac6e5a86e8e1b370d69ab0d9b1ba05d3c20
  decide +kernel

theorem part_llrlrllrllrrllrllrrlrlrr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.r.l.l.r.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1ad6356ce30db1d60e71ad61b636c0e935b361ada1b338e9c359c79c06acd5d8399c966b4d62f01ce35acd86b5a0e71cc6b8e3971dc01d32d7627468e5738d036b989e4726ad9c636b988eb1c16ce34d98cd699ac760e66d316cd335a630da966ad98b1ba960e671d4d86ce3a7381ad8d366335a66b1d81cce4b366c6b17837259b3359a2c0ea4395ce31726cd8dd43c6366c6cd86e3c0ba78474ae666ea38e45b20
  decide +kernel

theorem part_llrlrllrllrrllrllrrlrlr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.r.l.l.r.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.r.l.l.r.r.l.r.l.r (by decide +kernel) part_llrlrllrllrrllrllrrlrlrl part_llrlrllrllrrllrllrrlrlrr

theorem part_llrlrllrllrrllrllrrlrl : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.r.l.l.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.r.l.l.r.r.l.r.l (by decide +kernel) part_llrlrllrllrrllrllrrlrll part_llrlrllrllrrllrllrrlrlr

theorem part_llrlrllrllrrllrllrrlrr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.r.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6e666ce3913d48d365b36c3c31b999ad8e4475a5382
  decide +kernel

theorem part_llrlrllrllrrllrllrrlr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.r.l.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.r.l.l.r.r.l.r (by decide +kernel) part_llrlrllrllrrllrllrrlrl part_llrlrllrllrrllrllrrlrr

theorem part_llrlrllrllrrllrllrrl : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.r.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.r.l.l.r.r.l (by decide +kernel) part_llrlrllrllrrllrllrrll part_llrlrllrllrrllrllrrlr

theorem part_llrlrllrllrrllrllrrr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1e8ba678e137a23c98db178cd8e86ba4d69cccdb1a11ad6c4da0b59ad1b1b358d619acd626cd39ac9d1b0b666b3446b52e4e946cd8d68d6cc3970e6a7391b31cce68d9b41d46b54d8d9a23666c5b26ad98b5a41d0d9a69b3ada6270d85cba62d5b313a5ad48d8dda4c71b5ad275a43d305d2b3635a59ad8a6c2733d262d99ab53611d2e93a08
  decide +kernel

theorem part_llrlrllrllrrllrllrr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.r.l.l.r.r (by decide +kernel) part_llrlrllrllrrllrllrrl part_llrlrllrllrrllrllrrr

theorem part_llrlrllrllrrllrllr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.r.l.l.r (by decide +kernel) part_llrlrllrllrrllrllrl part_llrlrllrllrrllrllrr

theorem part_llrlrllrllrrllrll : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.r.l.l (by decide +kernel) part_llrlrllrllrrllrlll part_llrlrllrllrrllrllr

theorem part_llrlrllrllrrllrlrllll : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x74f3839d46b6b20f3a835ccce8c795ce161e4a6cec70d5ccce8c3a9d691c83ce1e70753a8db8db4371c3c46e71b3639b0738d9c1db0c07a9d41b36339c69b3983d2e720d9b19cd8d9c39a6e0d9c6e39c0799b86d3a1b366b40369cd86d8e1b4d9b606ae646ba86b4e9d1b0d9b1b360d69b70db03a7646f48731b4dc3a764371c0ec66ce39366c74e00d99b1d1b3636c36e0da66e381ab9c62d9c6e386b91b370d9b381ae41abb8672b9c60e5b93ce083b38f07c781d9b1d0f63b01b3633671a6e3983d2e720d9b19b36369b839c6e0d9b86cd9c0766c6b4e86cd9ad006cb5b0d96e38d83666c746cd8d9b0dcd835c99bb0da03c7666cc1abb19cae71800
  decide +kernel

theorem part_llrlrllrllrrllrlrlllr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.r.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x79c2d9b3b1c1b58e1b371c0f385b3b38f07c781dc6c743d8ec0365acd686cb671e33607663cce3666cc036753b23a7900
  decide +kernel

theorem part_llrlrllrllrrllrlrlll : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.r.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.r.l.r.l.l.l (by decide +kernel) part_llrlrllrllrrllrlrllll part_llrlrllrllrrllrlrlllr

theorem part_llrlrllrllrrllrlrllr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1b2d9b1b707361ba360ec6763b381b369b3366b406f3b01b4cd66cd335a43750d66d4ec6cce06d6b900f4d63c1d9c33b26ce39c6c1d67035d9c2359c6b478e3c70e86d66b11ad2e93748758d9c72d835ad0d66b626b300
  decide +kernel

theorem part_llrlrllrllrrllrlrll : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.r.l.r.l.l (by decide +kernel) part_llrlrllrllrrllrlrlll part_llrlrllrllrrllrlrllr

theorem part_llrlrllrllrrllrlrlrll : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1d8bcb98c7b1e701d74ba741c1ad2d99d8d5c1ace6a1cf0e8d9cd03cea3a7666836758e86b35d1e039d46cd9d63a00e974e8e35ad876e1d81e643b19b363a31da70eb383b34e6875a69cc036763cc386b66b433ccd9c1e71b380072f1ae1b0eb30dce86dd06c6da7643a36cda86e701d2e9335ca6c6d4cd603b4db0da6c367381dd4c6ea61ad8d6cd0ec741b3a746c06e70f0d9b1b658753391ae6366c369d46ce037387986b56c3b0ecb618dc71d1e1ccd6a3a0d9b16cd8d686b62d9b11bb0d83a99d4c6e5cc3b0eccd6186b58d6cd836716cd8d6c0e99ba001cbcb98e879c6c760771d2f279070396b6336c786f01d69d076671ae636c6c366ce03b338ea67531ad9c35b335b03ae1c1b3a791b000
  decide +kernel

theorem part_llrlrllrllrrllrlrlrlr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.r.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6b790e8dd1d661ae396b983671b38d8d6c6c06cd6b4356c9ccd8d6a0739d60ecd8d6839d1ce8e5b33600d7568ece2ec43c5ab98d8762dc6d1cc6e361b39c36c03b1c7669ce0f393c06b4b366b61b361ab99875d203ccd99cc1e66ce6c366074e3c9f10eb1c76731b383ce4f000
  decide +kernel

theorem part_llrlrllrllrrllrlrlrl : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.r.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.r.l.r.l.r.l (by decide +kernel) part_llrlrllrllrrllrlrlrll part_llrlrllrllrrllrlrlrlr

theorem part_llrlrllrllrrllrlrlrr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x7a5d318f93c8e71d3c83ce03cbd27b11c3a0
  decide +kernel

theorem part_llrlrllrllrrllrlrlr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.r.l.r.l.r (by decide +kernel) part_llrlrllrllrrllrlrlrl part_llrlrllrllrrllrlrlrr

theorem part_llrlrllrllrrllrlrl : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.r.l.r.l (by decide +kernel) part_llrlrllrllrrllrlrll part_llrlrllrllrrllrlrlr

theorem part_llrlrllrllrrllrlrrlllll : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.r.l.r.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1d8e34db1d8730b7135e1ba1b2cde07938dc1ce8d8d5e1ba0d9b1e4e06af919a1b670ed0d72835ca572d38dc398d966f06b386e383a369b9843a5af24cd9d3c86c275b2475692366d86e386cd9b81ae51cba1b39d1b0d9c6cd8366d8db03a727c86c7363a764369c0ec66ce39371b1d3807638d39b1d8730b7135786c6cb3781cb938dc1d3a36359e1b0d9b1cb4d81abe91c68770ec35ca06ad98b59ace86b91b370d9ce06b43a5af24cd9ce86c2396e4f38275a40
  decide +kernel

theorem part_llrlrllrllrrllrlrrllllr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.r.l.r.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1ad9b46ba626cdc4396cd63b1d86e868d9d320ee1e1ad368e66366d1b38875b0e8ec5a762d1b363b0d9783686b3a5a3b1d1ad8ec1b00d9b3686d87638d36761cc1dc1b371ad0d6c366c6cd87363706e366c366c6ce03b59c3b3601b368e9c39b1b4e835728f0d66b1e334d9a1b358d69ccd06b38dc398d9b1b361b8e06b6726e7003b38766c6b626cd9076670d6d363a761b18d9d3206dc6da1b8e1e236ce366c7360e71b383cd87036e1e174e8d371d1d30dc1aec70ec34d9b1b361ad8d686ce366c366c6b606d9c3cd800
  decide +kernel

theorem part_llrlrllrllrrllrlrrllll : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.r.l.r.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.r.l.r.r.l.l.l.l (by decide +kernel) part_llrlrllrllrrllrlrrlllll part_llrlrllrllrrllrlrrllllr

theorem part_llrlrllrllrrllrlrrlllr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.r.l.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1e3ce34e60dcb95cc83b4e3a31d6943b19e70ee34d81adacc3b2e903d295e573858f4a30
  decide +kernel

theorem part_llrlrllrllrrllrlrrlll : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.r.l.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.r.l.r.r.l.l.l (by decide +kernel) part_llrlrllrllrrllrlrrllll part_llrlrllrllrrllrlrrlllr

theorem part_llrlrllrllrrllrlrrllr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x763b3835d31b35ac703cea0d72ce31e57345a1e4a6cec70d73338c3a9e4720ecce1d6707c4cf49d0f16ce70d9c1f861d2dc6ce6c1b3703d9b0f007a9d681b363b0e719b390f4b9c835b8747339a367439c6cda0767386d3a1b366d00d9b61e386cd9b81ae51e2e86e3761b0d9b1b360dc6e366c0da7469cd8e9a3a60f31c6ce39371b1d380366c5b6370db83a5e306b662d9b3a1b91ad70d9ce0741b2eb61e1cae710e5b93ce083b38e1f1e075b1d0f63b01b36339c66ce60f4b9c8366e19ce39b0da7439b1b3681d9b86d3a1b366d006cb5a365ccd8366c66b6370db83a66e303c7666cc1abb619cae71800
  decide +kernel

theorem part_llrlrllrllrrllrlrrll : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.r.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.r.l.r.r.l.l (by decide +kernel) part_llrlrllrllrrllrlrrlll part_llrlrllrllrrllrlrrllr

theorem part_llrlrllrllrrllrlrrlr : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6b9d60dcd68377035b26bc8731b38d6d4366e03b3172d9a3a1e91ab365b1b18d68d56c9b540d9a66cd8ce646b368d9c6cd835b16b8d8d7481b35c8e5b36386d6907335c35a3b1ace8766c3671ccd80d69b3666b4396cd8e01acf2636359b5a4f486d06ce3787386dc0f3638359c6d9b83c1b9d0e8e6e387981add84e8d9cb1ac7363580f1c6c6ad986b38d6c1ad39d1a6e39835c8d9ac6c7335a1ad640ece16db86db06e3c0f2d98d681b2da6c3ac359ce3c1d33c706b53a3599ad8035ac9ae4674ba46b1ae336c36633a676385accd988e6580
  decide +kernel

theorem part_llrlrllrllrrllrlrrl : start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.r.l.l.r.r.l.l.r.l.r.r.l (by decide +kernel) part_llrlrllrllrrllrlrrll part_llrlrllrllrrllrlrrlr
