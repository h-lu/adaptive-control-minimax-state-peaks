module

public import PeakReview.Proofs.MixZ22.Part0023

/-! Mixed root zero, proposed leaf ranks 20695486 through 20717933. Every instruction is checked by kernel reduction. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M0

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrrrlllllrrrrrlll : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6ce34d9b1cc35a6b46b4d686c35a6d1b4d86cd8b69b41b3630d5b3346cd8d69ad07386ce398da6c6ce0d9ce18357331b4b5a8da5b486ccd3671cc35b46b41b2d69d0d65ad35a0d5ccd1ad8d680d9ac6ce1ccd68d9b06b4d68d69ad06d361b36366c366b46cd8366c366c1b38d359b4730d6c6b61ad8d6c0da6c366b1b361ad35a366b06ce706cd81cccd9c70d69ad1ad35a1cc369b1b386cda366c1b3639c0d5ccc6d368da6d06cd87334d9c730d9b1b361b80365a6cb1b2d36586ad3568d969b362e40e9d0
  decide +kernel

theorem part_llrlrrrlllllrrrrrllrl : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1b366366d30
  decide +kernel

theorem part_llrlrrrlllllrrrrrllrr : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1ad35a35a6b439c9cc5ad35a0f199b4f0e46b62d6c4d6c5ad883969b474c6b4d68d69d06b62d69ad0e66b45b3620da74731b4b4da369c1acd68d66d0d6b46b35a06ae668d69d1cc6b4d68da700db471cd8cd9b186cd86d6c3c366c66cd8d839b35a3606b635a1b4f0e4d9b4768e0d66b1b361acd6359b07381ae4d68da5a73436c731ce16b4da5a0f199b4f0e46cd8d9b0d9b1b3606cd81ad36968d69b90d69ad1ad35a0e5738c6b4b59ad0d696b35a0369c731d2d36d23c986b4d68d69b435ad16b4d68035a6b46d2d6a16b626b4d68d696b3582d9b11ad35a35a9ad0b693569ad1acd6366c16cd886d2da4da5b48b66c4d696b49ad2d6919ad35a235ac6b46b635a16cd89acd6359ac359ac6b3582e673840
  decide +kernel

theorem part_llrlrrrlllllrrrrrllr : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.l.l.r (by decide +kernel) part_llrlrrrlllllrrrrrllrl part_llrlrrrlllllrrrrrllrr

theorem part_llrlrrrlllllrrrrrll : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.l.l (by decide +kernel) part_llrlrrrlllllrrrrrlll part_llrlrrrlllllrrrrrllr

theorem part_llrlrrrlllllrrrrrlrl : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b0db360da6c6c3569ce1b0da6c6ce1ccda366c1b4da369b43986b62d69b436716c8d9836c6731ab535a1b36366c36cd8366c1cccd9c70da5ad26d2d690da6c6ce1b368d9b06cda036569b361aab661b398d8d9b1b0da69cb4366c366c6c6cd8d86c6c1ab636c6c6c36c6731b334d68e61b36366c36cd836680d6a6b586ad68d5ac0da9b50
  decide +kernel

theorem part_llrlrrrlllllrrrrrlrr : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6b66c5b4d686b2d90db19b8c6cd8d635b1b0e703c66cb6985ad35a1da38d99b3630b69b11b38d399b1d0d9b1b361b358d9b060e71ac6cda61d9b0d9b06b665b3586ad41ad368da70d69cb46d34da0d6b46cd61ccd6936b403b2b69b41cad5366c6d81b365b2399d31b39836c66e31acd6358d9ac6b0d9c0766c6cd86d83b9c0d9ad1b369a1ad9b06b6716cd686cb640366c56a6d368da6d0cb651ad68d5a2d93696ad61b4b5a45b3621ab4ad4da6d1b4da15b28d95a9b4d369a32d941b636c0
  decide +kernel

theorem part_llrlrrrlllllrrrrrlr : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.l.r (by decide +kernel) part_llrlrrrlllllrrrrrlrl part_llrlrrrlllllrrrrrlrr

theorem part_llrlrrrlllllrrrrrl : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.l (by decide +kernel) part_llrlrrrlllllrrrrrll part_llrlrrrlllllrrrrrlr

theorem part_llrlrrrlllllrrrrrrll : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6b4e68d9cc3569ab46b4e60da6d1b4da0d9b0d6c6cd86b58d6c1b1b30e66b1b3586b4d68e66b06b4d68d69ad06cd86cd8d9b0d66b46cd8366c3439a6b46cd86cd8b69ac1ad35a35a6b4346cd8d9b0d9b1b360e63646b4da3a635a6b46d3835a6b46b635b0738366c5b4d686cd8b66c46cd883669ab46b4d9a1b34d668e66b606cd8da6d06c6b58d6c35ac6b583639b186ad4d68e69cc356c6ad46ad4e5a0d69ad1ad35a0d9b0d66b46b361acd68d66b41b361b06d398e66c366b4734e60da6d1b4da0d9b0d9ac6cd86cd6366c1b1b30e66b1b361ad35a3672c1ad8d6c35b1ad81b3635b06cd8d9b0d69ad1b360d9b0d80d66ac6b3961acd58d59ab40e70
  decide +kernel

theorem part_llrlrrrlllllrrrrrrlrl : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6b35a6b0d66b4d60
  decide +kernel

theorem part_llrlrrrlllllrrrrrrlrrl : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b2d6b0d696b48b66c4d96b46b4b5a45b35a2356b1ad86b358d5ac16cd89ab535a359ac6b3583366b44369b46d35a196ca6b4d68d9b1ad8398cd9b146b4b59ac35a5ad22d9b135b16b35a1b362d9b119ada35a20
  decide +kernel

theorem part_llrlrrrlllllrrrrrrlrrrl : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6d369a39a768366e46ce68367169acd8cd91ad8b4d699b21ad355a8d9c5a6cd8cd9035a6c6b4d686ce35a6d0369b1e4da1d8d8e781ad8d96a39b1d3606cd6366b0d9ac6cd606e360e6b62768789cb936b6236ad61e06cb4d99b235a6cd0d5a6cb646ccd399c81b4e35a6d0e9c6b4e81ada36968e971b690f16c9af11ae8e5a0d66cb1ace586b3568d66cb40d99acd86cd9c039ad878726b4cdad836cc1cb4d68d9b0d969b2d1ad35a073369c399b4e06d369a39a7a0d9b46ce68359ac6b3586b358d66b06cd8db01b68cd9b1c6cd8d839b1b0e6b61e1b36366c366c6cd81e3366c71b3636036731ae60e69e1c9b2d368dad4706b358d9b0d672c6b3606ce6367300
  decide +kernel

theorem part_llrlrrrlllllrrrrrrlrrrr : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b4d3b43c4da5c9cd6c47356b0f0365a72d1ad35a1b2d35a5a3969ad03671ad3a1ccda7039c6b86e361cb535c8e71b4b81b358d9ac366b1b3581b36366b0d9b3603d167359ad0f43c46cd8d9b0d69b1b360733a6399d306d34f43c4d6c5c9cd1cd3c0d66c6b361ace58d66b0366cc6ce6036d19b363366c61cd361b5b0f0d9b1b1b3636c0f19b363366c606b98d6c1b4f0e4e5a6d1b4e0d66b19ad35a1acd63359b181ad3968e969b43c731b85ae4e5a0f166d38e46cd3668d9b1b3606d3680
  decide +kernel

theorem part_llrlrrrlllllrrrrrrlrrr : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.l.r.r.r (by decide +kernel) part_llrlrrrlllllrrrrrrlrrrl part_llrlrrrlllllrrrrrrlrrrr

theorem part_llrlrrrlllllrrrrrrlrr : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.l.r.r (by decide +kernel) part_llrlrrrlllllrrrrrrlrrl part_llrlrrrlllllrrrrrrlrrr

theorem part_llrlrrrlllllrrrrrrlr : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.l.r (by decide +kernel) part_llrlrrrlllllrrrrrrlrl part_llrlrrrlllllrrrrrrlrr

theorem part_llrlrrrlllllrrrrrrl : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.l (by decide +kernel) part_llrlrrrlllllrrrrrrll part_llrlrrrlllllrrrrrrlr

theorem part_llrlrrrlllllrrrrrrrl : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b36369b0d6c6b0d8e6639a7345b3630d66b46b35a1acd68d66b06cd8731ad35a369ad0cd9b18365b26d361b34c6b358d9b0d1b362d69b4366c5b239c738635a6b46b4d986cd8720d9a6cd19b36361acb66c61b366359ac366c6ce60d9b0d9b0da6d1b4da19b36306cb5339c6365b3630d66b46d1ccd8da1b361b1ad3635a68cd9b180d6a6b51ad4d6a0da9b50
  decide +kernel

theorem part_llrlrrrlllllrrrrrrrrl : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6cb664d96cc8
  decide +kernel

theorem part_llrlrrrlllllrrrrrrrrrl : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6cd8b4e5c9cb917388e71ae169ad35a396b42da436569cce70ad46e362d396b472e45b3620
  decide +kernel

theorem part_llrlrrrlllllrrrrrrrrrrl : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b8b64d96c8db1b43997326b1b38d8366c6ce7606e363706b365a35b26d0d66b46cb41b36359ad0e71acd681ce370e761ad0e71ce1cd835a6cc6b4d8399a0e59acb64d9ad87360738e63569cc1b6336635969b362d91ae4d721ad35a365a1ad8d6c0d9b1ccdc1cd9b06b6366c35b1b0dc6e00
  decide +kernel

theorem part_llrlrrrlllllrrrrrrrrrrr : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x738e70e7836731ce0d9ac6b1b4d8d60db1b0d69b346cd1ce370da1b4d3968738c3746b6346d336d06cda3761b4d06cb366c5a3659b2d0d59b362d1b2cd6c5a06cd8d66b43666b3606cd3a6c3c69ce0dc6b4734ec6c0d6c6b61ad8d6c0d9b03c6c71b8c6b3658d68d69b1ac366c6cd81b398e66e0e6ce60d69a6ccd1ce06d6c38d3666d6c1d83969ad16b4d89b2cd968cd69ad10da6b1ccdb41ccda371cc1b36366b0d9b1b35836c6e00
  decide +kernel

theorem part_llrlrrrlllllrrrrrrrrrr : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.r.r.r.r (by decide +kernel) part_llrlrrrlllllrrrrrrrrrrl part_llrlrrrlllllrrrrrrrrrrr

theorem part_llrlrrrlllllrrrrrrrrr : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.r.r.r (by decide +kernel) part_llrlrrrlllllrrrrrrrrrl part_llrlrrrlllllrrrrrrrrrr

theorem part_llrlrrrlllllrrrrrrrr : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.r.r (by decide +kernel) part_llrlrrrlllllrrrrrrrrl part_llrlrrrlllllrrrrrrrrr

theorem part_llrlrrrlllllrrrrrrr : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.r (by decide +kernel) part_llrlrrrlllllrrrrrrrl part_llrlrrrlllllrrrrrrrr

theorem part_llrlrrrlllllrrrrrr : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.r (by decide +kernel) part_llrlrrrlllllrrrrrrl part_llrlrrrlllllrrrrrrr

theorem part_llrlrrrlllllrrrrr : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.r (by decide +kernel) part_llrlrrrlllllrrrrrl part_llrlrrrlllllrrrrrr

theorem part_llrlrrrlllllrrrr : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.r (by decide +kernel) part_llrlrrrlllllrrrrl part_llrlrrrlllllrrrrr

theorem part_llrlrrrlllllrrr : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.r (by decide +kernel) part_llrlrrrlllllrrrl part_llrlrrrlllllrrrr

theorem part_llrlrrrlllllrr : start.l.l.r.l.r.r.r.l.l.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.r.r (by decide +kernel) part_llrlrrrlllllrrl part_llrlrrrlllllrrr

theorem part_llrlrrrlllllr : start.l.l.r.l.r.r.r.l.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.r (by decide +kernel) part_llrlrrrlllllrl part_llrlrrrlllllrr

theorem part_llrlrrrlllll : start.l.l.r.l.r.r.r.l.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l (by decide +kernel) part_llrlrrrllllll part_llrlrrrlllllr

theorem part_llrlrrrllllrll : start.l.l.r.l.r.r.r.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6cd8b5a6c39726c5ad362399a6cce614d669b32d986ad4d56a0d99a6b4d8da61aad3656b4c1b536a8369ad86e172e4d686b36668d69ad0e9ad60d35ac6b61b845b4d370dc6359ad4729b4da46d635ad0dc0e26cd8b664e5c9b45ad3623665a9ce4cb66446ad4d68d6a6d0da5b49ad172b6535a0d995b329cda362b66c71436669ad363661b32d4d95b3203399a6ce39866b36366c6cc26b58ad66cd11ad68b573344da9c86d3363718e749b4c6d3370364d69b1b361cad35a3969b04e669b339856ccd8da6c6cc2399a7338dc619b3366366c6cce09aad355aa356cd104
  decide +kernel

theorem part_llrlrrrllllrlrll : start.l.l.r.l.r.r.r.l.l.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_llrlrrrllllrlrlrll : start.l.l.r.l.r.r.r.l.l.l.l.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1b35a98d66d1c8da6b986cd86ce9b66039b4733366346d8d8d6a61ccd9c36cd836763ad0369ae61b36035ad26cb5a4366b45a6d2d1b68cec7661365ba21b36359ac2e5359b345a8d746ce1c9d9b0ecd826da38ec7670418da66e1cdd0f06cd8e93698db46cd8737406da872d363726cc36a5a6b46cb744dc830
  decide +kernel

theorem part_llrlrrrllllrlrlrlr : start.l.l.r.l.r.r.r.l.l.l.l.r.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6cd8d66c364d9b46cd85356cd1c9b36359ac30d5b31b61acd8e6c730c74e356cc60d69b86b4d9c1a738e70c9ccd8d9c730d9369b46cda191b33998d939c7386e37068d5b31b361ccd39c730d036cd84db169b2c5b358b536c5a86cdb0b9366c5a34d9b3615ca6cd62b5063a66b36689ba46cd8e4da61ab668e4d66c6b4d618e9c6ad9a30e9c6ad98c6cda3906db09cad3568d969cb436c5a6cb16cd8b5365a08
  decide +kernel

theorem part_llrlrrrllllrlrlrl : start.l.l.r.l.r.r.r.l.l.l.l.r.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.r.l.r.l.r.l (by decide +kernel) part_llrlrrrllllrlrlrll part_llrlrrrllllrlrlrlr

theorem part_llrlrrrllllrlrlrr : start.l.l.r.l.r.r.r.l.l.l.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1b53366c4db48dd26d30d66cd1b1ad366b09d3366d11d3356cd137483935a6b472cd61cad3568dc5a72d04da69b1b31b693698da66e069b36366c35a6b1acd823699b1cdd0f06cd8e4da637472737406c72cd8d726c36969cb1b2dd137209ccd8e671b8c33671b31b363666c10
  decide +kernel

theorem part_llrlrrrllllrlrlr : start.l.l.r.l.r.r.r.l.l.l.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.r.l.r.l.r (by decide +kernel) part_llrlrrrllllrlrlrl part_llrlrrrllllrlrlrr

theorem part_llrlrrrllllrlrl : start.l.l.r.l.r.r.r.l.l.l.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.r.l.r.l (by decide +kernel) part_llrlrrrllllrlrll part_llrlrrrllllrlrlr

theorem part_llrlrrrllllrlrrl : start.l.l.r.l.r.r.r.l.l.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6d5b0
  decide +kernel

theorem part_llrlrrrllllrlrrrll : start.l.l.r.l.r.r.r.l.l.l.l.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1b334d9b1cc2d99b1b36366135733456b366688da6b985ad9c366ce09b68ae9b98439c69ce361b363670e6cd81ad4d99a6cd8e606cb3961b39c399b383399b361b38d9b06369ae615ae6366ce083666ce346cd86d4d66d06e8d731b367039b681b36398e6ce0d69b0e666ce346d8d835cc733a1b66c36cd81ba35cc6cd9c01ad2d59ab0d696cad395a036a56b58a6ae51b2b714dc5ca1ab662b666ccd14da56b58a37456d3730a72b6506d35b0dc2d9ba1e13573346cd874d6c1a6da36cc6d9c0e6e8340
  decide +kernel

theorem part_llrlrrrllllrlrrrlrl : start.l.l.r.l.r.r.r.l.l.l.l.r.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6b3699a3666c6d983a6cd9a0d68b59b33456b36668a6d2b6b14369c731ad368da706b59b0d9a1ae6636669ad3636606cd8cdb185b334d69b4730b671b1acda36704d673345acd99b088d9a6ccd874c6d4d9b41b4d66d0db41b66366cd835b31b60d99b4cd1d30d66ccd1b6361b4d66cd01ad2d6935b16cd20
  decide +kernel

theorem part_llrlrrrllllrlrrrlrr : start.l.l.r.l.r.r.r.l.l.l.l.r.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6ce34d9b1cc39b361b6366c0d5b31b38e6366c6ce035b1ccd3671cc1b5ac0d9ac6ce1b358d9b06b636c399a6e06d334d69b474c366b1b386d8d9ac06cce668d9b1ce1b36367035ac7334d9c7300db169b62d16d8ad4db15a86cd8b9366c5c8b66c5c9b362e4439b386d8d9b06b66369b07334d9c730e9b607334e71b0db31b30da9b34d99b01ad366c6b60e66738c6c8d9b1b386d8d9b06b6636c6c0d9c731b3636706cd9b1b607334e71b0d6ce1b301cb358e59ac35a6ad1b2cd9608
  decide +kernel

theorem part_llrlrrrllllrlrrrlr : start.l.l.r.l.r.r.r.l.l.l.l.r.l.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.r.l.r.r.r.l.r (by decide +kernel) part_llrlrrrllllrlrrrlrl part_llrlrrrllllrlrrrlrr

theorem part_llrlrrrllllrlrrrl : start.l.l.r.l.r.r.r.l.l.l.l.r.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.r.l.r.r.r.l (by decide +kernel) part_llrlrrrllllrlrrrll part_llrlrrrllllrlrrrlr

theorem part_llrlrrrllllrlrrrr : start.l.l.r.l.r.r.r.l.l.l.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1acd99a369b660e9ad60d5a366cc5acd9a26d2b690d9c6c6cd8e61b670d61ae66399a6ce3981cb3961acd99a3666c6d983a6b3668356a0d9a6ccd8749b4d9b06d366c36c1b66358d6cc6c3669b3361cc359b3346cd86d359b406b4b5a4d696b48395b4a6ad46ad4d686cd9a2b59b3453695b4a3695b4a6ad41cda38e635ac69cda1cda3836c0da5b49ab91b2d935721ab668b59ccd13695b48db45d37309b2b641b4d6c370b66e8784d5b31b361cd6869b68ec6d9839ba086b4d8e698d5ca6b46e2e539a0e65b361b8cb9726b00
  decide +kernel

theorem part_llrlrrrllllrlrrr : start.l.l.r.l.r.r.r.l.l.l.l.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.r.l.r.r.r (by decide +kernel) part_llrlrrrllllrlrrrl part_llrlrrrllllrlrrrr

theorem part_llrlrrrllllrlrr : start.l.l.r.l.r.r.r.l.l.l.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.r.l.r.r (by decide +kernel) part_llrlrrrllllrlrrl part_llrlrrrllllrlrrr

theorem part_llrlrrrllllrlr : start.l.l.r.l.r.r.r.l.l.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.r.l.r (by decide +kernel) part_llrlrrrllllrlrl part_llrlrrrllllrlrr

theorem part_llrlrrrllllrl : start.l.l.r.l.r.r.r.l.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.r.l (by decide +kernel) part_llrlrrrllllrll part_llrlrrrllllrlr

theorem part_llrlrrrllllrrll : start.l.l.r.l.r.r.r.l.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1b2b4d68d69ac36c56a6d2b51b4b935a0ad69ad1ab5359a85359b1b31ad35a359b056b4d68d5a6ad0a369b1b31b93963699b069ad35a359a9b3429b34d99b0ad66c6ad35850d9ad15ca6cd8ad46cd9a2b94e95ca1b3635ad0cdb135a6b5866c8d8d66c6b4d6196d8a6b3668cb65066b358d66b0d5a96ad3568274ad4d6a35a9ad0d9ad1726b9174ad94d6a0cd66a6b351ad2d66b045d336c4d7236d26d30d66cd196cd8a74adb1474d366b44d720e2d66b1acd86ad3568e5a6b05359b1b31ae539a399b41c5acd4d9a359ac6b358282
  decide +kernel

theorem part_llrlrrrllllrrlrl : start.l.l.r.l.r.r.r.l.l.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1c
  decide +kernel

theorem part_llrlrrrllllrrlrrll : start.l.l.r.l.r.r.r.l.l.l.l.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1ab668d9a6d836d835a35ac5ad6272e436669ad3636986b64d5a1b5359b2d81b633661ace668d9a6d9839ad60d683359ab4731cd6b074d6c3c1b4d62d6b1a359b346a359b3346cd8735ac06b4d68d69ad04e5c9b16b535a1ad62d6b135c8b96d26d11b68ce4dac69b86da383688
  decide +kernel

theorem part_llrlrrrllllrrlrrlr : start.l.l.r.l.r.r.r.l.l.l.l.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6ccd35a71b4c366ac4da9ab4d96a0d6b1b34da673076a0d9b1b31acd9b066ada668d9b0c7334da71cc36c6ac46d334d69d1b4c35ad386ab66c436a6cd3665cc0359ac6b3586cb4d968d969cb40f0ea716ccd99a346b368ba646cb4d6c8ea70d6b1b3621cb3699a366c3366c6cc6b4d68d9b06c63a9c5ab99a388ea6c66b3699a3646ad3665cc3a641ad35a356b1acd604d6b1acd686e1b1b4b6935a1acd968da6c4e6cd683968d6b1acd686da1ad066b58d37239b5870d9b175326b58d6c46b58d36d035a6b1ad35a08
  decide +kernel

theorem part_llrlrrrllllrrlrrl : start.l.l.r.l.r.r.r.l.l.l.l.r.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.r.r.l.r.r.l (by decide +kernel) part_llrlrrrllllrrlrrll part_llrlrrrllllrrlrrlr

theorem part_llrlrrrllllrrlrrr : start.l.l.r.l.r.r.r.l.l.l.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1b4d9ac370dc6359b2d1b36274d9ad06d366cd0f0366c6b4d682d9ac69ce4735b0e1b362d6b1a35ac68d9ac69cdb01b635a6b4135a6c6cd1cb6935a35a6c16d334da69b46e30e239726c5ab535a1b4d6b0dc2b9749b446da38e635ac66da1cda38389ad3366366c5ad360d5b31b32d910
  decide +kernel

theorem part_llrlrrrllllrrlrr : start.l.l.r.l.r.r.r.l.l.l.l.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.r.r.l.r.r (by decide +kernel) part_llrlrrrllllrrlrrl part_llrlrrrllllrrlrrr

theorem part_llrlrrrllllrrlr : start.l.l.r.l.r.r.r.l.l.l.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.r.r.l.r (by decide +kernel) part_llrlrrrllllrrlrl part_llrlrrrllllrrlrr

theorem part_llrlrrrllllrrl : start.l.l.r.l.r.r.r.l.l.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.r.r.l (by decide +kernel) part_llrlrrrllllrrll part_llrlrrrllllrrlr

theorem part_llrlrrrllllrrrll : start.l.l.r.l.r.r.r.l.l.l.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_llrlrrrllllrrrlrl : start.l.l.r.l.r.r.r.l.l.l.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6cb4d4d9b166a366c5a6b1ce39c2cd60d969b362d1b2cd61b362d935a39c73859ac0cd6a6cd61b2d9ac1369b36166ca6cd9b0ad946cd8d69ad0ad94d6c6b35856ca1b3635b42d9359ac6b5a19b62366c369b46d35a199b2c6b4d68d69ad0cb66c5066ad6359ac356a5ab35608d8d9b1b866b1cb5a396c8cd946b4d68e5ad0dc3666359cc6b4d706c6d3621b8dc2d35a369b46d36859b2c396b46ad466cdc31ad35b0da5ad834d9981c5ab3568e569ab43566ad1ab4d95a829ad358da5b3434d94d99acd1a6cd88d99ccd1c6cd6c274cd9b10d69ad1ad35a199b62c6b36359b1b3832d9b146ce398d9b1b383935b1ad18d6733469ad35b0c0e2d59ab46ace5872b4d5a395a6ad050
  decide +kernel

theorem part_llrlrrrllllrrrlrr : start.l.l.r.l.r.r.r.l.l.l.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1b362cd4db15a8d69ad16a6cd6c2d4366c59a9b362cd46cd8ccd4d69ae466a0ad6a6ad46b5359ac14db15a9b2b51b362d4db1686cd8ad4d9b15a8d6c6b619a9b35a335056ad4d68d5a9acd60a366c6cda15b29ad366c33651b34d66c33714da99b886cda366d0ae6c5359ac6b4d6856e28d69cc6b4d7069b3629b3366c3366c5069acd6359ac3566b1ab3560a6b62e535a35c9b43669acd866ca6d4ce51b5336c4db20d3669b346b358d66b050
  decide +kernel

theorem part_llrlrrrllllrrrlr : start.l.l.r.l.r.r.r.l.l.l.l.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.r.r.r.l.r (by decide +kernel) part_llrlrrrllllrrrlrl part_llrlrrrllllrrrlrr

theorem part_llrlrrrllllrrrl : start.l.l.r.l.r.r.r.l.l.l.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.r.r.r.l (by decide +kernel) part_llrlrrrllllrrrll part_llrlrrrllllrrrlr

theorem part_llrlrrrllllrrrrl : start.l.l.r.l.r.r.r.l.l.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1c
  decide +kernel

theorem part_llrlrrrllllrrrrrlll : start.l.l.r.l.r.r.r.l.l.l.l.r.r.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1ad38e635a6b46b4e0d99ad360d7331b3363665b30357331b336359b46cc1b5ac0d69ad1ad36872d68b5a6b41cccda71a365ad1b4b5a41b4e398d69b46d30d5ad3686b2d906d38d8d69b46d30d9acda1ad8d66b40d72c6d334d69b46d300e59cb1cb3961b362d36c5a366c5a6d8b40e743a9ad35b07333671a36c46ccd8d6cc36a6c1b334d9b1b30d6a6d835ac6d3606ad99a365ad26d2d690da6c731b4d8d9c1b362359acd19acd99a36c4366cd86b63a1ab99a36c46d334d69b46d30ea6d806b358d66b0d59ab1cb39608
  decide +kernel

theorem part_llrlrrrllllrrrrrllrl : start.l.l.r.l.r.r.r.l.l.l.l.r.r.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6ce36366c6cc39c7386366c6cd86b358d9b066359b33472d9396c86d36398da6d1b38364357331ada35a1b38d8d9b1cc36474db1b360d5ccd1b360369b1b361b368d9b0738e70e61acd6366c366b1b360cd9b06ce34d9b1cc369ad1ad35a18d9b1b361acd68d9b06c6e073336718e6c7361b0d9b1b386cda366c1b30d5ccc72d68e5c86ce34d9b1cc39b10359ac6b3586b4d635a6b04
  decide +kernel

theorem part_llrlrrrllllrrrrrllrr : start.l.l.r.l.r.r.r.l.l.l.l.r.r.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1b358d9cc396b3586cd60e666ce346d2d9ac3696b4835a6d1d31ad35a39a741ad8d9ac399ad1b680d9c6c6cd8e61b8d9b0d6c6cd81ab998d9c731b358d9c03576331ad35a35a6b4366c5ad35a06ce34d9b1d835a6b61ad8d6c1a1ad35a35a6d0d6a6b46b4d683999b38d1ad2d66b0d696b481b396399c366b1b398357331ad35a8da5ad40da71a72d368e986cd6366c35ad1b358035a6b45b26b4d68b691b36369b42dc4d69ad1ad35a16c86cd8ad4e71ce196a35b46b45b272d68d96c8b66c418
  decide +kernel

theorem part_llrlrrrllllrrrrrllr : start.l.l.r.l.r.r.r.l.l.l.l.r.r.r.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.r.r.r.r.r.l.l.r (by decide +kernel) part_llrlrrrllllrrrrrllrl part_llrlrrrllllrrrrrllrr

theorem part_llrlrrrllllrrrrrll : start.l.l.r.l.r.r.r.l.l.l.l.r.r.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.r.r.r.r.r.l.l (by decide +kernel) part_llrlrrrllllrrrrrlll part_llrlrrrllllrrrrrllr

theorem part_llrlrrrllllrrrrrlrll : start.l.l.r.l.r.r.r.l.l.l.l.r.r.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1b363670da6b46cd8366c39c366c6cd86b358d9b0718e59b38e46cd866b4d98d66b1b360cc3966ce391ad365b21b4da3670d69b46d360d9b06d4d8b999b4e391b6035a6b46cd61ad35a399ac1b36369b41b361acd6366c359ac6cd83631acda36635a6b46b36835a6b35839c359ac6cd86b4d68d9b06c7381b36398da6b1b3835a6b46b4d686366c5b4da1b362d9b11b23966ce391b366c1b86d368d98d69ad1b4d836c40d5a6ad1ab5359ac0c
  decide +kernel

theorem part_llrlrrrllllrrrrrlrlr : start.l.l.r.l.r.r.r.l.l.l.l.r.r.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1b36366c3c5ad1b360d9b0da66734e8f11ad35a35a6b430da71cc6b4da369c1ab3966c30d69c731ad368d69c1ad359b4396c9ad81ae58da71cc6b4da36980ed199cced0f11b36366c359b1b36072e98d7306d33723d18d69b34733c0d9b1b361acd6359ac0d6c6b606cd8d9c3c5ad1b360da6d0f16734e3c46b4d68d69ad06cd81ad35a35a6d0e731b16b4da5a0f199b4f0e46b4b66c4d6c5b3620da6726b4da36986b2d69b4396c5b3620366b61726cd62e46cd9b0b9366b45c86b4d96c8b66c4d69ad45b6235a6b46cb5685b3626b35a365ad0b6c40e9d0
  decide +kernel

theorem part_llrlrrrllllrrrrrlrl : start.l.l.r.l.r.r.r.l.l.l.l.r.r.r.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.r.r.r.r.r.l.r.l (by decide +kernel) part_llrlrrrllllrrrrrlrll part_llrlrrrllllrrrrrlrlr

theorem part_llrlrrrllllrrrrrlrrl : start.l.l.r.l.r.r.r.l.l.l.l.r.r.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d66b46cd839b0d8da6d1b4da19b2366c6cd86b4d68d9b06cdc1b361ad8d6c35ac6b60cc369b46cd86b4da369b06cd8c6b4d68d69ad0d8d1b36366369b1b360d9b1b368635b16d3686b62d66d06c8359ad1acd86cd6366b06c6c6cda366d0ce7186b4d68d9b0d69ad1b360d9b8366c35a9ad1ad35a19b21b362d69b4366c5b2366c6369ad1b4e61b361b0da6d1b361b362da6c1b36366d0d1ad35b0d69ad8363640d6a6b51ad4d6a0e70
  decide +kernel

theorem part_llrlrrrllllrrrrrlrrrl : start.l.l.r.l.r.r.r.l.l.l.l.r.r.r.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6b6635b30
  decide +kernel

theorem part_llrlrrrllllrrrrrlrrrrl : start.l.l.r.l.r.r.r.l.l.l.l.r.r.r.r.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6b35a2e4d66b45b239c7385a6d359ad0b6435a6b45b26b4e5c8b66c4738d6c2d935a6b472d685b620
  decide +kernel
