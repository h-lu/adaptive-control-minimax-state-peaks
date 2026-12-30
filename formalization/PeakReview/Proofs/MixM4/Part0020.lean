module

public import PeakReview.Proofs.MixM4.Part0019

/-! Mixed root 4, leaves 391121 through 410708 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lllrrrrrl : start.l.l.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1d69de3c2f1e10ef8a0bb7386e16cb9c41de3c2f1e10435a6e57325cce70b42dccb6b4712e71d4e1684b72e62e5cc46e5c96b9219b9c7385ce39c2372e4b97243843e51fa3d8a161ce2d9b12e71c9b363644d5ac6e5c8e2dab9646c4b7a2d1b1b5c972d23741619ce3c2b9c7385356d1c5b4da25b57348dad90b5a6d46c48e16b4dad1b686e71e1738f08dae416d636b0dcb1b9608d69b2db0b96d843639c7385dc709b9b178c8db2d90d69aad9a46b4d96c82dccb1b6586e3658d9b2c11ad36b46c5b58d886e0c0
  decide +kernel

theorem part_lllrrrrrrllll : start.l.l.l.r.r.r.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1b747a0e366e8f070d969ad356a390f4e869ac9b6346ce9835b26b646b535b21b636c35b1ad81bd1d1e8e81ab535a39c6e39c1b1cd9b0dad836706ccd8d9b1b0733c7838d6d86b5a8738366c71b363603738b4d9686d66b01ab58d6b0db19ad68372e83569b2d46b4e9686cda636c4d5a9ccb641d4e8d6c726ad5a01ab4e5729b46d886b4d68d96c35b1ad86ce636730396d8e0f4e8f41e90d9b19b2746cb4e873358e356cd8d9c1d8366c71cb4d68d9b036c35b386731adc6c34d6d38706d06d96a6cb643ab4d96c836b53a039969cae535a8e6c40
  decide +kernel

theorem part_lllrrrrrrlllrll : start.l.l.l.r.r.r.r.r.r.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1acd97235cb18e5a6cb646b365c838d6c6b61b3635ac1c3665cb89ad36672c1d35b216cb5c4d9b1acd823666c6d98cd986d1b335b1b60e86b365cb872e8359b38d9c0e36674dcb06cd6870365b361b2d16cb4d9b16c89b362e64d95a3696cd86ce2d911b2d3658e59ab643566a6cb4e65a06b4b999b2c6359b1b336622d69acd86b668472cda5b2359ab90d969b362d91acda5b20da35ac6d86ce5b0dac1b0d9b1b1b8b61ab63596b886cb998d9b1b1b362e606cb66365ad305b2d356399b2c68d66c6cb4d96820d6a5ab526ad94b656ca60
  decide +kernel

theorem part_lllrrrrrrlllrlrl : start.l.l.l.r.r.r.r.r.r.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6d2d6a4d5ca5b2b6530
  decide +kernel

theorem part_lllrrrrrrlllrlrrll : start.l.l.l.r.r.r.r.r.r.l.l.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6cd4d356cd8366c356d8cdb1b60d9cd06bc6cd40e5c9cb91b3586cb64d6c5ad88d69b4b640d9b4e0d96b3635a1ab61b66c6cd0ecd61e06cd8dc35a72e46d3681b3983699b316cd627393c46cb4e7173886ab54d66b468da6d61b35b0369c6cda1cb6235c6e1b35a366b61359b106cb64e39726c3716e26c6d8b6c4d681b61ad39c366c396e235ad878b90dc6c726b4da8e61cce70d9a3a6696b4da039726c72e4d86cb64d8d96c9b0360
  decide +kernel

theorem part_lllrrrrrrlllrlrrlr : start.l.l.l.r.r.r.r.r.r.l.l.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1cce70d9b0d9b16a6b358d9b11b368d6c0d9b1b361b368d6c2e5a9b4e40d9c6d8726b4d66b0d6b4369c1cce9c366359ad1ac9acd6366b41b4da366d00d96c9b1cb935a1b362d9b135a35b16b626cb640db0d9b19ad89ae368b9c46b63635a9ce1b4d839c6e06cd8b9c4da716c8d9b1c6cd8c6cda35b43366c41b60d5a6b5a1b4e1cd91b3370b65b26cda0f2721b4d8d366c6c35a6cd89b366b06d8d872d8d69b406b4b56a635a71b2d93609ccd36635c9b47386b64356b1b38d369c6c0d96c9b2d908
  decide +kernel

theorem part_lllrrrrrrlllrlrrl : start.l.l.l.r.r.r.r.r.r.l.l.l.r.l.r.r.l.ok :=
  Work.join start.l.l.l.r.r.r.r.r.r.l.l.l.r.l.r.r.l (by decide +kernel) part_lllrrrrrrlllrlrrll part_lllrrrrrrlllrlrrlr

theorem part_lllrrrrrrlllrlrrr : start.l.l.l.r.r.r.r.r.r.l.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1ab6363b16b88d71e2e4366c672d369b4366c1ad8d8d6c5ad36035a6d1b361b4b69396c8e5a72e40d9b0d96ada361cce5c86ad9b1b0d96b4d8da06cd8d8d69b1b3606b60f25a762dd12ed85d891ad365ad21c6b62e5939999ad363670c365b26cb5a423671d3358d86ccd69ad1b06ccdb4d870d99b363606e749d8968db4b435b1b4b6c3346b35a6681ad8da369c0
  decide +kernel

theorem part_lllrrrrrrlllrlrr : start.l.l.l.r.r.r.r.r.r.l.l.l.r.l.r.r.ok :=
  Work.join start.l.l.l.r.r.r.r.r.r.l.l.l.r.l.r.r (by decide +kernel) part_lllrrrrrrlllrlrrl part_lllrrrrrrlllrlrrr

theorem part_lllrrrrrrlllrlr : start.l.l.l.r.r.r.r.r.r.l.l.l.r.l.r.ok :=
  Work.join start.l.l.l.r.r.r.r.r.r.l.l.l.r.l.r (by decide +kernel) part_lllrrrrrrlllrlrl part_lllrrrrrrlllrlrr

theorem part_lllrrrrrrlllrl : start.l.l.l.r.r.r.r.r.r.l.l.l.r.l.ok :=
  Work.join start.l.l.l.r.r.r.r.r.r.l.l.l.r.l (by decide +kernel) part_lllrrrrrrlllrll part_lllrrrrrrlllrlr

theorem part_lllrrrrrrlllrr : start.l.l.l.r.r.r.r.r.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1b358d9b0da6c6c38db1726d63990d99ad2d86cd61cb66c6c35ad8d81b3366c6c1ad86d98cdac6359b2e46cd96836835669ccf19a366cd835a399a9b3646d0359cad46b26cd56b235ac1b963a8dab4741b4d8da6c6cd8367383666ad686d83669c6b4c738db1c368d9cc6c1acb5366c71b36380d6c3969ad8b645acd97226cad6c4d9b1c5ad8a359ad8b6441ad9cc3b46c6ac6cd8d91b46cd968d4d9b0e80d5a9cae51b361b4ada53715b8a356a72b940e71cc5b4d86cd6366366b1b3582da6c6d36846b2d4e5a73345cce621d34eb1c366c366cb45b396272d8d6c5b22d9b2d11b62db1359ad8b91b620d66c6cd1ad8e4d6b1b60b99ccd841b8cd5a9ad1b680
  decide +kernel

theorem part_lllrrrrrrlllr : start.l.l.l.r.r.r.r.r.r.l.l.l.r.ok :=
  Work.join start.l.l.l.r.r.r.r.r.r.l.l.l.r (by decide +kernel) part_lllrrrrrrlllrl part_lllrrrrrrlllrr

theorem part_lllrrrrrrlll : start.l.l.l.r.r.r.r.r.r.l.l.l.ok :=
  Work.join start.l.l.l.r.r.r.r.r.r.l.l.l (by decide +kernel) part_lllrrrrrrllll part_lllrrrrrrlllr

theorem part_lllrrrrrrllr : start.l.l.l.r.r.r.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6cdb0eb60da6d1db0369c6d4da0dce3c1b9c0d9b1b31b46cd98da1b398d9b30d6c366c6d3361b606e8dc35b1ad86b61b35b235b00d996a6ad4d6a3990d6c6b86b635b06f1e06cd8d366d386cd83a66b635b01b36370dc366d1b361b8dc07335ad1c0e9d1b4da169b366366cc36731b399839c6cd836c6d86b635b0738e701d4e8b4d69ab46b35a1cb61b58dac39701b5a86cda3ad83e0d8f1e19b0d9d386cd61c6ccdb1b0e1b8dcb0b9c73846e35b0eb60db1b61b8d6c0e5c83569ad2d40d9cc6cd986b4e5a1b398d9b30d69cb41acf1c738771c18d66b0d672ce8c4d9e2e71e0c6cd986cd6c620
  decide +kernel

theorem part_lllrrrrrrll : start.l.l.l.r.r.r.r.r.r.l.l.ok :=
  Work.join start.l.l.l.r.r.r.r.r.r.l.l (by decide +kernel) part_lllrrrrrrlll part_lllrrrrrrllr

theorem part_lllrrrrrrlr : start.l.l.l.r.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x7dc13d28
  decide +kernel

theorem part_lllrrrrrrl : start.l.l.l.r.r.r.r.r.r.l.ok :=
  Work.join start.l.l.l.r.r.r.r.r.r.l (by decide +kernel) part_lllrrrrrrll part_lllrrrrrrlr

theorem part_lllrrrrrrrlll : start.l.l.l.r.r.r.r.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1ad8dad6838dc6b5a36b41e0d69b343666e9d071ce36b46d6c0f06cb4da6b51a0d6d866b6c36872e7072be306cb3365c9a3969b4e8d866b4b4d6b1cb91b4da0da0dad26e71b2606b62d698e5c8d790d9cc6d1b398d6b06b35c6c34d9b638721ad35b16b6301ad39686b635a35a6b439c6d8db0378e3d1d0365a6a6cb3961b370b4d9b1ce369b41b360d9cce0dc6e19b1b38db26d91b6636cc0e6c736072cd9b1b406d96c9b0db2d939680d6c746b661cb6c46e5d21b398d6b0d99cd360d66d8e1b49b369c3a435d1ad8cd6c603569ab94e3640
  decide +kernel

theorem part_lllrrrrrrrllrlll : start.l.l.l.r.r.r.r.r.r.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1ada4d6a5ab948
  decide +kernel

theorem part_lllrrrrrrrllrllrll : start.l.l.l.r.r.r.r.r.r.r.l.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x738d9b31b26acd660d9ce0ece70766cc1aad9b3630d6b366c6073ac371f40396d272da46d3686b4b66c4d6c5b36235a9d2db10369c6cd8db039b351b64dd06ce61b34d34eccd9b1b606cd6c6b6036766c3d01b2d93696d235a72e4366c96cd926cd8b66c46ad4d6c5b6206ccd9b1b6036d26d19b5a70db30db05b335a626cd8cd9b1b360d99b4d84d9b1ad86b636c1b336366c6c236b49c6d89b5968db443599acd6c1b363366c606e4b69365b89c72db1381b61b366c366cc3a366cd1b3661c3ce23671b263b1cc6ad1b362e71366c5b3621ad33665b26b4d8d6906d96c8dab50d69ad46b4d6a06ad4e59c35b2c8db2c6d6c26d5a8dad840e5b266b531b8b713636c5b626d036b40
  decide +kernel

theorem part_lllrrrrrrrllrllrlrl : start.l.l.l.r.r.r.r.r.r.r.l.l.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6ad96c8d5ae44d9726b3661ad35b22336cb646d68746b4d96c8d672d0e18d99b1b361ad63666c1b2b664d69b1b3621b4d9b0db4356ca6b4cd941b65b2370dad46e06cd6366b436c6c6cd8366731b38d9c13666c6d361ad635b606ccd9c366c6cd8236b2d946e89b65b23710365ad26b4b65b260db0d6c9b61ad4d5a87339b41cd3a1b2d35c6b0d66cb660b69b86b35a23ce21b63369ad0d699ad6c0da71b1cb8369ab61ba1b2b6535a69b321e335a9ad981ab5a8d6d0da71cd806cb9724d696cb64e070
  decide +kernel

theorem part_lllrrrrrrrllrllrlrrl : start.l.l.l.r.r.r.r.r.r.r.l.l.r.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1ad68dac35ad1b5839c7383a6d86e86ccd35a66cd81acd68e64d66b1ad35a0359b631cce61d38d68d69b62e435a66cb1d0366cb61ad61ad98dae36073a3a1ad368d5a6b4359b46b536835a6b3586cd681b636c3b8730e69a8ec66cc72da1ad35a356cd81acd68d9ad0d9ad1b35a00d69b345ad39a26e2dc46d2b694d95b286b4d8db0d69ad1ad35a0cd69b1b46b4d68d69ad063a6b45d3688d69b636471ad36c6c8e1ad365a2d69b2d1070
  decide +kernel

theorem part_lllrrrrrrrllrllrlrrr : start.l.l.l.r.r.r.r.r.r.r.l.l.r.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6b4d36c69ad35a39b035c6c6cd68d9b40e66c6cd86b668db606cd8e70da6c6cd826d98d6e0e7660d9b16e26b4d68d9b1035acd61d9b306b638e71b0e66cd836c3b1b1ac6ccd9b1b0839c6b34d686d9ad076366c35a6c3c71ce06d38d6a36730d666cd8e61ab9b3601ab668d5b60e9d8e0d69ad1b4d89ab4d68d5a9ad0369b31ae6635a6c1acd63599b2d01db1c6cd8db0366c6b61ae636c0e69b1ad1b362e6c4d6a6d16cd886b34d366c5b3626b4d68d9ad0035a6cb45ad365a27368b9b446b62b5b14db15b6286b4d68dc4d69ad1ad35a0cd69ad1b626b4d68d69ad06365a9b2d985ad4d96cc235a7362d919ad366c5b2386b4e56a2d69b2b51070
  decide +kernel

theorem part_lllrrrrrrrllrllrlrr : start.l.l.l.r.r.r.r.r.r.r.l.l.r.l.l.r.l.r.r.ok :=
  Work.join start.l.l.l.r.r.r.r.r.r.r.l.l.r.l.l.r.l.r.r (by decide +kernel) part_lllrrrrrrrllrllrlrrl part_lllrrrrrrrllrllrlrrr

theorem part_lllrrrrrrrllrllrlr : start.l.l.l.r.r.r.r.r.r.r.l.l.r.l.l.r.l.r.ok :=
  Work.join start.l.l.l.r.r.r.r.r.r.r.l.l.r.l.l.r.l.r (by decide +kernel) part_lllrrrrrrrllrllrlrl part_lllrrrrrrrllrllrlrr

theorem part_lllrrrrrrrllrllrl : start.l.l.l.r.r.r.r.r.r.r.l.l.r.l.l.r.l.ok :=
  Work.join start.l.l.l.r.r.r.r.r.r.r.l.l.r.l.l.r.l (by decide +kernel) part_lllrrrrrrrllrllrll part_lllrrrrrrrllrllrlr

theorem part_lllrrrrrrrllrllrr : start.l.l.l.r.r.r.r.r.r.r.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1b4da38d9b44e71c738e0d698d9b1ad36686b35a6cd06cd9c6c35a738d0d9b6361ad369b1b206cd4dac8d6c6b626b635b1035c9c731b4b6c4e5b239726b90366b360ec5b26d8db13b611ad39c5e21ad36b1b2366c367386b4d9b07335b0e0d66b58d6c4d9ac701cb935a366c36c5b49b2d91cb9397206cd98379c8bce3846e871b9c9db41738e39c48dad90e0dc6cd9b8361b39c6c1ae366b46c359ad35a3606d68dac3738e39c70b46d9681b3635b0dc0
  decide +kernel

theorem part_lllrrrrrrrllrllr : start.l.l.l.r.r.r.r.r.r.r.l.l.r.l.l.r.ok :=
  Work.join start.l.l.l.r.r.r.r.r.r.r.l.l.r.l.l.r (by decide +kernel) part_lllrrrrrrrllrllrl part_lllrrrrrrrllrllrr

theorem part_lllrrrrrrrllrll : start.l.l.l.r.r.r.r.r.r.r.l.l.r.l.l.ok :=
  Work.join start.l.l.l.r.r.r.r.r.r.r.l.l.r.l.l (by decide +kernel) part_lllrrrrrrrllrlll part_lllrrrrrrrllrllr

theorem part_lllrrrrrrrllrlrl : start.l.l.l.r.r.r.r.r.r.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1d369748
  decide +kernel

theorem part_lllrrrrrrrllrlrrll : start.l.l.l.r.r.r.r.r.r.r.l.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1b359ac366c36d1b5b06da366c6cd81b8d9b0359d38c366b439e1acd986cdc1d9b0ecd98366cd1b3661b34d4d9b363039c6cd606d3a36396b626b691ce81ad3668395cb16b526acd568e572c35ac6b941b61c9d4e336a6d18b59b313599ad26b366c6366b84752d372c5b486b3598e59ccc0d674b90d6c0
  decide +kernel

theorem part_lllrrrrrrrllrlrrlrl : start.l.l.l.r.r.r.r.r.r.r.l.l.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1cccdcb46c62e59d4cc4e56a732d91b3586ccb664d66b46b4da0d69ab41cb3ad1706cd8b4e669b4e19ad88e572d0372d0db0db2b651b626d65ad236b445b972368cdb2d91b6189acd68d69ad0d9ac6cd68356a72b50d9b1b35a1b636366c1cae53665b320db2b946e1b65ad237036716cc9acd68d91b35a26b35a364d9ac6cd6835a73398475a33936cae51b881ae4d696b921b60
  decide +kernel

theorem part_lllrrrrrrrllrlrrlrrl : start.l.l.l.r.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6d8f0e668d99b36361d0e669a6cb4d9b16e20d66b46c9b358d9ad06b399b09b358d9ad0db1b1b360e66c6ce367070359d1ace5986cce6c6c367235b0db19b36361b3661b603c669a6b4d68dc4d69ad46cd681accd69ad46cd686b4d5aa366b406cd8d9b0d99b61b360d69b46cc9ad4d68d69ad03666d86b361b668db3606b535a366c4d5ca6b46ad4d6806b59ac3acd9b18366c6cd86cd8db0732d936716d21ad8db0e69b0d9b16c9b4d8b66c4035b16cd989cb711d2da4d6c86ccd9c730b671b1b4d8d9b04dac5ad39688d9cc5b37189b4b66b440d669b36366c0
  decide +kernel

theorem part_lllrrrrrrrllrlrrlrrr : start.l.l.l.r.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1b63366c6d8366cc4e6c6c6b636c1b3670e0e65a9b38b991ad89b38b64d66b46c8d9ad10d666b3a1b36638cd99b8d86b460d6c6d873361ce2d935a6d1b381ccd8d6366c5b89ad35a366b406b368d9366b1b360d5a73398366b1b35a1b36366c1ccb64d69b46d3806ccd4d9b0d59acd60d9b38c6b3586cd8cd9b1b360d5a6cb900d6d2746d386d2d9b3135b235ad2740d9ad0
  decide +kernel

theorem part_lllrrrrrrrllrlrrlrr : start.l.l.l.r.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r.ok :=
  Work.join start.l.l.l.r.r.r.r.r.r.r.l.l.r.l.r.r.l.r.r (by decide +kernel) part_lllrrrrrrrllrlrrlrrl part_lllrrrrrrrllrlrrlrrr

theorem part_lllrrrrrrrllrlrrlr : start.l.l.l.r.r.r.r.r.r.r.l.l.r.l.r.r.l.r.ok :=
  Work.join start.l.l.l.r.r.r.r.r.r.r.l.l.r.l.r.r.l.r (by decide +kernel) part_lllrrrrrrrllrlrrlrl part_lllrrrrrrrllrlrrlrr

theorem part_lllrrrrrrrllrlrrl : start.l.l.l.r.r.r.r.r.r.r.l.l.r.l.r.r.l.ok :=
  Work.join start.l.l.l.r.r.r.r.r.r.r.l.l.r.l.r.r.l (by decide +kernel) part_lllrrrrrrrllrlrrll part_lllrrrrrrrllrlrrlr

theorem part_lllrrrrrrrllrlrrr : start.l.l.l.r.r.r.r.r.r.r.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1d333a718b5a359b49b36635b11d2e4dac66d21acd6639674cc0d66d3343a7174e899d8b46cdc70d9b13674e1b362372b46d89ab65b235b10d666b26d8e336c6d181ccd396d2746d380e71ce0db1b586e0d99c6cd6c361ad86cce366cd86c366cc1ce39c1b635ac360
  decide +kernel

theorem part_lllrrrrrrrllrlrr : start.l.l.l.r.r.r.r.r.r.r.l.l.r.l.r.r.ok :=
  Work.join start.l.l.l.r.r.r.r.r.r.r.l.l.r.l.r.r (by decide +kernel) part_lllrrrrrrrllrlrrl part_lllrrrrrrrllrlrrr

theorem part_lllrrrrrrrllrlr : start.l.l.l.r.r.r.r.r.r.r.l.l.r.l.r.ok :=
  Work.join start.l.l.l.r.r.r.r.r.r.r.l.l.r.l.r (by decide +kernel) part_lllrrrrrrrllrlrl part_lllrrrrrrrllrlrr

theorem part_lllrrrrrrrllrl : start.l.l.l.r.r.r.r.r.r.r.l.l.r.l.ok :=
  Work.join start.l.l.l.r.r.r.r.r.r.r.l.l.r.l (by decide +kernel) part_lllrrrrrrrllrll part_lllrrrrrrrllrlr

theorem part_lllrrrrrrrllrrll : start.l.l.l.r.r.r.r.r.r.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x72b94e5728d69ad435b15ad8a6d8ad6c51cae53695b4a0
  decide +kernel

theorem part_lllrrrrrrrllrrlrl : start.l.l.l.r.r.r.r.r.r.r.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1acd368d4d98d730db26d45ac9b355a8d9ad0399a9a738e70dac66d8db01acd3ad8781ab66c6cd86ae635b06d8ec3b1a73037638e66c1b66c6a06b62db1356d16ada2339726d2da4636731c6ce638734d9ad1b0e39a6cd68e1b066b62d69366c66cd8c306cd8d3666d8da1b360da6d1b635b03599b36366c1ce39b40d66ce3670d9b1b381ad9b1ccd81acd6366b1b3581ad99b360dacd436d1b680e674b5d2380dad1da1e334d5369b46c6c8e67638359a669b3346ce980
  decide +kernel

theorem part_lllrrrrrrrllrrlrr : start.l.l.l.r.r.r.r.r.r.r.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x78e36358e71b1b236730e66c6a6cc6cd836d1da346cd86cd34dad86ce7036768c1ad35a39c365b26d2da46b4d7207335b1b06cd356d8366c356cd8d9b06b5b1ad0366c73872e4e5c8d9ad0366d380dad86d68733c786c399b30d9b30e66cc733661b3980
  decide +kernel

theorem part_lllrrrrrrrllrrlr : start.l.l.l.r.r.r.r.r.r.r.l.l.r.r.l.r.ok :=
  Work.join start.l.l.l.r.r.r.r.r.r.r.l.l.r.r.l.r (by decide +kernel) part_lllrrrrrrrllrrlrl part_lllrrrrrrrllrrlrr

theorem part_lllrrrrrrrllrrl : start.l.l.l.r.r.r.r.r.r.r.l.l.r.r.l.ok :=
  Work.join start.l.l.l.r.r.r.r.r.r.r.l.l.r.r.l (by decide +kernel) part_lllrrrrrrrllrrll part_lllrrrrrrrllrrlr

theorem part_lllrrrrrrrllrrrl : start.l.l.l.r.r.r.r.r.r.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1ab94d728e70da56b629b2b6c51b535ca0
  decide +kernel

theorem part_lllrrrrrrrllrrrrl : start.l.l.l.r.r.r.r.r.r.r.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x734d8d369ae46726ce96b48cd90d6699b4e5c8b7135a6b932d72646c83ad875b06b35935acd6073a35c1d636668ecd9b1876c66cd8dc0399cecd8072da4da5ad623a6d435b16ce631b362da6e3186ba4e5ad20d9b381ccd6358db3661d9b3039a73b360357638d9ce1ad835b1b61e3b0d81bb33643733580d6c5ad8c6ada2d673461ad356a86cdc63a399cd8e1b43666cd68d871b638d9ad47360da0d696b4c6cd8b6731c06cda700dad1d61b39c36371c35c8e67630dc786c6cd86da38d91ccdb180
  decide +kernel

theorem part_lllrrrrrrrllrrrrr : start.l.l.l.r.r.r.r.r.r.r.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1b39c36399b0d99b2366d8c3cc6c6b31b8d8d987336c70366b46cd8763b4366c6d1ad35b039c6b3606ccda6d1b06b366873c369a6b50d9b0ed1da1ad6c36cd81ce39c0e71b1ae4e5c8e70399b36360366b46cd6c1b366b1b0d68d66cc366ce70d86ce61acd980
  decide +kernel

theorem part_lllrrrrrrrllrrrr : start.l.l.l.r.r.r.r.r.r.r.l.l.r.r.r.r.ok :=
  Work.join start.l.l.l.r.r.r.r.r.r.r.l.l.r.r.r.r (by decide +kernel) part_lllrrrrrrrllrrrrl part_lllrrrrrrrllrrrrr

theorem part_lllrrrrrrrllrrr : start.l.l.l.r.r.r.r.r.r.r.l.l.r.r.r.ok :=
  Work.join start.l.l.l.r.r.r.r.r.r.r.l.l.r.r.r (by decide +kernel) part_lllrrrrrrrllrrrl part_lllrrrrrrrllrrrr

theorem part_lllrrrrrrrllrr : start.l.l.l.r.r.r.r.r.r.r.l.l.r.r.ok :=
  Work.join start.l.l.l.r.r.r.r.r.r.r.l.l.r.r (by decide +kernel) part_lllrrrrrrrllrrl part_lllrrrrrrrllrrr

theorem part_lllrrrrrrrllr : start.l.l.l.r.r.r.r.r.r.r.l.l.r.ok :=
  Work.join start.l.l.l.r.r.r.r.r.r.r.l.l.r (by decide +kernel) part_lllrrrrrrrllrl part_lllrrrrrrrllrr

theorem part_lllrrrrrrrll : start.l.l.l.r.r.r.r.r.r.r.l.l.ok :=
  Work.join start.l.l.l.r.r.r.r.r.r.r.l.l (by decide +kernel) part_lllrrrrrrrlll part_lllrrrrrrrllr

theorem part_lllrrrrrrrlr : start.l.l.l.r.r.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6d368da6d0e71d3a0da6d1cba0d9b1b361b35a0dc6cc6cd86e366366cc1b8d98d9b0dc6cc6cd606cd8d6c366b46cd6072cd395a8db1b46d8db035a6d1b4cdac03569b4e34369b46d3686d368da6d06d368da6d06cd8e71ce0d9ce06cd98d9b360d9cc3669b3661b360d9b31b3661b361b366366cc366c0d5a9b46b635b0d6c6b606b4da35ac6b601ab4d69ad1b20dce36b1b60b9c73846e5b625cb921c79c2d36b1b586cd98d9b3066d8db0db1b608f169b638d9ad0cdb16d84360e71b1e70e361cceb189b398d9b30d9cc61be169b0de4b13578e3c70b1ad61ab971620
  decide +kernel

theorem part_lllrrrrrrrl : start.l.l.l.r.r.r.r.r.r.r.l.ok :=
  Work.join start.l.l.l.r.r.r.r.r.r.r.l (by decide +kernel) part_lllrrrrrrrll part_lllrrrrrrrlr

theorem part_lllrrrrrrrr : start.l.l.l.r.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x75e3c1ce1eb433a60e8ef8dce09f1e107d1ed140eb4ef91c0dbd391f0035695f8cb4d5ea3b41af1e01ccf1721e3c1dc79c3983b4d4371e07b1d1b360d668eac74356a3553e3b9682f1ea13a746d8db06cd8da1e3d681d67343c746cd0f1e01b8aed8761395ba26b34d3d686e00eb1c69a7c785ce27668eac39e0e747380f8e2e64d99ea3b6072f1e000eaed6847ab98f173041f196a7c93b48f30f33353738f301d6e71cc076ec60f7200ebb61da0f1c3e666b06b1d300
  decide +kernel

theorem part_lllrrrrrrr : start.l.l.l.r.r.r.r.r.r.r.ok :=
  Work.join start.l.l.l.r.r.r.r.r.r.r (by decide +kernel) part_lllrrrrrrrl part_lllrrrrrrrr

theorem part_lllrrrrrr : start.l.l.l.r.r.r.r.r.r.ok :=
  Work.join start.l.l.l.r.r.r.r.r.r (by decide +kernel) part_lllrrrrrrl part_lllrrrrrrr

theorem part_lllrrrrr : start.l.l.l.r.r.r.r.r.ok :=
  Work.join start.l.l.l.r.r.r.r.r (by decide +kernel) part_lllrrrrrl part_lllrrrrrr

theorem part_lllrrrr : start.l.l.l.r.r.r.r.ok :=
  Work.join start.l.l.l.r.r.r.r (by decide +kernel) part_lllrrrrl part_lllrrrrr

theorem part_lllrrr : start.l.l.l.r.r.r.ok :=
  Work.join start.l.l.l.r.r.r (by decide +kernel) part_lllrrrl part_lllrrrr

theorem part_lllrr : start.l.l.l.r.r.ok :=
  Work.join start.l.l.l.r.r (by decide +kernel) part_lllrrl part_lllrrr

theorem part_lllr : start.l.l.l.r.ok :=
  Work.join start.l.l.l.r (by decide +kernel) part_lllrl part_lllrr

theorem part_lll : start.l.l.l.ok :=
  Work.join start.l.l.l (by decide +kernel) part_llll part_lllr

theorem part_llrlll : start.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x793972366c5e27b943aa6d996ca0b90
  decide +kernel

theorem part_llrllrllll : start.l.l.r.l.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6b5a3b0d2e99a4d69ab46acd5a86e16b4d6c35ac3988ce716359a9accd6617588d5a6a6b31ad5a3a8d2ba95a9ab06ab596a26ad568c35a6cd86b6356a1b686b4d68d9a6cd83781ab666cc3935b34761d23ac5ad688d9a6cb61ab63656c87366b01ad35a356b1acd606cd66366c1b5a3c9cb90d9d4d5a8369b446b4d35a63a574a6c6b4d8335a6aad5446cd8d9b0d69ab50dd1d0cd5a73346b6874c4d69a99b2d4d96cd0e706b59ad846cd1acd33569cb4b5435675435a0da6c35a6b1cea32d4d5acb45a17523599aa6b94e35a616b3556a20
  decide +kernel
