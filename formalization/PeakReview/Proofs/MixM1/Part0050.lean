module

public import PeakReview.Proofs.MixM1.Part0049

/-! Mixed root 1, leaves 982016 through 1001596 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M1

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_rlrrllrlllrlllrllll : start.r.l.r.r.l.l.r.l.l.l.r.l.l.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x7671b361b36366c0db9c361b7386e701b34d366c6b40f38d6366c6cd06d9b0db70d8355b34d0396cd8d9a366c6e4d81e70d8dd86f03cce7074ec76035a69cb9358d6074e366c6b1b363668366c6cd86e70dce0de1b06ad69a0366c6f0d86cd8f1dc1cdc0770d9d0ec6c8d738e706b633a43b4d6c1ad6cc1e6c399d06e70d9b19ad8c0766c6cd86cd8d9b0366e70d86b7386e701b34d4d9b1b3407726c72d93721e3537235b272dc40f31cec1f41b2da4e58e9668e65b3626e2d6b11b34b369603e16cd8da6c3726c6b64dc81b9c37383c761cec0dcce70763b1dc0359a6a6cb693963a59a00d5d4ad30
  decide +kernel

theorem part_rlrrllrlllrlllrlllr : start.r.l.r.r.l.l.r.l.l.l.r.l.l.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1dce1bb1c0f98dce03ce1e706cd8e8d9b1d81e70dce0d9b1a6cd8e03bb1d83770ec077386ec6c0770f0d9b1ce361b363b1da1e3c0373879c1b363a366c7580356b345d274b1ac6cd8d6366c6cd0b596cd344d65b34d16d48d6a969ca0
  decide +kernel

theorem part_rlrrllrlllrlllrlll : start.r.l.r.r.l.l.r.l.l.l.r.l.l.l.r.l.l.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.r.l.l.l.r.l.l.l (by decide +kernel) part_rlrrllrlllrlllrllll part_rlrrllrlllrlllrlllr

theorem part_rlrrllrlllrlllrllrl : start.r.l.r.r.l.l.r.l.l.l.r.l.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6cd8ec7a1e38371b8763ab60ec75a80eb36687a1d6c351d9b19ad21d9b1cd83ad9a60ece6c1da0ecd8cd9b180ecd8d9b0d9b1b36074d9b0db9c0d9b1ac6cd8d9a03b368da9ad90f19b1b36a07569b2e46b346cd5b2366b01dc9b1ad9361b64dc8d5cc9cb640e73b07d06cb394d639c5ad26e2e472cd00dce1d9b0eccd6c06e3a76607718eccd83b4d68d9b60766c0ece3366c703ce31d99cc1d9b181b8d8ee1d6b0763d039d86f079c3b34e703b61d5b300ecd399b3075b075cc36741d366c66b63079c6ce1b366c0ecd83ccdb1b341d6c0ecd8e366c601ec78731b361d8e360ecd8d9b0d9b603cd36c8d6a6cb710eb4787a351b35a81d5b2738b691b2cd1b395ac8d9b2c00e95a66b2d9a62e936a58d50
  decide +kernel

theorem part_rlrrllrlllrlllrllrr : start.r.l.r.r.l.l.r.l.l.l.r.l.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x79ce1bcce700ece6c3673603b871b8d8ee3a3643761bc1d8eb43b87a806e70f38366c7961b363b8e3900fce0f439d873ce39b006b761e70eb35a078e9d40ee1f06f0dc3cd8d68dc703761bb07670ecce60f361d6cc003669ac6cd8d9a16ad9a689aad9a68ba91b52cd46d3636c9b0d9b91b7136c82d9749cb1ac7362d96cd1365b5235a59cb04d9b1ad1b363726c16b339669ac2359a69b2e4e58d616b5926ad662e40
  decide +kernel

theorem part_rlrrllrlllrlllrllr : start.r.l.r.r.l.l.r.l.l.l.r.l.l.l.r.l.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.r.l.l.l.r.l.l.r (by decide +kernel) part_rlrrllrlllrlllrllrl part_rlrrllrlllrlllrllrr

theorem part_rlrrllrlllrlllrll : start.r.l.r.r.l.l.r.l.l.l.r.l.l.l.r.l.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.r.l.l.l.r.l.l (by decide +kernel) part_rlrrllrlllrlllrlll part_rlrrllrlllrlllrllr

theorem part_rlrrllrlllrlllrlrl : start.r.l.r.r.l.l.r.l.l.l.r.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1ce36cd9b0d9b3606d6cd86cd9b00e71cd9b361b366c0d9b366c366cd8035b25c9cb1ac7334e66cc2d5b3344d5ac5d236a59a0d6cd86cd9b06cd8d9b0d9b1b3606b66c366cd8366c69b36366c07666a6cd8d9a0d9b70d86cdce1b9c06ad660eccd99a86b66c36d8d83a81b37386c366e70dce0366c6cd86cd8e69b0366cd86cd9b06cd8d9b0d9b1b360366c6cd86cd8f1a6d06d8db0d37386e7068f51ce26d91cd9b0dcd83581d9b1ac6cd8d9a0d9b9c361b37386e701ab669a01aae9669a0
  decide +kernel

theorem part_rlrrllrlllrlllrlrrll : start.r.l.r.r.l.l.r.l.l.l.r.l.l.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1d2cd33596cd35174a752b1ab0
  decide +kernel

theorem part_rlrrllrlllrlllrlrrlrl : start.r.l.r.r.l.l.r.l.l.l.r.l.l.l.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6d8db0d9b33661b366c0db1b61b3666cc371b336603786e1e6d0dad43b86ce81ad9b0d9b360d9b0e760ed8d9b0766733581d9b835ab6600ec786cd86d8db0d9b361b06cd8ec6c9e343786e1e6d0d9d43b86c80f1d86f0766b43b50ed1ae0763cda0f1dc0ecd8e67381d666cd30767383ad807599b3630f43ad661ce30d6c9b343b363366c61d6c1d9a66cd8c35ad0766c71b01b363c6c9b90e6d86e1d6b436743b46c8374e1b9d06d2c6cd9b0d9b3660d61b5b0f1c636d1d8ec2399b3399b06cd00
  decide +kernel

theorem part_rlrrllrlllrlllrlrrlrr : start.r.l.r.r.l.l.r.l.l.l.r.l.l.l.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1ce366c3c71b366c360d9b1e34da1b363b1a9e340e66cd8738d9b06cd8d9b0d9b1b4d80d9b1b4da1bc363b469e3641b98dce0e537386cd9b068dcce706b62e46ce66cd83581b66c6b1b36366c0d9b9c361b37386e701aad9a680
  decide +kernel

theorem part_rlrrllrlllrlllrlrrlr : start.r.l.r.r.l.l.r.l.l.l.r.l.l.l.r.l.r.r.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.r.l.l.l.r.l.r.r.l.r (by decide +kernel) part_rlrrllrlllrlllrlrrlrl part_rlrrllrlllrlllrlrrlrr

theorem part_rlrrllrlllrlllrlrrl : start.r.l.r.r.l.l.r.l.l.l.r.l.l.l.r.l.r.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.r.l.l.l.r.l.r.r.l (by decide +kernel) part_rlrrllrlllrlllrlrrll part_rlrrllrlllrlllrlrrlr

theorem part_rlrrllrlllrlllrlrrr : start.r.l.r.r.l.l.r.l.l.l.r.l.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x79d0f3a0e71b63b0d9b0ec6d86cd81d3a3c71b361b63b0d9b00f4f07a7606f386dc1b361e9c3ce8371b03b1e1b636c366c37386dc1b3600d9a69b3636685ab5989ab598ba4752cd1b36366c366c6cd82d9b1ac6cd8d9b04d99ac6cd8d985acb669a23599b363585ad649ad92e40
  decide +kernel

theorem part_rlrrllrlllrlllrlrr : start.r.l.r.r.l.l.r.l.l.l.r.l.l.l.r.l.r.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.r.l.l.l.r.l.r.r (by decide +kernel) part_rlrrllrlllrlllrlrrl part_rlrrllrlllrlllrlrrr

theorem part_rlrrllrlllrlllrlr : start.r.l.r.r.l.l.r.l.l.l.r.l.l.l.r.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.r.l.l.l.r.l.r (by decide +kernel) part_rlrrllrlllrlllrlrl part_rlrrllrlllrlllrlrr

theorem part_rlrrllrlllrlllrl : start.r.l.r.r.l.l.r.l.l.l.r.l.l.l.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.r.l.l.l.r.l (by decide +kernel) part_rlrrllrlllrlllrll part_rlrrllrlllrlllrlr

theorem part_rlrrllrlllrlllrrll : start.r.l.r.r.l.l.r.l.l.l.r.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x79d0f3839d1ce3367186e3999ce303d3b07a741d3c366c66cd8d9b03a74738cd9b180d666b52cd4d43acd9b0763b0ea1d6b0ec7611b599b34d60d9b361ccd9b0750ead661b366c366cd821d9b1ccd983ce1f1c1aad69a0ecd366c1d8ec35a836cd8d6366c6cd07636c366c3b1d86cd8356b4d06d69a6cd8d60e71b361ce366c1b501d0
  decide +kernel

theorem part_rlrrllrlllrlllrrlr : start.r.l.r.r.l.l.r.l.l.l.r.l.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x7b1e60f63b03b1e1b363366c741d8f30d9b19b36303e70f4f01ec79c07339b1b361cd8d9b03b87706cd8e366c74036a59a9a6b4d366c6b0b5ac935ac9723a5683ccd98d9c6cd81bb1b0f63b03596cd341d9a738d60ece1db1b06b590766c6b46cd8d9b03b1c6cd8763741aad9a68396cd34d9b1ad0736366c3b1c6cd835aa06cd8d9b0d9b1bc360f1a6d1b67383a587638f1a8f31ad8e3a40ece3668d9b1b3606dce1b0de637380d666cd3580ecd8da6c366c6d372074dc3359a6a6b64e5c8d6681d9b1b346cd8da6c0f31b1bc361e637381accd669a806b590
  decide +kernel

theorem part_rlrrllrlllrlllrrl : start.r.l.r.r.l.l.r.l.l.l.r.l.l.l.r.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.r.l.l.l.r.r.l (by decide +kernel) part_rlrrllrlllrlllrrll part_rlrrllrlllrlllrrlr

theorem part_rlrrllrlllrlllrrr : start.r.l.r.r.l.l.r.l.l.l.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1b8dad9c35b3606dce1ad9c0371b66cd86cd9b036b66c366cd803a59a69b2d99a2da936a58e56837386e706cd8d9b0d9b1b3606e63738366c66cd8d9b01d99b335836d8e1b6c6d81d43ab661b98dce086b66c35b636c0d9b1b361b36366c0d7386b66c1b36366c366c6cd80d9b1b361b36366c1ccb7386e704f1c69b9c3738341e669b3635835b6361b6c6d81ad501ad6436ec760dd3b01b763b06ec7601accea59a68763b0d9a66cd8d9b03a761accd9a60ed4763b09e3b1d843b1d86cd8d9b0d9b1b360763b0d9b19b36366c076673343b1e61d0eb661d8ec20ea0
  decide +kernel

theorem part_rlrrllrlllrlllrr : start.r.l.r.r.l.l.r.l.l.l.r.l.l.l.r.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.r.l.l.l.r.r (by decide +kernel) part_rlrrllrlllrlllrrl part_rlrrllrlllrlllrrr

theorem part_rlrrllrlllrlllr : start.r.l.r.r.l.l.r.l.l.l.r.l.l.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.r.l.l.l.r (by decide +kernel) part_rlrrllrlllrlllrl part_rlrrllrlllrlllrr

theorem part_rlrrllrlllrlll : start.r.l.r.r.l.l.r.l.l.l.r.l.l.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.r.l.l.l (by decide +kernel) part_rlrrllrlllrllll part_rlrrllrlllrlllr

theorem part_rlrrllrlllrllr : start.r.l.r.r.l.l.r.l.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1b36366c366cd86c6cd836c9b46e9d84db886e744db23798dce09bb1d840d9b1b361b36366c1b4da3c713726d1b9d135b203b34d36a6d1b341ec3b39c39ce07666ce6c03d1dce1e703b39c371ce00d5ab307599b33435f31e703ce06bb9c35ce07cc6e700750366cd86e706cd86cd9ac37360d9b06ec761374e88db39c3673826dce1ae6c10de63b09bb1d11b67386ce704db39b0d9cd8206cd8d9b0dce1b1b360db26d1bb1d84d74e886e64da8db9c373826bb1e6101da9b1b4c6cdb2366c0f987c738739c0f38e6c39c73806ee70f381dc7386e39c01d4b34d3669b345ad926d2e474ac0eccd8da66c1d8ec3cce6c39c7381d99ccd9b00f70771ce1b8e703ce366c39c73600d65accd00e8
  decide +kernel

theorem part_rlrrllrlllrll : start.r.l.r.r.l.l.r.l.l.l.r.l.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.r.l.l (by decide +kernel) part_rlrrllrlllrlll part_rlrrllrlllrllr

theorem part_rlrrllrlllrlrll : start.r.l.r.r.l.l.r.l.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_rlrrllrlllrlrlrlll : start.r.l.r.r.l.l.r.l.l.l.r.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x7a78679c7383743ce1ba037987d81d3b0eb360cecd87a61d6c6d1d21d8ecda0ecd8d9b400fc26bd1d68436c9b46b346d4db23672c16b4cd5a72c6b09b34d35c9b1ac2d6b311ab598b93a51b36a366ad0d9b1b360b66cb1acd1b368d66b04db89cb646cb4e586e64db4d88d5b26cb905d2cd3535969ad4b1b342366c6b1b368d9a16ad9a626b2d9a68b6903a761d63b067670ed383b3635b0da703b1d9b607999cce683acd680766c7383b368d9a366c6cd80766c63b3639b03b36366d0e6c6cd81d9ac6cd1b36366c01d3a3c9d60ceccd9b0761e8f03b3631d9b1b3601ad64ad4cd6699acd6316b49ab6698ba474ac0
  decide +kernel

theorem part_rlrrllrlllrlrlrllr : start.r.l.r.r.l.l.r.l.l.l.r.l.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x6b6c6d86cd85b363668d9b09b368d9a366c6cd82d9a69b3635a11b4cd98b56a4d5b34d17486ad9b14d9b1b361b3616cda366c366c2356aa6cd8d3668b596cc40e9e85b34cd98b69356b3168e54d9996b49b3633662d6c46cb4e940
  decide +kernel

theorem part_rlrrllrlllrlrlrll : start.r.l.r.r.l.l.r.l.l.l.r.l.r.l.r.l.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.r.l.r.l.r.l.l (by decide +kernel) part_rlrrllrlllrlrlrlll part_rlrrllrlllrlrlrllr

theorem part_rlrrllrlllrlrlrlrlll : start.r.l.r.r.l.l.r.l.l.l.r.l.r.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1b52cd34d9a69b3636685d4a6ad9a68b1d4ad0
  decide +kernel

theorem part_rlrrllrlllrlrlrlrllrl : start.r.l.r.r.l.l.r.l.l.l.r.l.r.l.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6cd9b83a760cece1d99b39a0766c6cd83b335b01d3b23a7640e71b33661b8d99b30763b683c7606ce70e66e1b4cdb183b1e61d8f36c01da6b60ecb99a83cd86d6c83b363366c61d6c1d666cd8c3d03b8d8799ac6cd81dc73683b34d9c6b4076c6c6cd83b360ecd8cd9b1875b003b31d5a1d99cc3ad07a3d07666cd86c3b360f271d81d9a6ce60ead9a60eb61da83b3635b0d6c60ee3707666cc1e6c6d35b03accd9a60766730ecd83b361e03b36335b18766c1d9b19b36383b3600
  decide +kernel

theorem part_rlrrllrlllrlrlrlrllrr : start.r.l.r.r.l.l.r.l.l.l.r.l.r.l.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1b366730d9b3660f1d86f0366c6ce399cc1cccd9b30ec7700f36875a8770f41d666cd3583d0eb59861e70f3360f361d5b303b36366875b076699b363660eb40366cd86c6cd86cd99b30d9b360e761bc07634f1a3d1b26e710eda1ba8770d4756cd30f43b51cc80ecd8d9b439c78c6cd81d9ac6cd1b36366c072d9b1b4d86cd8da9b9036c6e19acd3535672c6cd00
  decide +kernel

theorem part_rlrrllrlllrlrlrlrllr : start.r.l.r.r.l.l.r.l.l.l.r.l.r.l.r.l.r.l.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.r.l.r.l.r.l.r.l.l.r (by decide +kernel) part_rlrrllrlllrlrlrlrllrl part_rlrrllrlllrlrlrlrllrr

theorem part_rlrrllrlllrlrlrlrll : start.r.l.r.r.l.l.r.l.l.l.r.l.r.l.r.l.r.l.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.r.l.r.l.r.l.r.l.l (by decide +kernel) part_rlrrllrlllrlrlrlrlll part_rlrrllrlllrlrlrlrllr

theorem part_rlrrllrlllrlrlrlrlr : start.r.l.r.r.l.l.r.l.l.l.r.l.r.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1e798f381bb39c03adb86d83679d0dce00ef3071b363b1e1e30db1d9c3b1e01cf3870de70f380d9b1b361b363c787300fcc336e71ce073cce700733d9ce07cc0d6cd8763b06738e70e6399da3c0e673c1b3366c1d9b0eb475b000d9b1ac6cd8d9b05accd9b1ac26b3366c6b0b5aa46b592e4e51b363726c366c6d4db20b966c6cd1b2cd96366c1366c6cd1b36366c16cd34d66c6cd08d669a9acd8d9a16ad9a689ab669a2ea40
  decide +kernel

theorem part_rlrrllrlllrlrlrlrl : start.r.l.r.r.l.l.r.l.l.l.r.l.r.l.r.l.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.r.l.r.l.r.l.r.l (by decide +kernel) part_rlrrllrlllrlrlrlrll part_rlrrllrlllrlrlrlrlr

theorem part_rlrrllrlllrlrlrlrr : start.r.l.r.r.l.l.r.l.l.l.r.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x779863d19b8ec760c3366c6cd86cd8d9b05b358d9a366c6cd826cd8d9a366c6cd82d9a69acd8d611b34d366c6cd0b56b31356cd345d21b636c366c2d9b1b361b361366c6cd86cd8d9b05acd8d9b0d9ab1b3608d9b1b3616cd8d36689b36358d9b1b360b596cd8d61039c6ccd9b0763b36074e9d07666cdc0eb1d6a0ecccd99b3075a740ec9d61d998eb01db1b61b360ecd8c7666c6cd8074d686cd34d9b1ac2e94d6b3163a56366c6cd86cd85aad4a6cd8d6366c6cd0b5ac946b2d98b36a580
  decide +kernel

theorem part_rlrrllrlllrlrlrlr : start.r.l.r.r.l.l.r.l.l.l.r.l.r.l.r.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.r.l.r.l.r.l.r (by decide +kernel) part_rlrrllrlllrlrlrlrl part_rlrrllrlllrlrlrlrr

theorem part_rlrrllrlllrlrlrl : start.r.l.r.r.l.l.r.l.l.l.r.l.r.l.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.r.l.r.l.r.l (by decide +kernel) part_rlrrllrlllrlrlrll part_rlrrllrlllrlrlrlr

theorem part_rlrrllrlllrlrlrrll : start.r.l.r.r.l.l.r.l.l.l.r.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1dc738739c0ecd9b0e71b3603ce1dc1b363cb0d9b1d66720739c3738366c71b363a03b8f0ec6d87b0db01cce74766c686e3ac0f387706cd8ed2c39e1b1d6c746d200d5acc5c9d29a9b36358dc9b1acd0b56b34d13596cd345d48da966a0ecd8d9b0d9b1b3606b669a9b3636681d9b1b346cd8d9b039b61b61accd9a6a0766d1b3586cd8d9b03acd4d366b1ad03b363668da6d1ae4d81cdd83e0d65b2cd340739c3b361d8f0371d8ec0ecd8d8d6c70766c66b621e6730ece83b363603b36366c366c6cd81e2d9b1ac6cda366a03b36366c366c1d9b1b346d8d9b01da6d1b4d721b368d9ad03ab396358d9b2d1b3401ae9590
  decide +kernel

theorem part_rlrrllrlllrlrlrrlr : start.r.l.r.r.l.l.r.l.l.l.r.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1f61d86e0f1e1b3a33a6794738ecc03a6bc43669a6cda36685ab5989aad9a68ba4752b46cda366c366c6cd82d9b1ac6cd8d9a1369b1ac6d36c8d9ac16b2d9a688d65b34d45b526b592c0d9d319ce3b388e71d8e81d9b1e0ecd8d9366c6cd01d9b19b36366c0ecd8e70766c6a6cd8d9a01e3a70bab1d6618ecd8c766c738072b2d5b34d1727529a0
  decide +kernel

theorem part_rlrrllrlllrlrlrrl : start.r.l.r.r.l.l.r.l.l.l.r.l.r.l.r.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.r.l.r.l.r.r.l (by decide +kernel) part_rlrrllrlllrlrlrrll part_rlrrllrlllrlrlrrlr

theorem part_rlrrllrlllrlrlrrrl : start.r.l.r.r.l.l.r.l.l.l.r.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x7b1d83d3b03b1d86cd8d9b0d9b1b360763b0d9b1b361b36366c03d8ec1ec76078e37386c6cd879c3738371b03b1dc1b36366c366c6cd8035aa5a6a69b34d366c6b42d5acc4d5acc5d23a966836c6d86cd86d8db0d9b06cd8da6c366c6d3681b38d9b0db1b1b360d9b1b26cd8d90766c6b1b36366836c6cd87361ab5a6836b4d366c6b06cd9b0d9b360da81b9c36e0d9b0dce86e706cd8366c7a34da873c363ad61c7a340db1b61b361b9c36e0d9b06cd8da6d0d9b1b64db203b36366c366c6cd81cd8b669a9b4d8d9a06b66c6cd1b36366c0e71b361d3673366c06b2d9a6a01ab95a60
  decide +kernel

theorem part_rlrrllrlllrlrlrrrr : start.r.l.r.r.l.l.r.l.l.l.r.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x7d3b07b03b9c3763c0399cd8d9b0e6e0770ee8366c6cd86cd8d9b00fa3376707b01cce6e19b63639c36c73a00d9a69b363585ad649ab598b91d2b46cd8d9b0d9b1b360b669a6d37236684d9b1ac6cd8d9a16ad9a688d65b34d17526d4b037386e706cd86ce6738373078ce63d19b0e9c7631d8e3b4606e70d8d9b0dce1b9c1b360d9b1b4db21e3363c66d40766c6cd86cd8d9b03b34d4d9b1b340ecd8d9a366c6cd81cd8cd666cd3501b9c3743399cd8e706cd8d9b0f186e399b360d99b361d8f00ec761d68ec1e3c1e33d18f4678c3a78758f41d68f43ad1e803a71d8e19d69a3b0f1d81d9b1b361b36366c0ecd8d68d9b1b36006acb56cd345c9d4a6a0
  decide +kernel

theorem part_rlrrllrlllrlrlrrr : start.r.l.r.r.l.l.r.l.l.l.r.l.r.l.r.r.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.r.l.r.l.r.r.r (by decide +kernel) part_rlrrllrlllrlrlrrrl part_rlrrllrlllrlrlrrrr

theorem part_rlrrllrlllrlrlrr : start.r.l.r.r.l.l.r.l.l.l.r.l.r.l.r.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.r.l.r.l.r.r (by decide +kernel) part_rlrrllrlllrlrlrrl part_rlrrllrlllrlrlrrr

theorem part_rlrrllrlllrlrlr : start.r.l.r.r.l.l.r.l.l.l.r.l.r.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.r.l.r.l.r (by decide +kernel) part_rlrrllrlllrlrlrl part_rlrrllrlllrlrlrr

theorem part_rlrrllrlllrlrl : start.r.l.r.r.l.l.r.l.l.l.r.l.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.r.l.r.l (by decide +kernel) part_rlrrllrlllrlrll part_rlrrllrlllrlrlr

theorem part_rlrrllrlllrlrrl : start.r.l.r.r.l.l.r.l.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6
  decide +kernel

theorem part_rlrrllrlllrlrrrl : start.r.l.r.r.l.l.r.l.l.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b36366c39c6738c6cd86c6cd836ec3c26dd8738739c11e8f198db8e70de821b5373b0f08ed1da86e9e190366c6cd86cd8d9b06e71cd86ce704db366c3673608dce39b0de7073826e71b361e70e39b04374e8e6c371d9b0e09b66cd86ce6c11bb1c7c361f30f63813738d9b0f3879c1cd8203b36366c366c6cd81f22dc6c6e16b2d9a626cce71b0b6a91b2cd472b6664e71cc78e16cd34d9b1ac23569ab4b901d9b591b361b36c8d9b90379879c6e0f38e8e71d8074ee339e1ce01ab99a2e93a96358e71b1ce3985acb66c6b09acd9a2da91ad92d3500
  decide +kernel

theorem part_rlrrllrlllrlrrrr : start.r.l.r.r.l.l.r.l.l.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b36366c366c6cd83739c373826d7386ce7046e7386e704db8e70dc73821b9ce1e704db39c39ce08e739c3c26dc73878e7040d9b1b361b36366c1bcc6e704dd8ec23b39c367381d6cd86cd9b0136ce6c3673826db386b9b046e71cd874e39c1373366c39c736080ecd8d9a366c6cd81cf31d99cc0f71c0da966a69b34dc6c2d6b24d5b25c8e5607726c6b1b36c8da6837c707719b8c3ce339c607a3cdc36e079c66e39c01acb6a59a680
  decide +kernel

theorem part_rlrrllrlllrlrrr : start.r.l.r.r.l.l.r.l.l.l.r.l.r.r.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.r.l.r.r.r (by decide +kernel) part_rlrrllrlllrlrrrl part_rlrrllrlllrlrrrr

theorem part_rlrrllrlllrlrr : start.r.l.r.r.l.l.r.l.l.l.r.l.r.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.r.l.r.r (by decide +kernel) part_rlrrllrlllrlrrl part_rlrrllrlllrlrrr

theorem part_rlrrllrlllrlr : start.r.l.r.r.l.l.r.l.l.l.r.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.r.l.r (by decide +kernel) part_rlrrllrlllrlrl part_rlrrllrlllrlrr

theorem part_rlrrllrlllrl : start.r.l.r.r.l.l.r.l.l.l.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.r.l (by decide +kernel) part_rlrrllrlllrll part_rlrrllrlllrlr

theorem part_rlrrllrlllrrlll : start.r.l.r.r.l.l.r.l.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_rlrrllrlllrrllrlll : start.r.l.r.r.l.l.r.l.l.l.r.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6ec760dd8ec0ec7986cd8d9b0d9b1b360763b0d69b361b36366c03763b06ec760763b0d9b1b361b36366c0ec761b36366c366c6cd803a366c6cd86cd8d9b06cd8d4d9b1b21b34d9b0d9b1b360da6cd8d41ba35b361b36c6c135b9c35ce086cd8d9b0d9b1b360d9b1b361b36369b0366c6cd86cd8d9b06cd8d9366c6c839c6ad9a686cdce1b0d9b9c37380e86da8d9b361b37386c104
  decide +kernel

theorem part_rlrrllrlllrrllrllr : start.r.l.r.r.l.l.r.l.l.l.r.r.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x6d9b361b37386c0db366c35b360366cd86cd9b06cd8d9b0d9b1b3606cd9b0d9b360d9b1b361b36366c036b7386e7035b9c3ce01b5b386f38701b366c366cd8366c6cd86cd8d9b035b361ad9b06cd8d9b0d9b1b3600d5ac366c6cd86cd8d9b06cd8e71366c6d937206cd8d9b0d9b1b360d9b1b26cd8e71074ec356cd3439c6cd9b0d8738d9b3586cd9b01d0e71ad51b366c366e70d821b36366c39c6cd86c6cd8369b1b9c4db21e364da35d3b09b9d10366c6cd86cd8d9b06cd8dc784da6c6dc4db20369b46d8db09b64dc8d763b09ae7441ce6d837382e9d1b3998738d9b04d9ad9b0d6cd81b366b069d8ec366c66cd8c3c786cd8341d8ec3599b3635836c6d86cd9b0d86d8db0dc6cd986e366c06d501d0
  decide +kernel

theorem part_rlrrllrlllrrllrll : start.r.l.r.r.l.l.r.l.l.l.r.r.l.l.r.l.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.r.r.l.l.r.l.l (by decide +kernel) part_rlrrllrlllrrllrlll part_rlrrllrlllrrllrllr
