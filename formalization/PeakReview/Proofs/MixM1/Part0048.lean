module

public import PeakReview.Proofs.MixM1.Part0047

/-! Mixed root 1, leaves 942603 through 962364 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M1

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_rlrrllrlllllllrlrrr : start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1b99ce0e67386c3b1b0ba75878ed07668ecd83ad8766c073ac3ac766818f31d86cd8763b0d9b05b8d8ed1da1b50de1b1d6c3ad83c7808d9b3873b0673398d8f27690d9b3366c1cea07718ecd83b361c3d1e0ecd878766c3b360766c6cd83d381d8ec3b361d9b03b38d9b077401ad35a30d71b8e7433a1b6730e67386c3a6c2e761b1d8eb0f1c1b98e9d7011b370cecd1d9b07387a3c0d6c6b61b80
  decide +kernel

theorem part_rlrrllrlllllllrlrr : start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.l.r.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.l.r.r (by decide +kernel) part_rlrrllrlllllllrlrrl part_rlrrllrlllllllrlrrr

theorem part_rlrrllrlllllllrlr : start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.l.r (by decide +kernel) part_rlrrllrlllllllrlrl part_rlrrllrlllllllrlrr

theorem part_rlrrllrlllllllrl : start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.l (by decide +kernel) part_rlrrllrlllllllrll part_rlrrllrlllllllrlr

theorem part_rlrrllrlllllllrrllll : start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x74ad3359b2c5a6b4b1ab0
  decide +kernel

theorem part_rlrrllrlllllllrrlllrl : start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1e63b398dc0f361d6c6ce603b636c366c1d9b075b19b36366c0ece603b387718f38e6c0766c66cd8d9b03b3399b00ecd8cd987b0799cea0f701ec761d8ec076663b360f3a3661f303b3b1d803cdb0db0dc6c9b90ec6e6b6078d9b81b6c35d0dc6c81b98e760cd9786cb1e38d86b5b0dba8371d1d83b8761d8f003d9b0e3b46b0e66e50eccd9b0738738e6076c72b61b3636707339b0d9b3601d99b8d89b8b5b1b39846ce2d99cc4d9b85cce621d6c38e66738dc239a9b8dc2d99b3103e85b33662d4da66b63858d66c356c6ce3662d61b3635600
  decide +kernel

theorem part_rlrrllrlllllllrrlllrr : start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x76e1b1b64da1e3b839b83b1a6cd903a6e866cb358d9b0dd1d86cb8763c3980f16cd8d9b0db1b1b93681b98dce0de1bc0dad873a780d9b1ad1b2cd6366c03ab9c4d96d36c23996cd89cd8b56cc43b466ccd9c46d4e717339881ae66c59b3698b1b361ab65399cc5a3669b01f383d0d973689cb646e2d6cc4d9721ce2d6c6e61365cd6c2369b85b339c627362d6c40e74f0799ce0ee387673601b8e9dc701ab662ce9634e671b38c5ad89b398b1b3600
  decide +kernel

theorem part_rlrrllrlllllllrrlllr : start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.r.l.l.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.r.l.l.l.r (by decide +kernel) part_rlrrllrlllllllrrlllrl part_rlrrllrlllllllrrlllrr

theorem part_rlrrllrlllllllrrlll : start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.r.l.l.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.r.l.l.l (by decide +kernel) part_rlrrllrlllllllrrllll part_rlrrllrlllllllrrlllr

theorem part_rlrrllrlllllllrrllr : start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6f386e706e361e760f383761bc03b1e1b9c36366c37386e706cd80e71f0d86e3d87c0763ad43b1e83b36335b183cdb07667330770eb660766c6cd86cd8c0738d9b0e71b8d83c66c736961d8f43c70db36336900fc71cf03761cec0f8e1bb01cbce1b9c1bc3707cc6e7037383c761bb0073d8ec0fb03ce1e67381d9b83b339981d9b1b361b3630766c3b33983b363666cd8039c7b0de074f383db41bb01db43ab660ee1d683b363366c60eb6367307999b38c1e6c3b339981d9b19b363003669a9b64da396685ab59a626ad99a2ea46d4b351ae9ad84db88db459cb0d96b98d7309ba7446d8d6c2d37160b5b3166c6a6ce336718b94d6c5a3644dc9b1ac6d936366c16b3366c688d9a66b4d8d45ad626b58b40
  decide +kernel

theorem part_rlrrllrlllllllrrll : start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.r.l.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.r.l.l (by decide +kernel) part_rlrrllrlllllllrrlll part_rlrrllrlllllllrrllr

theorem part_rlrrllrlllllllrrlrl : start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x793cce0eccc766c0cecd8dc1db074e3b03d8ed0f1b83c66d90ec761d63ad81d8e3b4607746cb8738d87638f4760e71d8e00f638d8f1b076c6d86cd81e66e51b356b21d638e6399b03b4d9968d69b0d9b61b4d9a00ecc7667381d99c3b3607d0766c6e83ba3703a71d81e71cc78e60ecd8ce6c6cc733600d6ac5a6d29a9b34d4d4d9b1ad1ad30b5ac9c4d59accd168e95a6a0
  decide +kernel

theorem part_rlrrllrlllllllrrlrr : start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1aecc73b066d9b1b360f31dc6c0eccd9b0763b1dc00e7b0676376c6c0e7b36c01d98ece0eccc3e0ee39c366e0766cc6b41d9b1b361b07719b8e6c0ecce366cc0eccd9b0d803e4e9d0c6f42ee276661d99860e716b4d9b09b2da91ab62ce961ab9c7384e716cd399b308d9969ae68b05ad64b36358d99b3169ad1acd09cb936358dc5ad9a272e91b52cd60b599b34c46b3359b1a2d6935ac9721b3573639c2369cd32d0d9b1b4da0b569ab51ad3586d35a35a6b413a717336639c6cd826cb59b3611ccce98b4d6c586cb9b1b84dc5b398e67382399c5a6ce62d05ad363535729ab946cc88d69ad1b26b4d68d916acd9626cd335a6c6a2d6ac40
  decide +kernel

theorem part_rlrrllrlllllllrrlr : start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.r.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.r.l.r (by decide +kernel) part_rlrrllrlllllllrrlrl part_rlrrllrlllllllrrlrr

theorem part_rlrrllrlllllllrrl : start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.r.l (by decide +kernel) part_rlrrllrlllllllrrll part_rlrrllrlllllllrrlr

theorem part_rlrrllrlllllllrrrlll : start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x74b34cd99b336174a6b1d2b0
  decide +kernel

theorem part_rlrrllrlllllllrrrllrll : start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x75b1b398366cd9983b3706e35b03b361e2e1b66c3cc7860ece70e71b3606b66c71b363a81dc74db0399b3981d9d3a0f7036cd878cf00d9ce1b6336673078e361b63c371b0d9b072e66399d4ea1d878f035c9d8f0f180f387b06d36366c36c6cc6e46cb3581bb1d83763b0373876c1b361cdb036738f1da078cd99cc36d86db06cd9b1c0366c6cd1ccd8d9b00
  decide +kernel

theorem part_rlrrllrlllllllrrrllrlr : start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.r.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x6cd99b366c0d6b3660f1b7078db036cd9b0d6cd81b59ad9b01d8db4d6c0e739b403b4d6c1ccd99ccc1e6c366ad981b66c66cd8c3b1e1b360e6cd876373830766c6ce703673366366c6cd80ece6d0738d99b38e80ecd8e8d9b1d606ba6758ea06b66c66cd8e0db61e1b398035acd61b66c1bc3706d66c36b360db706db01dc36743b1b30dad8763b0c6da3b1d843b4d6c1ce366733079b0d9ad81b366c37386d9c1c36cd87636c300
  decide +kernel

theorem part_rlrrllrlllllllrrrllrl : start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.r.r.l.l.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.r.r.l.l.r.l (by decide +kernel) part_rlrrllrlllllllrrrllrll part_rlrrllrlllllllrrrllrlr

theorem part_rlrrllrlllllllrrrllrr : start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1cd9b0dcd8371b0d9b3586cd9ac1cdb0de03b1a78d1da3a744f1ce21db0d9ad60ee1b3a0db36718763b0c6d6c3b1d860366c6cd87366c36366c1b3636c6d868f1a7347a3a744dce203cc7a1b36366c39c9b1acd81ba70dd3a0ec786cd86f037339c1ccf1e0d99c6cd80d9b1ac6cb3636681d8ec366c6cd1b36366c0db1b61b361b9c37383a746cd86e06b34d66c6b00
  decide +kernel

theorem part_rlrrllrlllllllrrrllr : start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.r.r.l.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.r.r.l.l.r (by decide +kernel) part_rlrrllrlllllllrrrllrl part_rlrrllrlllllllrrrllrr

theorem part_rlrrllrlllllllrrrll : start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.r.r.l.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.r.r.l.l (by decide +kernel) part_rlrrllrlllllllrrrlll part_rlrrllrlllllllrrrllr

theorem part_rlrrllrlllllllrrrlr : start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6db63b06ec76036f1c3763b00d770db06bce1e701b36366c366c78f0d81b9c3770e0d9b1b361b36366c03f31d83d8e81f63a1e701bce1e7037a70f380e9c6cd86c763b683c7607339c67330d9b3660ec75b1b3981d8ecd6c00f9c3b07b1d81b3636e1b0d9b361b1b6d836e00356b16ad626d1cb31b34d99b0b669b33613696d48d6a5ad626c0
  decide +kernel

theorem part_rlrrllrlllllllrrrl : start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.r.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.r.r.l (by decide +kernel) part_rlrrllrlllllllrrrll part_rlrrllrlllllllrrrlr

theorem part_rlrrllrlllllllrrrrll : start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6ab669a2ce958d58d9b1b346d36369b05aab5b166a68a6cb699a2ba946b562cd0
  decide +kernel

theorem part_rlrrllrlllllllrrrrlrll : start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1db1b1b360ecccd9b303b3366c1dd03a7991e4e0ece366c1dd81d9d381d98e3b03b36366c366c6cd81e674c1d6c66cd8c35b360766c761b363c076c6d86cd83ccd983b36366c366c6cd81ea74764e80ecd87a1e6730f601ec761e383d8f0e60f63b0f3a1dc076c761d8ec00
  decide +kernel

theorem part_rlrrllrlllllllrrrrlrlr : start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1e38d9b19b3366c0ece1e718f3639b00d69ae784378673c39d81d9b1e0ecce8db1b01d999b33660ecd8799b01d9b18ecd8c3b331d9b00f387986cd8cd9b187a3d0d9b19b3630769ad83b398e66ce03cd86b5a6ce601e38d9b1b1cd83c786cd8cd9c60ee3879c6cd87360771b83ccd9c39c6cd801e71b361b36366c0ecd8e8d9b1d680ed36c35b1b36073366cd8e03b3638d9b1d41e6753a81ad9cc3c5e03b36366c366c1d9b8761b36366e01d6c6cd86cd8d9b03b363a8dc6c76680766c746cc3d3a3a740f53a8d9cc76681f35a800
  decide +kernel

theorem part_rlrrllrlllllllrrrrlrl : start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.r.r.r.l.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.r.r.r.l.r.l (by decide +kernel) part_rlrrllrlllllllrrrrlrll part_rlrrllrlllllllrrrrlrlr

theorem part_rlrrllrlllllllrrrrlrr : start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1d8ec366c66cd8c3c786cd9b183b6875a6ce60770dad680f1c6ccd9b0768ed8366c66cd8c1e70f398e703cd8766c6ce7003b398e71b381d999b36381dc736c0d9ab66981d9b19b3630ecd83b361ac1d9c6cd86cd83b36336c6c0ed35b0d6c6cd81d9b19b363a80ecd8cd98766c1d9b19b36383b3a600ec761b361b1d8db43c6e0763b0d9b19b3630f1e1b360ee1b66cd81d8d9ad601d69b360e71b43ad86e3a0d6cd86d8f0c735b0dcc6e7043b398e66ce0733599b36307673683a71ad81b66c3c5e0d9b361b66c3b0c03da3c3c6c8dc6ac3b361d5a1d6c3741d8e37601f1c6c73361e3a36c7839c78e01e8cdb26d1cb3586da36635b2365c6cb03763c1d3b1d81d3c86cd8d9a366c59b1b3600
  decide +kernel

theorem part_rlrrllrlllllllrrrrlr : start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.r.r.r.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.r.r.r.l.r (by decide +kernel) part_rlrrllrlllllllrrrrlrl part_rlrrllrlllllllrrrrlrr

theorem part_rlrrllrlllllllrrrrl : start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.r.r.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.r.r.r.l (by decide +kernel) part_rlrrllrlllllllrrrrll part_rlrrllrlllllllrrrrlr

theorem part_rlrrllrlllllllrrrrr : start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x79c6dce1b9c0dcdce01cdd8f0db1b600db37386e70366d9b670373600e79c3b3607cce701cec3783b4dc1d99ccd6076c3ad980d9e1b361d8ec1e63cd39a0ecdd07999b38c01e38ecd86c399d9b30db360371b1dc3d0f186ec3783cd6c1d5ccc1dc3b5003b763c0f439bb1d8763c06de38f1e007ce0ce766c6cd81cf3366c0371e1b361dc6c3b36366c074f41b36366c3b61d83cd87707599b3630eb6603c71cf06e36371b0798f383b3366c1d666b63000d99b31b3636616ccd6366c6cc26b3668b56cd11b33668b6a4da5c86cd8d9b0d9b1b360b66c6cd86cd8d9b04d99b1b33616ccd8d99cc23666c6ce36616ccd366c6cc26ad62d5b3440
  decide +kernel

theorem part_rlrrllrlllllllrrrr : start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.r.r.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.r.r.r (by decide +kernel) part_rlrrllrlllllllrrrrl part_rlrrllrlllllllrrrrr

theorem part_rlrrllrlllllllrrr : start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.r.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.r.r (by decide +kernel) part_rlrrllrlllllllrrrl part_rlrrllrlllllllrrrr

theorem part_rlrrllrlllllllrr : start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.r (by decide +kernel) part_rlrrllrlllllllrrl part_rlrrllrlllllllrrr

theorem part_rlrrllrlllllllr : start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.r (by decide +kernel) part_rlrrllrlllllllrl part_rlrrllrlllllllrr

theorem part_rlrrllrlllllll : start.r.l.r.r.l.l.r.l.l.l.l.l.l.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.l.l.l.l (by decide +kernel) part_rlrrllrllllllll part_rlrrllrlllllllr

theorem part_rlrrllrllllllrl : start.r.l.r.r.l.l.r.l.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6
  decide +kernel

theorem part_rlrrllrllllllrrl : start.r.l.r.r.l.l.r.l.l.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b361b1b360db366c36d826b5b361b7387046f339c1b1d3613579c36366c3ce1e706cd821b6c64d6b66c36e673808da9ab7339c1b1e4d840d9b1b3686cd8d9b41af3879c135d8ec239c5ce366c3b1c6cd826b66cd86cd9b0435e70f9c3826bb1d84738bce1c6cd8798ec366c1365b366c366cd8203b64d8d98d9b646cc1f18fa3c30cd5b16b36689ae46d31acb66936a5ad48da701d99a6d3360f9c3e079ce1b9c06f61c6ecd83b1d681ea3759ad00f1c6cd8f330d9b1d99807d19ec3d73803a73760ce6c793a1b639d401b336397499b00
  decide +kernel

theorem part_rlrrllrllllllrrr : start.r.l.r.r.l.l.r.l.l.l.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360d6b66c35b3609adce1e7046b9c6cd879c38d9b04d5ce366c3ce1c6cd821ad9b361b366c135b670dce08d766c38d9b0f3879c1b3609ab9c6cd879c3ce0d9b040d9b1b361b36366d06bb1d84dd3a236cd9b0d9b3606d6cd86b66c04d79c3cc26ec7611b2e71b361ccd9b04d6cd9b0d9b36080eda4d8d98db326d1b4c1e63e70ee03cf83d3d03d1ec06e71e61ec3e0f5a3c00ebc7079ec19ecd8375b1b40f986f3366c0036a5ad49b1ac6b3668b59b344e5c8d72607669b3360f9c3b81d7386e701b9c74738d9cc0e66cd8cd9b1d01f8783b9c3ce03e38dda1b83e1c6ecd8375a01ae6c75873639c6c01b34d99b00
  decide +kernel

theorem part_rlrrllrllllllrr : start.r.l.r.r.l.l.r.l.l.l.l.l.l.r.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.l.l.l.r.r (by decide +kernel) part_rlrrllrllllllrrl part_rlrrllrllllllrrr

theorem part_rlrrllrllllllr : start.r.l.r.r.l.l.r.l.l.l.l.l.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.l.l.l.r (by decide +kernel) part_rlrrllrllllllrl part_rlrrllrllllllrr

theorem part_rlrrllrllllll : start.r.l.r.r.l.l.r.l.l.l.l.l.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.l.l.l (by decide +kernel) part_rlrrllrlllllll part_rlrrllrllllllr

theorem part_rlrrllrlllllrll : start.r.l.r.r.l.l.r.l.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_rlrrllrlllllrlrl : start.r.l.r.r.l.l.r.l.l.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x75a3b343ad875b03b34d9b0d9a6cd80eb47668759ad03acd8d58d69ac6b4c1d9a66ccd98e607669acd83b0ecd8c0d6cd8e70b66c6cd84d9b1b31b3636705b36366366c6cd82399a5b33989b34e668b666ccc436a6cd8d9c2db1b1b3611b36696cce62074f42d9b1b1b3616cb4b706ccd8d6c62cd65b33161b362d359586adcc36665b1aca8d5b1acd803b636367076715b3336626ccb59b11ab5a4d5ad21b994db32366d501db1b1b383b2b566c4d6a355ad26b436ca6d1b54da00
  decide +kernel

theorem part_rlrrllrlllllrlrrl : start.r.l.r.r.l.l.r.l.l.l.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x76a6cd8d9c2d99b311b36596b486cda8d9b03ab54d9b168d66a366cad1b3580f45b3635a6b4366c6cd682d69ad1a6cd68d135969ae62c6b346d399968d69ac16b34cd69ac6a23669a6cd85ad89aad669a2e90d9b1ce16ccd989b4da35a6b4366d1b35a0b5a6b46a6cd68d911b3632d9b1359ac6b1b358d85b362074ecd88f389d9b183359ac5a6b58b474ac6cd8b535999b2c5d28d6969ad280
  decide +kernel

theorem part_rlrrllrlllllrlrrrll : start.r.l.r.r.l.l.r.l.l.l.l.l.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1d3b30f3631d99833666cc6cd98771cd83b3701d9b1b361b36366c0eccd98d6cc079c3b8c771cd80ecd8d9b076666ccd9803b3631d9b0766387c1d99b30eccd983b361d9b03b36366c1e703b3633666cc1d9b0ecd81d99b360ee803b331d987619d9b1b360ecd8e0ee360ecd87667076e01d9b1e0f38d8d9b0db1b61b3600d69d3cc85d9b18ecc3b31c31e9d1b18ecd8c0d9a69ad3636685d4a6ad9a62c74ac6b4d68d66b0d9ad1b35a0b5a66cd8d16366c6b1ad36366c16b564a366c59ad62c0
  decide +kernel

theorem part_rlrrllrlllllrlrrrlr : start.r.l.r.r.l.l.r.l.l.l.l.l.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x72dd8f0db1b606e3366c366c6cd81f1e0f19b3603ccd9c1d3b1dc0793741d3b30f3275833b3639b0799cd1ae607666cc6ccd983ad8d6c07663cd39a0eccc766c00e9ad0d9b1b361b36366c16cd8d9a369b1b4d826ccd8d99cc2d99a6ce36611b334d9b1b30b56cd31356b45d486cd8d9b0d9b1b360b69b1b4d86cda366c1366c6cc6cd8d9b05b36366366c6cd82366c6cc6d8d85b363366c626cd3666c2d99b33440
  decide +kernel

theorem part_rlrrllrlllllrlrrrl : start.r.l.r.r.l.l.r.l.l.l.l.l.r.l.r.r.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.l.l.r.l.r.r.r.l (by decide +kernel) part_rlrrllrlllllrlrrrll part_rlrrllrlllllrlrrrlr

theorem part_rlrrllrlllllrlrrrr : start.r.l.r.r.l.l.r.l.l.l.l.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x766c65b3636709b36366c366c6cd82da6c6cd86cd8d9b046cd32d99cc4d9b1ac6cd8d85acb66c6886cd9b196cd8d9b08d9b38cb669b3840d6cd8d9b0b6699b31359b1ac6cd68d9b05d4a35a5c9b4a3572a6b68d8d9b0b565b06ad4d9b1680
  decide +kernel

theorem part_rlrrllrlllllrlrrr : start.r.l.r.r.l.l.r.l.l.l.l.l.r.l.r.r.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.l.l.r.l.r.r.r (by decide +kernel) part_rlrrllrlllllrlrrrl part_rlrrllrlllllrlrrrr

theorem part_rlrrllrlllllrlrr : start.r.l.r.r.l.l.r.l.l.l.l.l.r.l.r.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.l.l.r.l.r.r (by decide +kernel) part_rlrrllrlllllrlrrl part_rlrrllrlllllrlrrr

theorem part_rlrrllrlllllrlr : start.r.l.r.r.l.l.r.l.l.l.l.l.r.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.l.l.r.l.r (by decide +kernel) part_rlrrllrlllllrlrl part_rlrrllrlllllrlrr

theorem part_rlrrllrlllllrl : start.r.l.r.r.l.l.r.l.l.l.l.l.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.l.l.r.l (by decide +kernel) part_rlrrllrlllllrll part_rlrrllrlllllrlr

theorem part_rlrrllrlllllrr : start.r.l.r.r.l.l.r.l.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1b36366c366c6cd8366ecc6c646cda86cd8e71b0366c6cd86cd8d9b06aece1b9c1b361e6738399ce1b04e65b9c3ce0d9b0f3879c1b3608f31ce7439b0f31b1b361d36366c068d79c3632732f386e706cd86e6738399ce1b046d4d5b63639b080ecd8d9b0d9b1b076a7334b5a67311b35a1b36a8db01db26da46d31b36b62366c0f8c7d1e1866cd36668b666ccd13696d239698da6696b4ce626ad62d5b311ad4d803669b361b1b1b386cd8e74366c1b36366c366c6cd8366adce1b1d3846cd5a86cd8d9b01b38d93671b383b636364756b26ab5a46b46d36a366c00c
  decide +kernel

theorem part_rlrrllrlllllr : start.r.l.r.r.l.l.r.l.l.l.l.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.l.l.r (by decide +kernel) part_rlrrllrlllllrl part_rlrrllrlllllrr

theorem part_rlrrllrlllll : start.r.l.r.r.l.l.r.l.l.l.l.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.l.l (by decide +kernel) part_rlrrllrllllll part_rlrrllrlllllr

theorem part_rlrrllrllllrlll : start.r.l.r.r.l.l.r.l.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_rlrrllrllllrllrllll : start.r.l.r.r.l.l.r.l.l.l.l.r.l.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360d9b1bb1d8373a09b36376389ba50366c6cd86cd8d9b06cd8dce1b984d9b1b20dbb1d0dd3a07d3879c06ccd8d9a6cc1d38d9b361b66c0e71acdb36036719ce366c1d3b3839d9c079c399b398d7380379c3b06f38760738d9b0d9b360de61b363b036c67366c1bb0dd00d5a6ad41bb1d83d3a0d9a6cd0d6cf381b6707635b63b039ae701bb1c376383666d9b06e361bc81b380d9b1b361b34d9b06cd8dca6c366c6cd81b34d9b0d66cd8366c6cd86cd366c06e536a35b366c3b06d66d9c068da6c6bb1c763b030e99acecd81ccd9c17363b0dd86cc3699b66c1ba37031bb1c373b02ec66d8ec1b33366cc10f4e8761ad35a1e98f2359d9b06cd86c36798ec3666cc3b4786cd8082
  decide +kernel

theorem part_rlrrllrllllrllrlllr : start.r.l.r.r.l.l.r.l.l.l.l.r.l.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x7339c6cd86cd9b0366cd9b0d9b360399b361d8e366c1b36366c366c6cd81b366c366cd8366c6cd86cd8d9b00d9ad9b0db9c373806cd6cd86d9a07638d9b0ec71b360d9b1b361b36366c0d9b361b366c1b36366c366c6cd802
  decide +kernel

theorem part_rlrrllrllllrllrlll : start.r.l.r.r.l.l.r.l.l.l.l.r.l.l.r.l.l.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.l.r.l.l.r.l.l.l (by decide +kernel) part_rlrrllrllllrllrllll part_rlrrllrllllrllrlllr

theorem part_rlrrllrllllrllrllrll : start.r.l.r.r.l.l.r.l.l.l.l.r.l.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_rlrrllrllllrllrllrlrl : start.r.l.r.r.l.l.r.l.l.l.l.r.l.l.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b0e71b361b1b360d9b1b361b36366c0d9b1b361b36366c1b36378c9bb1c4366c6cda80e66c76686cd8e71cc1d4ecd0d9b1d681bc64de6388e67336c1b0d9b51d343b1c7333666c16cccdd86e0d46b92e80
  decide +kernel

theorem part_rlrrllrllllrllrllrlrr : start.r.l.r.r.l.l.r.l.l.l.l.r.l.l.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1b3637326e9c4366c6cda8378a6e991cae6c64ed1c5b366c36c21b36366aec640d9b1b9936a1b36369b06e5363b1c6b66c36cd81ce359d9b01366c72b6cd876c135d9b0ec2035e29ab66cd87611ccd99ce0d9873378a3b381cd8db0d9db06ce0d9a39c5d8ec31b360d726b1d9b01b36d8f06db386e700dbc70366c6cc6cd8d9b03b61e1b36366c39b076c3b60d9b19ce366c06d8f0d9c3b38766ec078ec0f3b0e6d81d9b1b8dc1b363761b801ae4db19b63b0366c66ce366c1cec339dd06ec01b34d98d69ad00
  decide +kernel

theorem part_rlrrllrllllrllrllrlr : start.r.l.r.r.l.l.r.l.l.l.l.r.l.l.r.l.l.r.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.l.r.l.l.r.l.l.r.l.r (by decide +kernel) part_rlrrllrllllrllrllrlrl part_rlrrllrllllrllrllrlrr

theorem part_rlrrllrllllrllrllrl : start.r.l.r.r.l.l.r.l.l.l.l.r.l.l.r.l.l.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.l.r.l.l.r.l.l.r.l (by decide +kernel) part_rlrrllrllllrllrllrll part_rlrrllrllllrllrllrlr

theorem part_rlrrllrllllrllrllrr : start.r.l.r.r.l.l.r.l.l.l.l.r.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1e63cc36ce1b9c1b361b9c3738366c0ec761b9c3738366c37386e706cd80d9b1b361b366c36366c1b3636a6d90d9b1b3681b36366c366c6cd8366c6d93686cd8da9b500ec786ec7437383671b361b0e99ce366c39c6cd80763b0f387986cd86ce71b361b01ad9b0db360d9b0d7339c1b3366c360d9b1b361b36366c0db361b1b361b9c3738366c1b36369b50d9b1b368035b0
  decide +kernel

theorem part_rlrrllrllllrllrllr : start.r.l.r.r.l.l.r.l.l.l.l.r.l.l.r.l.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.l.r.l.l.r.l.l.r (by decide +kernel) part_rlrrllrllllrllrllrl part_rlrrllrllllrllrllrr

theorem part_rlrrllrllllrllrll : start.r.l.r.r.l.l.r.l.l.l.l.r.l.l.r.l.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.l.l.r.l.l.r.l.l (by decide +kernel) part_rlrrllrllllrllrlll part_rlrrllrllllrllrllr
