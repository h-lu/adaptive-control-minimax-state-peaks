module

public import PeakReview.Proofs.MixM1.Part0031

/-! Mixed root 1, leaves 628291 through 647485 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M1

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrlrrrlrrlrllll : start.l.l.r.l.r.l.r.r.r.l.r.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1bce3639b0378ce6c6c738d80db638d6c1d9c39c6c6e361ad03799c1bce33b1b01b5b360f31b638d6c0356c9675299b8d39b0b5a4d973345d23560e6c786b3586cd8c78dc3723c6d0d6a4d9a6cc586cd8cd4d9725728766c3968e671b2d26cd8d0d9c669cb2cd941d43e38739c36e0d699b34c1e6c7360e71ce1b8e706ad641d5b239c6738c4d74734ce6c621e63b1c73634e6c683b63706ce70e73835a66cd8c0f34e70738ce718d68765b30e719ce3106aea5646d398d9366d1b23365acc69366c69ccd8d45d4e2356c959aa371b1ae46cda1ad926d34d98b1cd398d9369cd1cc8cd96ccc6c4733398ae94d5b25608
  decide +kernel

theorem part_llrlrlrrrlrrlrlllrll : start.l.l.r.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x7e1b1ce64db21ee0de0ec678e7103d1f381b8f38707a3a7381ce2cdb16398e59a738b1ae80ee1e1b3637268d9b1b64dc81bb38376c0f38738c7636710f9c1bb36079c358ece1ce30395a66d8b394c0e71e37073c6e06cd53366c68736398d68e71cd1cb43a47b83e0d9e3990f47b81b8e983596cad30e666738b1ad1cce7198d9c183f383dc0e9c76350f4f381b8f31c07c339a73331ad8738e6c35a072dd86c78e7136e21f360dd83b873278e7103e47ce074e3ce1cb07cc371e4e0738b8db1636a39c666ce2e1ad6806f83c399b1ac738e635a0e7386e46e31ab64d839f306e370763c6e06acd96336732c68734d668d98e69cd1ccc3a40da9669a72b335c59ca62d35a963560
  decide +kernel

theorem part_llrlrlrrrlrrlrlllrlr : start.l.l.r.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x7c8fb87700de71cd8738e701bce35a39c6cd00f387e381bce39c371ce0379c6cd8738e6c00dcc79c16cd34d9b1ac26cd8e6c2d5ac91b2e668b93a94770ee0e8d9b1b346cd8da9b04e7386e705b34d366c6b08e71b1ce3985ab5989b2e668ba40
  decide +kernel

theorem part_llrlrlrrrlrrlrlllrl : start.l.l.r.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.l (by decide +kernel) part_llrlrlrrrlrrlrlllrll part_llrlrlrrrlrrlrlllrlr

theorem part_llrlrlrrrlrrlrlllrr : start.l.l.r.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1f23f8706ee39c371ce00fb70f00d6ad91cd8d9b0e71cd8278f0cd9b1b346cd8d9b046d8dc2d9a69b36361366c6e3985ab5921e669ce360f87361cf06b6439c6ad661cd8d9b0f1b1b360c3c719b363639b1b42739c39b82d9a66cd8d103cdc3c1e71cce61e3981f987b81b8e987e70371b80f85cd359a359a39c73473340771b1b361b8e60f16b360de1e1cd36358e67346b41cec399c8f18d66cb01e6ec1f03e398ce71cc738e603d8c7670771cc6b46e36683c5ad35806cd9636369b1ac2d6b13565b2ce53168da568e66c6b4733685acd626acdc58cd9ccb1ac2d6b311b362d3540
  decide +kernel

theorem part_llrlrlrrrlrrlrlllr : start.l.l.r.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.l.r.l.l.l.r (by decide +kernel) part_llrlrlrrrlrrlrlllrl part_llrlrlrrrlrrlrlllrr

theorem part_llrlrlrrrlrrlrlll : start.l.l.r.l.r.l.r.r.r.l.r.r.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.l.r.l.l.l (by decide +kernel) part_llrlrlrrrlrrlrllll part_llrlrlrrrlrrlrlllr

theorem part_llrlrlrrrlrrlrllrl : start.l.l.r.l.r.l.r.r.r.l.r.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1bc786cb99a0f38739c39b835aa0eb1ce36371b09ce669ce3610dcb9c6c738d81d8db8786b4ce69a0798dc6c7361d0eb91ce3639c6c20d5d2b2366c6b478d8d9a1d1ab36589b3636366c6b0ba51ab58b4d473c3668f1cc35ab0d69ad1366c6b46e368d6866cb64a359b169ab64ad04eb98738e6371ce09e8e66b1ce36846ad56d3139e1748769e0dc7386ce706b590ead98738e639c73830f473339c62738b596b4c41d1accd9a62d35a94d6366c69ccd8d45d4c9accd9a62d1ab508
  decide +kernel

theorem part_llrlrlrrrlrrlrllrrl : start.l.l.r.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x7d8f303d6c7360372d99ccd41e70ee1e1ad40fb8781f363ce01bce35a39c7340e9e38d9a734d600db16729a734db0b56b24d6b168ea560f387706cd34d9b1ac1bc3636b89b43761bc1d8e7136b620d6a1ce70dce0d5acc3726c6b46d4dc8da6861ce36a6c3e1c6cdb20e8d967299ccb3658e1366c6b1b3636685ab56621e38d9b1b4d1b3636c9b40f9c1bb079c3998ec73887ce0f6703cc71e70e7181caccdc59ca60f3879c1b34d366c6b41bc36c8dad89b4376c1ce1d8e7136835a83d1f06cd873d8371b06b2d6987339c58d8e66b31b30c73636c9b0f871cd4da0ea365999ce2cd63841ab590
  decide +kernel

theorem part_llrlrlrrrlrrlrllrrr : start.l.l.r.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x73f1c0ddc7386e39c06f38da39c73403a71f39c39b80de71ce1ce39c00f1e16b4cd9a6a26d3b0b5aa46ad98b3a51ccb66c6b473636684ec7705ad34d9a6b08e69cd85ab5926ad9a2d03e38d9b50f61f06cd81e3c6e0e6ec0d5a6cb1ab1b4e568d66a078b66c6cd1cd8db26c0f9c1ec1d8e3b1ce21f23e70371e70d6072b33716729a06e39e0dce0d9a69b4d8d60e71cd1b346e39c399b06b439f06cd8738f1b06ad6986d356358e69b1ad0c1e7b06e361e3c6e03e1735368d59ac39c73946cd603f0d8d9b643dc1f06cda81de60dc74e0e6e7039969b8b1b1b4e7168d603c71b368d98d9b1b341b8e6730f1cc359ab0738f1b839cf0369a69b4d8d839b1cd1ad1ce39b0d686b40752b4cd65aad345c9b529a0
  decide +kernel

theorem part_llrlrlrrrlrrlrllrr : start.l.l.r.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r (by decide +kernel) part_llrlrlrrrlrrlrllrrl part_llrlrlrrrlrrlrllrrr

theorem part_llrlrlrrrlrrlrllr : start.l.l.r.l.r.l.r.r.r.l.r.r.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.l.r.l.l.r (by decide +kernel) part_llrlrlrrrlrrlrllrl part_llrlrlrrrlrrlrllrr

theorem part_llrlrlrrrlrrlrll : start.l.l.r.l.r.l.r.r.r.l.r.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.l.r.l.l (by decide +kernel) part_llrlrlrrrlrrlrlll part_llrlrlrrrlrrlrllr

theorem part_llrlrlrrrlrrlrlrl : start.l.l.r.l.r.l.r.r.r.l.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x73cb9e1f07ccc379c360f5ce076c00fcf0f803e27c9e6707938f339872e6641f2701d9f8f03e7386dc01f93bc3c00f4f339a701f907738783c5b39a3936720f38f1b8371e3701ce6d0db0e69c9b31cd3939c40f1e1b363939b1a1b93639a69b3611b8e6c39ce0e5a6c9b393643b1738c72ec46cb5a63603c9e67079cf06f03c5b39a39399c81e6730e673388dd8786ce4dc4e69c86e4d8d9a69b68d86800
  decide +kernel

theorem part_llrlrlrrrlrrlrlrrll : start.l.l.r.l.r.l.r.r.r.l.r.r.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1b7a1bb39c39ce0378e39c731ce39c01b3db86dc06ee39c3673800f91bb9c3b807b1c3c71cf0e5c8e71ae40ee70f381ce70dce0da6d1ce387368e71807cc379b4707b8783d871e3639c4e71c8078e39e1b8d8738f1b80e786d39a1ce371b41ccd358e69a6cc0ee1dc1e36369b0f1e1b4da06e370e69cc3c6e1cd39a0d9c66b636039c6cda1ce39b06cd34d9a6c8738b6639c5ccc3a478dc369cc39e1b4da0d99acc372669b64da361d3b060f38f1b8371cf01cf1b0de0e69cd1b2734e68e71078e39e1b8da1cf0dc6e03c786d39a1cf0d9b41ad8d63969b301b8e70dce0d9b1b26cd8d90e5ce26e4e46cb593439e1b368738d9b41ad3535a6c86d4da3639b4730f1c3a900
  decide +kernel

theorem part_llrlrlrrrlrrlrlrrlr : start.l.l.r.l.r.l.r.r.r.l.r.r.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1df30f6e1e01ef3803bce68f01fc41ee1e0f178d8d72371b40ee39e0d9ce073c6e0f839a7346c9b39a39903c71ce3639c6c1b34e639a69cc46ce783738366c6c9b36390d727389b4e46ad920ee70f07c670f17368e4d9c81e6c730e5cca3c71cd8e4e71a1b93639a69b36100
  decide +kernel

theorem part_llrlrlrrrlrrlrlrrl : start.l.l.r.l.r.l.r.r.r.l.r.r.l.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.l.r.l.r.r.l (by decide +kernel) part_llrlrlrrrlrrlrlrrll part_llrlrlrrrlrrlrlrrlr

theorem part_llrlrlrrrlrrlrlrrr : start.l.l.r.l.r.l.r.r.r.l.r.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x7c9ee3c1ec7361cec01fc780397e383dce1dc0367c3c3e70e1bcc361e9e70366c0e7a706ef301cd663b1c6c373961e638d8039fc3c073de60e6c39b607b0f83ce1d3ce0d87cc70de46b000
  decide +kernel

theorem part_llrlrlrrrlrrlrlrr : start.l.l.r.l.r.l.r.r.r.l.r.r.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.l.r.l.r.r (by decide +kernel) part_llrlrlrrrlrrlrlrrl part_llrlrlrrrlrrlrlrrr

theorem part_llrlrlrrrlrrlrlr : start.l.l.r.l.r.l.r.r.r.l.r.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.l.r.l.r (by decide +kernel) part_llrlrlrrrlrrlrlrl part_llrlrlrrrlrrlrlrr

theorem part_llrlrlrrrlrrlrl : start.l.l.r.l.r.l.r.r.r.l.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.l.r.l (by decide +kernel) part_llrlrlrrrlrrlrll part_llrlrlrrrlrrlrlr

theorem part_llrlrlrrrlrrlrr : start.l.l.r.l.r.l.r.r.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x7e71ce1ec38e701f36366c39b1b3601f1c7363639c6d03b9c36e0d65b34d01f3e0e70e7cc1e380f9c7361eae43c39b00f9c731ce39c07b8786cd8d6366c6b400
  decide +kernel

theorem part_llrlrlrrrlrrlr : start.l.l.r.l.r.l.r.r.r.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.l.r (by decide +kernel) part_llrlrlrrrlrrlrl part_llrlrlrrrlrrlrr

theorem part_llrlrlrrrlrrl : start.l.l.r.l.r.l.r.r.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.l (by decide +kernel) part_llrlrlrrrlrrll part_llrlrlrrrlrrlr

theorem part_llrlrlrrrlrrrllll : start.l.l.r.l.r.l.r.r.r.l.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x7b0f83d8ec0fc3c1dcc6cf1b21bb1c36770d603e1c6cd8d9ac366c6cd9680397b0f81bce3761bc0e7a1f360dd803e272e6c6d93721f0d8e761b6400dcf06ee07c71e3c0f871f0ec1b4da36c6d990d9b1b36806ec760db8dc0ee1e1ec3d81cb66c6cd9686cf18d9b8cd903d87706cd8d9b0d9b1b35800f3a1e741ad8e8e91e38d9b0e71b360d1ec783d8ec0d9b1ad86b63a0dce3a760763c366c1ad2c1b3670d5b26ccd90d9b1ad35a834d5a9b2d91ab6586b5a3a136746cec1ccd37193b1e1e31adc36c341b3670d96c9b3399074b1b33c64e99a763c239996a6cf0e62d64356a6cb646ab6583079c3b0d371ad873a13d3a1e7074b1ce366c371ad830d9b1ad1ad25d2c9b3635a6ad4366c6b4335ad1d1d240
  decide +kernel

theorem part_llrlrlrrrlrrrlllr : start.l.l.r.l.r.l.r.r.r.l.r.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1dc3b0dc6c3ce1e7078ec39e03d3a1b35a36a1ec760e91b671b3836ccd9c0d9b1b46d21ec760d9b1b361ab6683d8ec1ad68e836ce8d9ce06d9c6ce81b4d6a356ad0d6c7403d8e366c3b8761b3606db361bb036d9c376037269ab1b71372365c9a80
  decide +kernel

theorem part_llrlrlrrrlrrrlll : start.l.l.r.l.r.l.r.r.r.l.r.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.r.l.l.l (by decide +kernel) part_llrlrlrrrlrrrllll part_llrlrlrrrlrrrlllr

theorem part_llrlrlrrrlrrrllr : start.l.l.r.l.r.l.r.r.r.l.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x7b1d86cd8763b0d9b036d9b0de0773b06d9b01b4d358db26e46cb340f38d9a39c6cd81d9b0ee70d8359a6d34d603d87b06e706f1c3ad8d9b0db1b360763c369ac6b636680770f0f61ec0de71b361ce366c079c3c5b38d9b0d9b1b36007c370ec763c39c366c6cd86cd9a037386e1dc8f173b06cd8d9b43669b3600738d3c6cd8735b04e71ad2c738d9b0dc6cd834366c6cda1b363685ad8e3926cd98d6a6ad90d9b1b35a0cda6b51ad586b63843c65e32763c339ad87846d2cb5366c6d1b4972c80
  decide +kernel

theorem part_llrlrlrrrlrrrll : start.l.l.r.l.r.l.r.r.r.l.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.r.l.l (by decide +kernel) part_llrlrlrrrlrrrlll part_llrlrlrrrlrrrllr

theorem part_llrlrlrrrlrrrlr : start.l.l.r.l.r.l.r.r.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6b738e8e6c741b66738e0367ce1c793879c3ce0ecda8740db363a366c7600
  decide +kernel

theorem part_llrlrlrrrlrrrl : start.l.l.r.l.r.l.r.r.r.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.r.l (by decide +kernel) part_llrlrlrrrlrrrll part_llrlrlrrrlrrrlr

theorem part_llrlrlrrrlrrrrlllll : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1ec783669b361ab660f63b06ad9a3a0e71b36399cc1d49d8ec366c6cd830f26cd8d9b0d9ac6b35a07b1d8366c6cd86ad9a079c7386e3d8703666b351b50f1e1b36399cc1b520d9cd1cce706b4f168ec6731b362f10749b36366b0d66b1ad35a0c6b4d68f169ce2d0d666cad4c2d666b4d46d44738f870e71ec3e03a7387631ad9b0cd9b84766d83a7383ce1b49b366c30356b4d1d0e6734738e6c1ccd36c5a3b19e31b370b6c41d237276276b0b9c47663a723b3866b5b086cd632d9936367196cd6326b3819ad35a3b19c9b362d0e5666e32cc20
  decide +kernel

theorem part_llrlrlrrrlrrrrllllr : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1ee1c3cf8c3e8f00fc3877670ecd81e63b839ce307e38766c0de70799cc3580f16cec6b83b1c6ce2e6c436766c3b81dc3b0f1c66cd8803c5f8781bf2e7039e670e0f46f3398079d9b0ed81e70ec39673c306f8f0766c0f279c1cf19800
  decide +kernel

theorem part_llrlrlrrrlrrrrllll : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.l.l (by decide +kernel) part_llrlrlrrrlrrrrlllll part_llrlrlrrrlrrrrllllr

theorem part_llrlrlrrrlrrrrlllrll : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1cf61ec0fad80ece70766c1dc63b1c8767339c0ecc75b180d69a6cd8b64e561ab6439c78e1b8f61e06dc3c63ce8673623b3706e70798e4f3a181ab598e0ecda1d91b4f3847b0ee35a0ecc74d074ce71ad13665c3a74c6d81d26cf13b616e23b26d1e70bb610e6c65b29b1ce366c2e6c64e60c3c5f23ccc3e06b9c2d9b84d665ca3a66cd9c26b2d6c6435a5666b32e3606cf987b037b3700ecd9c1d9b60766c63ce1b4875cc6cd9b03b38c766c6037169a9b36c2e71369586ad981eb0eb35a60f583b347391d8e0d96cc63b8d687661e4d3b3861d6ce0f38d6c0ec79341ae4ce7193670ec6b931ad81d20
  decide +kernel

theorem part_llrlrlrrrlrrrrlllrlr : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1d9b1b3986cd68d9e2d036cd8d9b0d9a6b3580f3d87c0dcf601b358d9ad0d572b4d0771ce1b8f870365b347503b39c39f0e0e6762f11e70e3676206d9b1b3986b35a369e2d01f18d9b473368762d94d8ec5ad689b03b3dc1f037a3dc01b358d9ad0d65b32d4d00
  decide +kernel

theorem part_llrlrlrrrlrrrrlllrl : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.l.r.l (by decide +kernel) part_llrlrlrrrlrrrrlllrll part_llrlrlrrrlrrrrlllrlr

theorem part_llrlrlrrrlrrrrlllrr : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x77e61bb38766c073d9c00fa0
  decide +kernel

theorem part_llrlrlrrrlrrrrlllr : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.l.r (by decide +kernel) part_llrlrlrrrlrrrrlllrl part_llrlrlrrrlrrrrlllrr

theorem part_llrlrlrrrlrrrrlll : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.l (by decide +kernel) part_llrlrlrrrlrrrrllll part_llrlrlrrrlrrrrlllr

theorem part_llrlrlrrrlrrrrllrl : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x79d0f383b1db41e3c0f4e87a741d8ec36746cec0ec6dad00f63b06cd8d9b0d99b3606ec760d9ad86b506e71ce1e39c0dce3a39c76035a6ad91ab365a86cda35a81d9cc7336703d8d87b1d81b335366c6cd03ad8d9cc1e70f383666ccd40eec3e1c39ec3e01cb9b1d87638f8701ab64d9a78c8e65aa7363c2d99c90d69ab51ab365a00
  decide +kernel

theorem part_llrlrlrrrlrrrrllrr : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1e4f3a0d6cec39c7981d8f0d9d1b3b00f9c1e71ec3c1b8f61ec03c66cec39c7c600f3398e71b360770f0d9c6cd1b36366c0766c7336703d8e1ec7607334d9b1b3407f07839a72d1e38ec5e21b62e4d95a8d9b85cd89b8d68b671036e3e1c3d1ec3e01b358d69ad0d69a78b4e5601ce39c3761b360ee1e1b66c6cd86d8d681e6c3e0ecd8d9b0d9b1b3600e71cc78e39c1e363b1dc1b8e8e43e1cc74f38366c6b61b8c03a76c38e9c9d88ecdd079b076c743b1c835b19b3709ccd68b71b4475a4d731a35a5ce366c207d1ec3d81f603669cb47c363b19e21b62e4d95a366d85cd89b635a2d9400
  decide +kernel

theorem part_llrlrlrrrlrrrrllr : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.r (by decide +kernel) part_llrlrlrrrlrrrrllrl part_llrlrlrrrlrrrrllrr

theorem part_llrlrlrrrlrrrrll : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.l (by decide +kernel) part_llrlrlrrrlrrrrlll part_llrlrlrrrlrrrrllr

theorem part_llrlrlrrrlrrrrlrll : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x7cc77036ce8dd037b0f81d9cc6cdc5b21cec783c66b37103e1e1b363672c366c6cd97200f63c1dd1e701f870eec783a71da39c43e70ec1bb0ecd8701e2d9b1b365c86cec6399ce2d9003d8ec1d27a760c763c366c6cd82e746ad9a11ec78365b34750f63b07523c71b36366c19d8ec366c6cd821b36366c3669acd60b669b361ad44d5b31c5d28d9b1b3986b4d68d69cb419b36366c3669acd609acd635a6b4356acc2d5b347440
  decide +kernel

theorem part_llrlrlrrrlrrrrlrlr : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1f87837b1cece1da073e70ecd803f18d9cd90f4f06ced1e003bbe5ce03e81ee873b61e07379c3ad8003b36366c356cd07c70d5b34750766c6ce60da9396cd8d9b061d9b1b361b34d9ad03c9b36366c356cd03b3c70e73c06ccd9a8da8766c6ce7035a906ce63673839a78b47363b17620e9366c6cd86b35a35a6b418da78b4733b178872b4d366d1729ab05acd4d69ad0d5acc23678e1cf61f01e6c38f2727708ecdb079b076c63cc7206ab5a68e86ce6399ce0d9a762e478e63b867620ea474e3cc5d88eb68791b4f384399ab616e3689ad2b51d9c339c6cd84d9b196b6320cd69e2d1cd3b85e21b2b4d371ad16ca6ad040
  decide +kernel

theorem part_llrlrlrrrlrrrrlrl : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.r.l (by decide +kernel) part_llrlrlrrrlrrrrlrll part_llrlrlrrrlrrrrlrlr

theorem part_llrlrlrrrlrrrrlrr : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1dc3b0f1d873c0f3879c1e3c3671b3a0ec76c03b4d6c1d8ec356cc1db43b1d875079cc739c0db38d9d0369ad46ab65a1b363a0766c6ce60f387707334d9c6b03ad366c1d8f30d5b340f39c3ce06e71d86e39c06ad4e66c8d96a78cb964366b51ab5600ec761d8e1dc3b0f1e1b079c35ad1d0f4e87236ccdc1b666cc1ad8e8e90f4ec1ad366c35b307b1d836c706d9c6ce60db38d9c0d9b46b561ad8e00
  decide +kernel

theorem part_llrlrlrrrlrrrrlr : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.r (by decide +kernel) part_llrlrlrrrlrrrrlrl part_llrlrlrrrlrrrrlrr

theorem part_llrlrlrrrlrrrrl : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.l (by decide +kernel) part_llrlrlrrrlrrrrll part_llrlrlrrrlrrrrlr

theorem part_llrlrlrrrlrrrrr : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1cf70ec3d5b21e0f31dc1ecd366c0f5a8079c79387638eba87403e9f3636c0763d69b3407dc703b87b3639b001af63dac0e7983ce1eb4d9b01d8eb5ad000
  decide +kernel

theorem part_llrlrlrrrlrrrr : start.l.l.r.l.r.l.r.r.r.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.r.r (by decide +kernel) part_llrlrlrrrlrrrrl part_llrlrlrrrlrrrrr

theorem part_llrlrlrrrlrrr : start.l.l.r.l.r.l.r.r.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r.r (by decide +kernel) part_llrlrlrrrlrrrl part_llrlrlrrrlrrrr

theorem part_llrlrlrrrlrr : start.l.l.r.l.r.l.r.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.r (by decide +kernel) part_llrlrlrrrlrrl part_llrlrlrrrlrrr

theorem part_llrlrlrrrlr : start.l.l.r.l.r.l.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r (by decide +kernel) part_llrlrlrrrlrl part_llrlrlrrrlrr

theorem part_llrlrlrrrl : start.l.l.r.l.r.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l (by decide +kernel) part_llrlrlrrrll part_llrlrlrrrlr

theorem part_llrlrlrrrr : start.l.l.r.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b3639c738738e704d9b1ce39c39c7382366c738d8e71ce09b36399a738d84366c738e70e671ce09b3639c738738e7046cd8e71ce1ce39c1366c738e639c73820
  decide +kernel

theorem part_llrlrlrrr : start.l.l.r.l.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r (by decide +kernel) part_llrlrlrrrl part_llrlrlrrrr

theorem part_llrlrlrr : start.l.l.r.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r (by decide +kernel) part_llrlrlrrl part_llrlrlrrr

theorem part_llrlrlr : start.l.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r (by decide +kernel) part_llrlrlrl part_llrlrlrr

theorem part_llrlrl : start.l.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l (by decide +kernel) part_llrlrll part_llrlrlr

theorem part_llrlrr : start.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x73398dd686c73ac360d9ad1b636c39c36c761b8f01adb1c73c1d38e9c06d8e71ce1ce39c0d738e70e71ce01ad366c369c6d386cd8d9b039cce6399cc0d69cce61b8e3670dc6c6d8d81ce71ce1ce39c00d69cce61b5cc6b98368dce39c399cc1d69836b4d686c6d69ad0d80e66c73b0d8dd86c1ce66c738d836cce71b036b986db03673361ce39c371b1b8d81d68e71ce1ce39c06d9a366c6cd8e7036c6cd8e71ce006e5a36ccd9b07546e8c6d69ad0d8dad35a1b00
  decide +kernel

theorem part_llrlr : start.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r (by decide +kernel) part_llrlrl part_llrlrr

theorem part_llrl : start.l.l.r.l.ok :=
  Work.join start.l.l.r.l (by decide +kernel) part_llrll part_llrlr

theorem part_llrrlllll : start.l.l.r.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x735d8e0f43ce3b1d81b9b3635a06b6c7439b363a740369b1ad8db05b36366c31acd98d66b0b66c51ccda6c2d9b1b3618d66c6ccd985b36286b4d9a366b42d9b1cd86359ac6cd616ce28d6c6d86cd366c16cd8d9b0c6b366359ac2d9b140dd9b0f3136b46dd841b8e2db69d0396d6d1ada039c7385669cce70acd1b8d8acd39c73856680
  decide +kernel
