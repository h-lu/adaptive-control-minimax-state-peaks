module

public import PeakReview.Proofs.MixZ23.Part0004

/-! Mixed root zero, proposed leaf ranks 21192144 through 21214463. Every instruction is checked by kernel reduction. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M0

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrrrrlrlrllrrl : start.l.l.r.l.r.r.r.r.l.r.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6cb66b135b235b26d0da5ad8a6b691ad6935a0cd9b16d8d626cd9b11b361b358d5b1b2d439b358366c1b358b59ab44d6c6cd623671b360d6c5b3635b09b366c46cd81c8e69b1b6386d36366c16cb66c4d68d6d26d0e56b629ae51cb66b135c82369b46d361ad9368da6c16b358b56a6cb518d96b35a235a5b36366c26b66c435a56cd366c2c6cb66c51ad2d5b1ab4635b358831b4e3a6371c5b4e0d6c9b46cd936d06b69368d6c9b410
  decide +kernel

theorem part_llrlrrrrlrlrllrrr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6b64d9a369a6d8396d89ad1ad939a0cd9ac5ad35689b2d9ac46cd8b5a6ad84d6cd886cd68d69b61366cd60d9b0d9ad16ad356a26cb66b4418d726d1b4e1b68d8b72706b64da35a6d835b49b46b64e682365a9ad91ad9b136c86cd936d0b5b3626d906cd8b5b1ab51396cd88b66c5b34d5b09b36366c44d9ac5ab5356a31b2d9ad116cd8b56c6ad46356cd6221d33a6369c74c365b29ad91b2d9b135b886cd8d936cd82d96ca6b9b100
  decide +kernel

theorem part_llrlrrrrlrlrllrr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.l.r.r (by decide +kernel) part_llrlrrrrlrlrllrrl part_llrlrrrrlrlrllrrr

theorem part_llrlrrrrlrlrllr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.l.r (by decide +kernel) part_llrlrrrrlrlrllrl part_llrlrrrrlrlrllrr

theorem part_llrlrrrrlrlrll : start.l.l.r.l.r.r.r.r.l.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.l (by decide +kernel) part_llrlrrrrlrlrlll part_llrlrrrrlrlrllr

theorem part_llrlrrrrlrlrlrll : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6ab54d572a3959b2b46db0ad373615a0
  decide +kernel

theorem part_llrlrrrrlrlrlrlrlllll : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x6b4d3569ad0d666ad35a0
  decide +kernel

theorem part_llrlrrrrlrlrlrlrllllrl : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6cd8d66b0d69b360cd6c6cd684d69acd86cd9b066cd9ad08d66c6b361ad35a359ac19b3635a6b426cd8d9b0d69ad1acd8335b1ad35a10d96cd86cb6619ab5a365b226cb66c365b30cd6b46cb6446b4d68d69ad0d66c6b4d6838d69ad1b36359ac135a6b46b4d686cd8d69ad071ad35a366c6b35820
  decide +kernel

theorem part_llrlrrrrlrlrlrlrllllrr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x6d363670dcc6c6d8d835cc6b9836d89c726d3936b5836b58706b36366c35a6c6b4d81ae635cc0da71d31ad3a369c1b4d8d9b0ed19ad1b4d8366c0e5a6e46e4c6d8b64d68d9a6da06e4d8b5a72d0db5871b6336c619ce63621aba668d69b46d31ad35a35a6d00ed19b361cb66c1b5ac38d9b0ec66cd81cce9c3674c1b4e4eb5836b35a1c369727346ce4ed80d69ad1b2d935c86b4d68d96c9ad90369c6b4e873369d01b36398d9b1b3835b1ad0ed19c9b4e3b186cd8d9b0d9b1b4d81ae635cc06b64e5a36c5b26d9b10e6cc6d869ada4e5c839ab5a1c726d3936b5836b58706b4d8d9b0d726b91b3936681cce98e674c0db271e31ad3a36c9c1cd362d69ad0ed866b3619ce636300
  decide +kernel

theorem part_llrlrrrrlrlrlrlrllllr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.l.l.r (by decide +kernel) part_llrlrrrrlrlrlrlrllllrl part_llrlrrrrlrlrlrlrllllrr

theorem part_llrlrrrrlrlrlrlrllll : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.l.l (by decide +kernel) part_llrlrrrrlrlrlrlrlllll part_llrlrrrrlrlrlrlrllllr

theorem part_llrlrrrrlrlrlrlrlllr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x74ce6369c74c35a6b46b4d686d36335a6b40d6b1b4ce98da746d30359b346b4dc8db35870d69b46b4dc81b669d336035a6d1b4e1b362d69b41ccd8d6c37266c73360d6c6b41b34e66c36716b4e86cd8b66c41d336369c74c35a6b46b4da1b4d8cd69ad036a6d33a635a746d300db1b619b636c31b6368cdb1b461b36366c3366c6cd86366c6cd866cd8d9b0c1b6368cda6c6366c66cd8c366c6cd866cd8d9b0c6cd8d9b0cd9b1b36180e56a6b946d362e714e716cd886b4e8e65ca9ad9c40
  decide +kernel

theorem part_llrlrrrrlrlrlrlrlll : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.l (by decide +kernel) part_llrlrrrrlrlrlrlrllll part_llrlrrrrlrlrlrlrlllr

theorem part_llrlrrrrlrlrlrlrllrll : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1ad35a356a9ab50d69ad1ab5356a0
  decide +kernel

theorem part_llrlrrrrlrlrlrlrllrlrl : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6b358d69ad0d99ad35a0cd69ad1b2d684d66b1ad35a1b335a6b419ad35a365ad08d69ad1ab3561ad35a359ab419ad35a35ac6b609ad35a3566ac35a6b46ad3568335a6b46b35366c10d99b631b2d98672d9397226ccd9b18d99ad30cd96b26cb6446b4d68d69ad0db19ad35a0cd6b1ad61b2d6b04d69ad1ab4d5a86cd8d8d69ad06c6b358d66b0d6c5acd6820
  decide +kernel

theorem part_llrlrrrrlrlrlrlrllrlrrll : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6d9b0ec3b13671d68763835a9ad91ad9366cc1b35a35a6d035a746ce2d3968738d69d03726b6391b4d36b581b4dc8d9b4d06e362d359b46732399cc5a9b363366c43569aad46e38b4d66c673883671b361b36700ed1c6ccd98dc7381cd9b0db81b5b0e366c6ccd9c0ec673398d9b380794e396cd89da740e6794f206d34dad60ed18d9789cd9b11cd66b43b40d9b16c9b335b11b3364e6721ccb64d99b388d6c66c9b3369035a6d1ad36686d3a35a6d00
  decide +kernel

theorem part_llrlrrrrlrlrlrlrllrlrrlr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1b4db48db361e0da6d1b3b40d9ad1ad35b21b36366b40e71ad35a1b39c0da6d1cb67321d9c366cd835b59ac06b635a8e6c6b5a06cd68d66cb4366c6cd681b8db4366d80dad61c726d3c8ec61ad368da6d0d9b1b3681b4e8d69b4399b4e81adb32397235b1d86d66b40e5b26bb11aec8d9c8356a732e646ce2d9366c66cd886b4d68d5a9ccb99035a6d1ad35a1ce35a6d00
  decide +kernel

theorem part_llrlrrrrlrlrlrlrllrlrrl : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.r.l.r.r.l (by decide +kernel) part_llrlrrrrlrlrlrlrllrlrrll part_llrlrrrrlrlrlrlrllrlrrlr

theorem part_llrlrrrrlrlrlrlrllrlrrrl : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x7359b0f4366c6cd86cd8d9b036b46d361cdb0366d361d6c1b36366c366c6cd81b5ac38d9b1b361b36366c03969d86d368d36d3681d38e669d9c0369a6d6b0768c6b4b9369a39acd687681b362d35b19b234da56ca732e50d9b169acd633646c6b62d3699b2340e5cd89b62e46b62e4e6b621b62d6c6cd84d736239736c26d8b906d6b0e34da69b5ac1da30d69b1b361cb4d68d69b0399d31cce980
  decide +kernel

theorem part_llrlrrrrlrlrlrlrllrlrrrr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x7369ac3ad83ad8639726d6c46d9b0ec0d96c9ad91b335c4d9b306b4d6a356a6b640d69b46b4e71a1b4e35a6d03c5cd709ad8bb11ad8b9369b3621d8b5a6c4e5cd9b08e5cd689b358e41b362d35a6d16c8d9b169ccdc33643569aad46cd8b4d66d19b20d66cd86cd9c036cd871b36366c1b36c70db06d9b0ec399b1b360eb61c738e70e71ce01b4e399a750e99b4e81ad63936b5836b5870d6c5b689b4e46d8d36b580d6c5a6cb46d2e4d68738b64d96c8d9b19b26e2d9035a71ad3686b4e35a6d00
  decide +kernel

theorem part_llrlrrrrlrlrlrlrllrlrrr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.r.l.r.r.r (by decide +kernel) part_llrlrrrrlrlrlrlrllrlrrrl part_llrlrrrrlrlrlrlrllrlrrrr

theorem part_llrlrrrrlrlrlrlrllrlrr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.r.l.r.r (by decide +kernel) part_llrlrrrrlrlrlrlrllrlrrl part_llrlrrrrlrlrlrlrllrlrrr

theorem part_llrlrrrrlrlrlrlrllrlr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.r.l.r (by decide +kernel) part_llrlrrrrlrlrlrlrllrlrl part_llrlrrrrlrlrlrlrllrlrr

theorem part_llrlrrrrlrlrlrlrllrl : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.r.l (by decide +kernel) part_llrlrrrrlrlrlrlrllrll part_llrlrrrrlrlrlrlrllrlr

theorem part_llrlrrrrlrlrlrlrllrrl : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1ab994d5a8da715ad8db0a738ad9b1435a9ad1ab994d72a0
  decide +kernel

theorem part_llrlrrrrlrlrlrlrllrrrl : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b36366c3666cd836366cd86cd9b06366cd86cd9b06c6cd9b0d9b360c366c6b4da1b36366c1ce1b3635a6b4366c6cda0e1b36369b0d9b1b360e70d9b1ad35a1b36369b070366d86cb61a6cdb0e5b0c6cd9b0d96cc36366cc6cb5861b36366c366e0e6366c6cd86cdb068d9b1b361b36366c1b1b36366c366c6cd683980
  decide +kernel

theorem part_llrlrrrrlrlrlrlrllrrrr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6b4d68d969b690d9b19ad35a0ed1c726d3b0ec61b36369b0d9b1b36073369d0d9cc0dc9c731ad3a37261b4d8cd6c9ad0db31b466d8d8d036b627876386b4db236c9c1cb673135b48e5b36709b4b6439b3473686c72d9cc4d9b16d206ae5a3969b646d9b13c1b62d935a36726d900d6c6cd86cd8d6c1b398d6c1b538e4da7474e0d9b1b361b6366c0d9b4e1b3606b4da369d0d9b16b4da0ec66cd872d9b074e36c399b606ce635b01ad368da7435a6b46b4da0ec71b35a1b1b6636c361d8e39b0d8f19b361b03a669b4e3986b64e5a365c9b66c4369b19ad35a00
  decide +kernel

theorem part_llrlrrrrlrlrlrlrllrrr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.r.r.r (by decide +kernel) part_llrlrrrrlrlrlrlrllrrrl part_llrlrrrrlrlrlrlrllrrrr

theorem part_llrlrrrrlrlrlrlrllrr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.r.r (by decide +kernel) part_llrlrrrrlrlrlrlrllrrl part_llrlrrrrlrlrlrlrllrrr

theorem part_llrlrrrrlrlrlrlrllr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.r (by decide +kernel) part_llrlrrrrlrlrlrlrllrl part_llrlrrrrlrlrlrlrllrr

theorem part_llrlrrrrlrlrlrlrll : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.l (by decide +kernel) part_llrlrrrrlrlrlrlrlll part_llrlrrrrlrlrlrlrllr

theorem part_llrlrrrrlrlrlrlrlrl : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1ad38d5a9ad4399ad35a0d95b34a6cad994366b4e86ce61ccd69ad0d9ad3680
  decide +kernel

theorem part_llrlrrrrlrlrlrlrlrrlll : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6b4d68b5a6b44d69ad16b4d688d9b1b3619b36366c26cd8d9b0cd9b1b3610d9b196cd8c9b3632d9b191b2d8d96c8cd6c6b644d96c6cb6466b635b220
  decide +kernel

theorem part_llrlrrrrlrlrlrlrlrrllrl : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1b4da369c35a6d1b4e8366c6cd86cd8d9b035a9ad474da35d06cda3635a9ad06cd8d9b0d9b1b3603966d3391b34d9b0d9a6cd81ad368da70d9b1a6b4da0d9b1b361b36366c036731b361b368e6d06d368d9b1ad80f26726d3a3b186cd8d9b0d9b1b36073369c367306ba8da35c6e90d6a6b91ae8da0d66c6b4d686cd8d66b40d9c6b36873359b406b63670e5b1ad835cc6b60da71e26b4f236d2706cd8d9b0d9b1b3606ce6367300
  decide +kernel

theorem part_llrlrrrrlrlrlrlrlrrllrr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6e4ce4da747930d9b1b361b36366c0d9cc6ce60d6c9ad1d2f0da1cb535a35b46b41b36366c366c6cd81ccd9c366ce035b1b3872d8d6c1ad8d6c1b4e39369d1b4e0d9b1b361ad366c0d9cc6b603c5b1b4d86db0e35a3c5ad0733a6367306ce3b43b618e9726d1ce3b0359b1ad361acd8d69ad03671acda1ccd67406ce34d9b1b3835b1b43c59b4e3c46cd8d9b0d69b3606b4d680
  decide +kernel

theorem part_llrlrrrrlrlrlrlrlrrllr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.r.r.l.l.r (by decide +kernel) part_llrlrrrrlrlrlrlrlrrllrl part_llrlrrrrlrlrlrlrlrrllrr

theorem part_llrlrrrrlrlrlrlrlrrll : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.r.r.l.l (by decide +kernel) part_llrlrrrrlrlrlrlrlrrlll part_llrlrrrrlrlrlrlrlrrllr

theorem part_llrlrrrrlrlrlrlrlrrlr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6d38e98d9c5b4e0e5b1ad874cd8e5b06b4da0d5b346ccb698d9c5b320d69d3346cd8b5a74366c5b3621b99a6d33980d9b1cc6b6366c1ad35a1d334da71cc366cd1b3668366c6b607336399730d66ce1cb636c1b4d81b4e3a636716d38396c6cd874cd8d6c1ad368356b46d38da6366c5b4e00d6c6b6466b635a26b635a335b1ad186cd8d9b0cd9b1b3618d9b1b3619b36366c306cd8ccd9b19366c666cd8cc365b1b2d919ab6356c8c6cb6365b2335b1ad9180
  decide +kernel

theorem part_llrlrrrrlrlrlrlrlrrl : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.r.r.l (by decide +kernel) part_llrlrrrrlrlrlrlrlrrll part_llrlrrrrlrlrlrlrlrrlr

theorem part_llrlrrrrlrlrlrlrlrrrll : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1ad935c8b69b44d6c9ad45ad35a2366b46cd685cd8d9b09b358d9b0cd9b1b3610e656a9b3632d9c6472da35c8b5b1b44d96c6cb6466b635b220
  decide +kernel

theorem part_llrlrrrrlrlrlrlrlrrrlrl : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd68d9b0d99b60d9b1cd835b1b361b8db06cd8e6c0d69ad1acda1ad8d35a6b41b6366c369b606b4d68d69b35836c6c6b4d68369ad86cdb00e6d1b1b4e369c1b2d9396c8da6b473680d9ac6cdc1b35a366b06d8d9b0d9b606e35b0e6e06cd68d69b4d60d9ad1b36836c6cd86cda0d6c6d87363701b4da36d270d69b46d3c8366b46b35a1b36366c0e71ad3686ce70369ac74da1d8d9cc39d9c06b4d6a39b1d3681b36366b4366c6cd81ad8d9b0dc6b600
  decide +kernel

theorem part_llrlrrrrlrlrlrlrlrrrlrrl : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1ae9368d9c9d9ac0d69ae472e4e6835a6ad46ad4d97321b35a35a6ad41b366c366c0d9a6ce346d98d9b1cc1b1cd9c2d6c6c4ec5b4d9b086b5366cc3635a7331d8d67306c1acd68d59b2d0d9b1b35a0da6cd86cdb00dad89e1d89ad36d236cd61c1ad368d69b4359ac6b4da06d38d69b4399ad3a072d9b384da5d88d6c5b689b390e9b34739b06c72e6ce13a5d8835a6b46cb4d9686b4d68d5a9b2d41b366c366ce00
  decide +kernel

theorem part_llrlrrrrlrlrlrlrlrrrlrrr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1ad35a39b1ae835a6b46cd7035b1b361b4db0371ad8737035a6b3586ad4d69b2d06b4d68d69ad06d8d9b0d9b606cd8db0d9b1b6035c9b46e3c86b4d7235d1b41b36359ac366c6cd6073369b0d9b4e06cb56396ccc37386cb9878d9b035b1ab586d358e9b340d9b1b361b36366c0d66b61b35b00
  decide +kernel

theorem part_llrlrrrrlrlrlrlrlrrrlrr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.r.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.r.r.r.l.r.r (by decide +kernel) part_llrlrrrrlrlrlrlrlrrrlrrl part_llrlrrrrlrlrlrlrlrrrlrrr

theorem part_llrlrrrrlrlrlrlrlrrrlr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.r.r.r.l.r (by decide +kernel) part_llrlrrrrlrlrlrlrlrrrlrl part_llrlrrrrlrlrlrlrlrrrlrr

theorem part_llrlrrrrlrlrlrlrlrrrl : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.r.r.r.l (by decide +kernel) part_llrlrrrrlrlrlrlrlrrrll part_llrlrrrrlrlrlrlrlrrrlr

theorem part_llrlrrrrlrlrlrlrlrrrrl : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6cb66396c8ce5b26b644d96cc6cb6466cb64d96c8c366c6cd86d8d9b066b4d9b0d9b360c6cd8d9b0d9b1b360cd66cd86cd9b060dc6c666ce3273639b0e6336c6e1a61b2db0e5b23365b61cb918d99b361b2d9866cb66c365b30c0
  decide +kernel

theorem part_llrlrrrrlrlrlrlrlrrrrr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6b366366e1b360d9ce1b360da7474e1b4da369c1b36366d0db1ad81b39b4366c0d9b1a6b636706ce635b074cd369c730d9b1b361ad8d9b036731b3980d9b1cc6b6366c1b3a6366c1e4e39369d1d8c366d1b4d86cd8d9b0399b4e86ce606d38e98d69b46d38396c6d361d8cd9a396cd06ce635b00d66cd1b36366c1b368d9b43666e0d9b1b3606d4da6d86cd83a71c9b38e61b36366c36c6d806d8e35b26b4369c6cd8db01ad6366c7360d9b1b60e9c72738e61b6366c366d81b39c366c0d9b1a6cd8d9c1b3635b07333a71c8d9b1b361b6366c0d9ce1b3600
  decide +kernel

theorem part_llrlrrrrlrlrlrlrlrrrr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.r.r.r.r (by decide +kernel) part_llrlrrrrlrlrlrlrlrrrrl part_llrlrrrrlrlrlrlrlrrrrr

theorem part_llrlrrrrlrlrlrlrlrrr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.r.r.r (by decide +kernel) part_llrlrrrrlrlrlrlrlrrrl part_llrlrrrrlrlrlrlrlrrrr

theorem part_llrlrrrrlrlrlrlrlrr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.r.r (by decide +kernel) part_llrlrrrrlrlrlrlrlrrl part_llrlrrrrlrlrlrlrlrrr

theorem part_llrlrrrrlrlrlrlrlr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.r (by decide +kernel) part_llrlrrrrlrlrlrlrlrl part_llrlrrrrlrlrlrlrlrr

theorem part_llrlrrrrlrlrlrlrl : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.l (by decide +kernel) part_llrlrrrrlrlrlrlrll part_llrlrrrrlrlrlrlrlr

theorem part_llrlrrrrlrlrlrlrrlll : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1ad368da635a6b46b4da0d59d2cd618d673346d3398d9b16d380d66d3346b4d8d98d69ad1ad3606d673340d9b1b361e2d6369b06d3686d334d9a746e30d69ad1ad35a0d9b06b4e398d69b46b4e0d66cd872cd861ad368da635a6b46b4da0d65ad35a1e2d8b66c43573346b4e398d69b46b4e00db169b62d1b62d36c5a1b366c2e4d9b45c8d9b361726cd9b0b9036c6d0
  decide +kernel

theorem part_llrlrrrrlrlrlrlrrllr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6d38d9c35a6d1b4e8366c359ad1acd86b4d68d66b41b60d9a7339871acd8d98d66d1acd830d99cc6ce3661b1b36366366c6cd831ace668cd9a6ccd9860da71d31b4e369c1ad35a35a6b4399b19ad4d681acd68da746d386ce2d69d01ad35a366c35a6d1b3606b3a3670d66d1ace8366d8366b1b3586b4d6366b06cd8399b1cce986e1acda366359b46b3683603699b3634da1b4cd9c69b40
  decide +kernel

theorem part_llrlrrrrlrlrlrlrrll : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.r.l.l (by decide +kernel) part_llrlrrrrlrlrlrlrrlll part_llrlrrrrlrlrlrlrrllr

theorem part_llrlrrrrlrlrlrlrrlrll : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6cd69a366b4d0
  decide +kernel

theorem part_llrlrrrrlrlrlrlrrlrlrl : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6b4d68d66b1acd60b66c4d69ad1ab5359ac16cd88d69ad1b36366c16cd89ad35a366c6cd82d9b10d696b3586b4b66c616b635a26b4b59ac35a5b362335a6b446b358d66b0d69ad1ad35a0cd9b1ad35a1359ac6b361ad35a35a6b419b3635a6b420
  decide +kernel

theorem part_llrlrrrrlrlrlrlrrlrlrrl : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6d6cc38e4da6cd875ac1d6b0e0d69ad1ad361b2d935c8e6726cd039c69d1b4da34da1b4e8da7469b40d9ac727359ad06d5ac3c1adb44d6b1c8d6b1a6d6b01b362d36c5a36c5c9cb90d95a6e2b51acd68b64d6b16c835a6b40e5cc9ad1ad35a1b35ac6c39cc3397326b62d06d6b0e3935ac69b6b06dac30d9b1b361acd8d66c0d731ae60365d326b646cd8b64da687366c35ac7360f1d3834f173626cd8b641b5ac38e4d69a6d6b06da30d69b16b4d686cb4d68b5a6b441b4d368db4635b1726d346d34dc0da6c5ad35a1b6a33666cc339a6c40
  decide +kernel

theorem part_llrlrrrrlrlrlrlrrlrlrrr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1b3936335a72d0dad61c6cd8cd9b1866ce63630dad61c726b58d36b5836b58706b362d9b1359ac5acd883969b91b931ad3968e5a6d072d8b66c4db466b45cb620e969b91ba4e1ad4e5a36a69b681cb59a8d66b436d61c72d3961cb59ac06b372668d69b46d31ad35a35a6d00
  decide +kernel

theorem part_llrlrrrrlrlrlrlrrlrlrr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.r.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.r.l.r.l.r.r (by decide +kernel) part_llrlrrrrlrlrlrlrrlrlrrl part_llrlrrrrlrlrlrlrrlrlrrr

theorem part_llrlrrrrlrlrlrlrrlrlr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.r.l.r.l.r (by decide +kernel) part_llrlrrrrlrlrlrlrrlrlrl part_llrlrrrrlrlrlrlrrlrlrr

theorem part_llrlrrrrlrlrlrlrrlrl : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.r.l.r.l (by decide +kernel) part_llrlrrrrlrlrlrlrrlrll part_llrlrrrrlrlrlrlrrlrlr

theorem part_llrlrrrrlrlrlrlrrlrrl : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b362d4d68d9b45a9b362d43996a6b46d368b94d9b16a0
  decide +kernel

theorem part_llrlrrrrlrlrlrlrrlrrrl : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b366c366c3366cd84d9b361b3619b366c2366c6cd86cd8d66c19b366c26cd8d9b0d9b1b360cd9b3610d9b1b3619b36366c26cd8d9b0cd9b1b3611b36366c3666cd838d69ad1acd9a18d9b1b361b366c1c6b4d68d9ad0c0
  decide +kernel

theorem part_llrlrrrrlrlrlrlrrlrrrr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x72d36c8dad89e0d69ad1ad36c8365b4d1ad46b635a1b66b0e359b0d365b5346b50399a74ce61ad35a35a7435a9cb46d2d35a0374669b5b138dd186b62cd68da66e0e5b46b62d1ad8b8e681d4e99a734e3c6035a9cb46d2d35a1b4d8cd6a72d07366c3b0d66c36b61c6cd8d9b0366cd89b686cd36686d66c3c366c6cd80e66ce86ce701b4e3a635a6d1b64e0da6c5ad939686d9368cdb1b181b34db436b35a1c365c9b5b11b366c4db03696d6391cb6472e68d6c5a1b32d66ad1ce2365b348db16d636c472d903969cce46d2d36d88e6b6270d6c9ad1b4b4db6200
  decide +kernel

theorem part_llrlrrrrlrlrlrlrrlrrr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.r.l.r.r.r (by decide +kernel) part_llrlrrrrlrlrlrlrrlrrrl part_llrlrrrrlrlrlrlrrlrrrr

theorem part_llrlrrrrlrlrlrlrrlrr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.r.l.r.r (by decide +kernel) part_llrlrrrrlrlrlrlrrlrrl part_llrlrrrrlrlrlrlrrlrrr

theorem part_llrlrrrrlrlrlrlrrlr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.r.l.r (by decide +kernel) part_llrlrrrrlrlrlrlrrlrl part_llrlrrrrlrlrlrlrrlrr

theorem part_llrlrrrrlrlrlrlrrl : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.r.l (by decide +kernel) part_llrlrrrrlrlrlrlrrll part_llrlrrrrlrlrlrlrrlr

theorem part_llrlrrrrlrlrlrlrrrll : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1b36366396c6cd835a6b4372666d3a3c986b4d68d69ad06d3683699c9b4e36986cd9b0e59b0d835a71d31ad368d69c1acd9b0f16c6b0e706b96369c731b362da700e59e4ce46cd6366cd06ce6367306d3a3d2635c9b4734ec0d9b1acd86cd8d66c0d9b31b3981b38d366c6ce0d69b43966d38e46cd68d9ad06b4d681b36398da6c6cd835c9ad0db4666cd3b43b461b36366c366c6cd81ad35a0e99c9b4e3a61b36366c3c5b1b360e700d9b1b3616d89b36366c2db11b35a366b42db1366b46cd685b621ad8d6c8b66b44d6c6b645b35a2366b46cd9b05b3626cd68d9ad0b66c40d9acc6cd660
  decide +kernel

theorem part_llrlrrrrlrlrlrlrrrlr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1ccd8da6730d9b16b4da1acb66c60da73398da71cc0d66cd1ad3a369c35a6d1ad3a0759b340d996d386ce2d991cb635b0e99b1cb60da6d06b3668d996d386ce2d99073363699cc35a6b46b4da1b36335a6b40e9d3398da71d300d9b17389b362e711b636c2d9b136c6d85b3621b362e71366c5ce236c6c5b3626d362d9b1035a6d1b38b5399686d38e56a6b40
  decide +kernel

theorem part_llrlrrrrlrlrlrlrrrl : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.r.r.l (by decide +kernel) part_llrlrrrrlrlrlrlrrrll part_llrlrrrrlrlrlrlrrrlr

theorem part_llrlrrrrlrlrlrlrrrrll : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1acd69ac366b4d60
  decide +kernel

theorem part_llrlrrrrlrlrlrlrrrrlrl : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1b3635b0b6c4d9b1ad85b6235a6b46b4d685b626b4d68d69ad0b6c435b26b645b3626b64d6c8b66b446b4d9b0d96cd82d9ad84d66cd86cb66c16cd6c20
  decide +kernel

theorem part_llrlrrrrlrlrlrlrrrrlrrll : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.r.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1b4e4eb5836b3561c3697627346cd9b13ad80d96a6b51b2dc4d6c86ad3568d973272d9035a746b4d686d38d69b40dad85ad36272e9b4472dad135ac721b3670d9ac6c3ad1ad8d9b034ec5b4e709adad106cb4d968d969b2d0d5a6ad1b362d366c5a0d9b31b3580ed199b66b0f0ec46cd8d9b0d9b1b4d81d38d69d0e66d381ad63936d236b5870d74da26d346b58e4dad60365a72d1cb4d686ad3568d9b169b2d06b4d680
  decide +kernel

theorem part_llrlrrrrlrlrlrlrrrrlrrlr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.r.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1cb693a5c8da5d9b0735b10d6a6b91aea35c8359ad1ad35a1b358d69ad03671ad3686cda70366726ce331b33366c661b3635a6d0d6c5b360db361b358d9b01acd635973330d9a9ccb46ce64d96c81b36359ac366c6cd606cd6366c0e69e1da272e4da36b62781b36369b0d9b1acd81ccda70d9ce072d998d6c8d74d6c1ae0d96ccc72d991cb66c6c8d6d90366c6b3586cd8d66b03671acd87336700
  decide +kernel

theorem part_llrlrrrrlrlrlrlrrrrlrrl : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.r.r.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.r.r.r.l.r.r.l (by decide +kernel) part_llrlrrrrlrlrlrlrrrrlrrll part_llrlrrrrlrlrlrlrrrrlrrlr

theorem part_llrlrrrrlrlrlrlrrrrlrrr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1b63936b5836b35a1c35d89b346d393ad6035a6b472d35a1ad35a3569ad0369c6b4da1ccda740da6cd86b58e1cb9b076369b0dc1b36363366c6639b16d8cc3a6b35a1b3636c1cba6d806cd8d9b0d9b1acd606b635b03b4666d3c3b11b36366c366c6cd81ccda70d9d381b4b8e68e670e5cc9cb474b8db48366c6cd86cd8d66b0366cc6cd980dad871c9b4f0eb5836b5861acd8d9b0d69ad1ad3606d38d69d0da71ad3a06b62e4e68e69e0e5cd89b4b91acd63939ad88359ac66b358c72ce58d365a72d1a06d363670ed19b361b4d835cc6b9837499a6d34db436d186cd8b5a6b4359b16cd880
  decide +kernel

theorem part_llrlrrrrlrlrlrlrrrrlrr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.r.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.r.r.r.l.r.r (by decide +kernel) part_llrlrrrrlrlrlrlrrrrlrrl part_llrlrrrrlrlrlrlrrrrlrrr

theorem part_llrlrrrrlrlrlrlrrrrlr : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.r.r.r.l.r (by decide +kernel) part_llrlrrrrlrlrlrlrrrrlrl part_llrlrrrrlrlrlrlrrrrlrr

theorem part_llrlrrrrlrlrlrlrrrrl : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.r.r.r.l (by decide +kernel) part_llrlrrrrlrlrlrlrrrrll part_llrlrrrrlrlrlrlrrrrlr

theorem part_llrlrrrrlrlrlrlrrrrrl : start.l.l.r.l.r.r.r.r.l.r.l.r.l.r.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6b535a3995ce29ab50d69b46ae54d6a0
  decide +kernel
