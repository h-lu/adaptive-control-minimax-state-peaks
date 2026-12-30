module

public import PeakReview.Proofs.MixM1.Part0003

/-! Mixed root 1, leaves 78453 through 98348 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M1

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llllllrlrlrrrrlrrrlrr : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1f383db1e10f3878e39c738739c0f306ce70e7383b46da1d8ed03d8ec1ccec700f9c72879c3ce3c18f1c763b0e7607c70f38035b4dc369b072e4e6c787363c06b666cc366c739c1b38e7381ad98e8d9b386d8079c3ce0f3879c06cd9b1b360ecd83671b638db18d6c0d9b1b361b36366c1b36366c366c7407670e5a7363c36703b38dc706cce6c35cd8399b361cdc1ce366c36e00f3879879c3ce035b36361d9b06d8dc66e31b3606ce366c3671b360d9b1b361b36366c00
  decide +kernel

theorem part_llllllrlrlrrrrlrrrlr : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.r.r.l.r (by decide +kernel) part_llllllrlrlrrrrlrrrlrl part_llllllrlrlrrrrlrrrlrr

theorem part_llllllrlrlrrrrlrrrl : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.r.r.l (by decide +kernel) part_llllllrlrlrrrrlrrrll part_llllllrlrlrrrrlrrrlr

theorem part_llllllrlrlrrrrlrrrrll : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6b3668e8d6c4d8dc6c6e3706b61ccea70c6b662d690dcb3a668ba46d46b662d6c4d6c6b474c6cd8d9b0d6c6b41ab961cb369a72236ae998ba40
  decide +kernel

theorem part_llllllrlrlrrrrlrrrrlr : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1b6370e71ce1cf0e70367386ce6c1ba38e6d86e80dc6d1e36c1ada61d98e8db61d835b06b4d99b30d9cb90d6c6b61b4e1b36366c35b1ad035a6b3586b3666cc1d2cd6c6c720371b2d1b8e6c1acce6686ce3639d86e0d6c1ae5a62e5cc4d6c6b474c6cd8d9b0e56c72b41aba66874b35b1b1c8e80f19b8de0dc6e07398e6c39cd8736c1ce6c39b3601b70e36c6d1b8da0e6c6d9b06cd73606e3366d86e0366b1d86cd8d9c366c6cd8366c6cd8d9b01b3972366b4366c6b46d346cd8d9b0d9b1ad006cdb839b839c6b1b8dd039b46d3a1cd8dc7606e339b61b80e6c69b8d686b547638db31d835a1b3366369b1b4d835a6cd8d9b035b1b4749b36366c36c6d0366c6b1b4c6ccd98d6c6b41ab699a00
  decide +kernel

theorem part_llllllrlrlrrrrlrrrrl : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.r.r.r.l (by decide +kernel) part_llllllrlrlrrrrlrrrrll part_llllllrlrlrrrrlrrrrlr

theorem part_llllllrlrlrrrrlrrrrr : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1d93671b3636c0f19b8dc371b81cdc3c3b1c371ac6e36d06cd8d9cc366c6cd80371c6cd9c36c1b3636369b1b686cd81b8e6c39b60dc6b1b8d839b46b1b8d986cd8d9b1ad0d9b39c06b598d9a9a6cd8d600f38f06dcf0f0d9b1d8079396d8d8371c6e370e6e0736c3c3738760d9a7361b363668d9b360039c6c6b986e36371b0d6c1b366c36cd839b1b366c0e99b5a3835b31ad3534d9a6cd1b4d07a06b4b5a93a71b668e1d1ea21af19cc371b8737074cec740e6c7361b1cd9b0ed0db1b606e8d8f1b0e6c7361b361e3c366c0d69ab335a6a6a0366c6ccdc70e86d8ec3670e5cc35a9accd9b1a8700
  decide +kernel

theorem part_llllllrlrlrrrrlrrrr : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.r.r.r (by decide +kernel) part_llllllrlrlrrrrlrrrrl part_llllllrlrlrrrrlrrrrr

theorem part_llllllrlrlrrrrlrrr : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.r.r (by decide +kernel) part_llllllrlrlrrrrlrrrl part_llllllrlrlrrrrlrrrr

theorem part_llllllrlrlrrrrlrr : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.r (by decide +kernel) part_llllllrlrlrrrrlrrl part_llllllrlrlrrrrlrrr

theorem part_llllllrlrlrrrrlr : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.r (by decide +kernel) part_llllllrlrlrrrrlrl part_llllllrlrlrrrrlrr

theorem part_llllllrlrlrrrrl : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.l (by decide +kernel) part_llllllrlrlrrrrll part_llllllrlrlrrrrlr

theorem part_llllllrlrlrrrrr : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1b66ec1b3703666cecd8637c1d9b0f4036738bb1d846cd5e3886ce36706cd6d1636763b0b5b44366c6cd80db36361ade4798eb606e3b1d9b006e538d9c6c3678e2e9d11b39973c21b36366c035b1d9b136cd88eb49d0ecd8d686d9b11d693ad20d6a1e66c7a4ce611e671ce384ead621b363b36366c1b66c61d698dad21d9b360db3630eb35875a41acd9a0e9b5b138e636cd89d1d6930e83ce38e71c31d9a733440
  decide +kernel

theorem part_llllllrlrlrrrr : start.l.l.l.l.l.l.r.l.r.l.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.r.r (by decide +kernel) part_llllllrlrlrrrrl part_llllllrlrlrrrrr

theorem part_llllllrlrlrrr : start.l.l.l.l.l.l.r.l.r.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.r (by decide +kernel) part_llllllrlrlrrrl part_llllllrlrlrrrr

theorem part_llllllrlrlrr : start.l.l.l.l.l.l.r.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r (by decide +kernel) part_llllllrlrlrrl part_llllllrlrlrrr

theorem part_llllllrlrlr : start.l.l.l.l.l.l.r.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r (by decide +kernel) part_llllllrlrlrl part_llllllrlrlrr

theorem part_llllllrlrl : start.l.l.l.l.l.l.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l (by decide +kernel) part_llllllrlrll part_llllllrlrlr

theorem part_llllllrlrr : start.l.l.l.l.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1b3635ac4d6c746b4d9cc4366c66ba0d9b1b33668e87339c35ac36731b3366c21b3634e99b5a40
  decide +kernel

theorem part_llllllrlr : start.l.l.l.l.l.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r (by decide +kernel) part_llllllrlrl part_llllllrlrr

theorem part_llllllrl : start.l.l.l.l.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l (by decide +kernel) part_llllllrll part_llllllrlr

theorem part_llllllrrll : start.l.l.l.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1b96cd68ec49b66c7489bc2d9b16cd8a374e705b362d9b140d6cd8b9c51b366c3978c6e7185b370a1b95371b361e663ac2dc6e141ce39c2b34e67385668dc6c5669ce39c2b340
  decide +kernel

theorem part_llllllrrlrl : start.l.l.l.l.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1b36366c35a6b42d9b1b3618d66b1b3585b3628d9b1ad86cd8d9b05b36366c31b33598d66cc2d9b14366b46d85b36370c6cd8d68b951ad35a359b0b66c6cd86366c6b616cd8a0
  decide +kernel

theorem part_llllllrrlrr : start.l.l.l.l.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1ecd86ec363d1e8378c6a73b18d40f66c1e339a731cd4e6a03ac6ccf631d31ccd076635b1ba39a3d19a03e63f0c3b1e981e9d874e81b8e374e4733a740dad1b346dc5ce2373866c1b58d9a3738b991ce34d3580e69cd86cda36d9c1b341cd8e70d5ad1ab5601ec7b1d81dba1a788de9d0cec40f63b0e9d80e78f0ee27710736c731e6c63b36301b66c5b36239999b0e6b70b66c46b58ec3b10db362d9b11b535b0d9b0d9b13c586d9b16cd88d69b46d4dad06cd86cd89b4da2f101e8e39c37366c1e33986f1b360f3867c30366c6cd86b4d68d5a6ad400
  decide +kernel

theorem part_llllllrrlr : start.l.l.l.l.l.l.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.r.l.r (by decide +kernel) part_llllllrrlrl part_llllllrrlrr

theorem part_llllllrrl : start.l.l.l.l.l.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.r.l (by decide +kernel) part_llllllrrll part_llllllrrlr

theorem part_llllllrrrll : start.l.l.l.l.l.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1ccb66c4d8e5ad26c35b389b1ad8b5a4d82d96a6cb51365b26cb6466cd8a366c6c6b4d8d9b05ad35a26cb4d96c8cd9b1435ce26c6ce2d69361b9936365b3626c16cb64d65b226cb64d96c8cd9b146b4b936359b0d65b26c6acd82d69b2d1365b26cb6466cd8a0
  decide +kernel

theorem part_llllllrrrlrlll : start.l.l.l.l.l.l.r.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6b96d9b071ad8e71e38738db1c1b360eb35886ecd838d9b1ccdb1c366d38366c1d66b1036cdc8e6d0768e36b4da078ecc6e0e70e5726ce2e46d3720dcce66668e673341d69ad01e4ee9a0f368d86d7318dad35a01ec3c370db47474e0e5d8e6c6c6c3671b2d923e686b365ad3581f0ecc83746e5c47b0f5983d1d501d3ca79476c71c8ed38d03c7835c9d86a9adb1b1b0ce57291e5a2bb146b3399a355d4a1bb1d1d16a3a39c72039c6727b0f0f1e0d96c9d2e660d5d9b0c71eb438e1ab6483d2e78cd86c1e56cd8e4d35906cb5b2d93666a0f1996b5a40738e70cda366c5b43671ce19b473398cda0d9ac6d619ce89ce29cce6399cc35a9b50ba5351d98f30ce9d13953a6731cce61d53a85ad8a74a80
  decide +kernel

theorem part_llllllrrrlrllrl : start.l.l.l.l.l.l.r.r.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1f27a0bf1c3c9f1721e9c3c5ce39c39c1db361d803e4f27881d68d764dd0e5cb6707372d40e6e07c71c9da4f236c66ad3874366ac1da600f8366736361b36366c1b63b0d68e6cd1b959ae286d4db341ad07ce31d43ad0d666a9b33543b19374cd1d9a3a85d321b38d9b46c35a6b4366c6cd85b665a9a36ccac36cd46d608ead973074d3b31cc1ad98d96ccd9b03ccd9c1d41ccd9d306b34d58d669ab06b4d68d9666c366b09ccb9c36c714e715ad368a3a731b86c6d36c3626b35a2d9b11b2d4e650e69ab5472d36535a716cc8d9aa0b9556ce2a9ab35441d6c8d6cd86e8d8d9b03669c6c6ce1b95938e43a746cb3a746c61cb56a6c394e66cd86cd61ad1ad3880
  decide +kernel

theorem part_llllllrrrlrllrr : start.l.l.l.l.l.l.r.r.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1f3877072d9a6cd1b336681d3a35b34d9a074cec70f9c1ece341d3c1ccb54e58d69b0da6b2c6b4d60366c7ce0e372c6e7183e471e3738c0d9a6cd8078b6c761b0e9c6cd8d9c0e71b1db1b61b3606cd8e6e6c1b86cd8d9a00
  decide +kernel

theorem part_llllllrrrlrllr : start.l.l.l.l.l.l.r.r.r.l.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.l.r.l.l.r (by decide +kernel) part_llllllrrrlrllrl part_llllllrrrlrllrr

theorem part_llllllrrrlrll : start.l.l.l.l.l.l.r.r.r.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.l.r.l.l (by decide +kernel) part_llllllrrrlrlll part_llllllrrrlrllr

theorem part_llllllrrrlrlr : start.l.l.l.l.l.l.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x7738e43b99a0e7a0dd386e7072d9b26b5a1ad35a23b61e1e86a1bc8ec71b326e58c0fd3870ec1f89b43d0d9b362c6cd9c583cab279540
  decide +kernel

theorem part_llllllrrrlrl : start.l.l.l.l.l.l.r.r.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.l.r.l (by decide +kernel) part_llllllrrrlrll part_llllllrrrlrlr

theorem part_llllllrrrlrrllll : start.l.l.l.l.l.l.r.r.r.l.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6cd8b68d9b168e67316d1b362da0e66b47335a85b3626a6b4d9a3a8b4d47335a8e66b42d9b1394e66c73361ad35685a6a0
  decide +kernel

theorem part_llllllrrrlrrlllrll : start.l.l.l.l.l.l.r.r.r.l.r.r.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1f9c1c3d1e0d7633a68d3951b5a6c8e83b1c9d30f47b06f6073c366c39c70d66cd1d1ad88f4e46763cc761b50dba20db361ce361b36366c366c39c738706e5c8ee1ce36355b2c0db96c40793d8e0f6387a703ce39c367381ec706b66c6b4d86d366c0f381b99b1cce60f63835ab4d5a879c0369ad1e73878723b366c3b0e43b398d9cc3986d6a6b51cc0366a6cd86d98ecc19ad35a369d09e70a6b3568d99b1b33a60cd69ad1ad35a13d146cd8db0f31cc3d0d69b474d1373453569ad1b33663666cc19ad35a35a6b42766c2872ad9a9b6616c9a35b668ed0b64d01af1c373835a6b4753a83d38666d6b0cd58d51acbb358e61986cd620
  decide +kernel

theorem part_llllllrrrlrrlllrlr : start.l.l.l.l.l.l.r.r.r.l.r.r.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x6b73836f387036678e3d1e0e71ce0d5ad1ce1986bc71e8ec1ce31e4a0f1e1d53a839e9d0f41bbc1c1e2ce9639d1d8789b358ba43b16da6d13476339b4f309b01db2790ecd9936c83b4da1d66d40ec761ce398e71ce06d8ec3659b363641dad1d683ba06d8ec3572d0da74743ba183d3876c9d07a743d4e81ce3a71e31ce39c0f63b039c6b4d8e668d9b1ad3607b1d80ec71b34e66c1e9d0738d5ab43b80366b1b34e66c19ab5a356b426a756b0b4c6ccd9ac36731cd98335a6b46b4da13ae14d6c6b4e66866ad635ac26a1aba95355ad35a2d301ad9c35ce0d66b474e83c666ba2b49e70cce71d19b8b1a86b620
  decide +kernel

theorem part_llllllrrrlrrlllrl : start.l.l.l.l.l.l.r.r.r.l.r.r.l.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.l.r.r.l.l.l.r.l (by decide +kernel) part_llllllrrrlrrlllrll part_llllllrrrlrrlllrlr

theorem part_llllllrrrlrrlllrr : start.l.l.l.l.l.l.r.r.r.l.r.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1b8eb70db06f8d9c03e4769d0f9738039c6e1731b362e46e3c2e6399cc5c8372e6635cc1d69ad0369b1da3a36c7681ad8e5cc3d35a06d8ec36760e67383ad8d6a1c1ce36c6da1b8db40e719d9b1b360366d86b9c1da38db47606b6366c6d36c0fa01b362e4d68d9b1726b62e41b9c74666c9cb334d6c78660ecd603e4f81e1ce2e6399ce1730db1ce38b981b731e3836b4d681d9b61b8395d9b1b36036c6c6da3b436d1da06cd8f1c76383ad8d9b00ece1bce36701ccec7687383671cb91d9b1b3600d9b1726cd8b91b362e4d9b1720dd4cd371b1e70668e666ce3a3341d69ad00
  decide +kernel

theorem part_llllllrrrlrrlllr : start.l.l.l.l.l.l.r.r.r.l.r.r.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.l.r.r.l.l.l.r (by decide +kernel) part_llllllrrrlrrlllrl part_llllllrrrlrrlllrr

theorem part_llllllrrrlrrlll : start.l.l.l.l.l.l.r.r.r.l.r.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.l.r.r.l.l.l (by decide +kernel) part_llllllrrrlrrllll part_llllllrrrlrrlllr

theorem part_llllllrrrlrrllr : start.l.l.l.l.l.l.r.r.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1ad3ba1c75a6b61386db360e373398e71cc3a1e6c40
  decide +kernel

theorem part_llllllrrrlrrll : start.l.l.l.l.l.l.r.r.r.l.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.l.r.r.l.l (by decide +kernel) part_llllllrrrlrrlll part_llllllrrrlrrllr

theorem part_llllllrrrlrrlrllllll : start.l.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x6d35a2cd9c731b36371c168d6ad68a35ac5b4cd69d09b4738b930db1b985ce1b3639c6c366738d82c738ad69ad146cd399b0b5b31b46b6635cc13a96b6239c5b27282d5a9ab5155ab568aa6ad4d5a8aad5a6ad1544
  decide +kernel

theorem part_llllllrrrlrrlrlllllr : start.l.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1e38e669ccd8730e69cd87361b8e3c70dc6e1b8e07669b66037387c706b58dd073636c35b1ce0e69cda1cdc39b03669b3430e71b86b58737439b0e6c6d83a71b98e81ccd8e66c2d9b386b6c9873366c366ce81d072d6a6b435ab5a0e716c83ce3634766c6e0f4c1f0f0d9a6cd1d3b0371ce1d86cd366861d9a365b38e7039d1ce1ad473639b0db1b60e674e03b4e1d9c1ad5ac350359a6a6acd3560d9a6e361b361cccd63666b066b36635a2c6cd8e566a8d66ac6b30d69ad1b363660b355aa6ad451b58e6366c366c6cd835a66b4d60d9a6cd86b584d5ac99b31cce546cd4d9a3666cc16b35359a88d9a1d698cd8d9cc7459d2a365b361b29b34d9b0d6c2d9c46cd04
  decide +kernel

theorem part_llllllrrrlrrlrlllll : start.l.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.l.l.l (by decide +kernel) part_llllllrrrlrrlrllllll part_llllllrrrlrrlrlllllr

theorem part_llllllrrrlrrlrllllr : start.l.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1b3358da747384d9a5cce6236cc9b71c439c7386cd86cd86cd8d669ab51ad35a0c6e38dc70d9b8366c35a6acd8d66ac11e2d9b0ed318e719b361ad6a6c20dad0d99b345b9c7385636b98ac3738dc2d31b99cc5608
  decide +kernel

theorem part_llllllrrrlrrlrllll : start.l.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.l.l (by decide +kernel) part_llllllrrrlrrlrlllll part_llllllrrrlrrlrllllr

theorem part_llllllrrrlrrlrlllr : start.l.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1d939635b31d368dc30e72c3c5b3639c1b2ecd18c6cdc39c366730d9c6cd369a35b061d98f163b38764c0d9b1b360d9b1ad866e9d17389a374e3a70b66c4e94372b94d1b9d1b16ce26b4a0e83749c767386e703c5b36399b360d9b1cd9a03b635cc1f1b0f0d99b46cda01be387c7076c760e5cd806ad2d36959a36c969b2b341d4abd316cd359a8d9a6a1d2e707a66c3a363a94374cd5835a1af38798e49b943798e54d8368f534a9d510
  decide +kernel

theorem part_llllllrrrlrrlrlll : start.l.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.l (by decide +kernel) part_llllllrrrlrrlrllll part_llllllrrrlrrlrlllr

theorem part_llllllrrrlrrlrllrlll : start.l.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1b359ad14d8dd2668ec59ccd366730b1ae946b5cc4ce542ea556a6b3568aae9544
  decide +kernel

theorem part_llllllrrrlrrlrllrllrll : start.l.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_llllllrrrlrrlrllrllrlrl : start.l.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1d3a35b4d86395d86d8e3a8c3575c1ab5a3c1ad2ce667385836749ccd6cc61ba3a635786cce30359a74ccd4335b4c66c6d8e2ce546ae33563566b166aca1ad3668d9b1aacd058d7166cd3668b1cc73a9634732cdb1c58e59ad28e59ad362c6c166ad8aad4e555acaa28d6c9cb5a46cd86ccd9a1b68d96b23a71b0d9b1b3606b51b2d4e94d98d5a8e66cb51b346cd36609ad358dd266b1ad0b56b3446cd50
  decide +kernel

theorem part_llllllrrrlrrlrllrllrlrr : start.l.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6ce2ec371cc6ce707463a59ad399a2c35a59b33662c73a5835761b8e356b0e86ce2cd9b1b398586b2f43999cc58e59acd98b0356b0cda6b1b366859ab68b1ab5a2cc6b592ccd1b638d6a33b1c58d9a6cd6166b68a36699b259ab52c6b52cc163999a9b35ac58d366166ad55a28dc99ab31ad1ada4f48d9a399b305ab956a626ad698a6cb30
  decide +kernel

theorem part_llllllrrrlrrlrllrllrlr : start.l.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.r.l.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.r.l.l.r.l.r (by decide +kernel) part_llllllrrrlrrlrllrllrlrl part_llllllrrrlrrlrllrllrlrr

theorem part_llllllrrrlrrlrllrllrl : start.l.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.r.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.r.l.l.r.l (by decide +kernel) part_llllllrrrlrrlrllrllrll part_llllllrrrlrrlrllrllrlr

theorem part_llllllrrrlrrlrllrllrr : start.l.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1e3c70de3835a9b836f06e1b8dc1cd8dac36b86b81ad399a1ae835cc72e619b8e398dc71b8e0b50d9a733616b6a790d730d9b36c86b6703a1ad4ba71b4e847638b9c4e9d16c83ce1e781acd9a39c1cd8e6e839bb06d8369cd873636f00e66c6e8e3983ab5a073398e7383c371b86b8e1b6370d71b81ad61a1ccd8dc730ce66ed0d86cd9c1ce3761b0e66cda06ce98359b345af263a35b31b608e71ad61b31ce2e640d59ab50
  decide +kernel

theorem part_llllllrrrlrrlrllrllr : start.l.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.r.l.l.r (by decide +kernel) part_llllllrrrlrrlrllrllrl part_llllllrrrlrrlrllrllrr

theorem part_llllllrrrlrrlrllrll : start.l.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.r.l.l (by decide +kernel) part_llllllrrrlrrlrllrlll part_llllllrrrlrrlrllrllr

theorem part_llllllrrrlrrlrllrlr : start.l.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1b335a68b66c4e968da6c731d1cce9c26cd98b5b10eb45e91b666cd85ad621acf4a1d633b36236cd8d9b0d6c366733610d791b666cc5d206b61ad8d99ab5360c6ccd5e518bd11b8ecd88dad8b670d9b1b4435d91b6671ad86ccd68839c6e586cea36d940d9b0d9b1d6c2cd4d5a8e966a74ad418d6765d21ae1ae36ad64367606b61d359ab3420cd6b16d6958da37339c2b1ba5608
  decide +kernel

theorem part_llllllrrrlrrlrllrl : start.l.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.r.l (by decide +kernel) part_llllllrrrlrrlrllrll part_llllllrrrlrrlrllrlr

theorem part_llllllrrrlrrlrllrrl : start.l.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6d6d1b6837383ae635cc1ce371b83c78dc0d69ccd1b4d6b01e70d6ce1ad9c1d303798ec1ec741e67386ce703e3707d81b8d8d9b30dc6c73366c03b361b66c3b8d83666ccda00d969a9b2d2d359a0d6ce70cd1ad72661e553a8753a2770ed8db03760d761d8f0d6b11ce33b1d860ec7b1c1bb0798d6b3688d761e38e980d669ad33586e83ad35a19b1d8e35ac4e718e9d85ce21e98cd35ab4d6899ce2e6418d99b2d744d1b336674ec26d066ae54dce2a21b668ecd0e4e535c9cb9c1d3a8f475906ec7606b4e959a8d9a6b2b35072ae66c3cc39c1d339cc9adc435ccdca0d8f32a75106d0f38673a7613686cee1d8f309b71071da7454f53a8a88
  decide +kernel

theorem part_llllllrrrlrrlrllrrrl : start.l.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6cd366c2dae8d742d9b13651b99d385ad8986dd1b85b362738a374e3a70b66c4d04
  decide +kernel

theorem part_llllllrrrlrrlrllrrrr : start.l.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6e63cc366c36746e86369acb473a635687474e3729c23c66cd876c3b431cda36366c37329e946d36860f91cb1af386a1bb360d65cc8d56d8ec359ac36c6d6841e4cdd30d791b1aecd87281b36366c1b363669e62ce946b4e716738a0c6ccdc70eb60ece367423655b370d9b0d9b0e71cc6ce610e738e706767311bc761ce86e39c1b361ccd3a66c20dd9879b4711ad9b19b361b398d6c21d93ae0f4ce708db36366c366c399cc6cd840e66cc366c766c2d353d15a8ecd85a6a75b0b4d4186e39b1ba839b8366c6cd8366c6cd9aa36cd0639b946f26d321b3b32376635b1b10738e71c1b33661b363c969a9d9c2d351ad3535a6a0c0d9b1b360
  decide +kernel

theorem part_llllllrrrlrrlrllrrr : start.l.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.r.r.r (by decide +kernel) part_llllllrrrlrrlrllrrrl part_llllllrrrlrrlrllrrrr

theorem part_llllllrrrlrrlrllrr : start.l.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.r.r (by decide +kernel) part_llllllrrrlrrlrllrrl part_llllllrrrlrrlrllrrr

theorem part_llllllrrrlrrlrllr : start.l.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.r (by decide +kernel) part_llllllrrrlrrlrllrl part_llllllrrrlrrlrllrr

theorem part_llllllrrrlrrlrll : start.l.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.l.r.r.l.r.l.l (by decide +kernel) part_llllllrrrlrrlrlll part_llllllrrrlrrlrllr

theorem part_llllllrrrlrrlrlrlllll : start.l.l.l.l.l.l.r.r.r.l.r.r.l.r.l.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x7a760f4ec0d68d738d8dd706d46cd839d1b3366c06d9a6ccd1ad6681b33666cd46ccda683666c1b36369ad0d9ad0de1abc1ce587363986e374366ac366c73603b668db360366b1ad35a1b35a1ab334d998d99a6ccd076a740da6b46b4da1b368d69ad06b34e666b075b41acd4d69a3669ad350b076c760d6d4ea0f498ec5cd8e6c366c6cd8399cc1eb4741d8b666cd1b43d21b36369ad0d9b43999cb1ccce583b4e83669acd46d8580
  decide +kernel

theorem part_llllllrrrlrrlrlrllllr : start.l.l.l.l.l.l.r.r.r.l.r.r.l.r.l.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x6f8c63ae5a1e7387835d8e6e0e70766cd86d803c793e27903c5ce8d639b81b8cdce18d9b1acd4d69a366cd01ce3c6e0e78e0d9b1b360d9ac73616d36366c730d9b39835a6b407c370e70d66b1acd839b61b8763b0e71b360e71ce06cd8d699ad31b335a60371b86d386e370db1e06b35a1acd6366b0b71b1cc6cd8e61b36398d9b1cc1b3580771c36b69839c786cd8d9b06ccb5b1d1ad35a035cd8d872ec4e5b3663606dc3c6e0e6e0d69ad0e6c6c5b8d8e71cc366c359ac00
  decide +kernel

theorem part_llllllrrrlrrlrlrllll : start.l.l.l.l.l.l.r.r.r.l.r.r.l.r.l.r.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.l.r.r.l.r.l.r.l.l.l.l (by decide +kernel) part_llllllrrrlrrlrlrlllll part_llllllrrrlrrlrlrllllr
