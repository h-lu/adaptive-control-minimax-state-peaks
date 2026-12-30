module

public import PeakReview.Proofs.MixM1.Part0034

/-! Mixed root 1, leaves 686780 through 706412 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M1

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrrrlllrlrlrlrrrrl : start.l.l.r.r.r.l.l.l.r.l.r.l.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b9c373839d9c1bb80dd8e1b9c1bce0d83cc66c766c358e7638c1b363b361c766c35037386c6cd86e70f30d9b06cd8e766c3b09bb1d84366c6f14dd3203b3661ec1d9b0e661b6c4e7706e07666cc3d0ecd86b0f47cc1cf601e2d9c63d3a1e706c3f09ad8e70d66c6ce0ec79c03e93a361d66ce1ab9c1e70f30077339c0f4366c6cd86cd8d9b035cc6d8f0e6cd86d6c07363c3c77073b03ba3741d9c6e3706ce371b801bb18e6c7873b0d9e01b3639c6c366c6cd803a6738d9b0d86e5b381b363b319d8c35c9b1cd81b366c35b360d9b1b361b36366c07670ecd83b361c39e878f40f31d473839c7387a67930763a3b603b3871d8d4738e78cc1e70cd8e71ce06b9c3668d6e26cd8399b51d9a00d66a6b350
  decide +kernel

theorem part_llrrrlllrlrlrlrrrrr : start.l.l.r.r.r.l.l.l.r.l.r.l.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6f63b07a70379c3cc0de70f381bcc79c06cd8f1da1b0d9b361b366c1e3ad8378079c3d8ec0d9b1b361b36366c03e31ec741eb60e366ce366c1b3b1d81b98dd03d8e1e9c1b66c36366c36ce1b6706f0d803696a6c6cc6b3668b4e58e966c0
  decide +kernel

theorem part_llrrrlllrlrlrlrrrr : start.l.l.r.r.r.l.l.l.r.l.r.l.r.l.r.r.r.r.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.r.l.r.l.r.r.r.r (by decide +kernel) part_llrrrlllrlrlrlrrrrl part_llrrrlllrlrlrlrrrrr

theorem part_llrrrlllrlrlrlrrr : start.l.l.r.r.r.l.l.l.r.l.r.l.r.l.r.r.r.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.r.l.r.l.r.r.r (by decide +kernel) part_llrrrlllrlrlrlrrrl part_llrrrlllrlrlrlrrrr

theorem part_llrrrlllrlrlrlrr : start.l.l.r.r.r.l.l.l.r.l.r.l.r.l.r.r.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.r.l.r.l.r.r (by decide +kernel) part_llrrrlllrlrlrlrrl part_llrrrlllrlrlrlrrr

theorem part_llrrrlllrlrlrlr : start.l.l.r.r.r.l.l.l.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.r.l.r.l.r (by decide +kernel) part_llrrrlllrlrlrlrl part_llrrrlllrlrlrlrr

theorem part_llrrrlllrlrlrl : start.l.l.r.r.r.l.l.l.r.l.r.l.r.l.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.r.l.r.l (by decide +kernel) part_llrrrlllrlrlrll part_llrrrlllrlrlrlr

theorem part_llrrrlllrlrlrrl : start.l.l.r.r.r.l.l.l.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_llrrrlllrlrlrrrl : start.l.l.r.r.r.l.l.l.r.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b9b0d8da6d0d9b361b9c1b4da0d7c63d3826bb1d84732e9c6cd87361365b366c366cd821af587135d8e88d5cd8a6cb99b361cd840d9b1b4d86cd8da6c1b9c4db235b6637309ae9d84374e26d1ad6cd86b66c135d8ec203b34d99a1db61e0dc786ce366c0e9d0e669ae4cd81d5ac3e63cc1bb1d81e70f60d9b1b361b36366c0f31e706cd8cd9b181f1c78f03c66cd8d9b079c3d8366c6cd86cd8d9b006b36680
  decide +kernel

theorem part_llrrrlllrlrlrrrr : start.l.l.r.r.r.l.l.l.r.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6cd8da6d0d9b1b4da0d763b09ba711ab66cd86cd9b04d6d9c36ce086bb1e61374e88d973366c366cd826b5b361ad9b040d99b361b3366c1b64da3763b07a74136c9b46bb1d84d74e880eb366877387b03e70f380ee1c6cd8d9b0d9b1b606e70f38366c71b363a03f30f0f61ec0733d87c0d9b1ce1b3636366c6c03669ccd075a8f63b07a741d8ec366c66cd8d9b03a746ce3367181e9d0f383b1e1b36366c366c6cd81d3a36719b38d9b006b580
  decide +kernel

theorem part_llrrrlllrlrlrrr : start.l.l.r.r.r.l.l.l.r.l.r.l.r.r.r.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.r.l.r.r.r (by decide +kernel) part_llrrrlllrlrlrrrl part_llrrrlllrlrlrrrr

theorem part_llrrrlllrlrlrr : start.l.l.r.r.r.l.l.l.r.l.r.l.r.r.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.r.l.r.r (by decide +kernel) part_llrrrlllrlrlrrl part_llrrrlllrlrlrrr

theorem part_llrrrlllrlrlr : start.l.l.r.r.r.l.l.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.r.l.r (by decide +kernel) part_llrrrlllrlrlrl part_llrrrlllrlrlrr

theorem part_llrrrlllrlrl : start.l.l.r.r.r.l.l.l.r.l.r.l.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.r.l (by decide +kernel) part_llrrrlllrlrll part_llrrrlllrlrlr

theorem part_llrrrlllrlrrl : start.l.l.r.r.r.l.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1ce36c7435d3835b1ae61b36364d9a6c86b358d6a6b5037386e46b6635b30d66a6cd435b1b61b34d680b5a6d86d4da1b4d8da6d06b74e1b436b42d69b94da86ce71ce1b04dac7616cd9b0d6cd0874e369c3a71ce0dac7616b5ce1b0dad09d38b5ad1b6104
  decide +kernel

theorem part_llrrrlllrlrrrl : start.l.l.r.r.r.l.l.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1ad35a6c366cd835a6e4d26b35a4366a6b6686b5935a8374e1b986cd98d6cd8366c6cd86cd366c0db1b61ad366c366cd806d335b361b5a1acd9b0d6cd81d8e8d6cd86d9a016d68ec359b5a0ec746ce0e9c5ae66ce1b0db9c373809cadb361dcc7043a71d63a1cba706cd8d935a6cd8356e70dce09ae9e4437c9c3b0826ce9d1ad9b0db341b36703674ceb1d0d74e02e67386b986f387613763a21b934dd8e26e990435b346d61ad936b06d63a36a741aceb1d1ad9b0db341d38dac7603674e3ac7435d380b5cc6d1acd358d6d26d0dd8e886b4db347586b361ce8da70135ae9c3721b69a16b4dd326e50d9ce39c35cc082
  decide +kernel

theorem part_llrrrlllrlrrrr : start.l.l.r.r.r.l.l.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1ad8db0d66cd86b66c0db1d86b668dac0d9b1b4da1b4d8d69b41ad935a374e86e704d69ad1b6c6d8374e821b334d99a365b8c9ab6c6c40eb1d1b5a3b074e3b1d06d3635a6d0d9b1ad35a0d69b46cec74374e09b4d8d74e1b443666d361ad369b41b36369a4d9a6b202
  decide +kernel

theorem part_llrrrlllrlrrr : start.l.l.r.r.r.l.l.l.r.l.r.r.r.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.r.r.r (by decide +kernel) part_llrrrlllrlrrrl part_llrrrlllrlrrrr

theorem part_llrrrlllrlrr : start.l.l.r.r.r.l.l.l.r.l.r.r.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.r.r (by decide +kernel) part_llrrrlllrlrrl part_llrrrlllrlrrr

theorem part_llrrrlllrlr : start.l.l.r.r.r.l.l.l.r.l.r.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.r (by decide +kernel) part_llrrrlllrlrl part_llrrrlllrlrr

theorem part_llrrrlllrl : start.l.l.r.r.r.l.l.l.r.l.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l (by decide +kernel) part_llrrrlllrll part_llrrrlllrlr

theorem part_llrrrlllrrl : start.l.l.r.r.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1d8e2ec713a65d8f08dcc6d1d3a399b4d86cda6d0366cd9c35b3806b3a746b66c3b306ceb1d013996c9b2d91b36763a1ba7035b98da08e65a9ccb646e63730d9b1b361b368d9b03a7473366c399b3680e71ce1ce3b06cd9b18733639c6c366c0dd1c6cd8d9b0d6c6c1d3a399b3686b366d01ce39c3666cc399cc733986cd9b1809ab4d5a399b366366ce06cd6c6b606ad6339a1b366ce1ada70366b63b03669b346b3586d3410
  decide +kernel

theorem part_llrrrlllrrr : start.l.l.r.r.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x7638b993b1d1763236c6d86cd6cc6b660d9b636c06e70da39c6b66366ce06cdb1ad804d96a6cb646cdb86d8366e70db030d969b2d1d8ec3666cd86ce366c0e9d1b3366cd80e669ccd866ad630db1b61b36366c366c6cd81d3a366cd86cd9b01ce398e71cc366c3666cd1826b358d9acd61b66c1b386cd6cc6b660e6cd83699c10
  decide +kernel

theorem part_llrrrlllrr : start.l.l.r.r.r.l.l.l.r.r.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.r (by decide +kernel) part_llrrrlllrrl part_llrrrlllrrr

theorem part_llrrrlllr : start.l.l.r.r.r.l.l.l.r.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r (by decide +kernel) part_llrrrlllrl part_llrrrlllrr

theorem part_llrrrlll : start.l.l.r.r.r.l.l.l.ok :=
  Work.join start.l.l.r.r.r.l.l.l (by decide +kernel) part_llrrrllll part_llrrrlllr

theorem part_llrrrllrl : start.l.l.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6b4d68d69ad0da6c68d6a6b51d389ad35a399b360366c69b36346cd8d366c686cd8d69b41ad35a399366c6b40d69ad1ad4d686d38b6c6d11ad68db0b66b46cd684d6c6d85b35a366b421ad34d9a369d0d69b46b4e836c6d16b636c26d8da2d9b1ad840
  decide +kernel

theorem part_llrrrllrr : start.l.l.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6d36369b4366c6d368366c6b4d686cd8d69ad0366c69b36346cd8d366c68356c9ad91b2db1b44d5b4d21ad935a8db1d84366c6cd86cd8d9b06cd8d9b0d69b3606cd8d9b0d9b1b360d9b1b361b36366c06b5369b1a35b26b36350d69ad1ad4d680d69acd61ad366c1b4e1ad3535a68da9d06b4ba71d387339c1365cb98da235a5d38e9c39c7309b2e666a4366d361ad685b399a68d6b421b35a36b4398da6b46b5a1ce0d5ad26cd8d91ab5a4db21ab64d6c8d5ac9ad900
  decide +kernel

theorem part_llrrrllr : start.l.l.r.r.r.l.l.r.ok :=
  Work.join start.l.l.r.r.r.l.l.r (by decide +kernel) part_llrrrllrl part_llrrrllrr

theorem part_llrrrll : start.l.l.r.r.r.l.l.ok :=
  Work.join start.l.l.r.r.r.l.l (by decide +kernel) part_llrrrlll part_llrrrllr

theorem part_llrrrlrllll : start.l.l.r.r.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6cd358d9b1b30b599acd84d9a6cd16b623666cd1749ad8a369b1b346d3635b26c16b358d69ac26b363669ac2d9ac46ccd8d9a6b0b666b344d66cd16b620
  decide +kernel

theorem part_llrrrlrlllrll : start.l.l.r.r.r.l.r.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6dae637381b5b1b603bd8e1ec703b63b00d9b361b36e1b06cd8ec7618da6d1d8cec41b3668d9b360d7389b4f1d8607669ac6cd8d9a0e761b361cec36ccd986c1acd669a0eb34d9a6b0738d9b0dc6cd835acc06b7386d8379c3b0369b46e9d1373886cd8dd8ec26e9d840d9cc6b986cd8ec7618d9b1e70f38340db36369b0d9b1b713681e70f3a0e71b3367073703ce1e9d0738e71c738e839b5b403659a6b1cda2d6b13658ea59a07666cc6cd8d983a7706f0d873ce0db33661bc06b34e59a6b0037b1d83ce06f4e879d01d66b43b1dc1b43ad8763b0e836d876c1b666ce06cda359ab4366c60eb35a1f1c3ce8366c1d6c37387706e06db0db60db38d9cc0da6d91ab53596a86cda3a900
  decide +kernel

theorem part_llrrrlrlllrlr : start.l.l.r.r.r.l.r.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x6f236d4d6c39b60da6b61b36c039b6e71c86da1b68db4039c74da39c6b35b06d0d9cb6c74396ce00
  decide +kernel

theorem part_llrrrlrlllrl : start.l.l.r.r.r.l.r.l.l.l.r.l.ok :=
  Work.join start.l.l.r.r.r.l.r.l.l.l.r.l (by decide +kernel) part_llrrrlrlllrll part_llrrrlrlllrlr

theorem part_llrrrlrlllrr : start.l.l.r.r.r.l.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x738f386dc1b8da6b60d9b3581e70dce0e746b6366c1ce8d6c6b600e71b9c37383a6c37386e70738d66b0da037a760f3a06db636c1db1b601d6b0ec761c3d1d8ec23b61ec1b59b606cd8d6b0d6c4366b46cd9a1b371366c7388756cc3b1d8741d669b34d60dc6cd86e366c1ad60eb359a1b366c366cd83a01d79c386bce879c0379e0d86ee1d86d8dc06db1363668e6d36c26db11ad6b13600
  decide +kernel

theorem part_llrrrlrlllr : start.l.l.r.r.r.l.r.l.l.l.r.ok :=
  Work.join start.l.l.r.r.r.l.r.l.l.l.r (by decide +kernel) part_llrrrlrlllrl part_llrrrlrlllrr

theorem part_llrrrlrlll : start.l.l.r.r.r.l.r.l.l.l.ok :=
  Work.join start.l.l.r.r.r.l.r.l.l.l (by decide +kernel) part_llrrrlrllll part_llrrrlrlllr

theorem part_llrrrlrllr : start.l.l.r.r.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1b36367386ce704d9b1b39c366e08d9b1ce39c39c73826cd8e71cc738e610d66b46ce636730c6cd6366c6cd8741b3639c73879c38e704d9b1ce39c39c73820
  decide +kernel

theorem part_llrrrlrll : start.l.l.r.r.r.l.r.l.l.ok :=
  Work.join start.l.l.r.r.r.l.r.l.l (by decide +kernel) part_llrrrlrlll part_llrrrlrllr

theorem part_llrrrlrlrllllll : start.l.l.r.r.r.l.r.l.r.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_llrrrlrlrlllllrlll : start.l.l.r.r.r.l.r.l.r.l.l.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1adae70d6ce06d9ac0db66cd86b67036b9c35ce00d99ac72e4d8d983b35b0763b0d5b341e6d0ec761d41d99a9b363668366cd86cd9b06ad660eb366686cd9b0d9b360e81b366c366cd8366c6cd1b3639c6b03b4d6c1d8ec359ccd03b363668d9b1b360738d9b0e71b360d9a66cd8c1d9a6b1b363668366cd86cd9b06b366601ab560
  decide +kernel

theorem part_llrrrlrlrlllllrllrl : start.l.l.r.r.r.l.r.l.r.l.l.l.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1ce366c3b1c6cd8366c7636c3586d3636c6d86cd03b36399cc1e70f383666cd35036cd8d9b0d9b1b3607636c366c3b1d86f0dc0d9a6a6cd8d9a06d9b1ac6cd8d9b039c6cd878f0d9b06b3366980ec761b361d8ec366c1cdb0db0dce1b9c1b363360ec6cdb078d9b81bb1d8373b0366c786cd8c0738d9b0e9c6cd8366c6d8db0d61cd8da37386e706cd01cb66c6d361ce6c36371b26e40dd3a1b9c1e36e0e6d81bb1d83763b03b1b9b41e36e01cb363668dc5c72c6cd80db36366c366c6d3606dc36e0de1b0f386e7073b0de036699cb363a803a59a69b362e94e963560
  decide +kernel

theorem part_llrrrlrlrlllllrllrr : start.l.l.r.r.r.l.r.l.r.l.l.l.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1dc3ce0e71ce366c39c6cd81b3999ce366c039c6ec71b361d8ec366c0dce366c39c6cd80356b16ad626c72cd1b34d9a2d9a6cd84da5b48d6b16b626c0
  decide +kernel

theorem part_llrrrlrlrlllllrllr : start.l.l.r.r.r.l.r.l.r.l.l.l.l.l.r.l.l.r.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.l.l.l.l.r.l.l.r (by decide +kernel) part_llrrrlrlrlllllrllrl part_llrrrlrlrlllllrllrr

theorem part_llrrrlrlrlllllrll : start.l.l.r.r.r.l.r.l.r.l.l.l.l.l.r.l.l.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.l.l.l.l.r.l.l (by decide +kernel) part_llrrrlrlrlllllrlll part_llrrrlrlrlllllrllr

theorem part_llrrrlrlrlllllrlr : start.l.l.r.r.r.l.r.l.r.l.l.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1f4e1e703e63b03666c6ccd983a71ce366c39c6cd81d38e71b361ce366c0738d9b0e71b360d99ce31b3636c6d8683b34d9b0763b0d6b01ce366cd86b66c0e66cd9b0d6cd80e71b361ce366c1b4d8db1b61ac366c6e74373836681ce366c399b360d9a6e3c346cd8db1b61b006b34d66b03cc761ad36686b66cd86cd9b035b33660eb68763b0e8763a74436d9b0f381b6cd87981b366c35ce0d9b26cd8d9a0ee1d8ec3680d66b40
  decide +kernel

theorem part_llrrrlrlrlllllrl : start.l.l.r.r.r.l.r.l.r.l.l.l.l.l.r.l.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.l.l.l.l.r.l (by decide +kernel) part_llrrrlrlrlllllrll part_llrrrlrlrlllllrlr

theorem part_llrrrlrlrlllllrr : start.l.l.r.r.r.l.r.l.r.l.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1ec783d3b03669b3360d9b366c366cd81b3666cc1db0e744f1ce21b366cd86cd9b0366cd9b0d9b360366cd86cd9b06d9366c6c876d0e9d1d01ab5983b1d86b36686d9b60db360da6d0db635b06d9ac1d8e53c6a0da836dcc6e7036cd81b6b670d6cd81b7386b9c01d2cd34d5b345b5272c72cd079b43b1d1b50ee1d38e0ecd3666b06cd9b0d6cd836a1d5b3435b386d9b07035b361b366c1b36366366c6cd0766b43b1d86b581d9b1ac6cd8d9b0366cd86cd9b06b33669a0eb34d9b1ac1b366c366cd835ab00d5acc1f3a1b9c0fa760dce80d666b34d60f1a73475a8ec7613c763b0876396d43b1b0ecce6686e70f383a875ac3b1d8606b40
  decide +kernel

theorem part_llrrrlrlrlllllr : start.l.l.r.r.r.l.r.l.r.l.l.l.l.l.r.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.l.l.l.l.r (by decide +kernel) part_llrrrlrlrlllllrl part_llrrrlrlrlllllrr

theorem part_llrrrlrlrlllll : start.l.l.r.r.r.l.r.l.r.l.l.l.l.l.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.l.l.l.l (by decide +kernel) part_llrrrlrlrllllll part_llrrrlrlrlllllr

theorem part_llrrrlrlrllllr : start.l.l.r.r.r.l.r.l.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x763b0d9b1b361b36366c0e9d1acd366cd80ed1ec760f9c3b035a1bb1d843b1d86cd8d9b0d9b1b36074e8d9b361b366c06cd8d9b0d9b1b360d97b1d83d3a09ccbd8ec1e9d0439e63b0c0d68
  decide +kernel

theorem part_llrrrlrlrllll : start.l.l.r.r.r.l.r.l.r.l.l.l.l.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.l.l.l (by decide +kernel) part_llrrrlrlrlllll part_llrrrlrlrllllr

theorem part_llrrrlrlrlllrll : start.l.l.r.r.r.l.r.l.r.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_llrrrlrlrlllrlrlllll : start.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x6d2cd34d66ad174a6b46ad0
  decide +kernel

theorem part_llrrrlrlrlllrlrllllrll : start.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x7ce0f4371ad86b6366c31b3639b446d35b0ce96c36c5c1ce374738ec0e73873876a0e71b361b3636730c39d1b8786cd8d9b0d9b0c6ce7433a96c0399b33667307666cdc0f363c1da6b1b3601e4f279b181cce70d9c6cd82e968e635a71b0d9b1b361b3619b2e62d91b63c366c6cd8335a9721ab4b64d6968e97274b403e743ce07cce701ccdc4d6c8d9672c371ad86d366c31b339b446d35b0cd9d1ccec137160738d99b30e71b3660ed35b0766c7336701e6c399ae3674035ccdb0738d99b30771b0f33670e6c0ece706b6731b38d9b00366cc59b1b51b38d9c742e96358d9b2cd00
  decide +kernel

theorem part_llrrrlrlrlllrlrllllrlr : start.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.l.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x6db0de0f368738d9b3a0770d9b3603a746ce7186ec1db1b60e6733b0e71d80f3873a371cce803738cd9b1c1b9c37360ee81b66c36c6e70781ccdb19cd839c738ce7183b8761e3c06d9b1d1b363b036c761e63ad0ece1d9a035ad8e366c706b66c35b360f35a80e67387333671b381d6b1b36683b3560f36a1dc00dc6c76366b60f1cc1b8d8f38738d9b076367806ec760dcec0d9b19b0dc6ccd986cd9b306cd836cdc1b9c37383b06d9b0ec6d87074e8e719ce30e71b339c60ec787300
  decide +kernel

theorem part_llrrrlrlrlllrlrllllrl : start.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.l.l.l.l.r.l.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.l.l.l.l.r.l (by decide +kernel) part_llrrrlrlrlllrlrllllrll part_llrrrlrlrlllrlrllllrlr

theorem part_llrrrlrlrlllrlrllllrr : start.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x6cd8f1ce1cd83786c76366b60ec6cda0373a1b9d06cd8cd6c61b359ac366cd60d9a1b67330ec761e0ecd8763b0c39c6ccd986e3666cc1ce3603b36366c366c6cd81ce37361b0e71b66c36cd80d9a6b1b3636680f63b07ad81ad9372365b626b0d9b473689cb711b62d66ce1365cd881b3666cc366cd983cda1d6c6cd81dc366cd6c036cec1b3666cc1e63ce63703b361d9b1b398039b166cb1b51ad8d9cc2cd9b163672b01f1c3d8ec0da6c6e4d86b64dc8e5b89b640db361b1d8d9b60f1b3606d9ac39b360ee1ad9ad81d8e673601b2cd339b166cb1b00
  decide +kernel

theorem part_llrrrlrlrlllrlrllllr : start.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.l.l.l.l.r.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.l.l.l.l.r (by decide +kernel) part_llrrrlrlrlllrlrllllrl part_llrrrlrlrlllrlrllllrr

theorem part_llrrrlrlrlllrlrllll : start.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.l.l.l.l.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.l.l.l.l (by decide +kernel) part_llrrrlrlrlllrlrlllll part_llrrrlrlrlllrlrllllr

theorem part_llrrrlrlrlllrlrlllr : start.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x6d9b361b37386c0db366c35b360367361b39b06cd8d9b3343786c770dad83b1b01b366c35b360d9b1ad1b363673300edce1b9c0db9d0f3806de70e1bce1e7006b9c379c383761bc1da6b60ecd83b86b5b01bb83760ed8d6c1e7474ec079c36cdc00d6ce1b9c1b8d8e71b8ce60d9b1e70d9e0ec6cc00d69b345acd989cb691b4b4d1b336366730b6666ccd135ac5ad62359b316b589cb40
  decide +kernel

theorem part_llrrrlrlrlllrlrlll : start.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.l.l.l.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.l.l.l (by decide +kernel) part_llrrrlrlrlllrlrllll part_llrrrlrlrlllrlrlllr

theorem part_llrrrlrlrlllrlrllrll : start.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6b365a2d35b168d58f49c69b31d5b313b48d3d266b05ab5cc5a74a6389ab365a8ba51d52b4d60
  decide +kernel

theorem part_llrrrlrlrlllrlrllrlrll : start.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x7b33661e87c71e3a0f6078dc8f1b66c0766cc3ba0ee1b7203e3730dab3586c366c6cd8399e36cc1b366c03cba6798e839b1e1e8366c786ce636c6cd830dc666cb1cda3a6d833a5a0f5b0ecd0f1d81eb2d60733c676c3a839b1e1ea81ec36cd60e6c7871acb9b007d0b666cd866b4b46b98b63a9686cb3658e969ac1af0d8e5c96cd586b4b4366c6b4b4d69600
  decide +kernel

theorem part_llrrrlrlrlllrlrllrlrlrl : start.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.l.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x770d6b6367303b1b369ad80f38d9c3671b3606bb1d61e63b340799d8c3c71d38ec7500ec76731b39c07635ad8d7301e71b361ce366c0f670ecd8371b87603d35b0ec6b6072ec7668798ecd800d763b30d9b1d9b01e2ead6359b3406ce7473ac0e6cd86d879b501e33671cc3ad4d5b341e6ac1dd0ee01dc6c766c1b8dc3b3603d9a6cd86cd8d9b00d78ecd0d9cc766c06d8bab668d9a6cd803a6b4d9a6cd86cd83a6cd33660ead9a3669b341d66ac00
  decide +kernel

theorem part_llrrrlrlrlllrlrllrlrlrr : start.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.l.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6d8ce786e0f38766c7336700ecd8e707666cc1d6c6cd86cd8d9b03b8d8ecd8366e1d8036c673c36781e6c7360ecccd9d86cc03b63b0d9b07b1d86c1d9b1d9b06cdc3b03d9a6cd86cd3601ec761b1b59873666cd1b360eacd601d9b19b3b0d983b33b1d86c0eccdb36236d6600
  decide +kernel

theorem part_llrrrlrlrlllrlrllrlrlr : start.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.l.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.l.l.r.l.r.l.r (by decide +kernel) part_llrrrlrlrlllrlrllrlrlrl part_llrrrlrlrlllrlrllrlrlrr

theorem part_llrrrlrlrlllrlrllrlrl : start.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.l.l.r.l.r.l.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.l.l.r.l.r.l (by decide +kernel) part_llrrrlrlrlllrlrllrlrll part_llrrrlrlrlllrlrllrlrlr

theorem part_llrrrlrlrlllrlrllrlrrl : start.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1d6ce986ccc738da35b1ce861ccce6731366e16c1f1c7383d835ccf186e330f1c6e3336673103e85b3639b0b58da71ad8e174b0d9b1cc39b1b339b0cd961b36359ac03f1c1e86e3369b361365cda2369ad85b38e67609b8b0da71ae61b398e6d831cd8cd6c6ce611b398e6c33671e1b36384d9b85a81ce3999b3660eccd9b81e6c783b4e36c6cc035cc9e63cd8f00d9d1ce3b059b39c2c6b546cd8f0d9b1c2d6cc58da786b63b4174a3a66cb3500
  decide +kernel

theorem part_llrrrlrlrlllrlrllrlrrr : start.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1d8dcdb03b1b36c0ece6399b381ae71d3a81dc7368399b3980f3875b1b3981dc35b4d6c07671b361b36366c0ecd8ecd0d9b1d80ed36c35b1b3606ba751d8ecd003b363a366c7606bcda81ad9ce0db1d876072d998eea1dc1d8f01d9b1d986cd8ec0f668ecd0ec7603b363a366c75a078bb5356b403b56cd1ad83ab3583d35a879b003c5bc3639c9b0f1b361b70736371d0f1b206e6373a0e71cd8cd9878ec0db39c1cce70e666ccd980e5c6b1ccd86e35b0ee0d9c783b1d878e00
  decide +kernel

theorem part_llrrrlrlrlllrlrllrlrr : start.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.l.l.r.l.r.r.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.l.l.r.l.r.r (by decide +kernel) part_llrrrlrlrlllrlrllrlrrl part_llrrrlrlrlllrlrllrlrrr

theorem part_llrrrlrlrlllrlrllrlr : start.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.l.l.r.l.r.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.l.l.r.l.r (by decide +kernel) part_llrrrlrlrlllrlrllrlrl part_llrrrlrlrlllrlrllrlrr

theorem part_llrrrlrlrlllrlrllrl : start.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.l.l.r.l.ok :=
  Work.join start.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.l.l.r.l (by decide +kernel) part_llrrrlrlrlllrlrllrll part_llrrrlrlrlllrlrllrlr

theorem part_llrrrlrlrlllrlrllrrl : start.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6cd8d98d9b1b360b66c69b2cd8d9b04d9a6ccd85b3366623999b3345ad626b58ba4366c6cd86cd8dce26c1738b36366c39d169b2c6d3609b336366c6cc2d99a6cd8d446cd8d4d9b1b22d99a7334d91359b316cd620
  decide +kernel
