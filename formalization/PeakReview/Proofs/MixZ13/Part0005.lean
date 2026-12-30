module

public import PeakReview.Proofs.MixZ13.Part0004

/-! Mixed root zero, proposed leaf ranks 12025305 through 12047746. Every instruction is checked by kernel reduction. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M0

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llllllrllrrlrrrrrll : start.l.l.l.l.l.l.r.l.l.r.r.l.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6ad4d6a366e1b3706b4da0d99b30e66cc733661acce59b0e66b3606b4d68d6c6b606ad4d66a35a6b435a6b46b4d6c0356a6ad46e368d6c6b60d5c9b33906b661b3363666c3599ac6b335835a6b46b34d99b0359ab46ad61ad6359acd00e99b36370d9c1b33646ae638e5cc70da66b638356a6c6b4d86b4d68d6c6b406b5368dc6b61b361b393683666cc3666c6b46ccd8d9a1ad35a366c6b41acd8d9a35a6b46cd35a00
  decide +kernel

theorem part_llllllrllrrlrrrrrlr : start.l.l.l.l.l.l.r.l.l.r.r.l.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6ccd98e66cc39c73835c9d361ae4e9b41b8dc371b603a71d93a86d68365b26ccd98738e706b36639726cd836c6d1b636c06ce70d839c6c738c6cd8d8d9b1b06ccd98d99b306b4d3669b0d66b1acd60d99ccc6cce6607333998d9b1b1b36360d99b31b33660d66b31ad359a1ad4d9b300d6c71e31b4e70d9b8371b86e0753a8e70d69872d368e718e5c9ce1b4e61b8dc371b03a71ce1ac1b33939c71cc36669b33435a66cc6b358d6873336639c66cc0d99b31b36363661b3363666cc1b33663569ad0d5a9b336600
  decide +kernel

theorem part_llllllrllrrlrrrrrl : start.l.l.l.l.l.l.r.l.l.r.r.l.r.r.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r.r.l.r.r.r.r.r.l (by decide +kernel) part_llllllrllrrlrrrrrll part_llllllrllrrlrrrrrlr

theorem part_llllllrllrrlrrrrrr : start.l.l.l.l.l.l.r.l.l.r.r.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1b62d8db16c359cb43a69c6d8ce1b399835a71ad386ccda61cb64d721ce3635a6b4736035a6c73361acd6359b0d69ad03969ac6b361cccd3561ad3398da6730d969cb4366c6b336606b4e356b1ab5036c71b8c6d38e63666cc1b3636635a6b46cd81b34d8d66c3669b46b4e1b34d66c0d666b34d680d6c71b631b39874b9361cb635b172d0dc72d8366c6c6cd6387336c606cd69b1b36072cd63668e969ac72cd61ccd3960eb4d81cb4e6c71ce30db363660d99a6cd8d6359b075980
  decide +kernel

theorem part_llllllrllrrlrrrrr : start.l.l.l.l.l.l.r.l.l.r.r.l.r.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r.r.l.r.r.r.r.r (by decide +kernel) part_llllllrllrrlrrrrrl part_llllllrllrrlrrrrrr

theorem part_llllllrllrrlrrrr : start.l.l.l.l.l.l.r.l.l.r.r.l.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r.r.l.r.r.r.r (by decide +kernel) part_llllllrllrrlrrrrl part_llllllrllrrlrrrrr

theorem part_llllllrllrrlrrr : start.l.l.l.l.l.l.r.l.l.r.r.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r.r.l.r.r.r (by decide +kernel) part_llllllrllrrlrrrl part_llllllrllrrlrrrr

theorem part_llllllrllrrlrr : start.l.l.l.l.l.l.r.l.l.r.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r.r.l.r.r (by decide +kernel) part_llllllrllrrlrrl part_llllllrllrrlrrr

theorem part_llllllrllrrlr : start.l.l.l.l.l.l.r.l.l.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r.r.l.r (by decide +kernel) part_llllllrllrrlrl part_llllllrllrrlrr

theorem part_llllllrllrrl : start.l.l.l.l.l.l.r.l.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r.r.l (by decide +kernel) part_llllllrllrrll part_llllllrllrrlr

theorem part_llllllrllrrrlll : start.l.l.l.l.l.l.r.l.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1b6ea18ea5ce39c33c5bc80e78f866ec3e03878b5a635d1d68ec39a6cd86b6686e36c39b600e6666ac78e2d68da67361b34e706cd363698db1c74c03ac6d6a9ad9b1ce00d78bc4e878e2d96a381cbd1e0b996b670cf311ce39c1b3359ac6cd0d9c6cd83b10d72bc8794d6b361c0f51e86ea3750672e59b0d35ccd868e96b61c9cb59b0e43a74753a8359ac6b3586ad3668d5a6b41b36366c1ce39c3078cf46dd8c0e9e710dcc7172e66c34ec770f381c1cf1728e9d3a2d941acd34d66b1dc33b18ee1c730366ad3546cd5a6a835ce8600
  decide +kernel

theorem part_llllllrllrrrllrlllll : start.l.l.l.l.l.l.r.l.l.r.r.r.l.l.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x79b87873c3c1b63b0ec760db1d8763b00f63a3b1d83b1d1d8ec0e71d38738e9c035e31b34cdb1b4739c0792db9c1a3725b9cc390d66c72d1b9c7383738d839e1ce1cf0d81acd63968d9ce39c1b39c6c1b8e70e70e71ce1b00738b71d1cf0365b4e39c730366c746d9b0dce360e5ce307336368e6cd86cd9b0738b66c606cd3536cc6d1e38d3583669ac6cd98d639c6c69ac00
  decide +kernel

theorem part_llllllrllrrrllrllllr : start.l.l.l.l.l.l.r.l.l.r.r.r.l.l.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x6cda3639b61b0d9b1cc736360d6c6b59a1ad99b341ceb0dad81b35ac35acd0e761ad6c0738db1d0d9b638371cda1b36c700e9d19d8ec31cb3586b5a635b235a669b330ecc746b358396cc72d1ad33636668764e8d66b036731ae61b398d7300d6d86c6e361b6c398db1b06ccd8d9a7343b1c73636835b1b36b06cd8d9b1cd01b92dc93c96e48d66b1cb46b358e5a1ad635a359ac72d01b93c8d71ad0e71b8d836d31b661cce396c1d3a371b0359b4e1ccd9a1acda70d9b4e03666b1b46ccd8da1b3358d68d99ac6d06cd358d9a6a359a6b1b34d600
  decide +kernel

theorem part_llllllrllrrrllrllll : start.l.l.l.l.l.l.r.l.l.r.r.r.l.l.r.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r.r.r.l.l.r.l.l.l.l (by decide +kernel) part_llllllrllrrrllrlllll part_llllllrllrrrllrllllr

theorem part_llllllrllrrrllrlllr : start.l.l.l.l.l.l.r.l.l.r.r.r.l.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1ce2e713597388dad1ad9b1b06b99b3606cdb30db66c06b5a35b36360d6ccd9b0367661b5ad01b4d8db1b43666d8d8369c6d8da1b336c6c03997389ab946b66c635b236669cb0ecc746b360d6cd8c6b646b4cd36587663a359ac0e6731ad986ce635cc0371a71ad8d3721b34d8d8db1b1b38da1b38d60792f24dc9792359ac6b46cd8d686b358e5a359ac6b40738e70d8da746e361ce3703669a6ccd9a366c0d99b1d1b363a1b3358da399b1d06b4d4d66a3669a9ad3500db86766d83c1cce633b3361cce60733633b3361b8e703599d6399a06ae670e66c6b1b36399c3b1ce1dc370770dc03671a734d98dd8763b06d81acd359ac7638d8d9a00
  decide +kernel

theorem part_llllllrllrrrllrlll : start.l.l.l.l.l.l.r.l.l.r.r.r.l.l.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r.r.r.l.l.r.l.l.l (by decide +kernel) part_llllllrllrrrllrllll part_llllllrllrrrllrlllr

theorem part_llllllrllrrrllrllr : start.l.l.l.l.l.l.r.l.l.r.r.r.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1cd66b0e5d89ce8bb1e611cd68cd8d8d9cb919b1cc366c6cd86b4d8d9b1b3606b62d9b1b61c1d9a36b4d6836cc1b4d8d9b0d69b1b36366c0d9b16cd8d9b0e0dad1b5a6b06b6600dbad861e1adb6730e437a06ad4d5a8373b70cdb8701b5ac0d726b3561b6d0cdcdab581c3ce1b5a7071b69ad0dcb64d68370369ccdc619b1cc6b4dc66e30cce61ad35a366c396c9ad1b36366c0d9b16cd8d9b0e0dad1b5a6c1ad9c60d69ad1b361b2d98d68d9b1ad06cd8b66c6cd8706d68d6b4d8365b4d8c01b2d7399ce0d6c436ed18397316d2d6a738e706cd886b75a3a40d5a9cad41bb36d8786db0f00e9cc6adc356d00
  decide +kernel

theorem part_llllllrllrrrllrll : start.l.l.l.l.l.l.r.l.l.r.r.r.l.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r.r.r.l.l.r.l.l (by decide +kernel) part_llllllrllrrrllrlll part_llllllrllrrrllrllr

theorem part_llllllrllrrrllrlr : start.l.l.l.l.l.l.r.l.l.r.r.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x78e769e2e761818f26c75347c66d8e1ce36366c7380f333671a3999b38d80e0
  decide +kernel

theorem part_llllllrllrrrllrl : start.l.l.l.l.l.l.r.l.l.r.r.r.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r.r.r.l.l.r.l (by decide +kernel) part_llllllrllrrrllrll part_llllllrllrrrllrlr

theorem part_llllllrllrrrllrr : start.l.l.l.l.l.l.r.l.l.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1bc793ae71c04ec6b3586bc4f2746dac3a1b8e7039b16e39c26b63a359a6ccd8db036747339b1b40dc71ce6d06ce8d9acd803c59d39d1e8368ec9cdc8dcd07397380d731c9ae631b663935cc7201cbc6369e398cf3661cd80e78b36c7589b39b0e01d68d9b0e66c6cd8d8738cd9b0e71b61ce39b81b36371b806b4ce9d3a1e371d81cd8e6e074d36b1c8e5d34037998f8d9c3ce0f1b879c03731e2ed870d6c7276373839e11d63936c739c1b39c3000
  decide +kernel

theorem part_llllllrllrrrllr : start.l.l.l.l.l.l.r.l.l.r.r.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r.r.r.l.l.r (by decide +kernel) part_llllllrllrrrllrl part_llllllrllrrrllrr

theorem part_llllllrllrrrll : start.l.l.l.l.l.l.r.l.l.r.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r.r.r.l.l (by decide +kernel) part_llllllrllrrrlll part_llllllrllrrrllr

theorem part_llllllrllrrrlrlll : start.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1e3c3c782db16b5a2762d6c46e3706cd8d9b0d9b1acd8369b60e673843c7878f066b668b731396d869cb59b0c39c738366c6cd86b358d66b06cd8d9b06ce7083c7a1e3d05d8b6c4e5b6239366c6cd86cd366c1b6361b8dc21ea3d43d47a83396c69cb6c346b62d6d1a1ce8dc1ab4d63569ac35a9ad1ab535a0d9b1b360e71ce180
  decide +kernel

theorem part_llllllrllrrrlrllrll : start.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1b4da8d9c399cc6cd86e370db06b4d68e6731ad03a7474e86ccd69c3671ce03599b363686cd8d9c1cce63668d71b1b360d69ad1ccd8d681ce38e746e0d9ac746cda368359ad346cd8d9b00d9b19b6365b31ad90f1d878f00dc99b4f21ce370e399cc6cd8736c36c074e8e9d0d9cc746cd9c36c1b4e35b1d01cd8dc39c35b1ad1b36366c0e9c7386b1b3366399cc36c6e1b63603671b86cd3707368db0da6d1b607334d68d9a6cd0d69b1ccd366806b633b46cccda6738c1d8ec3b475a00
  decide +kernel

theorem part_llllllrllrrrlrllrlr : start.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x74cda743a66cd8dc1b30e9d1d3a1b3638e6c70d69d1b398e80e719a6cd8d8e6c6c1ab366c6cd0d9b06b38d998d9c6cce0d9a6b1accd86b4d3669ac0356e9a39c78f00e5b1cba70d99b363c1ce381ccccd8d99a6b38d986b36668e6606db980
  decide +kernel

theorem part_llllllrllrrrlrllrl : start.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.l.r.l (by decide +kernel) part_llllllrllrrrlrllrll part_llllllrllrrrlrllrlr

theorem part_llllllrllrrrlrllrr : start.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1d8dcb4d96c83d1e1ec3d80fc478cf8780d69cb986b636c66cc6ce634d73181eb0f583d61eb01ad6369b2cdb19cc0db706ee06b6b435b6cd800
  decide +kernel

theorem part_llllllrllrrrlrllr : start.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.l.r (by decide +kernel) part_llllllrllrrrlrllrl part_llllllrllrrrlrllrr

theorem part_llllllrllrrrlrll : start.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.l (by decide +kernel) part_llllllrllrrrlrlll part_llllllrllrrrlrllr

theorem part_llllllrllrrrlrlr : start.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1ab79871d38e9e40f923673176c63b30eb4c75a60e9d1ce06ae97663c1d3a39d00dc6c5cb9c26ce70b71ce10
  decide +kernel

theorem part_llllllrllrrrlrl : start.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l (by decide +kernel) part_llllllrllrrrlrll part_llllllrllrrrlrlr

theorem part_llllllrllrrrlrrllllll : start.l.l.l.l.l.l.r.l.l.r.r.r.l.r.r.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1ad6c3936b58730d6b8726d70e439b1cda1b36369b41b8e70dc73a03a5e49d2e91ad368d6b1ad0da66b4e03666ce361b4cd9b1c1ace399b06b66c70d6b630e671cb606d3399a366c66cd8d83667336360d99b38d86d2d9b1c1b338d6c66c06d38da70d99b4e0e6d1b361d38da6c06ccd98d68d99ac6b435acc746ccd98d68359a6b1acd3586b4d8d669ad00
  decide +kernel

theorem part_llllllrllrrrlrrlllllr : start.l.l.l.l.l.l.r.l.l.r.r.r.l.r.r.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1b4d6b4c366b660e74736cc0d726d335a61b35b3073a39b40d9b1b35b06e363703666cd8d8d686b6986b4d6673360d5ccd8e606cb66998f235b3361b6607368d9ac39d1b35a0da6d1b8db00e66cd8d86d3366b1b41b3366c6c35a66cd8e0793c8d6d31ada41ad36366c6c356cc6d1b33668d6c0d699b3631b3636366c6c0db31b5a61ad66396b4c06ce6368e9d1ce86b606b3636366c6c359b31b46b630d9b1cc6c6cd8d8d0d699b36346b4cd986cd8d8d8d9b19a0d9b1b1ca6ccda35c3947334cd9b1b1a1ad33666c35b1c6b4c3671b1b1b3636340d69b1acd1ccd986ad4d6a3699acd00
  decide +kernel

theorem part_llllllrllrrrlrrlllll : start.l.l.l.l.l.l.r.l.l.r.r.r.l.r.r.l.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r.r.r.l.r.r.l.l.l.l.l (by decide +kernel) part_llllllrllrrrlrrllllll part_llllllrllrrrlrrlllllr

theorem part_llllllrllrrrlrrllllrl : start.l.l.l.l.l.l.r.l.l.r.r.r.l.r.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1ad9c3935cce1c8e5ae31c9ad99c390e71ce1ce39c1b358d9b0e71cd80d749ad1b35a635b03699b1b363361ccd986ccd98d9b19b30d99b341b38d8cd9c6c6399b2366c71ac6cd8e3661b336681b38e63671cd8359ac6b46cda366c06acd6a74366b4c366b31ad80
  decide +kernel

theorem part_llllllrllrrrlrrllllrrl : start.l.l.l.l.l.l.r.l.l.r.r.r.l.r.r.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1ad366c366c35a6b61b360d9b1b33986cd86b635b0d9b0366c6c6ce361b358db0d9c68366b1ad1acd68d6c1ad366c35b0d9a6cd86cd81ad8e366c6c366c6c6cd8d80e6731ccda61ad366c1b4da36706b4cda635a66ad4d83669b360da71ce06cda366c39635a6b46cd872c1b34e66c366b0d9a6cd86cd83666c6d38e61b3661b36366c359b0366b1b46cd8d86b35a366c366d1b380396c9cb46b4d686b4d68da741ad8b5354e5a6b0e5b26b46b4d680e596a6b46b4da3670e535a6d1ce1a399a6738cc1ab4d4e9c699d38d26cb506ad4d66a6ad0d9ab580
  decide +kernel

theorem part_llllllrllrrrlrrllllrrr : start.l.l.l.l.l.l.r.l.l.r.r.r.l.r.r.l.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6cd8da366c6d0d66b46b61acda366c0da671ad8e3671b03699ad31b3636366c6d06b63666cd8c0d66b46cd86ce3661b36366c366b4369b1b381b38da38d9b1ad872c1ad8e366c6c359ac6b46b3635a0da66c6b638d9b1b00d69cb91b35a1ce8dc1b4cd4d6c5a8d69cb435a72d1b3603972cc746d8b66c6c635b21ad3a35cb4c741ab535a366b1ad4366b4d680
  decide +kernel

theorem part_llllllrllrrrlrrllllrr : start.l.l.l.l.l.l.r.l.l.r.r.r.l.r.r.l.l.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r.r.r.l.r.r.l.l.l.l.r.r (by decide +kernel) part_llllllrllrrrlrrllllrrl part_llllllrllrrrlrrllllrrr

theorem part_llllllrllrrrlrrllllr : start.l.l.l.l.l.l.r.l.l.r.r.r.l.r.r.l.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r.r.r.l.r.r.l.l.l.l.r (by decide +kernel) part_llllllrllrrrlrrllllrl part_llllllrllrrrlrrllllrr

theorem part_llllllrllrrrlrrllll : start.l.l.l.l.l.l.r.l.l.r.r.r.l.r.r.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r.r.r.l.r.r.l.l.l.l (by decide +kernel) part_llllllrllrrrlrrlllll part_llllllrllrrrlrrllllr

theorem part_llllllrllrrrlrrlllrll : start.l.l.l.l.l.l.r.l.l.r.r.r.l.r.r.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1ccd6c34d731a366b61c9b36c39835a6c6cc6d3639a1b4d8d6371b06cd8da6d0da71cc6cd39a03c9792792dc91acd35a359ac6b4359ac6b46b358e5a035b31b46b361b4da366c1ad9b18d730e671ac36d31b661ae3581b33663666cc3666d386ccda606cd38d99b1c3666b1b46ccd6368359a6b4d46cd353669a80
  decide +kernel

theorem part_llllllrllrrrlrrlllrlr : start.l.l.l.l.l.l.r.l.l.r.r.r.l.r.r.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1b6636cc366c6b69839b1cda0da9ad6986b635ad8c1d3a369b90366c6d363661cdb0e6c1b34d9b0e71ccd80d9b1b361b3638d9b1cd81b38b66c6c1b3366c35a66cd8d9b03696d8e36c06cd398d9b1b1ce3670365ccd8e60d99b361ad3366c6cd06cb66c6c6cd806d4da35b1ad0da6d1ad8da0da6d1acd686d3a35b1b4036cc7986b64d721cda39d06b5b18d6b630e5ad8c72da60e9d1b93c81ad9371c36b1b506cd8ce6c636c6730e6c71a6cc3699b36386cb661b36336399a0d9b1b1b36361b3638db186cd8d8d8dc6686b4cd9b1b0d699b30d9b1b1b1b63340da71b31cce61b4e359a399b300
  decide +kernel

theorem part_llllllrllrrrlrrlllrl : start.l.l.l.l.l.l.r.l.l.r.r.r.l.r.r.l.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r.r.r.l.r.r.l.l.l.r.l (by decide +kernel) part_llllllrllrrrlrrlllrll part_llllllrllrrrlrrlllrlr

theorem part_llllllrllrrrlrrlllrrl : start.l.l.l.l.l.l.r.l.l.r.r.r.l.r.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1ad70e4d6b61c8d6ce1c9ad70e435b1b361cce6366d06e39c366c6cd80e9749d2e91accd69ad0d66b4c0e5b1ad1acd86b98d6c359ac1b3363666c399b30d99ccc733986ce3581acd98d66cc399cc6ccd9c06b4cd69c35a673358e83566b346b359a80
  decide +kernel

theorem part_llllllrllrrrlrrlllrrr : start.l.l.l.l.l.l.r.l.l.r.r.r.l.r.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x7335a63699b363835b1b2d9b1835b31ccd9b186b635b36303699b36386cd8d8d9b1b06b8d99b36306b663699b363835b1b3366c603671ad1b36399cc1b35a370e71ad80db19b3636361ad986cd8e6366c6c6cd8365ad8d06d8b66c6c635c8dc66cd8d8da1ada606cd6366c369ad1acd60d66a6b46d35a366b00db19ad8e1b4cda61ccdb18d721ccdb18e5b30e5b631ae41b358db0d9ad1ad8366b1c6cd8dc0d6c66cd8e1b6336c60d6c71b36361ad8e366c706ccd9b18da66d8c06b4d6a35a74731d33981cd8e34d4d99a8d9b1c6cc6e3346e334d60d9d1b19b31accd46cd6368d9c6366c6c68d9c6c6c7330356a6ccd986acd6359a9acd00
  decide +kernel

theorem part_llllllrllrrrlrrlllrr : start.l.l.l.l.l.l.r.l.l.r.r.r.l.r.r.l.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r.r.r.l.r.r.l.l.l.r.r (by decide +kernel) part_llllllrllrrrlrrlllrrl part_llllllrllrrrlrrlllrrr

theorem part_llllllrllrrrlrrlllr : start.l.l.l.l.l.l.r.l.l.r.r.r.l.r.r.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r.r.r.l.r.r.l.l.l.r (by decide +kernel) part_llllllrllrrrlrrlllrl part_llllllrllrrrlrrlllrr

theorem part_llllllrllrrrlrrlll : start.l.l.l.l.l.l.r.l.l.r.r.r.l.r.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r.r.r.l.r.r.l.l.l (by decide +kernel) part_llllllrllrrrlrrllll part_llllllrllrrrlrrlllr

theorem part_llllllrllrrrlrrllrlll : start.l.l.l.l.l.l.r.l.l.r.r.r.l.r.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1ce3a742d9b17336639c6cc39c738366c439c74e16cd8b669ccd1ce39b06cd883a7473a16cd8b9c738738e7073639c1b3621d3a3a742d9b16ccd8e6730d9b1b360d9ce180e5729cae50
  decide +kernel

theorem part_llllllrllrrrlrrllrllrll : start.l.l.l.l.l.l.r.l.l.r.r.r.l.r.r.l.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6ad4d5a8d6cb46b5876668d6b40d8cd5a6ad1ad636c35ac6d81b1b0d5a9c7535b330e9d4199ab4d5a36b1ad8758ec0d8d835a6b46cd8d9b06cd86b4cd98da66cc366c6cd835a6b46cd81b38b66b46cd8706b4d68d99b30d9b0d66c6cd86ccd986cd8d9b0366c5b36366c381ad38d69ad0e4e99d31b361b36366c1b33670356d38d9b0e0d69ad1acd86cd86cd8e66c3666cc359b1b3606ccb66c6cd8700
  decide +kernel

theorem part_llllllrllrrrlrrllrllrlrl : start.l.l.l.l.l.l.r.l.l.r.r.r.l.r.r.l.l.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1cb718d68e71ce1ce361b36366c0dc5ce8c6b646cda39c366c366b46d86cd8366c7336035a6b46cd86d38d6c6b606cd8e71b0d9b30e66cc74cd986cd8d9b00dcb6635a1b65b31ad06d38d9ac6cd8369c6cd8d9b0d9cc03999b38c6cb661ccd8e99cc366c6cd81ce370e3a746da1b83999ccc366b46d61b63706ae58d6a36c6c1ccd8e66c06b4d68d9ac399ad3583671ce1b8e3986cd8d9b073398d9b0d9b1b3601b3666cc6b4399b8ce718d5b20d69ad1b3366c1b2d98d68e66c73361b336600
  decide +kernel

theorem part_llllllrllrrrlrrllrllrlrr : start.l.l.l.l.l.l.r.l.l.r.r.r.l.r.r.l.l.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6ce5b8c3569cad0e6d871b8db3683c1d3a336c6d9c1b06b69b46d83936db072365ab58d5ac3b81c9b66d8390e671b4cd9c1ad9873730d6b06cce35a6c736360d6cc366d986b5803569e32d91acd636c69cc6cd8e63b1b01d3a3a79036b46d99e34c73a336738606d39ae43a7474e80d66b98cdc747072b5356a1ba366acda6c0dd839c6da36b30736c0e9e61b4d6d381ce1b636b368366c6d335a6c0e7603572d66d0e1c9b6760e47c98d37638721b33366c6b46b60d6cc366cd9a1ad98365b38d631ae46b3666b0d6cc01e2b64f15ca35a72d1ccd8e4d6c730e66c726cd8d80e9d1d3a07356a3a7478d38ee1a70e71b61b1ce8db0dc0359ab1ad39c674d8e074e8e9d00
  decide +kernel

theorem part_llllllrllrrrlrrllrllrlr : start.l.l.l.l.l.l.r.l.l.r.r.r.l.r.r.l.l.r.l.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r.r.r.l.r.r.l.l.r.l.l.r.l.r (by decide +kernel) part_llllllrllrrrlrrllrllrlrl part_llllllrllrrrlrrllrllrlrr

theorem part_llllllrllrrrlrrllrllrl : start.l.l.l.l.l.l.r.l.l.r.r.r.l.r.r.l.l.r.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r.r.r.l.r.r.l.l.r.l.l.r.l (by decide +kernel) part_llllllrllrrrlrrllrllrll part_llllllrllrrrlrrllrllrlr

theorem part_llllllrllrrrlrrllrllrr : start.l.l.l.l.l.l.r.l.l.r.r.r.l.r.r.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6ccd6cd99b307630dbb1b0356b19b2d6a6ccd983b186dd8730366c56b29b362b650
  decide +kernel

theorem part_llllllrllrrrlrrllrllr : start.l.l.l.l.l.l.r.l.l.r.r.r.l.r.r.l.l.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r.r.r.l.r.r.l.l.r.l.l.r (by decide +kernel) part_llllllrllrrrlrrllrllrl part_llllllrllrrrlrrllrllrr

theorem part_llllllrllrrrlrrllrll : start.l.l.l.l.l.l.r.l.l.r.r.r.l.r.r.l.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r.r.r.l.r.r.l.l.r.l.l (by decide +kernel) part_llllllrllrrrlrrllrlll part_llllllrllrrrlrrllrllr

theorem part_llllllrllrrrlrrllrlrl : start.l.l.l.l.l.l.r.l.l.r.r.r.l.r.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd8b996cd8d9b0d9b0d0e71b85b362d9cc6ce61ce39c1ce20d9b16b66c6cd8738686e370b6716ce636730dc6e0d90356a6b50
  decide +kernel

theorem part_llllllrllrrrlrrllrlrrll : start.l.l.l.l.l.l.r.l.l.r.r.r.l.r.r.l.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x7670ad67474eca375053c95b746c28dc9738e70c6e474e8d69b433674c6b61ad8d6c1cb90d72d9c306b64e8d6d385b63a36c70c6d7240
  decide +kernel

theorem part_llllllrllrrrlrrllrlrrlrll : start.l.l.l.l.l.l.r.l.l.r.r.r.l.r.r.l.l.r.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6b4cd96b31d0d9ae4c35a66b58e1d335b31c0da71b6368396d274738d8cd9b1ad86c356cc1ad336972e70c6b41b2d9368e5a6ccd1ad435a66cccdc698d681ad8da35b1b40d69b46b635a1e46cda635b0d9b1ad8397380d66ccd86d61b68dc1ad9a6368d6b46d06d8e398d6b1c73074ce98d730e6731b3606d38d98d6c6d1b38d8359b3360dc9ada61ad35a0d9b1b46c6cd8d9b0e5a1b3366c61ccd98da71ad8d835a6d33580d69ad1b46d8e1cb4da66a35ac366b46c0d7266acd998d6a1d335ac9b41ad3369b0d9b4c072e4d723669b360dad36835ac66d8e1ad335ac707336399cc1ad8d68d69ad00
  decide +kernel

theorem part_llllllrllrrrlrrllrlrrlrlr : start.l.l.l.l.l.l.r.l.l.r.r.r.l.r.r.l.l.r.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1ad98e8d9ad1b60d6cc746b399a368366731ad3369c0d9d31ad86cd8d6c0e66c7331ab51cce6399cc366b41accd9c635a8da71ac6cd8d8d9c1ace6606cd36369c359b31b46cd68d81b35b274366b4c366cc6b6980d69ad1b34d6c1d9b06cd98d9b4c366c6cd8369b46d3680db1c731b35a36c371c1b36399b06d8cdb18da66d8e0d9b1ccd81b4d730e6d0e746e0e6731d336986b4d6874dcc39b40d99cc6d8e3660d673346b46b4d68db06cb598d68d69b3361ad606cce6369c6ce01ad3968d9ac35ad35a0d99b386d8cd986cd8d9b06ce635b0d6c6b600
  decide +kernel

theorem part_llllllrllrrrlrrllrlrrlrl : start.l.l.l.l.l.l.r.l.l.r.r.r.l.r.r.l.l.r.l.r.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r.r.r.l.r.r.l.l.r.l.r.r.l.r.l (by decide +kernel) part_llllllrllrrrlrrllrlrrlrll part_llllllrllrrrlrrllrlrrlrlr

theorem part_llllllrllrrrlrrllrlrrlrrl : start.l.l.l.l.l.l.r.l.l.r.r.r.l.r.r.l.l.r.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x74cd9ae4c6ba60e4e6ad68786b933738672d9c31ad90e672e93a06d335b1b40da9c73a3729b507235a672db18e8d6b61d8372746e63a06ad4da86cd3a746e4c3ac7946ccd66b0e99b8e340d731b36cc6d0366b61b91b38d66b839c6ce06b633671ad8707335b1ad0e99acd70d6c0d99b1ad8da3671b01b98cdb386c3972e4c36c6b661ad68d99b3606cd8cd9b1b361b900e96dc98d1ae91ad3369738d9c31ae4366b93a01abc535728d726d1b38d39c6c68d99a738e340e66e80
  decide +kernel

theorem part_llllllrllrrrlrrllrlrrlrrrl : start.l.l.l.l.l.l.r.l.l.r.r.r.l.r.r.l.l.r.l.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x72ce5a35ad8746e3872e71c3a36d8740e5729ab94371b6706cda369b1b35a072d6c6b61b81b70db4da0d6ce6c074f236b872da6c0e5b38d9b0e0db5a1b3671cb981e2d69b46d6c01b35b1b0e66cd8db0399b1b4ce703b1b986d35cc0d69b46ce35b06b98d68da6d1b3606cce366c6c6b606d69b0d6b5368366c74cd9c01dce18d365ce8d9b0e1c8f269ae5b4e18d0da6738dc31ad1b338d9b1b1ce0d6cc1adc98e8d9b19b3635b0da1ad980395e29caf146b4d68d9c69b36346ce34d9b1a073a3740
  decide +kernel

theorem part_llllllrllrrrlrrllrlrrlrrrr : start.l.l.l.l.l.l.r.l.l.r.r.r.l.r.r.l.l.r.l.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1d2ea4d68d6c9d1cb671c3a1d3396b631d0369c39731ad1b670e36ce1b90e5b70c1ad3a399e4e1adc9072d8ce5b18e5c8d9b1b61cb706cd8db0e71b81b33371c6c0da5b31ad1b38d9b0e369b1b361cb90d973370c06ba4d68d9ad31ae980d5a9b51d34d95b3346ad99a06cdc0
  decide +kernel

theorem part_llllllrllrrrlrrllrlrrlrrr : start.l.l.l.l.l.l.r.l.l.r.r.r.l.r.r.l.l.r.l.r.r.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r.r.r.l.r.r.l.l.r.l.r.r.l.r.r.r (by decide +kernel) part_llllllrllrrrlrrllrlrrlrrrl part_llllllrllrrrlrrllrlrrlrrrr

theorem part_llllllrllrrrlrrllrlrrlrr : start.l.l.l.l.l.l.r.l.l.r.r.r.l.r.r.l.l.r.l.r.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r.r.r.l.r.r.l.l.r.l.r.r.l.r.r (by decide +kernel) part_llllllrllrrrlrrllrlrrlrrl part_llllllrllrrrlrrllrlrrlrrr

theorem part_llllllrllrrrlrrllrlrrlr : start.l.l.l.l.l.l.r.l.l.r.r.r.l.r.r.l.l.r.l.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r.r.r.l.r.r.l.l.r.l.r.r.l.r (by decide +kernel) part_llllllrllrrrlrrllrlrrlrl part_llllllrllrrrlrrllrlrrlrr

theorem part_llllllrllrrrlrrllrlrrl : start.l.l.l.l.l.l.r.l.l.r.r.r.l.r.r.l.l.r.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r.r.r.l.r.r.l.l.r.l.r.r.l (by decide +kernel) part_llllllrllrrrlrrllrlrrll part_llllllrllrrrlrrllrlrrlr
