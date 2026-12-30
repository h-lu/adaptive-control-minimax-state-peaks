module

public import PeakReview.Proofs.MixM0Base

/-! Mixed root zero, proposed leaf ranks 28414572 through 28436729. Every instruction is checked by kernel reduction. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M0

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrrlrrlrrllrllll : start.l.r.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1cb998d69cb439c6cd8738e70738d9b0e71ce0369b1b1ad36369c1cce6366730738d9b1b4d60e71b8dc0db1b359ac1ce39c035b38c6b35b163b46d9b03b1b1cf0356cc9b646cd9b06cd58e6b01b38ce71cf41b38366c5b3626d9b11b4da366c6cd81cb35a5b0ecd874b81b32d9b1365b362366c6cd835b29ad991ce369b400
  decide +kernel

theorem part_lrrrrlrrlrrllrlllrl : start.l.r.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x7a3ad8370dd18ecd86d9cc1d6c3acd81e3ad0de80d9b16cd8c72d9b11b4d8d9b1ad81ad8b366c5c3966b62e06cd8b66c63596cd88d9b1b360d9a5b3626ad9a4738d9b00ece61b66ce07ac3ace607a3ad837a06e66c36d9a0db361ad8e71ce03ad1b5a1d6c3b39806b2d9b1366c8d5b3626d90da9b51b4da06d358d9b30db1ac6b63660e6c73474d8e9b0369b46cd8d6c1b32d9936699b36306cd4d9b2369ac6d36600
  decide +kernel

theorem part_lrrrrlrrlrrllrlllrr : start.l.r.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1b639d6c0d9b0d69b86d360d9c7386cce60e6a7351b36366cc1b368da7341b369b4356a6cb590e71cd39a80d9cb1d98dd06b4e9b41acda670d9ac35b1b606e4e369c36c9b1b4e06d3669366c8d6c6cd8c6d8d9b1836a6d46d366369b330366b635b06ab65366c5b3621b369b435a6ccb66900
  decide +kernel

theorem part_lrrrrlrrlrrllrlllr : start.l.r.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.r (by decide +kernel) part_lrrrrlrrlrrllrlllrl part_lrrrrlrrlrrllrlllrr

theorem part_lrrrrlrrlrrllrlll : start.l.r.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l (by decide +kernel) part_lrrrrlrrlrrllrllll part_lrrrrlrrlrrllrlllr

theorem part_lrrrrlrrlrrllrllrl : start.l.r.r.r.r.l.r.r.l.r.r.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1ceb61b878eb41b8dd06cd70d9ae0e6c78d80d738c6b68d65ad837474b6c0dc6da1e8dc0d6a9b6646b4d6c366c6cd81b4e366d1ad8d6c00fa3339b1b8736c381d4f46e1d35b0736c386b8d6c5b0d9ae0d9b873600
  decide +kernel

theorem part_lrrrrlrrlrrllrllrr : start.l.r.r.r.r.l.r.r.l.r.r.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x733371bd0730d6c5b3631bb186b636c366c6cd81ad8d6c5b43b361b681b32e66c4d9a5b3630d69b46cd8d9b0356cc9b6691b3635b1ad80366c69cd8e78366c1ad3b30da7836747381b6366369b30db1b31b63660e9b1cd874d8e9b0366c6cd8c6d366c61b36366c6366c6cd8c1ad358d9ccc35b1b31ad8d9803a9d9b0e9b360f475b03c75a1bb035b16c6cd8cda1d9b0ec5b41d9b0e96c3ad1d9b006af475b06c7a30d6c66d86cd8cd6c1d9b0e99b60766c3a66d83ad8766c06cd8cd9b18ec5b3630d9b1b61b398d9b035b19b46cd8cd6c1d2da35b19ad800
  decide +kernel

theorem part_lrrrrlrrlrrllrllr : start.l.r.r.r.r.l.r.r.l.r.r.l.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.r.r.l.l.r.l.l.r (by decide +kernel) part_lrrrrlrrlrrllrllrl part_lrrrrlrrlrrllrllrr

theorem part_lrrrrlrrlrrllrll : start.l.r.r.r.r.l.r.r.l.r.r.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.r.r.l.l.r.l.l (by decide +kernel) part_lrrrrlrrlrrllrlll part_lrrrrlrrlrrllrllr

theorem part_lrrrrlrrlrrllrlr : start.l.r.r.r.r.l.r.r.l.r.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1af475ac1cf99070
  decide +kernel

theorem part_lrrrrlrrlrrllrl : start.l.r.r.r.r.l.r.r.l.r.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.r.r.l.l.r.l (by decide +kernel) part_lrrrrlrrlrrllrll part_lrrrrlrrlrrllrlr

theorem part_lrrrrlrrlrrllrr : start.l.r.r.r.r.l.r.r.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1e4e9cf0dc3746366b1cd87363701ad9c63672c76361e363706acd996359acb0d9ac78d806b39c6e878c3786e878c6b66c6c6b6366c0e761b806b71e1a39ad871a7638e760d9b03a6dd1981b3366c6c359ab1acd961b3639b06cda8d9b0e6c6cd80d9b1b1b4d8dc1ce36399b06d368da6d0e6c6cd8369b46d39a1ce366d00fa331d8e6c39d839c6e0d66cb1b63586cd639d01e2cf475a1b86cc35966cd8b1b5b0e961d8e58ec75b01b2d9b135b2366cd83566b2c6b365803738e70d9b0dc6b61b3981b64d9b1b361b8e706e366c366d8079d1c6734e70dc6c0ea736370dc78366b1b361ad8e7000
  decide +kernel

theorem part_lrrrrlrrlrrllr : start.l.r.r.r.r.l.r.r.l.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.r.r.l.l.r (by decide +kernel) part_lrrrrlrrlrrllrl part_lrrrrlrrlrrllrr

theorem part_lrrrrlrrlrrlrllllll : start.l.r.r.r.r.l.r.r.l.r.r.l.r.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x6e9b98668e9b361ad8d9b0766c3b360766c3a6cd83d1d6c06cd8b68d9b19ad835b1b361b36366c0d6c6cd86cd8b686d9b0ec6cd803746675ad0e9acd9b037a0f47b0781b36335b0d9b19ad83b1b361ad8d9b03b1b361b36335b0766c3a6cd80d9b19ad86cd8cd86cd8cd9b0d9b19b3606cd8cd6c366c66b60d6c6cd86cd8cd6c00
  decide +kernel

theorem part_lrrrrlrrlrrlrlllllr : start.l.r.r.r.r.l.r.r.l.r.r.l.r.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x7a3ad60d8dd18e9ace61ad9a3666ce075b0dacda075b0e9acda0de80d9b19b46cd8cdb06cd8d8d9b19ad81b362d8d9b19b43a6cd86b63606cd8b66c6366c5b362366c6d8d8366c5b3631b32d9b11b36366c03a6b3661ad68d99b3607ac3b36681d6b0dacd9a0de81ad35a36366cd8366c6cd86cd873366c0eb1b34d9b06ad68d8d9cd80eb1b3636706b3636366ce0766cd0e9b34d9c01b363366c6366c5b3630d9b1cd8db0366c66cd8c6cd8b66c61b3636c36731b360366c66e3631b362d9b186cd8db1b06cd8cdc6c6366c5b3630d9b1b636c00
  decide +kernel

theorem part_lrrrrlrrlrrlrlllll : start.l.r.r.r.r.l.r.r.l.r.r.l.r.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.r.r.l.r.l.l.l.l.l (by decide +kernel) part_lrrrrlrrlrrlrllllll part_lrrrrlrrlrrlrlllllr

theorem part_lrrrrlrrlrrlrllllrl : start.l.r.r.r.r.l.r.r.l.r.r.l.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1bd0ce4dacd9b0758d9a6cd81ec3ad607ac3b3668370366b46c6cd8cd6c1ad8d9b0d9b1b3606b6366c366b1b0e9b361d8d9b01b363366c366c66c359b61b1b363366c0d9b19ad86cd8cd6c1b358d9b0d9b19b3600ecd6874d6736073d81e8eb60d86ad9a366c6cd835a6b46c6cd9c0dacd9b0758d9a6cd80e9ad366c1ad9a366c6cd81d6b0ecd9a01b36335b0d9b19b0d9b19ad86cd8cd6c0d9b19ad86cd8cdb06cd8d9b0d9b19ad80d9b19b3631b362d9b11b3639b1b06cd8cd9b18d9b16cd8c366c7366c36c00
  decide +kernel

theorem part_lrrrrlrrlrrlrllllrrl : start.l.r.r.r.r.l.r.r.l.r.r.l.r.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b34d9b0d9b1b360d69ad1b1b6366c0eb1ad35a1acd9b0e71ce035b346ccd9b06b4d68d8e66ce06d66b43ac6d39b00d9b1b361b36366c1ad35a36366c6cd81b36366c35a6b4366c6cd8738e701b3635b0d9b1b360d69b1b1ad8d9b0359b361ad35a1b34d9b0e6c7380366c5b3626cd91b362d9b1399b21ce2d9b1366c8d9b16cd89b3640da6c9cd1ad8d98db1a86cd8e68db1b1b4d81b636366c6cd83665a6cd8cd9c436c6c6cd8d6c1b2d4d9b19b3880
  decide +kernel

theorem part_lrrrrlrrlrrlrllllrrr : start.l.r.r.r.r.l.r.r.l.r.r.l.r.l.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1d63669b360d673346cd8d9b03ad6874d66cd80ecd9a1d4d9a6cd81e8f60366c6cd86c7336706cd8d9b0d9b0db1b3606b668d9b1b360d69ad1b1b366c06b399a366c6d835a6b46c7336703a6b39a1ad68d9b1b3600d9b19b3631b362d9b186cd8e6c6c1b363366c6366c5b362366c6d8db01b362d9b18d9b16cd88d9a6d8d8366c5b8d8c6cd8b66c46cd8db1b00
  decide +kernel

theorem part_lrrrrlrrlrrlrllllrr : start.l.r.r.r.r.l.r.r.l.r.r.l.r.l.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.r.r.l.r.l.l.l.l.r.r (by decide +kernel) part_lrrrrlrrlrrlrllllrrl part_lrrrrlrrlrrlrllllrrr

theorem part_lrrrrlrrlrrlrllllr : start.l.r.r.r.r.l.r.r.l.r.r.l.r.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.r.r.l.r.l.l.l.l.r (by decide +kernel) part_lrrrrlrrlrrlrllllrl part_lrrrrlrrlrrlrllllrr

theorem part_lrrrrlrrlrrlrllll : start.l.r.r.r.r.l.r.r.l.r.r.l.r.l.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.r.r.l.r.l.l.l.l (by decide +kernel) part_lrrrrlrrlrrlrlllll part_lrrrrlrrlrrlrllllr

theorem part_lrrrrlrrlrrlrlllrl : start.l.r.r.r.r.l.r.r.l.r.r.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1d4ecd86d9b07a3ad81e3b60dd81ad8d9b0d9b19b60ecd874d9b036cd876366c1d6c3b3600d5e8eb583637461d8cda366c66d83b361d366c0ecd874b6875b0ecd80d9b19b61b3633686b6336c366c66d81ad8cdb0d9b19b60e9b361ad8cdb003e8b3b476c1d36c1d35b0e074f1da1bb073b0c74d9b0e5c3b61db03b61d6c1d8d6c00
  decide +kernel

theorem part_lrrrrlrrlrrlrlllrr : start.l.r.r.r.r.l.r.r.l.r.r.l.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x72cf58766cd06e1bd0c35b1b361b36336c1b66c3b1b36074d9b0d6c6cd83b361d9b01b36336c366c66d8366c6c6cd8cdb0366c66d86cd8cdb076366c366c6c03d875ad06c6cc7535a6ce0d6b466ce60eb586d66d03ad6874d69b306f601b36336c366c66d0d9b1b1b36336c0d9b19b61b36336c1d366c35b19b60366c66cd8c6cd8b66c46cd8db1b06cd8cd9b18d9b16cd88d9b1b636c00e9d6c3b360e783b1b361ba0ec6cd86b6366c1d9b0db360766c3a6cd83b61d9b006b7a19a3a6cd86b6366c1d9b0ecd81d9b0db360f476c06cd8cdb0d9b16d0ec6cd86b6366c0d6c6cd86cd8cdb0766c3a6cd800
  decide +kernel

theorem part_lrrrrlrrlrrlrlllr : start.l.r.r.r.r.l.r.r.l.r.r.l.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.r.r.l.r.l.l.l.r (by decide +kernel) part_lrrrrlrrlrrlrlllrl part_lrrrrlrrlrrlrlllrr

theorem part_lrrrrlrrlrrlrlll : start.l.r.r.r.r.l.r.r.l.r.r.l.r.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.r.r.l.r.l.l.l (by decide +kernel) part_lrrrrlrrlrrlrllll part_lrrrrlrrlrrlrlllr

theorem part_lrrrrlrrlrrlrllr : start.l.r.r.r.r.l.r.r.l.r.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1be8a2cfa2ceb968759cd81bd073d4381e53d61d5cd06e1bd0c74e6c763836cd8db1d80eb99a1d3969b36603ae61e67381e8f5801e8f7a19a0758d5e9ad87a0e60e0
  decide +kernel

theorem part_lrrrrlrrlrrlrll : start.l.r.r.r.r.l.r.r.l.r.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.r.r.l.r.l.l (by decide +kernel) part_lrrrrlrrlrrlrlll part_lrrrrlrrlrrlrllr

theorem part_lrrrrlrrlrrlrlrlll : start.l.r.r.r.r.l.r.r.l.r.r.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1f458eb61d366c1d8eb6078ed0e706b638d9b170e9b361ad8d9b039ad1b4e1da36b600e59ec3ad60dc37186b6366c366c5b0db361d8d9b036cd876366c1d6c3b360366c5c6cd8b61b3636366c5b06cd2cd9b170ec6cd86b63600dd35b0e393b1b6878ec1cf0e9b601d4ed1d6c1cf06d8d9b0dd074d6c35970eb61d366c0ec735b0763b400
  decide +kernel

theorem part_lrrrrlrrlrrlrlrllr : start.l.r.r.r.r.l.r.r.l.r.r.l.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x73b0cceb61d366d07a3d81e8eb60d8366c6c6cd8b6876366c35b1b36076366c366c6cd83b361d366c06cd8b6366c5b0d9b1b1b362da0d9b171b362e1ad8d9b0d9b1b00eb586d66cd81bd06f4386b58d9a738359ccd86cd8d6c0ecd61d4d9a736036cd61d63669cc1e8eb5806cd8cda366c66b60d9ac6c6cd8cd6c0d9b16d1b3633686b6366c366c6c0d9b16cd89b362d9b11b36369b06cd8b66c4d996cd88d9b1b3600f2c766c3a6cd83b61d9b03b1d6c1d35b035b1b361b36366c1d366c3b1b36074d9b0d6c6cd83b361b66c01af475b06e86e8c35b1b361b36366c1d9b0e9b3606d9b0ec6cd83b361d9b01b362db0d9b19ad8366c6cd86cd6366c0d9b1b361b362da1d8d9b0d6c6cd800
  decide +kernel

theorem part_lrrrrlrrlrrlrlrll : start.l.r.r.r.r.l.r.r.l.r.r.l.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.r.r.l.r.l.r.l.l (by decide +kernel) part_lrrrrlrrlrrlrlrlll part_lrrrrlrrlrrlrlrllr

theorem part_lrrrrlrrlrrlrlrlr : start.l.r.r.r.r.l.r.r.l.r.r.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1d3c75a1d36c1d35b0e1cd6c3970ec75b03c76873c035bd0e391b66c3970ed875b03b475b07635b0366c5b1b362d874d9b0d6c5d072e35b16c3ad1d366c00d66d8d9b0dd0dd1874db0e393b361d9b07b0eb6078eb60e7600d673c37437461d8d6c3743d18ecd874d9b075b0ecd81e3ad0dc074dcec3340
  decide +kernel

theorem part_lrrrrlrrlrrlrlrl : start.l.r.r.r.r.l.r.r.l.r.r.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.r.r.l.r.l.r.l (by decide +kernel) part_lrrrrlrrlrrlrlrll part_lrrrrlrrlrrlrlrlr

theorem part_lrrrrlrrlrrlrlrr : start.l.r.r.r.r.l.r.r.l.r.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x79dc66198
  decide +kernel

theorem part_lrrrrlrrlrrlrlr : start.l.r.r.r.r.l.r.r.l.r.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.r.r.l.r.l.r (by decide +kernel) part_lrrrrlrrlrrlrlrl part_lrrrrlrrlrrlrlrr

theorem part_lrrrrlrrlrrlrl : start.l.r.r.r.r.l.r.r.l.r.r.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.r.r.l.r.l (by decide +kernel) part_lrrrrlrrlrrlrll part_lrrrrlrrlrrlrlr

theorem part_lrrrrlrrlrrlrrlllll : start.l.r.r.r.r.l.r.r.l.r.r.l.r.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1b4d8d6c6d8367383b1d86d68dad0738d6c6b6036696cd26cd8ccd9b1b186ccb66935999accc1b2d936699b34d0d8d5a9b336686d039c6d386ce61d8f0db46d839c6b636c06ccb64d9a5b323665b26cd8cd990d5a6ccd61c6ad3669b30d80d9b1b361ae6366c1d368e9b41cd9b0e6cd83a6cd874d9b0366c6ce61b398d9cc06cd8ccd9b198d9b171b36338366999b36331b32cd9b160d9b16cd8c6cd8b66c46cd86cd8b66c63665b362367301ad8da366c6cd8369c6d8db039b361cdb06d366c39b3606cd8d6c36731b3980d9b1a66ccc6cd8ccd9b1986cd8ccd998d9b199b363306cd8d39c6366c66cd8c35b0d9b1a6cd8d1b363366c686b600
  decide +kernel

theorem part_lrrrrlrrlrrlrrllllr : start.l.r.r.r.r.l.r.r.l.r.r.l.r.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1b8d70e9b34739c6c0d9b1d4dccd80d66d3386cd9ac1ad635b40da6d1b386e4e369c0d99b363873474e39ce361b66c06b698da39c6e66c36cd806b638d66b46d836c6d30ec761ad98db03666cd8d87391cf0da9b406cb5b135a8d6d26b50d6c5b3626b646cb66c4dc80ecd86d9ac1ceb6073d0de81b4d37350e9a6b98d9b039d9a1bb301b364e8d6a70e71ce06b98e71ce0dd366c0d6cc6cd86ce70d69ad039ce39c1b671ce0766c3a6b4d680eb4738d86b59b360738e70d9b0ecd86b4d81cd9a36d9b035cc6cd8768d9b00d5b349b66c1ab664db3606b536cd8369b6600
  decide +kernel

theorem part_lrrrrlrrlrrlrrllll : start.l.r.r.r.r.l.r.r.l.r.r.l.r.r.l.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.r.r.l.r.r.l.l.l.l (by decide +kernel) part_lrrrrlrrlrrlrrlllll part_lrrrrlrrlrrlrrllllr

theorem part_lrrrrlrrlrrlrrlllrl : start.l.r.r.r.r.l.r.r.l.r.r.l.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6d8d8d6c6d83671b4d836d86d87366c39b60763b0db46d80d996b26cd8d8cd991b34b664d9b1b19ccd886ccd8d9b1a7330e3599b31b3634d9c61b0399b386ce61b38db1b0e71b63606ad3665a8d96a6ccb64359ad19ad36668e036731b361b398d9cc1b3636c35b1ad81b4d9ad0e6cd835b1b35a1b6366b40e6cd87366c1d366c369b3601b3634cd9b1a6366c669b36330d9b1a66cd8d8c6cd8ce366c660d9b1a6cd8d1b363366c61ad86cd8d366c6c366c66cd8d0d9b01b6368d9cc6b60da71ad8da0e6cd86d86cd9ad0e6cd81b636c39b361cdb00d9c65b326cd8d3366c646cd8d2d99366c6c66cd8d3073334d9b19b38c368d9b19b31b3634d9b186d00
  decide +kernel

theorem part_lrrrrlrrlrrlrrlllrrl : start.l.r.r.r.r.l.r.r.l.r.r.l.r.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x738e70d9b0d6cd8d9b035b346cd86b4e70d9b035cc6cd86ba6cd81d366c35ac6cd80ecd86cd86b66c6cd81ce39c366c39c7386cd81d6c366c36cd8d9b03667386cd873639c366c0366c6cd89b61b36366c4db06cd3664db0d5a9b6036cd8738e7072d9b1b3606ccd9b0d9b0d99b361ce39c075b0e71ce0d6cd8d9b039a7386cd86d9b0e71ce01b366c39c73835b19b36366c0db361b361b66c39c7380db361ce39c1b3366c6cd81b66c366c36cd8738e7006cb66c4d9b360d96cd89b366c0d5b326ce61ab664d9b3600
  decide +kernel

theorem part_lrrrrlrrlrrlrrlllrrr : start.l.r.r.r.r.l.r.r.l.r.r.l.r.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1b4cd6cd0d9b19b660db361ce39c1cd9b0e71ce035b661b4cdac1d68e71ce0db4738e700d9b1c6d86cd68d8db41b3668e71b0d6c6cc738d81b4ce366c71e0da9b346cd6399b00d6c9b3351ad93666a1b2d9368d6c9b40d9b1c6b4d9a3706cd8d6c61b6636c366c738e706cd8e71b01ad8cd9ad1b435b1b30dac6d1ad39c73836738d806b4d68d8d9b1b361ce0d9ac6cd8c36cd61b5ad06cd366c359b360366b1b1b34d9b0d9b06cd8d9b1c1b68db4359b361ad9a01b362d9b13665b36235b16cd89b32d9b10d9b16cd89ad91b362d9b1396c80
  decide +kernel

theorem part_lrrrrlrrlrrlrrlllrr : start.l.r.r.r.r.l.r.r.l.r.r.l.r.r.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.r.r.l.r.r.l.l.l.r.r (by decide +kernel) part_lrrrrlrrlrrlrrlllrrl part_lrrrrlrrlrrlrrlllrrr

theorem part_lrrrrlrrlrrlrrlllr : start.l.r.r.r.r.l.r.r.l.r.r.l.r.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.r.r.l.r.r.l.l.l.r (by decide +kernel) part_lrrrrlrrlrrlrrlllrl part_lrrrrlrrlrrlrrlllrr

theorem part_lrrrrlrrlrrlrrlll : start.l.r.r.r.r.l.r.r.l.r.r.l.r.r.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.r.r.l.r.r.l.l.l (by decide +kernel) part_lrrrrlrrlrrlrrllll part_lrrrrlrrlrrlrrlllr

theorem part_lrrrrlrrlrrlrrllrll : start.l.r.r.r.r.l.r.r.l.r.r.l.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6e8cceb5a1d69cc1bd06f60e0d9b19b61b36336c1d366c35b19b6074d9b0d6c66d83b361d366c06cd8cd9b18d9b16cd8c366c6d86cd8d9b0366c66d1b36336c1ad8b68d9b19b600eb5a1d69cc1bd06f4386d9b30e5ccd9c0eb36874da6cd80eb39a1b66cc1e8eb5a01b363366c635b16cd8c366c6d86cd8d9b0366c66cd8c6d6c61b3636c366c6cd80d9b19b8dc31b362d9b186cd8db1b606cd8cd9b18d9b16cd8c36c6c73636c00
  decide +kernel

theorem part_lrrrrlrrlrrlrrllrlr : start.l.r.r.r.r.l.r.r.l.r.r.l.r.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1e8ed0f475b0371b0db361b66c1d9b0f339c0736c3d1d6c0356cd26cd9b06ad9936cd81ad4d6cd8369ad9b00da6cc6cd986d8d98db1b306d36366c3a6c74d81ad8d9b18db1b3630d9b1b3631b36366c60da6cc6d367186b636635b1b300db361ae66c1d9cc36cce701e8db43d1ec06ba399d0e9ccd86db340db1ae1d9b0dccd806b664d9a6cc8d6b26ccd990dc9ad1b4da06d8d9b18d9b2366c6cd8c6d8d9c60da6cc6cd986b636636c6cc0d6c6d86ce6366c1b363366c4d69ad19b36306b6366c6369b362366c6cd8c6b6366c600
  decide +kernel

theorem part_lrrrrlrrlrrlrrllrl : start.l.r.r.r.r.l.r.r.l.r.r.l.r.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.r.r.l.r.r.l.l.r.l (by decide +kernel) part_lrrrrlrrlrrlrrllrll part_lrrrrlrrlrrlrrllrlr

theorem part_lrrrrlrrlrrlrrllrrl : start.l.r.r.r.r.l.r.r.l.r.r.l.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1d66d0eb1b4d9b03d1d6b03d1d6cd06c359b1b1b39c1b34d8d8e66ce074d66cd835ad1b36366c074d9a6cd835b19b39c0eb586d66cd00d9b19b3631b362d9b186cd8db1b606cd8cdb0d9b19b60d9b19b61b36336c06cd8cd9b18d9b16cd8c366c6d8d8366c66cd8c6cd8b66c61b3636c6d8035cc6cd366c1b3633666ce06d66b43ac6d39b01b59b30d6cd983d8766d01b5b0e71ce0d996b6366c0d67361ad35a1cd8e70e6c736036731ce39c1b2db1b360758d69ad0d67346cd8d9b00732d9b1366c8d9b16cd89b364365b3626cd91b38b66c4d9b206d36639b235b1b31b6358366c7346d8d8da6c0db1b1b398d6c1b362d9366c66cd886d8d9b18d9b2366c6ce31ad8e6600
  decide +kernel

theorem part_lrrrrlrrlrrlrrllrrrl : start.l.r.r.r.r.l.r.r.l.r.r.l.r.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1cb738d835b19b9c6c0ed1ce39c1ad6c6cd80d6d9b06ccdb36074e71ce0dd366c036c66d986cd8e36cc1b66c39c7383666b639c6c07336cc35b19b660ed1ce39c1ae738d803665b3626cd8d9b11b32d9b1366c6cd886b713669b235b26ccd40da71ad8da1b38b64d9b19b3621b39939b235b1b3631b4d9c41b6368d9b1ad836716a6cd8b66c436c6c6cd8db06cd8b99366c66cd880
  decide +kernel

theorem part_lrrrrlrrlrrlrrllrrrr : start.l.r.r.r.r.l.r.r.l.r.r.l.r.r.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6e6c73835b66c0e9cd8e706b98e71ce036cd9c1b99ce0759b436d39c035b9c6c1b33738d81cce70e71ce0eb61ce39c06db360d6d9b03b1ce39c1ae639c7380366c66cd89b363646cd8b66c6366c7321ab669366c6c8d5b326cd8d90369b3631b3646cd8d9b18db1b38c1b36639b235b1b31b4d981ad8da366c6b60d9b16ce26cd8cd9b10db1b1b3635b06cd8ce64d9b19b36300
  decide +kernel

theorem part_lrrrrlrrlrrlrrllrrr : start.l.r.r.r.r.l.r.r.l.r.r.l.r.r.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.r.r.l.r.r.l.l.r.r.r (by decide +kernel) part_lrrrrlrrlrrlrrllrrrl part_lrrrrlrrlrrlrrllrrrr

theorem part_lrrrrlrrlrrlrrllrr : start.l.r.r.r.r.l.r.r.l.r.r.l.r.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.r.r.l.r.r.l.l.r.r (by decide +kernel) part_lrrrrlrrlrrlrrllrrl part_lrrrrlrrlrrlrrllrrr

theorem part_lrrrrlrrlrrlrrllr : start.l.r.r.r.r.l.r.r.l.r.r.l.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.r.r.l.r.r.l.l.r (by decide +kernel) part_lrrrrlrrlrrlrrllrl part_lrrrrlrrlrrlrrllrr

theorem part_lrrrrlrrlrrlrrll : start.l.r.r.r.r.l.r.r.l.r.r.l.r.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.r.r.l.r.r.l.l (by decide +kernel) part_lrrrrlrrlrrlrrlll part_lrrrrlrrlrrlrrllr

theorem part_lrrrrlrrlrrlrrlr : start.l.r.r.r.r.l.r.r.l.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x766726b637836703b36368d9c39da1c738e7072e71e00eb671876667a37437a0d9c03e51e5b36381bd40f2cdc670793b48ec79839c6e0f339c2e71ce1366c66cd8c1da5ad272da4077687686d1bb3983b360d83d6c2ecd84dc66da30e5c9cb90e6b3668673666cd831ad8d9b0e35b1b35861d6c2eb584ed175b08074f46d6c1e8f606e361b6730e99d683b339c1b6678e03b46da1e8eb98036b1b698e3b4761d730ece60371b87a3d80d6c71b358db06e61d6c3b43738e706e71ce01b369c38f1c75cc3b39800766c71b38e70d9b03738e7438f2e935b16b621ce39d00ecb71b1b0766c731b39c3d1ba0da6c00
  decide +kernel

theorem part_lrrrrlrrlrrlrrl : start.l.r.r.r.r.l.r.r.l.r.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.r.r.l.r.r.l (by decide +kernel) part_lrrrrlrrlrrlrrll part_lrrrrlrrlrrlrrlr

theorem part_lrrrrlrrlrrlrrrlll : start.l.r.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1d68db43d8766c0dc6e0dc6da1d9b0dad81b63c75a0366c5b3626ad9b11b366c1ab66935b2367381b32d9a4d96cd88d9ac35a9ad646cd80dad1ba8759b0e7339c07363ad1d6c06cd8db31ce66c0d6c74ecc06d4d6a369b43671ce06d368d9a9b364369b46d36839c6d361ab4d96c86ce70d69ad00de871a75b0db360f475b03d1d6c1b06ccb366c58e9b361ad8b0e66b2c768e9b3603596cd89ad646cd9b06cb366963566b2c075b0dace60e7b039ec1b0dae61aad9ce06d9b0eb1b3981d9b0dad83d1d6c0366c5b3631b2d9b11b36366c1b362cd9b170d6c59b362e06cd8b66c4d996cd88d69b360d9b16cd89b2d9b11b366c00
  decide +kernel

theorem part_lrrrrlrrlrrlrrrllrl : start.l.r.r.r.r.l.r.r.l.r.r.l.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1d366c35ac6d3983d8766b03d8766c1bd0366c66ce61acd8ce67381d8d6730d9b347339c074d9b0d696ce60eb61d366c0366c5b3626ccb66c46cd8d9b06cd8b366c5c366c5c6cd8b81b362d9b136696cd88d69b360d9b16cd89b2d9b11b366c0359cd86ce36706cd8d369b3607535a6b435b346cd8d9c074d99cc35b19b3983ad874d673406d6c39c7383665b36399b03669b386b361b38d9c39c7380e6738738e706ab6c6cd81ad6366c3669cd8738e7006cb66c4d9b2365b3626b50d96cd89b46b66c4da06cd939a8d6c6b1b63660e69b46d36366c0da6c6b635b06ad4d9b16cd88738da6d0d69b2d900
  decide +kernel
