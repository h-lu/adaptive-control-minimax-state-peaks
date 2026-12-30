module

public import PeakReview.Proofs.MixZ30.Part0039

/-! Mixed root zero, proposed leaf ranks 28382802 through 28405179. Every instruction is checked by kernel reduction. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M0

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrrlrrllrrrrllrll : start.l.r.r.r.r.l.r.r.l.l.r.r.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6f43d0f44ece61db607a3ab607a3d0d8366c66cd8c6d9b186b63371a374c1b363366c635b16cd88d9b19ccd8c74b66c606b636366c6b60da71b4da0d9b1b361b3636366c6cd803746cda1b741ad8d99b0dad81cd6b60e6b5b03ace874d99ad80db61cdb07a37601b3633666ce1b0d9b16cd8c35c6c66ce366c361b363366c60db19b98c6cd8b66c61ae6335b361b0d9b19b3630365a6cb91b4e366c6d81b4e369b0d96a6cb500
  decide +kernel

theorem part_lrrrrlrrllrrrrllrlr : start.l.r.r.r.r.l.r.r.l.l.r.r.r.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x6e370f46da0e9ad874d6c0ed87987ad836d6c06ce63d1b680db361a6d9b0e706cd8cd6ce186d6c3636cd86cd8366c66b6c341b66339b31a366c66e630db3866d9b0d1b36336cd8606cb4d6c5b236c6c6cd8d6c0da6d1b4da1b2d9365b20399c9b68d6c1ad8d8e5b1ccd81d98ec8db5a1e6c0e6726d8e606cd9b0d98d6cd0db3866d9b0d839b361b31ad99a1b66c3636cd86cd80d9a66cb61b9c3366cd8686ce4e396c36cd869cd9b0e40d69b2d1ad365a1b3369b0d969b2d900
  decide +kernel

theorem part_lrrrrlrrllrrrrllrl : start.l.r.r.r.r.l.r.r.l.l.r.r.r.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.l.r.r.r.r.l.l.r.l (by decide +kernel) part_lrrrrlrrllrrrrllrll part_lrrrrlrrllrrrrllrlr

theorem part_lrrrrlrrllrrrrllrrl : start.l.r.r.r.r.l.r.r.l.l.r.r.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1d9cc3b6c0f4756c0f4756c1b0e9b335b074d99b3607a743a6cd8d6c07d0db5b03d877403671ad866cd8d9b0d86cd8cd9b186b6368cd9b1b361b0d5b19b363073366c33671b3618d9b16cd8c366c6cd866cd8d9b0d86cd8ce66e181b38d9b0db1c6cd8d6c0da71b4d86d36369b00e9ad6c1cd6c1d35c6d0e9b336c07b436da0eb61dd01b3666cd836ccd835b1b36366c1ad8d9b1b36039b5b06db41d3666d83a6ccd6c01b38d9b0cd99b361a366c67339c30d9b1b361b1b38d9b0d9c1b363366c6cd860db3616b6709b362d9b11ad9b0cd9b361a366c66ce3670c0d99b386ccd9b06ccda6c3699b4da00
  decide +kernel

theorem part_lrrrrlrrllrrrrllrrr : start.l.r.r.r.r.l.r.r.l.l.r.r.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1db43cc3b5b06dad80f87875cc3da036b6361d9b186d9b360db4d9b01e63b30ed6c1b6b600d9b361b1b36366c3986b66c335b361a1cd9b0d9c369b361b360d99b3619cb66c3606cd9b0ce71b38636cd866cd9b0c366cd869b36366c3661b66c339b361a06d3369b4369c6d3683699b4da1b4e369b403cc746db43b81d8e8dd8781db18ec8eb6361da703b2791e6c3cc06cd8d9c398d9b1b18d9b361a6ce634366c6cd86cd86cd8d8e1b366c3670da6cd86cd80e71a6738cc6cd9b0cd9b186cd8e6366366c66366cd869b38d9b0e40d6c6ce61ad8d9b300
  decide +kernel

theorem part_lrrrrlrrllrrrrllrr : start.l.r.r.r.r.l.r.r.l.l.r.r.r.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.l.r.r.r.r.l.l.r.r (by decide +kernel) part_lrrrrlrrllrrrrllrrl part_lrrrrlrrllrrrrllrrr

theorem part_lrrrrlrrllrrrrllr : start.l.r.r.r.r.l.r.r.l.l.r.r.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.l.r.r.r.r.l.l.r (by decide +kernel) part_lrrrrlrrllrrrrllrl part_lrrrrlrrllrrrrllrr

theorem part_lrrrrlrrllrrrrll : start.l.r.r.r.r.l.r.r.l.l.r.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.l.r.r.r.r.l.l (by decide +kernel) part_lrrrrlrrllrrrrlll part_lrrrrlrrllrrrrllr

theorem part_lrrrrlrrllrrrrlrlll : start.l.r.r.r.r.l.r.r.l.l.r.r.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1d8db360dc375b070eb61b66c1b6c1e36cd83780de1bae41f0da7681b8e6e07ad0f666cd80dda1b3b36039f078dda01b36366d1b0db360d9b1b36361d9b0366c6d3631b66c1b36359ad1b0db3600d5d6c2e472d9b438db61c35a66b4da366c1cd98736d8380
  decide +kernel

theorem part_lrrrrlrrllrrrrlrllr : start.l.r.r.r.r.l.r.r.l.l.r.r.r.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x6cd8d9b0e6b586cd8399b358da0db46cd9b06d69b0366c6cd86d99b360d9b06b63359b346cd81b4d9b0dc6cd8366cd8db00d9d9ac1b6cd8d9b01acd68db60d9b1d366c06ecd83759b340da761b363b3601ba6b4d6c0dad9366c6cd80d69b46d366c1b3635b1b3603759b341bb36366c06b398eb60d9b1b66c01b36366c4db38366c6cd8c6d9b0366c6cd89b986cd8d9b18db3600ecd85ec27366c33b3611b3638d9b1ad86cd836c6d8c35b19b3636366c1d98359ad1b1b36366c36706cd8d9b1c1b3636366c6b61b360d6c6b6300
  decide +kernel

theorem part_lrrrrlrrllrrrrlrll : start.l.r.r.r.r.l.r.r.l.l.r.r.r.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.l.r.r.r.r.l.r.l.l (by decide +kernel) part_lrrrrlrrllrrrrlrlll part_lrrrrlrrllrrrrlrllr

theorem part_lrrrrlrrllrrrrlrlr : start.l.r.r.r.r.l.r.r.l.l.r.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6e36cd83d236d6c1c369b1b8d9b06d9b1c1e36cd836c0d9b1da1da3b36074e366c7606f0dd683c6d3c06cd8ecd83ac766b40d6c786cd8dad80dd686ecd81b8d9b1d806cd8d9b18ecd8366c6cd8c75b0366c6cd8c6d9b06cd8d9b18db3600d7a2c6e66c38db8636c66b638d6c1e46e99b0e037871c9b6b60e378706d8de0d9c39bc1e3781b360d9b1b3631da1d3698f06cd8d9b1b0ecd8366c6cd8c768079726dc38e40
  decide +kernel

theorem part_lrrrrlrrllrrrrlrl : start.l.r.r.r.r.l.r.r.l.l.r.r.r.r.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.l.r.r.r.r.l.r.l (by decide +kernel) part_lrrrrlrrllrrrrlrll part_lrrrrlrrllrrrrlrlr

theorem part_lrrrrlrrllrrrrlrr : start.l.r.r.r.r.l.r.r.l.l.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6cf710e3b2ec47a5ad8e07b2d9b0769b1b8de0da01cf640
  decide +kernel

theorem part_lrrrrlrrllrrrrlr : start.l.r.r.r.r.l.r.r.l.l.r.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.l.r.r.r.r.l.r (by decide +kernel) part_lrrrrlrrllrrrrlrl part_lrrrrlrrllrrrrlrr

theorem part_lrrrrlrrllrrrrl : start.l.r.r.r.r.l.r.r.l.l.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.l.r.r.r.r.l (by decide +kernel) part_lrrrrlrrllrrrrll part_lrrrrlrrllrrrrlr

theorem part_lrrrrlrrllrrrrrlllll : start.l.r.r.r.r.l.r.r.l.l.r.r.r.r.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1ad98e6635b31b38c36cc758d983a6b1d8d98766c36cd80d99cd86cce6c1ab9a36673606cd8cd69b46366c66cd8c1ad98d9b18d9b31b3630ea7331ad98d9c6036731b3631b36366c61ad98e66366c6ce306b636635b1ccc3a6b1ad8d981b39c36730d99cd86ce7035a6b46b4d686cd8da6c1b3660d9cc6cd8c6cd8d9b186cd98d9b18d9b31b36300
  decide +kernel

theorem part_lrrrrlrrllrrrrrllllr : start.l.r.r.r.r.l.r.r.l.l.r.r.r.r.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1b36366c6366c6cd8c366cc6cd8c6cd8d9b1835b1b38c6b6366c61ad8d98d6c733036731b3987339b0d9cc1ad35a35a6b435a6b46b4d68367306cd8d9b18d9b1b3630d9b31b3631b398d9b180d6c6cd8c6cd9b11b36366c6366c6cd8c1ad8d9c6367388d6c6ce31ad8e6606cd8db0d9cc6cd8369b46cd86b4d68da6d06b60d9b1b3631b6366c46cd8d9b18d9b1b36300
  decide +kernel

theorem part_lrrrrlrrllrrrrrllll : start.l.r.r.r.r.l.r.r.l.l.r.r.r.r.r.l.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.l.r.r.r.r.r.l.l.l.l (by decide +kernel) part_lrrrrlrrllrrrrrlllll part_lrrrrlrrllrrrrrllllr

theorem part_lrrrrlrrllrrrrrlllr : start.l.r.r.r.r.l.r.r.l.l.r.r.r.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1bc36398e6d1bad06d8d835a7586d386d38d9c0db319d63b0ecd8766c072da6c74d7301ad9b18eb60ec71b6636cd80db4c78738ecc76601ad93666a35a9b3350d6d26d1ad93680e59ba70e3646f43d0f44eb61b67306f606f43703b1b36266ec49b3353b0d66a700
  decide +kernel

theorem part_lrrrrlrrllrrrrrlll : start.l.r.r.r.r.l.r.r.l.l.r.r.r.r.r.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.l.r.r.r.r.r.l.l.l (by decide +kernel) part_lrrrrlrrllrrrrrllll part_lrrrrlrrllrrrrrlllr

theorem part_lrrrrlrrllrrrrrllrl : start.l.r.r.r.r.l.r.r.l.l.r.r.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1ad8da366c6cd8369b1b636c0e6cd86d87366c39b3606ce635b0d9cc6ce60366c666cc9b3633366c661b3633367198d9b199b363306cd8ce718d9b19b3630d6c366c6c6cd8d86cd8cd9b186b60399b4e1b3661b8d8db1b83671ad8da06ccb64e665b323665b26ce333664359a73335871b336366c69b30d80d9b1b361d8d6c1d368f41d366c3a6cd83a6cd874d9b0367386ce61b39b0d9cd01b362e366c6639971b38b0d9b171b36331b2e367170366c5b3631b2e6473366c1b362d9b18d97323666b63601b3636c366c6b60da6c74da0e6cd86d874d9b0e6cd81b398d9b0d9cc6ce60366c6673326cd8b3671986cd8ccd9c66366c5c6ce3306cd8ce66366c5b36235b0d9b19b3631b362d9b186b600
  decide +kernel

theorem part_lrrrrlrrllrrrrrllrr : start.l.r.r.r.r.l.r.r.l.l.r.r.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1b99b0d6d9b03b361b667380dad86d9b075b0eb6035b46d336878d9b0d736606e397436cd86d9b00d99a9ad9b06ccd4db3606ce4db0d9a6d03666cd8d86d1b66c36cc35b1ce39c1b39c73806b66c638db361d98739c73839ce39c01ad8cd69ad1b0d9b30dad86da1b3639c6c366cd80d99b358d86e4763b0d9ce361b71b006ad9b1366c6cc8d5b3626cd8d990d96ce26b472d9b136680ec6ce61e86d9b09e8bad847339c3b360ec6ce60d9b361c35b1ec1bb07366c21b6730db34e703d874d9b03d86d9b306f40d9b4d9b06b5a6cd81ae6366c359b6366c073673835cd9b036b61b66cc0366c6cd89b61b36366c4ece06cd8d9936c366c6cc9b600
  decide +kernel

theorem part_lrrrrlrrllrrrrrllr : start.l.r.r.r.r.l.r.r.l.l.r.r.r.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.l.r.r.r.r.r.l.l.r (by decide +kernel) part_lrrrrlrrllrrrrrllrl part_lrrrrlrrllrrrrrllrr

theorem part_lrrrrlrrllrrrrrll : start.l.r.r.r.r.l.r.r.l.l.r.r.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.l.r.r.r.r.r.l.l (by decide +kernel) part_lrrrrlrrllrrrrrlll part_lrrrrlrrllrrrrrllr

theorem part_lrrrrlrrllrrrrrlrl : start.l.r.r.r.r.l.r.r.l.l.r.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6ade86c730d6cd8c71b36366c366c6cd81b68e96b60f61ba06cd8cd9cc636cd8c366c6cd86ce6366c0ec66cd8c6e91b36366c366c6cd8036719cdc37a0d9c1b36366c4eb60e9ad270d99a9d9b06b353b3601ad8d8cd6c6c63b19c6b63630e999b4d31ae3a660d9b1b3631b36366c61b398d9b18d9b1b36306b63670cd6c6ce18d6c69b1ad8e6300e7a370db60dd86374762db075b0ecd81d6c37437a01ade871a36d1ad8cdb075b0dc1d9b0db437b01b363366c63a762366c6d86cd8d9b03a5b61b36335b0766c35b400
  decide +kernel

theorem part_lrrrrlrrllrrrrrlrrl : start.l.r.r.r.r.l.r.r.l.l.r.r.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1adec1c7a23a5b46b6336c1d9b0db360766c36d0f475b01b362d9b18dad88d9b1b46cd8d9b03b19b61b36335b0766c3a5b4037a1c69e8dad60de837a1e81ad8d9b138e9d89366c6cd89d9b06cd8d9b13d01b4d8e9a3a6c74d839b1cd8766c39b035b1b31b63646b636635b1b306d8d636c6c3b1b1b63600
  decide +kernel

theorem part_lrrrrlrrllrrrrrlrrr : start.l.r.r.r.r.l.r.r.l.l.r.r.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1cf4363d18eb986d9cc1e8f607a3d0de80d66b46cd8c766c1ad8d9b18f41ad36366c4e6cd8359b1b3631d9b00db1b31b4d986d8d8db1ac1b4d8da6c3a6cd874d81b36366c636c6cd8c366c6cd8c6cd8d9b1835b1b31b63661ad8d98d6c6cc036cd9872e67381e8dad981e8dae60e7a06b6cc3699d9b03ace6c1b9b1ce036cd872e673075b0dacd9b006ccb66c4dc6b4da0d9b16cd8c74d69ad035b326cda6c1ab664d99ad3601b36366c636732366c6ce31ad8e660d6c6cc6cd91ad8d98d6c6cc0d9b1b46ce6366c1b363366c4d9b19b36306cd8d9b18da6cd88d9b1b3631b36366c600
  decide +kernel

theorem part_lrrrrlrrllrrrrrlrr : start.l.r.r.r.r.l.r.r.l.l.r.r.r.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.l.r.r.r.r.r.l.r.r (by decide +kernel) part_lrrrrlrrllrrrrrlrrl part_lrrrrlrrllrrrrrlrrr

theorem part_lrrrrlrrllrrrrrlr : start.l.r.r.r.r.l.r.r.l.l.r.r.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.l.r.r.r.r.r.l.r (by decide +kernel) part_lrrrrlrrllrrrrrlrl part_lrrrrlrrllrrrrrlrr

theorem part_lrrrrlrrllrrrrrl : start.l.r.r.r.r.l.r.r.l.l.r.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.l.r.r.r.r.r.l (by decide +kernel) part_lrrrrlrrllrrrrrll part_lrrrrlrrllrrrrrlr

theorem part_lrrrrlrrllrrrrrr : start.l.r.r.r.r.l.r.r.l.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x7ca3ccb66c7037438ece3a39738f06cd81e71e8e86c7699ad26b63366c60e71ce01d6ccc3b38d366e1bd06ce01e8eb5837a80
  decide +kernel

theorem part_lrrrrlrrllrrrrr : start.l.r.r.r.r.l.r.r.l.l.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.l.r.r.r.r.r (by decide +kernel) part_lrrrrlrrllrrrrrl part_lrrrrlrrllrrrrrr

theorem part_lrrrrlrrllrrrr : start.l.r.r.r.r.l.r.r.l.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.l.r.r.r.r (by decide +kernel) part_lrrrrlrrllrrrrl part_lrrrrlrrllrrrrr

theorem part_lrrrrlrrllrrr : start.l.r.r.r.r.l.r.r.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.l.r.r.r (by decide +kernel) part_lrrrrlrrllrrrl part_lrrrrlrrllrrrr

theorem part_lrrrrlrrllrr : start.l.r.r.r.r.l.r.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.l.r.r (by decide +kernel) part_lrrrrlrrllrrl part_lrrrrlrrllrrr

theorem part_lrrrrlrrllr : start.l.r.r.r.r.l.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.l.r (by decide +kernel) part_lrrrrlrrllrl part_lrrrrlrrllrr

theorem part_lrrrrlrrll : start.l.r.r.r.r.l.r.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.l (by decide +kernel) part_lrrrrlrrlll part_lrrrrlrrllr

theorem part_lrrrrlrrlrllllll : start.l.r.r.r.r.l.r.r.l.r.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrrlrrlrlllllrl : start.l.r.r.r.r.l.r.r.l.r.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1ab535a8d5a9ad4366b1b4d682d69b46d1ad368db07338d9c6c135a6cd8b66c46b62d35a5b3621ad3968d69b362e416b358d96c8d66a6cd8b6435a6b46b539682366cd8d8356a6cb51ab5396a1ad35a35a6b416b4d68db0d69ad1b60da6c6d1b4d8db031b2d6c4d96d30d9b31b39835a6d2d9b11b2d365b20cd66a6cd8cd9b186ad4da66cd8c1ab535c8d5a9ad8b9061b366c6c0
  decide +kernel

theorem part_lrrrrlrrlrlllllrr : start.l.r.r.r.r.l.r.r.l.r.l.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1aad94d9b19ccb0d56cca733594356a6cd8b51ab535a66a0d3355aa6acd58732b994e659ccb06ad4d66b0d5aa6b3560698da66b629b63a6cc1d8e98e7606cd8cd535b1a6cd8d0da66ca734db1a06cc66ce2cd99636c731b38b0d6c59b362c7366c36c583566a9b3633561ab3994d9b1a732c0d930e56b29d3946b94e686ad4d99a8d5a9b3506cc66ccad9c535966ce2c3656cd8a72b6960d5aa6b3561ab54d56ac0d98c73539c36c69cda0e66ca74e6873539c0d9b0ce59b62c763961ae539a1b2cd9963a69ad8c395aca763981b3860
  decide +kernel

theorem part_lrrrrlrrlrlllllr : start.l.r.r.r.r.l.r.r.l.r.l.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.r.l.l.l.l.l.r (by decide +kernel) part_lrrrrlrrlrlllllrl part_lrrrrlrrlrlllllrr

theorem part_lrrrrlrrlrlllll : start.l.r.r.r.r.l.r.r.l.r.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.r.l.l.l.l.l (by decide +kernel) part_lrrrrlrrlrllllll part_lrrrrlrrlrlllllr

theorem part_lrrrrlrrlrllllr : start.l.r.r.r.r.l.r.r.l.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x6cd4e6c39c73835a9ae46b539b0393355aa733661ab54e6c1ab5365ad88d5a9b366072639c6d35b06cdb0dc1b398e70e71ce072e4d68739a39c39c6d8d9b03666ca6d3986ce639b0371b10da73686e361b539c369b06cc673539c35a6d34356a6cd86b539a0d98c6e36366366d36c1cda360d96c9ad0db1b361cda1b8d873639c39a6d35b01cd8d88356a6b51ab535a86cd68d69ad059ab5356a356a6ad4369ad1ad35a0b1cb5399b30d9a9cd8365a9b2da46b535b20ccd5a9b4cd6c61ab5399b306ad4d6c5b362356a6cb5a41986ad4d6a356a6d435a6b46b4d6833356a6b51ab535a86b4d68d69ad06639b1ce1b3706b535a35a9cd81a66ad4d9cc39a9ce0d5a9cb646ad4d9a0d302
  decide +kernel

theorem part_lrrrrlrrlrllll : start.l.r.r.r.r.l.r.r.l.r.l.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.r.l.l.l.l (by decide +kernel) part_lrrrrlrrlrlllll part_lrrrrlrrlrllllr

theorem part_lrrrrlrrlrlllrl : start.l.r.r.r.r.l.r.r.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6b5368d6c35a9b46b60da71b1b4da3682d6c9ad1b46cb64d68d6c1ad4da3635b26b46d06356b1ad46b58d9b1686b535a8d6b1ad05acd6359ac359ab1acd60d5a9acd46ad4d66b030d9ad0d69b46d86b4da36c1b4d8db0da6c6d066ae64d6a366c356cc9ad46b60d6c9ad1b61ad9368db0346b2d6365b3630d99a9b3660d6a6b46b5365a0cd59b2c6b3561ab3658d66ac1acd6359ac356b1acd60686ccd9b1b03671cce1b3366174e38da9d1c3666cc26cd68d69ad0d9ac6cd60ba71b1b4e361b3367046cd68738e39c6c3666cc2da9b46c6d368d86ccd984d69ad1ad35a1b358d9ac16d368da369b1b60d9c733608d9ad02
  decide +kernel

theorem part_lrrrrlrrlrlllrr : start.l.r.r.r.r.l.r.r.l.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x6b535a8d6a6b50da6b46b4d682d69b46d1ad368d86d38d8da6c6c135b26b91ad35a1ad35a8d69ad05ab5365b362356a72d90d6a6b46b535682366d360d69ad1ad3686b4d68d69ad066b4da36369b46c369b1b1b4d8e0c6d36369b0d69ad1b4d83356a6cd86b539c1ad35b235a6b4186cda6c0d9b1b361b3705b3399c3666cc26b35a359ad0d9b1b3682da6b46b4d686cd6366b046cd61b36366c371b82e71c738e1b33661359ad1ad35a1b35a366b416b4d68d69ad0d9ac6cd608d9b302
  decide +kernel

theorem part_lrrrrlrrlrlllr : start.l.r.r.r.r.l.r.r.l.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.r.l.l.l.r (by decide +kernel) part_lrrrrlrrlrlllrl part_lrrrrlrrlrlllrr

theorem part_lrrrrlrrlrlll : start.l.r.r.r.r.l.r.r.l.r.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.r.l.l.l (by decide +kernel) part_lrrrrlrrlrllll part_lrrrrlrrlrlllr

theorem part_lrrrrlrrlrllrll : start.l.r.r.r.r.l.r.r.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6ad4d96a356a6cb50d69ad1ab5356a0b66c6d1ad35a3686ce3669b04d9b16c9b362d9b11b362d9b1366c5b3621ab4d96c8d96c9b362d905ad4e5a365a9b362e4359ad1ab4d96a08d9ad0d5a9b363351aad5366c66ac1ab5356a356a6b50666ad4d66a356a6b350d5a9acd46ad4d66a0cc6cd8cd94d9b1a6cd8c366c66ce29b4d98d6c60d96a6cd8cd9b11b362d5366c66cd8c0d3355a9b363351b2cd94d9b1a732c1ab5365ac359a9b363358198366c6cd686b6366c16ccd9c366cc26b4d68d69cb435a6b46b4d682d9ad1acd686cd68d9ad046cd61ad35a35a9ad4366b1b3582d99c6d36361b336704d69cb646b4d9b1721ad35a35a6b416ad356a359a9b2d90d9ad1b35a08d9ad02
  decide +kernel

theorem part_lrrrrlrrlrllrlrl : start.l.r.r.r.r.l.r.r.l.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrrlrrlrllrlrrl : start.l.r.r.r.r.l.r.r.l.r.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1ad35a35a6b50d9ac6cd60b366b46b4d686cd8d9b058d6a6cd8b66c46cd8b5366c5b3621ad35a35a6cd8b4166ad4e5a356a6cd8b90d9ad1ad35a0b0d69ad46ad4d96a1b358d9ad059ad356a356a6ad4366c6cda0b1ad8b535b16cd88d96a6ccda60d69b362d9b11b2d4d6c5b3620b356a6cd8b66c46ad4d9b16cd886b4d68d5a9b362e4160
  decide +kernel

theorem part_lrrrrlrrlrllrlrrr : start.l.r.r.r.r.l.r.r.l.r.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6cd8b5366c5b362366c5aa6b63366c60d6a6cd8b46b5366c5b3620b356a6cd8b51ab5366c5aa1ab535a8d5a9ad416366c66ce29b636366c6c1b4d366c639b1d360732b665366c66cca3657329ad8cd9b181ca6cd8cd5366c69b3630d9b19cca6b634d9b1a0d9b16a6cd8b66c46cd8b5366c66cd88330d96a9b335a61ccd5367306cb53696cd88d96a6cb690666ad5366c66cd8c355aa6d3366c60d5a9b362d1ab535b16cd88331b4e68e6d839b1ce0da66ca734d6c61ccd98da7340d9c4d6c66cd8a7358db1b30734db18ec7360732b665366c66cca3656cca6d335b181b320
  decide +kernel

theorem part_lrrrrlrrlrllrlrr : start.l.r.r.r.r.l.r.r.l.r.l.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.r.l.l.r.l.r.r (by decide +kernel) part_lrrrrlrrlrllrlrrl part_lrrrrlrrlrllrlrrr

theorem part_lrrrrlrrlrllrlr : start.l.r.r.r.r.l.r.r.l.r.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.r.l.l.r.l.r (by decide +kernel) part_lrrrrlrrlrllrlrl part_lrrrrlrrlrllrlrr

theorem part_lrrrrlrrlrllrl : start.l.r.r.r.r.l.r.r.l.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.r.l.l.r.l (by decide +kernel) part_lrrrrlrrlrllrll part_lrrrrlrrlrllrlr

theorem part_lrrrrlrrlrllrrl : start.l.r.r.r.r.l.r.r.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6ce35a6c6c3666ce0b666cc6ccd984d66b46ad4d5a86cd68d9ad05b38d9b0d99b382366b0d69b46d1ad35a36c1d338da71b05ad368e35a9ad1b0d9c6b4da3826b35356a359ac6ad435a6b46b535a82d5a9ab51ab5359ac1acd6356a6ad411b35a0d66cc6b45ad98d6a26b58d9ac366c2d9b31ad846cd61b3366366b0b666cc6b3661366b1b3586d8e6c16ce3670d66cc2366b02
  decide +kernel

theorem part_lrrrrlrrlrllrrr : start.l.r.r.r.r.l.r.r.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1ad4d6a35a9ab50d9b1b360b5a6d1c6b4da361b3399c135a6b46b4d9a5a1ad35a35a6b416ad4d5a8d5a9ab58366b1ad35a08d9ac356a6ad46ad4d6a1b368da6b416b535a368d69b46d0e9c71b4e3826b4d65b348d969b2d90d69ad1ad35682d5a9ad46ad4d9b1686b4d68d6a6b411b36c70366d873616ccd98d689b35a359ad0d9b0b66b1b3586cd846cd61b36366c366c2d99b31ad61359ad1acd686d8e6c16cd6366b436c6cd82366b02
  decide +kernel

theorem part_lrrrrlrrlrllrr : start.l.r.r.r.r.l.r.r.l.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.r.l.l.r.r (by decide +kernel) part_lrrrrlrrlrllrrl part_lrrrrlrrlrllrrr

theorem part_lrrrrlrrlrllr : start.l.r.r.r.r.l.r.r.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.r.l.l.r (by decide +kernel) part_lrrrrlrrlrllrl part_lrrrrlrrlrllrr

theorem part_lrrrrlrrlrll : start.l.r.r.r.r.l.r.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.r.l.l (by decide +kernel) part_lrrrrlrrlrlll part_lrrrrlrrlrllr

theorem part_lrrrrlrrlrlrllll : start.l.r.r.r.r.l.r.r.l.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6cc
  decide +kernel

theorem part_lrrrrlrrlrlrlllrl : start.l.r.r.r.r.l.r.r.l.r.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1d8e9639e0e69ad8d0d659b32c7398db1b072b6c53b1cd80dc6c3636c59b3629b70e961cb3a58ec6b06cb3658d6c69ccb0d9c59b38b1d398d71606cd86c36c6cd873687368d87639b0e70e69b4d6c06d8d9ad0d9b09cd4e70d9b1a6d36c0e9b31ad8b1d8e6c1d8e58e7036c6c360d6c69cdb07368d86b94e68d69b4d6c0736361b1ae58e7235c9b4db03a59ad8b1d8e586ba58e68366c6c361b8e34db1b361cda1cda360db16cda26cb6436c6cd8736c1cda361ae539a35c9b4d6c06cd8d86c0
  decide +kernel

theorem part_lrrrrlrrlrlrlllrr : start.l.r.r.r.r.l.r.r.l.r.l.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1b4d6c370dc70d69ad8d1b634e6d80db1b0d9b0d69b4d6c1b4d6c3706ce94e68d69ad8d06cd8db06e0e66736c370d9c1b4b66c4d96c86cdb0dc371c39a6d8d9b06d8d9b0e6d036c6c360dc6c731ad8d366d839b46e06d8d86c6d35b0e70dc6c35a9ad1ad8d366d80db1b0d86b935a35a6d0d9ad86e16b64d6836366d86e16b6935a1ad8d366d82da6b61cd846c0
  decide +kernel

theorem part_lrrrrlrrlrlrlllr : start.l.r.r.r.r.l.r.r.l.r.l.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.r.l.r.l.l.l.r (by decide +kernel) part_lrrrrlrrlrlrlllrl part_lrrrrlrrlrlrlllrr

theorem part_lrrrrlrrlrlrlll : start.l.r.r.r.r.l.r.r.l.r.l.r.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.r.l.r.l.l.l (by decide +kernel) part_lrrrrlrrlrlrllll part_lrrrrlrrlrlrlllr

theorem part_lrrrrlrrlrlrllr : start.l.r.r.r.r.l.r.r.l.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1cda362d69b436c6cd873685cda362339b61b1b386b4db1b360da6b61cda06ce18d5a9ab51ab535a872da4d68b5c9ad11cb6935a2d726b44db1b361cda15cdb0dc2835a6d16b535a1ae4d68b5a6d11ada4d68d69b4369ad86d85b636231ad4d68da6d0d5a9ab51ad4d6a0d5a9ab51ab535a86b6935a2d69ad1039b46c6cc738dc369ad86e06cb64d721cd369ad8369ad86e0e9ca738734e70371b0d86ccd369ad86e1b8d8365b35a1cb6439b61b86ce1ce36c6cd836c6cd873681b2d935c81b3636369cda1b8d8393366b61b86cd86b4da369a73681b318d99b363661b6366c35b06e3636636c69b36c1cda360d98c0d98
  decide +kernel

theorem part_lrrrrlrrlrlrll : start.l.r.r.r.r.l.r.r.l.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l.r.l.r.l.l (by decide +kernel) part_lrrrrlrrlrlrlll part_lrrrrlrrlrlrllr

theorem part_lrrrrlrrlrlrlrll : start.l.r.r.r.r.l.r.r.l.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x72
  decide +kernel

theorem part_lrrrrlrrlrlrlrlrl : start.l.r.r.r.r.l.r.r.l.r.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1b2cd963566cb0d96732c6cb3658359ab1acd61acd96359ab039365cc9ad46b61b2d9b135b2366c1ad935a366c365b26b46cd81b30db19ab1ccdb18734d9639cd06cd8cd635b19b3630d699ac6ccd6c606cc6acd96366c66ac3996732c6d8d39960d66b1b33586acd58d9b19ab03660d9c6b4da366c0d95b32c72b6586ada535ca1ab56356ac356a9ab541b31ccb66c4d5cc8d9b0d9c5b3626b5c46cd8365b326b51b361b2d9b135b2366c0da6c1cd639a35a736c0e66b1ce61cd4e70366c3659b38b1b63961b3a58ec6c1b2cd9635b19b2c3659b32c74d36581b3606cd3635c6b46cd80
  decide +kernel
