module

public import PeakReview.Proofs.MixZ29.Part0034

/-! Mixed root zero, proposed leaf ranks 27355325 through 27377774. Every instruction is checked by kernel reduction. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M0

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrrlllllrlrrrrl : start.l.r.r.r.r.l.l.l.l.l.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1af318d9766c30d99d8d873363ad3a1cc0e5b26b91b361d3a36706cb5a4e5b48e70d726b47381b38d86d2d69365ad235a9b435c9ae46b536835b16cd89ad8b66c46d361b2da4d96c8da6c0e71b06d38e6399b0d726c731d3398366c6cd8738dc0e5b49ae46d361ad368da706d2d9b1396d2366c35b26d1b3606cd8d9b0e71b8039b36366c366c6cd839721d39ad1b61b8d86ad635ac371b81cce606b64d9b1ce1b3636706d8e36c6c0e5b31b8d8d9b0d6c6d1b360db1b61b636c00
  decide +kernel

theorem part_lrrrrlllllrlrrrrr : start.l.r.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6cb6636c6d1b361ad6368d9b06d8d8db1b60365b3631ad396c8d9ad0e6b46d83966cb46b3961b35a35ac0db1b1b636c036c66dc3706b4d5748da6ad0d9b46cd8399b361b361b366c3673806e70d8d9ce1b60d6c72e91ad39721ad635a369b41ce369b4399b360e66cd86ce7003a738d8d9c730e673074d69b46d361ad368da6c1cce606b64e71b86cd86d8d8db1b80d96d8c6cda39b0d9c730d9ce1b61b39c36c00
  decide +kernel

theorem part_lrrrrlllllrlrrrr : start.l.r.r.r.r.l.l.l.l.l.r.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.r.l.l.l.l.l.r.l.r.r.r.r (by decide +kernel) part_lrrrrlllllrlrrrrl part_lrrrrlllllrlrrrrr

theorem part_lrrrrlllllrlrrr : start.l.r.r.r.r.l.l.l.l.l.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.r.l.l.l.l.l.r.l.r.r.r (by decide +kernel) part_lrrrrlllllrlrrrl part_lrrrrlllllrlrrrr

theorem part_lrrrrlllllrlrr : start.l.r.r.r.r.l.l.l.l.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.l.l.l.l.r.l.r.r (by decide +kernel) part_lrrrrlllllrlrrl part_lrrrrlllllrlrrr

theorem part_lrrrrlllllrlr : start.l.r.r.r.r.l.l.l.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.r.l.l.l.l.l.r.l.r (by decide +kernel) part_lrrrrlllllrlrl part_lrrrrlllllrlrr

theorem part_lrrrrlllllrl : start.l.r.r.r.r.l.l.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.l.l.l.l.r.l (by decide +kernel) part_lrrrrlllllrll part_lrrrrlllllrlr

theorem part_lrrrrlllllrrll : start.l.r.r.r.r.l.l.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1cce4d78c3ccd399b8c3b368d8e61cb64d6b1b46b58db00e6d68399a6e38d9399c7306ec072dda1396cc5ae4da71b4e83a71b4e06ed186e38db1c3c8d99b8e1ad4da36a6d06d368d72c6d035b974c3974c00
  decide +kernel

theorem part_lrrrrlllllrrlrlllll : start.l.r.r.r.r.l.l.l.l.l.r.r.l.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x7335a6d0e4e723666b4d8726da34375a1bacd701ad38d9a6da0733c6d81dac3cd6730366c6c6cd6a6cd80da6c7b0db01b664e36c9c3a99d3039c74e1ad9b18e36cc70d96ce631b91ad6c6380
  decide +kernel

theorem part_lrrrrlllllrrlrllllr : start.l.r.r.r.r.l.l.l.l.l.r.r.l.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1ad35a36c786d63c0d69ad35a0e9366c733c706cd9ac1d235a6b4758ec3c9d06b4d69ad0726cd8f1c738366b4d68390d9a7336366730d9b06cd9b1b361ce370d9b06cd8d9b01b36369b0d9b0d5c9ab46cd399b0d9b01b69b360dcb5b18d9a6b40d66cc6b1acd6366b1b3601b719b4733686cd83738e70d9b839c6e87339c0d69b0369b1cd86c72d35a399b1cce61b36036cb98d9b06d9c738c6b4d81ce39c36366c6cd3668d9b006d9938db3270e99d4c0ec9e46d93b21b362d9b1b361a39ad88da5b34d9a346e4366c5b3639b09b66c46cd8b66c6cd8636c80
  decide +kernel

theorem part_lrrrrlllllrrlrllll : start.l.r.r.r.r.l.l.l.l.l.r.r.l.r.l.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l.l.l.l.r.r.l.r.l.l.l.l (by decide +kernel) part_lrrrrlllllrrlrlllll part_lrrrrlllllrrlrllllr

theorem part_lrrrrlllllrrlrlllr : start.l.r.r.r.r.l.l.l.l.l.r.r.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1b363666cd0dad83ad139ad878762359ac6cd8dc6c1b4d9ac1b626b636730db43b10d9ac7366c1b4d9b0d6c9acd9a06cd6368d66b46b635b01ad3b0db1d9b03699b363701b36396cc6cd835b1b38cd9b1b0d9b1b360359b346cd86ad3568d9ac6cd80d9b5b06e6b36681b3636366b1b4d6c01b36366c4eb0d66cd89d8366cd89d1b366c4ec03a71e4e1ad9ac6c3a36d31c3699b34d9b0d86e46b66b1c380e726d1b698f13686cdc3738366c3786eb41b35b1e06e36c0e6d271b4c6cd9b13b0db2701ae63699c9b698e36980
  decide +kernel

theorem part_lrrrrlllllrrlrlll : start.l.r.r.r.r.l.l.l.l.l.r.r.l.r.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l.l.l.l.r.r.l.r.l.l.l (by decide +kernel) part_lrrrrlllllrrlrllll part_lrrrrlllllrrlrlllr

theorem part_lrrrrlllllrrlrllr : start.l.r.r.r.r.l.l.l.l.l.r.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1eccde1b61b03a6b63a35b8c6b603d6c6c6de0de3d03606e8dc673d0d86cd61cf0e636d1d7306b83666e3600f1e1f90f2d6980df0db4376c8eb980d9c3e5c86d9b06eccd986e4d9c6ce01e3dc806d33786f41b0e666b6368d1ae61ae638d36731b361b4c3666d368d01ec9ee439e5b380f6c8758eccd6c6c0371bc0f66c66cd81bc9b4d8da6d01ecd8e371b03a6d9366c6d1b358d6c01eb643e5ad8c00f8f419ed1d6c1d6c3b3603cf01b36d0d6c70e6cd874e66ce06d339b40dc6c73b437036672d98e66ce06cd9a35b06cd9a3666cd8d86d36369b40e673866cd9c36738073b435b1c39cd99b36074ce9b400796e30db2da703765b36360ecdc36366733986cd800
  decide +kernel

theorem part_lrrrrlllllrrlrll : start.l.r.r.r.r.l.l.l.l.l.r.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l.l.l.l.r.r.l.r.l.l (by decide +kernel) part_lrrrrlllllrrlrlll part_lrrrrlllllrrlrllr

theorem part_lrrrrlllllrrlrlr : start.l.r.r.r.r.l.l.l.l.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x735cc6d8395cb1ce8dc35b4e1d1ba0e5ce037678c436731cb987c337335b1b41c3c66da3c06cb4da67235a66cd8d6c1b46d3a1acce6726b60e8e6b4741d38ec9d01ba39b8cdd18dc80
  decide +kernel

theorem part_lrrrrlllllrrlrl : start.l.r.r.r.r.l.l.l.l.l.r.r.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.l.l.l.l.r.r.l.r.l (by decide +kernel) part_lrrrrlllllrrlrll part_lrrrrlllllrrlrlr

theorem part_lrrrrlllllrrlrrlll : start.l.r.r.r.r.l.l.l.l.l.r.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6e2b671c3d63d0dc3646cd9d0d839c6c6b4d61d9b0e5c9cb41b1acd399a6cd83986b33ac6b30d359ccd1a1d66cd0eccd366c6c0dccd8d9b06cc6b71b1b8e1b38d6c1b3603d61e5a346f3346e38dc6366c03ad1e66c31b572738dc3670d075a3ccd3580ea67531b60399a6cd6636c36c6c1db1c6c3b58766cd073d06ced0dc1b5368da6d00
  decide +kernel

theorem part_lrrrrlllllrrlrrllrl : start.l.r.r.r.r.l.l.l.l.l.r.r.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x76c74730f63c29ae4d9b348d9b350d9b51b40e6d3686d8c6ec46b4d9b0e639c87c36d0f5c86eb6039e0f586d86f3346d9b01d8f80d66cd89b586cd9b13b06d9938daa700
  decide +kernel

theorem part_lrrrrlllllrrlrrllrr : start.l.r.r.r.r.l.l.l.l.l.r.r.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x7ac3d99a0e7a0e7a1b8366a9d86b4ec1b4e36c0edb336367036d9b1ad1acd80f9687b33980f99a1ece360758f5806cd2ecd84d6cd88d5d626cd9b10d749b646d37320399e386e71cf01acd6366c6e3606d98e1b3635b0ed1b39836cc7078e39c3ce3660d69ad1b638e9c0e98d9a6b1d68d66b074c1b96c9b36366c0db3366c3666cc6ccd980d66b36706cd86b358d9b1b38e61ad35a03d66b81f3398e66c06cd9b0d9a6d359ad00ecce635a6c1d9b1ce386ccd98e67301b99a73360d9b0d9b1b363670dc6c6ce0d69b01db3360ee46cd83ab69b1b306b65ad8c6cd8e700366cd89d873366c4db306d9938db32700
  decide +kernel

theorem part_lrrrrlllllrrlrrllr : start.l.r.r.r.r.l.l.l.l.l.r.r.l.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.l.l.l.l.r.r.l.r.r.l.l.r (by decide +kernel) part_lrrrrlllllrrlrrllrl part_lrrrrlllllrrlrrllrr

theorem part_lrrrrlllllrrlrrll : start.l.r.r.r.r.l.l.l.l.l.r.r.l.r.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l.l.l.l.r.r.l.r.r.l.l (by decide +kernel) part_lrrrrlllllrrlrrlll part_lrrrrlllllrrlrrllr

theorem part_lrrrrlllllrrlrrlr : start.l.r.r.r.r.l.l.l.l.l.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x7e7833e1eb641b07ce2f1e1ce017d61ecce605d8f5a08fccec61e6770c0be5c8f62e4108
  decide +kernel

theorem part_lrrrrlllllrrlrrl : start.l.r.r.r.r.l.l.l.l.l.r.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.r.l.l.l.l.l.r.r.l.r.r.l (by decide +kernel) part_lrrrrlllllrrlrrll part_lrrrrlllllrrlrrlr

theorem part_lrrrrlllllrrlrrr : start.l.r.r.r.r.l.l.l.l.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1b8ad99c9b8ada6d86d86d30738e36c70e66b635a1b631cec46ccd69ad0e93b1d206cf19c9b3371c06d3398f1c731b399a636c366b1b40db33980
  decide +kernel

theorem part_lrrrrlllllrrlrr : start.l.r.r.r.r.l.l.l.l.l.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.l.l.l.l.r.r.l.r.r (by decide +kernel) part_lrrrrlllllrrlrrl part_lrrrrlllllrrlrrr

theorem part_lrrrrlllllrrlr : start.l.r.r.r.r.l.l.l.l.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.r.l.l.l.l.l.r.r.l.r (by decide +kernel) part_lrrrrlllllrrlrl part_lrrrrlllllrrlrr

theorem part_lrrrrlllllrrl : start.l.r.r.r.r.l.l.l.l.l.r.r.l.ok :=
  Work.join start.l.r.r.r.r.l.l.l.l.l.r.r.l (by decide +kernel) part_lrrrrlllllrrll part_lrrrrlllllrrlr

theorem part_lrrrrlllllrrrl : start.l.r.r.r.r.l.l.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x75c8f5a36f0d8d9c36d86c6ce035b1b972733903797307c0eb476d1b361b8e1b8d9a3701cce63726ce398da71cc06eb47600e6f5a8671b4dcb39683b43c40
  decide +kernel

theorem part_lrrrrlllllrrrrl : start.l.r.r.r.r.l.l.l.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1f4338e6f19b8f046f90c366f217e23d96ce03ae51d9c66d8d8d9c036e0734cec5c9b439b1b86ce1cce70dcc36c6e06d33939c9c6d30372d39720d6c72d9c63969cb9076b036b61c789cd1b4d9ac3c3b44ed1c721ad8e39da0e5b638366f06e60d9b1da1b68db3606d3366c73606e39da0d6b6380da6d8c787364e1b36366c63b4366b631e01e4dc99c9b6c638da6074cda74366c71b6370db074ce4dc9c7303cb397200
  decide +kernel

theorem part_lrrrrlllllrrrrrllll : start.l.r.r.r.r.l.l.l.l.l.r.r.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x72d935a6c75b06cec1ad36cd0db80f38b9c46cd8cdad91a366b1acd98c367346b635a60d976631acd8e673846b98d9a6cd2039d89b91b3b18dc87370e6f03639f06d8e7681b60d6c6cd8c75a1b3663c1b36366c4db360d9ad27600
  decide +kernel

theorem part_lrrrrlllllrrrrrlllrl : start.l.r.r.r.r.l.l.l.l.l.r.r.r.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b435a6cd9839b35870e69b5b075b0c399cc6e5cc1b363666cd81b359ad0e1ad36369b360db361c0d9a6d9ac1d36b366c06cd9b0d9ac74d9b01bb4375ac0db46cd8ed01b39b34d9b036d366c733980d726d1b3586b35a35b31b35a0375ac1bb3399b01b5b0d9b1b66c01ad35a366c6366cd8366b1b3631b66c0d69ad1b3626b69b41acd6366c4dacd600
  decide +kernel

theorem part_lrrrrlllllrrrrrlllrr : start.l.r.r.r.r.l.l.l.l.l.r.r.r.r.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1eb43d69ae6039c3d7307cce36701cf035a6b46b4d68c6cd69ad06cd8d67318e6cd606b3635c6c4d6b4d83669ac9b59b00fb436cd399b3603da1b99b1b3366c03b7076ce037666cc366ce366c06eccd986b366c6cd8076b43b5b201b3639c2d99b3618d69ad1ce3708e71ce19ad69b431ad35a366c6cd860e71ce16d9b09ad36371b11ce362db4d84d69b1cd8e7080
  decide +kernel

theorem part_lrrrrlllllrrrrrlllr : start.l.r.r.r.r.l.l.l.l.l.r.r.r.r.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.l.l.l.l.r.r.r.r.r.l.l.l.r (by decide +kernel) part_lrrrrlllllrrrrrlllrl part_lrrrrlllllrrrrrlllrr

theorem part_lrrrrlllllrrrrrlll : start.l.r.r.r.r.l.l.l.l.l.r.r.r.r.r.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l.l.l.l.r.r.r.r.r.l.l.l (by decide +kernel) part_lrrrrlllllrrrrrllll part_lrrrrlllllrrrrrlllr

theorem part_lrrrrlllllrrrrrllr : start.l.r.r.r.r.l.l.l.l.l.r.r.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6ce6e0d8e786eb506e0d9b1b358d87366c1b3635a70eb606b35a35a6b468d9b35a0d9b1ad6361b66c0374e8eb4d875c9b40e9d0ec75875b31ad0eb36635b01db0ed806b4d9a3366c6cd86366b1b368c366b1b1b3635b0d86cd8d9b18366c6cd866cd8d9b0c6b4d68e69cd861acd98cd9a6cd86366b46b4d68c0369a6da1da31d3c46b63639b360db3618db876886d3c3c76c0d9b3638366e1ce70366c75b0768ecd81b68d9b1b681b8dda0dc6b63c0366c6b631da1b4da63b06cd8d9b18db360d9b1b3631db00369b38ec39c369b1da1ce07717388d69c6ce361ad8d6c61cdb0d9cc1ad8d8db46c366c6cd6360d9ad686b4d69806e4e37274366c71b4db0d86ce638da70da6d31d86e4e00
  decide +kernel

theorem part_lrrrrlllllrrrrrll : start.l.r.r.r.r.l.l.l.l.l.r.r.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l.l.l.l.r.r.r.r.r.l.l (by decide +kernel) part_lrrrrlllllrrrrrlll part_lrrrrlllllrrrrrllr

theorem part_lrrrrlllllrrrrrlr : start.l.r.r.r.r.l.l.l.l.l.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x7b91c5d9b0fce20dc0
  decide +kernel

theorem part_lrrrrlllllrrrrrl : start.l.r.r.r.r.l.l.l.l.l.r.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.r.l.l.l.l.l.r.r.r.r.r.l (by decide +kernel) part_lrrrrlllllrrrrrll part_lrrrrlllllrrrrrlr

theorem part_lrrrrlllllrrrrrr : start.l.r.r.r.r.l.l.l.l.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1d9399e31b9366c787386b4d8ed0d9c073a71b93a06eb983ad81f233d18d96e26cd8d98dad8371d8359a6d9a1b6c0395cb1cec4dc8dce1d689bc40d7a6730e67300
  decide +kernel

theorem part_lrrrrlllllrrrrr : start.l.r.r.r.r.l.l.l.l.l.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.r.l.l.l.l.l.r.r.r.r.r (by decide +kernel) part_lrrrrlllllrrrrrl part_lrrrrlllllrrrrrr

theorem part_lrrrrlllllrrrr : start.l.r.r.r.r.l.l.l.l.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.r.l.l.l.l.l.r.r.r.r (by decide +kernel) part_lrrrrlllllrrrrl part_lrrrrlllllrrrrr

theorem part_lrrrrlllllrrr : start.l.r.r.r.r.l.l.l.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.r.l.l.l.l.l.r.r.r (by decide +kernel) part_lrrrrlllllrrrl part_lrrrrlllllrrrr

theorem part_lrrrrlllllrr : start.l.r.r.r.r.l.l.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.l.l.l.l.r.r (by decide +kernel) part_lrrrrlllllrrl part_lrrrrlllllrrr

theorem part_lrrrrlllllr : start.l.r.r.r.r.l.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.l.l.l.l.r (by decide +kernel) part_lrrrrlllllrl part_lrrrrlllllrr

theorem part_lrrrrlllll : start.l.r.r.r.r.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l.l.l.l (by decide +kernel) part_lrrrrllllll part_lrrrrlllllr

theorem part_lrrrrllllrll : start.l.r.r.r.r.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1ad38e6364d96c9c6cb64d86b4cd982d696ad989ad91b54da1ce26b4b666cc4d6c8d696ccd989ad90d69b46b4e04d69c6996ae65368d9c3648
  decide +kernel

theorem part_lrrrrllllrlrl : start.l.r.r.r.r.l.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1ab64b665b363984db0d5ca98d9c4d99acc5b3639c366c7309b61b2d98b671c9ad36136c1b4b5a4da35aa702d69c726cb5a396866d8e364d69b61ad360d86b61b334b66726386ab69c69389ad3366399b30d699ad31b33660cd71ad1ad93586ad635a356a6ad41b0d9b30d66c72d1b3363667219b636359b0d69b361ad35a0d686cd9c0d9a69b363616d93723698da6b46cd826cd6873332d6b1b473136818
  decide +kernel

theorem part_lrrrrllllrlrrl : start.l.r.r.r.r.l.l.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b35a366d0db1b0b366d1b35a1cd8e6c16356a6b46ad4da1b35a35b2199ab535a8d5a9ad4366b46d35a0cc35b1b1c96b935c8da6d09b1ad368d8da4cd96d1b2da1cb64d5a86360e665b363626d8e34b6c6d6873846cd686cccb6c9c693682d9b46d35a1b36366c1738d8d9c6c3666ce09ad396c8d69ae4359ad1acd682d6a6b51ad4d96a1b358d9ad046cdb1b06d35a369ad0d9b1b360b66c71b36386ce36704d69ad1ad3686b35a359ad066b535a8d5a9ad4369ad1ad35a0c366d8d81b36370b66c6b44dad1b35a1b3616cd6366b0d9b08d66b4366c7316ce635c26cd68d9ad0d9b0b66b1b3586cdb046b35a04
  decide +kernel

theorem part_lrrrrllllrlrrr : start.l.r.r.r.r.l.l.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6ce34b66c6c4d9b87316d8db0d9b08d9ad0e55b326cccb66c73846b60d69aad946cd686b5382d9b1ad16b36635a2736366c366c2d9c6ce1b3611b35a1b36358b59b1ad1366c6cd86cd85b38d9b0d9b08d9ad06cb5a64d996b4d2366b4356b4c9b32d6991b35a04
  decide +kernel

theorem part_lrrrrllllrlrr : start.l.r.r.r.r.l.l.l.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.l.l.l.r.l.r.r (by decide +kernel) part_lrrrrllllrlrrl part_lrrrrllllrlrrr

theorem part_lrrrrllllrlr : start.l.r.r.r.r.l.l.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.r.l.l.l.l.r.l.r (by decide +kernel) part_lrrrrllllrlrl part_lrrrrllllrlrr

theorem part_lrrrrllllrl : start.l.r.r.r.r.l.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.l.l.l.r.l (by decide +kernel) part_lrrrrllllrll part_lrrrrllllrlr

theorem part_lrrrrllllrrll : start.l.r.r.r.r.l.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1e9ad19b48eb31b5986c756a23ac9acd636c668d727368e34db19c836794366c6da10
  decide +kernel

theorem part_lrrrrllllrrlrlll : start.l.r.r.r.r.l.l.l.l.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6d8e3598d786e1b38d60d9b1b34d6836678d87386b5a98d721d8da3a6d1b4371b60e673a31ae7181b36369b1b0399b6386d368dc1ccec70d9b46e06cd8db0d9b361b360d5ad31b2d6986d335a8366c6d86cd9b0d9b06b5a4d6b48e66b40399a738d86b4d9b06d8d8e66369b1ccd0738d8dc70e761b1cd8dc0e71a6d36360d6cc6b61b3638da1ad98d6c366c71ad9803666b1accd1accd98e5a66b306cd366c1cec639cc35c98d9d8d873986b935a0d9a6cd81cb935a3666cc366d1b61b66386cd68db0db31b6073368d6396d1ad01acd359a3998db1c69ad0d729b6339369c680
  decide +kernel

theorem part_lrrrrllllrrlrllr : start.l.r.r.r.r.l.l.l.l.r.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x6e334dc6c730d66cd83969ccc733b18e71b03b1d86c78d89b63ce0ec78369ce366c1cd81b2d935b0d9c39c4d96c9b2d91ad93686d8e8da700d5a6cb46cb9369b1b1b20d9a6a6a739a38d351ad4d99c9ccd04
  decide +kernel

theorem part_lrrrrllllrrlrll : start.l.r.r.r.r.l.l.l.l.r.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l.l.l.r.r.l.r.l.l (by decide +kernel) part_lrrrrllllrrlrlll part_lrrrrllllrrlrllr

theorem part_lrrrrllllrrlrlr : start.l.r.r.r.r.l.l.l.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x7750f4ec8336b47873719b884f5a87935cc1d6e31b339d86c07d0fa07368d66cc6cd3671a6c0e9b58735ac0eb5366ac1ce3761e1b70c6ec3c36e1e00ed1d8796c80
  decide +kernel

theorem part_lrrrrllllrrlrl : start.l.r.r.r.r.l.l.l.l.r.r.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.l.l.l.r.r.l.r.l (by decide +kernel) part_lrrrrllllrrlrll part_lrrrrllllrrlrlr

theorem part_lrrrrllllrrlrr : start.l.r.r.r.r.l.l.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1f0bad13b4d6b067678c6cf618383669b38d661b366b06b4e1acd359a26cd8e718e6c678dc38366c6b4d83666b361ccd358e6719ccc0e6d1acd9b06cd8e66cc0da66c9e70f0ee1c1b366c1cccd639968d9c6c66ce31b8d8cdc7181cb358e6666ac0365e3b09ce2f4da1d69ad581c1ad35b0d5b3436359ad1acd9a1cb4e6683699b4c35a69b1ad34d1366c6cd6986cd8d9b07386cd8d9b0d9b1ce360d6c6b606d368d69b360d8d9b46cd366c1b36074ce98d699ad30d66cc35b0d699ad31ad335a6b41b336686cd835a6b1c6b4d63600
  decide +kernel

theorem part_lrrrrllllrrlr : start.l.r.r.r.r.l.l.l.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.r.l.l.l.l.r.r.l.r (by decide +kernel) part_lrrrrllllrrlrl part_lrrrrllllrrlrr

theorem part_lrrrrllllrrl : start.l.r.r.r.r.l.l.l.l.r.r.l.ok :=
  Work.join start.l.r.r.r.r.l.l.l.l.r.r.l (by decide +kernel) part_lrrrrllllrrll part_lrrrrllllrrlr

theorem part_lrrrrllllrrrl : start.l.r.r.r.r.l.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1dd1ba172d89b363ae4d97303636d686e1bc35a6b41b3603cad969ad913a9b7186e19ce3b19b26d8cdc70372b6786c366c69b3639c035a6d900
  decide +kernel

theorem part_lrrrrllllrrrrll : start.l.r.r.r.r.l.l.l.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1b9e86e863a9cd8e70e71b0d66b1b3586b639b01ab71b1b0d66cb1b3961b3639d81ad535a36738369b46cd8079b61c69cd8e70e71ce80ea73639c3a6b61e0d66b1b3586cd8e70078cce71ce1b3839b1b86e8c6b66d839b1ce036e331ab9c6e1b8c06cdc36366c6d8371b1b38366cd86ce706b4d9b0d9ad039c73ad06cd86cdb0e6c1ce370d9c1b34d9b0d9b360d9b1b61b366c03578ed0dc3661acd636c6b0d9ac73c0d69ad1b35a1acd6359ac073d0d8f1371b687a3ad81e3b43780d6c9ad1b369b06b358d9ac1ad935a366cd0d6a6b46cd9a00db26cd6c36730d9b61b701b2dc70d99b0d9b361b361b366c36738074e6c7386e361b358d9b0e67380db38c6cd639b0e6c73835a6b46cd86cd8d9b000
  decide +kernel

theorem part_lrrrrllllrrrrlr : start.l.r.r.r.r.l.l.l.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1d3999ce370e61ce36398d6cd98738e701b998d738dd0e6074db38c3706b64e67346c7388e666cdc361b3369b0d9ad0e6c6d86cdb00e9ce39c36366c4766639b1ce1ce39c1b4d8d66b0d9b1b3600dcd8d8d91d9b19b880
  decide +kernel

theorem part_lrrrrllllrrrrl : start.l.r.r.r.r.l.l.l.l.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.r.l.l.l.l.r.r.r.r.l (by decide +kernel) part_lrrrrllllrrrrll part_lrrrrllllrrrrlr

theorem part_lrrrrllllrrrrr : start.l.r.r.r.r.l.l.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x764ed8dc371874d6c36c71b6381dc6c6ce1b363703a6ce68d9b8366d86cd80753ccd0eb47666d8e01ad358d9ab1acd83969b38d83569cb6366c1b3638d366c6d86e360369a7c6680d73d0c6b5359ac399a72cd1cce4e673035b1cb66366b0367386d86dc36c1b39c36c36e1b60738e6c39c73836c6cdb0738e7039c738e70738e6c1b6371b60e71ce00f4733986d66b0dc71b6381d9b1b86db0db03a6cdb0d9b0d9b61b803a66c6d38e61ccd36686ce36398d9c6c6ce0d9b1b386d38e701ad6366c399b1b4e39872d35a0735c6b439ae35a0e6731ce366c39c6e073398d9c6cd8733601b4d9b0d6b1ccd399b03c6b58d9b0399b1ccd86cd8db0dc70d9ce1b61b63800
  decide +kernel

theorem part_lrrrrllllrrrr : start.l.r.r.r.r.l.l.l.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.r.l.l.l.l.r.r.r.r (by decide +kernel) part_lrrrrllllrrrrl part_lrrrrllllrrrrr

theorem part_lrrrrllllrrr : start.l.r.r.r.r.l.l.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.r.l.l.l.l.r.r.r (by decide +kernel) part_lrrrrllllrrrl part_lrrrrllllrrrr

theorem part_lrrrrllllrr : start.l.r.r.r.r.l.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.l.l.l.r.r (by decide +kernel) part_lrrrrllllrrl part_lrrrrllllrrr

theorem part_lrrrrllllr : start.l.r.r.r.r.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.l.l.l.r (by decide +kernel) part_lrrrrllllrl part_lrrrrllllrr

theorem part_lrrrrllll : start.l.r.r.r.r.l.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l.l.l (by decide +kernel) part_lrrrrlllll part_lrrrrllllr

theorem part_lrrrrlllrlll : start.l.r.r.r.r.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1ad395aa369aada4369d1b60e6b4d99b30f581c9d731b90c75747334d66b034f460d996b4c9b2d69c46b2d69ac4d96b4d886cea6b506d32bb194d69d16d8e348d9c6c6cc5b36363989ad35a2d9b1ad1b384356b3a27946ad53a572a0371a5ae37189b636d0f0b9b58710db471a75a8ce6369c1ab664d5b3239b543718d66a5cccd989ad35a2d9b1ad1b3611ab6935a696ce3636621ad4d596b3348e9b501b32e664dc6c725b63639c20
  decide +kernel

theorem part_lrrrrlllrllrll : start.l.r.r.r.r.l.l.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1b3636c3670b5b1b61b8d84da6ad46cd686cda39b05ad3568d9ad0d9ad1b3608
  decide +kernel

theorem part_lrrrrlllrllrlrl : start.l.r.r.r.r.l.l.l.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1ab4d68b999ccc6ccd9863666c5b3358d66a30d66b173334d968c6cd2d5a6b460d69a5acd635a26cd2d69ad11aad669365ad358835a6d46d3686d3a36706cd8d9b069aec4d65ad235a6b50d726ae46d35a0d9b1b361b360e61b4e363671b0e671ccc34d96b26b691ad64db21ad4da8d6a6d41b636366c1a1b38e70e71c3666c34da6d1b361b368d86e36366c1b30e667331ccce661a6d368d9c369b46ce0d9b1b360d981ccda398d9b0b66d1b61b4e1b363704d99b31acd616d3a369d0e99d30d9b1b0c3999ac5b38d366c7309b3366359a2e9c738733986ce36180
  decide +kernel

theorem part_lrrrrlllrllrlrr : start.l.r.r.r.r.l.l.l.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1d2f2d1399a6b16ccd399b0c35a6b4b5a435a6b2d6b11b3683b29ce36369c730d69b46b4d86b64db235a6d01d63b06e669d38d873363a7474e03a741d66b361b34da69ac0d8eb36686c0
  decide +kernel

theorem part_lrrrrlllrllrlr : start.l.r.r.r.r.l.l.l.r.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.r.l.l.l.r.l.l.r.l.r (by decide +kernel) part_lrrrrlllrllrlrl part_lrrrrlllrllrlrr

theorem part_lrrrrlllrllrl : start.l.r.r.r.r.l.l.l.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.l.l.r.l.l.r.l (by decide +kernel) part_lrrrrlllrllrll part_lrrrrlllrllrlr

theorem part_lrrrrlllrllrrl : start.l.r.r.r.r.l.l.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6b4d68d9ad0dac6d82d6b1b35a1cdb04d69aad46b4d5a86b4d68d69ad05ad35a35a6ad0d6b1ad35a08
  decide +kernel

theorem part_lrrrrlllrllrrrl : start.l.r.r.r.r.l.l.l.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1acd6366c2e999d3386ccd986366c6cd85b3366359ac2359ac6cd174cd8e998d99b30c6cd8d9a2d99b31acd61835a6b45acd635a26cd8b66c6b446b4d68b59ac6b44d9b16cd8d68835a6d1ab64da86d3a35a741b3637066b4d68d96c9ad0d69ad1cb935a0d9b1cd831d336369c6c3999ccc335a66b4d686d335a741cd8db061ab64db235726d90da746d3a0d9b1b360d365b26cb6474b6c4d996b21cb9356c8d749ab641b39b0d9b068da9d1b1b538d87338e66c19b2d935a3996c9ae6435a746b64da8366c6cd8341d33a6366c3670b5a6d1ae4da1cd69d06e384d99b31acd61733a636730d9b08e99cc6cd86cd85ae4d68da6b4369d1b3a0d9b1b09b3366359ac2e9c6d3874ce986d8d840
  decide +kernel

theorem part_lrrrrlllrllrrrr : start.l.r.r.r.r.l.l.l.r.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b4e36366c3369c731b363613999b31b336616b4e8da743a71ce0d9b1b0c35b345ab66c6c31b3366359b0b6746ce1cce1b36361835b316b989acd4d68b99cc6cc6ce11d2eb1359b1733366c20d9c69b36c3986cd8d70da726d391b34da06cb4d68d5b0ea4d99a738cd1b333666872b6668d5b2c06c74cd35b46c6ce0d69b46cd86b4da35b0738cd365a36669ad0d699b27362d91b334e5a0369b41acd6c70e97472b653a8ea433a9acd359c359b1ad1ab5a35a06c0
  decide +kernel

theorem part_lrrrrlllrllrrr : start.l.r.r.r.r.l.l.l.r.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.r.l.l.l.r.l.l.r.r.r (by decide +kernel) part_lrrrrlllrllrrrl part_lrrrrlllrllrrrr

theorem part_lrrrrlllrllrr : start.l.r.r.r.r.l.l.l.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.l.l.r.l.l.r.r (by decide +kernel) part_lrrrrlllrllrrl part_lrrrrlllrllrrr

theorem part_lrrrrlllrllr : start.l.r.r.r.r.l.l.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.l.l.r.l.l.r (by decide +kernel) part_lrrrrlllrllrl part_lrrrrlllrllrr

theorem part_lrrrrlllrll : start.l.r.r.r.r.l.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l.l.r.l.l (by decide +kernel) part_lrrrrlllrlll part_lrrrrlllrllr

theorem part_lrrrrlllrlrlll : start.l.r.r.r.r.l.l.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1f334771c6c1b873a274ec8ec759ac0d8dd51cead060f9c6c6c8f9c3b0ec43b1e59cb0763cb39603d3b03d4f2cd60eb3659ac079d00
  decide +kernel
