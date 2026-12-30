module

public import PeakReview.Proofs.MixM4.Part0076

/-! Mixed root 4, leaves 1512590 through 1532013 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrlrrrlrlrrllrl : start.l.r.r.l.r.r.r.l.r.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1b3636c3671b60e71ce1ad839b1b0d6cd8d6c1b646cd636cd81b63a369b439c7381b369b436c0e66ce1b2e61b398da1b5b0dc35a678b66c0d9b1b635835a9b46b9935b21d38da7406da36366e1b80dad1d1b63707339c361b8d86ad93665b3630d9b1ab660d69ad8c6d35a836736a1b81b635c8d6cd8d9b0366c6cd83a746d36a1b39c0d9b1b836666cd68d9b06b66c6b6072d8d6b48d5b36366c06b64d6a359b361b366c0e71b4da06e35ca6b439b00
  decide +kernel

theorem part_lrrlrrrlrlrrllrrl : start.l.r.r.l.r.r.r.l.r.l.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b32d9b18d9b19b3634365b331b363366c60d5b26cd8d9b0e1ab5365b330366da86e0d9b19ccd706cd8cd9b1b06b6368d9c6b61b336701ccb66366c66cd8d0d96cd86cd8cd9b181b5c8e5a6ccb5a7039b60366c6b61b363366c7381ad8cdc6c738d81ad2d9b0d96b630d99ad1b362d9b01ae64d6c8e65b3631ab6710da9d1ad4d6a06cd729ad0e6c1b36366c36366c6cd8738366c6cd86cd8d9b06cd9b0366c6cd8731b38d9c3686cdc366c39c371b86cdc1b60366c6cd86cb6356c8d9b1b2d81ccda6c35b381ce3634d9b1ce1cc366c6cd86cd8d9b073366c035a9ad46ce2d9c4da716cd886cda9ae500
  decide +kernel

theorem part_lrrlrrrlrlrrllrrr : start.l.r.r.l.r.r.r.l.r.l.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6ccd6c5b360db3636836c6ba46ad9a6cd0369b46b668d6c1ce39c0d9cda1b60d9b19ad8c6cd8cd9b186b635b0d9b19b3581b362d9b18d9ac6cd870d96cc6cd8cd9b181b4da395cc9cae710d9b6036cd872e1b3638d719b3606e38d6cd872e606b53a35cc9ad43a71b53a06cda6d0db06cd8e35b19b360e96cd8d6c0da5b361cb5b186cd8e359ad1b36035b26b46cd8da6c366cd81ad368d7326b5039c6b9935a86cda6d00
  decide +kernel

theorem part_lrrlrrrlrlrrllrr : start.l.r.r.l.r.r.r.l.r.l.r.r.l.l.r.r.ok :=
  Work.join start.l.r.r.l.r.r.r.l.r.l.r.r.l.l.r.r (by decide +kernel) part_lrrlrrrlrlrrllrrl part_lrrlrrrlrlrrllrrr

theorem part_lrrlrrrlrlrrllr : start.l.r.r.l.r.r.r.l.r.l.r.r.l.l.r.ok :=
  Work.join start.l.r.r.l.r.r.r.l.r.l.r.r.l.l.r (by decide +kernel) part_lrrlrrrlrlrrllrl part_lrrlrrrlrlrrllrr

theorem part_lrrlrrrlrlrrll : start.l.r.r.l.r.r.r.l.r.l.r.r.l.l.ok :=
  Work.join start.l.r.r.l.r.r.r.l.r.l.r.r.l.l (by decide +kernel) part_lrrlrrrlrlrrlll part_lrrlrrrlrlrrllr

theorem part_lrrlrrrlrlrrlr : start.l.r.r.l.r.r.r.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x733670d9cc369b0db1b0dc6c6b66c1b38d9b0738e70d9b06cd8dc0d6c6d1b361ccd9d0d9730d9cc6b606d8d8db1b036c71b8e1b36361cd8d86b99b30db30d9b1b6839c74e86cd8366e1b81b3c36c6e8399b835cc6c39b1b83671b361ae61b3366c6cd81b36366c6c1b53a35cc9ad4399d3a06ce6d0db00d69cc6c733670e730d9b07336396c7346ce06ccd9c3a9d1b3606b4d36636c66d8c6cd86e360d99a6ce366c39c6ce0db1b06ce371b00da5c9ad535aa1ccb9720
  decide +kernel

theorem part_lrrlrrrlrlrrl : start.l.r.r.l.r.r.r.l.r.l.r.r.l.ok :=
  Work.join start.l.r.r.l.r.r.r.l.r.l.r.r.l (by decide +kernel) part_lrrlrrrlrlrrll part_lrrlrrrlrlrrlr

theorem part_lrrlrrrlrlrrrl : start.l.r.r.l.r.r.r.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6b4d6a366b50d69ad1b35a0d8d69b2d91b366c1ad356c8d9ab41cc356a6cad946ad9355b286d2d5a935a6ad41b361b362d9b13656ca3596c9b2b66c4356cd89b2b651b2d9355aa0d9b039ad1b86da361a6d8db0db1b8361b3358d5b235a6b66c0d6a6b51b4da0d98d9b1b36366c1acd9b1ad06cb5356b62359b3636681b3603719b8d86c9b35a36c39ad1b81b3636c3719cd836c6c366d871b368db06cdc3606b359ad0e66b35a06e38d98b9ad1b86e3618da6d1cda1ae4e706b4d6c8d9ab50d69ad1cd6a06b66c039ad46b53a56a86cdc0
  decide +kernel

theorem part_lrrlrrrlrlrrrr : start.l.r.r.l.r.r.r.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1cb98d98d98e6c71cd3706e3836c71b8e1b361b361b5a38db1e0d9b1b0e6c6c0d99b19b68dc369c1cce63668d98d9ad1b361ce4e6c1b8e0399cc6b4d63661b33634db19b8e1b360d99b381ad6c6369b26b4d6366036a5b526b54d6a8738b9720
  decide +kernel

theorem part_lrrlrrrlrlrrr : start.l.r.r.l.r.r.r.l.r.l.r.r.r.ok :=
  Work.join start.l.r.r.l.r.r.r.l.r.l.r.r.r (by decide +kernel) part_lrrlrrrlrlrrrl part_lrrlrrrlrlrrrr

theorem part_lrrlrrrlrlrr : start.l.r.r.l.r.r.r.l.r.l.r.r.ok :=
  Work.join start.l.r.r.l.r.r.r.l.r.l.r.r (by decide +kernel) part_lrrlrrrlrlrrl part_lrrlrrrlrlrrr

theorem part_lrrlrrrlrlr : start.l.r.r.l.r.r.r.l.r.l.r.ok :=
  Work.join start.l.r.r.l.r.r.r.l.r.l.r (by decide +kernel) part_lrrlrrrlrlrl part_lrrlrrrlrlrr

theorem part_lrrlrrrlrl : start.l.r.r.l.r.r.r.l.r.l.ok :=
  Work.join start.l.r.r.l.r.r.r.l.r.l (by decide +kernel) part_lrrlrrrlrll part_lrrlrrrlrlr

theorem part_lrrlrrrlrr : start.l.r.r.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x72e4
  decide +kernel

theorem part_lrrlrrrlr : start.l.r.r.l.r.r.r.l.r.ok :=
  Work.join start.l.r.r.l.r.r.r.l.r (by decide +kernel) part_lrrlrrrlrl part_lrrlrrrlrr

theorem part_lrrlrrrl : start.l.r.r.l.r.r.r.l.ok :=
  Work.join start.l.r.r.l.r.r.r.l (by decide +kernel) part_lrrlrrrll part_lrrlrrrlr

theorem part_lrrlrrrrll : start.l.r.r.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1b334b6672639ad1b86b937066cd68db0d9ad1b60c35733919acb667310d573349acb666cc46d86b58c353719b4c66cd8d8d961b4d68e6b0da6b4735a0cd9ac71ad3968dac186b4d5b24d9b2d606b4cd4db16b46cb6434d699c9b2d93968d9b16b41b0da5a5acb921a8d5a956b4a8
  decide +kernel

theorem part_lrrlrrrrlr : start.l.r.r.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6b2d64b666cc5b36624d656a8e66a5b33525ad2355a9ad2b6946ad472e52d692d5a0e6c6e1cd8dc16d8ce6c709ad35a366b4365b26cd682d66b46d61ad35a366b4116ce62d692dac71cd68d85ccda6246b4d8d96c2e6c6e1ae4dc139b1735a1cd2dc46b4d68d9ad0d9b172d904b99a96b649cd8dc35a6c2db19cd8e111b3662d6c4b6b1c6b64da16cd9893656a6b62b69436c672d93616cdb189acd68db0d9b16b642db19b2d936845ad2d92e66d316b6240d56a6cd8ad69472b91ad68b6c4b5686ad3656a35a35a5b49a0
  decide +kernel

theorem part_lrrlrrrrl : start.l.r.r.l.r.r.r.r.l.ok :=
  Work.join start.l.r.r.l.r.r.r.r.l (by decide +kernel) part_lrrlrrrrll part_lrrlrrrrlr

theorem part_lrrlrrrrr : start.l.r.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1b4d5ac8da8d69634d5a9b34b66c46ad61aad64e1a3669b346ce366371c6ce06b4d9a6cd81acd65ad8c39b3581ce8dc3661b3873398b99cc4e6b46e1cda3705cd68dc39ad1b830d9a5ccd61b3398b666ce10d9b1733989ce363970b9b46e1ae4dc11ab59366c5b33620dc6c0da6cd366c1b6873a31b38c6aad54dc67315cce628d6c96ca36c6b5856b4835c9ce8ce46ad6366c66b63439e0d9b61b86c1b4e4d3974a6ca6a86ab6950
  decide +kernel

theorem part_lrrlrrrr : start.l.r.r.l.r.r.r.r.ok :=
  Work.join start.l.r.r.l.r.r.r.r (by decide +kernel) part_lrrlrrrrl part_lrrlrrrrr

theorem part_lrrlrrr : start.l.r.r.l.r.r.r.ok :=
  Work.join start.l.r.r.l.r.r.r (by decide +kernel) part_lrrlrrrl part_lrrlrrrr

theorem part_lrrlrr : start.l.r.r.l.r.r.ok :=
  Work.join start.l.r.r.l.r.r (by decide +kernel) part_lrrlrrl part_lrrlrrr

theorem part_lrrlr : start.l.r.r.l.r.ok :=
  Work.join start.l.r.r.l.r (by decide +kernel) part_lrrlrl part_lrrlrr

theorem part_lrrl : start.l.r.r.l.ok :=
  Work.join start.l.r.r.l (by decide +kernel) part_lrrll part_lrrlr

theorem part_lrrrllllllllllll : start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlllllllllllrlll : start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1b33663669b360ccd99b31b3366163b19d8c3666cc6cd8d9b0671b33663669b342c7633a60d9b1b361b336686786ccd98d5b30b1ad4da2b6651b3635b0e6c6c33a3669b361b33668670d96c9ac56b4da282d6a6b515b4d8a6b46ccd4d99b30b35a9ad45399a86b5368b36714d5a3666cc6ad9859ad4da2c732b504
  decide +kernel

theorem part_lrrrlllllllllllrllrl : start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1ce36399b0e71b1ce3982dac6d874ec13669b361b336685b336635b308d6c71cd8e0d9b1b361ce39c39c7305ce3b47609b36366c366c6cd82d9b1b361b3366c11d8cd9b1d80dac6d9a1b36b05ce8dc26ccd9a356cc2d6cc6b4472d35a1b66c36b360db346d66c0bac75a1d8ec1366c73361b34d9b05b3366c3666cc2366b46d86cda39b00c
  decide +kernel

theorem part_lrrrlllllllllllrllrr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6ce2ec3570d9a366c5d86ae1acd0d69ad1b361ad35a36703366d1b36366c0d671b1ace361ce39c3a71ce05b36b40d69b1ad361ad363669b066da1b36359b0d9b1b360bc0d566b1acd61acd4d5a86b4d68d6d87c0d746ba1ae8f405d3366c6cd81b336366c3a71ce1d38e702eb63681ad36366c3669b1acd360cd9acd68366c6cd86cd8d9b05da035a6c6cd86ad935a369b06ce366c35ca6d1b4d819b366c35acd835b46b66c09ce363671b0e66c738d83366c73361b34d9b046d396b48d9b0d9ad46cd81ae935c8d69ad0d672e46b4d68356ab51b5a1d4e82d6b4d86b969ac1ad69b0d732d35a04d9c6b1ce398738e639c1738d8e71b0e71b1ce3982366c6ac6cd2d91ad35b0d6c86cd8d8d5a359ad1ad00c
  decide +kernel

theorem part_lrrrlllllllllllrllr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.l.r.l.l.r (by decide +kernel) part_lrrrlllllllllllrllrl part_lrrrlllllllllllrllrr

theorem part_lrrrlllllllllllrll : start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.l.r.l.l (by decide +kernel) part_lrrrlllllllllllrlll part_lrrrlllllllllllrllr

theorem part_lrrrlllllllllllrlr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x6cd8d9a6c35a6cd82e366c6cd86b66c16366c6cd86cd366c171b33668d9b30b0d9b1ad1ab8d70d9a1b38e70d9b1b36066cd86cd8d8d9c6c366c6ce3982dc1b3635a6c366c6cd833b0d9b1b361b34d9b0660dad1c5b326d68e2ec646cd61b36366c6cd835a6cd82d6b686c4d9b1ccd86b4d9b05b33668d9b308d678b40cd9b361b616ce26b4e8b6711ae61b36399b0d9b1b360b66d1b84d66cc6b585ad4da23719b63072b4e56368db1b16ce26b53a2da711b35818d5b31ad459ad368a6e2d1b33663666cc2cd5b31ad453b19c86b5368b369c5355a3666cd1ab66171ad4da2c6ce2b505b38ad4d68da6c56cca6b43956a6b46cd8ad535a08
  decide +kernel

theorem part_lrrrlllllllllllrl : start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.l.r.l (by decide +kernel) part_lrrrlllllllllllrll part_lrrrlllllllllllrlr

theorem part_lrrrlllllllllllrrl : start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1acd9b1b342cd66cd8d9858d66ccad946acd995b28359b32d919acd65b226cd358d5a36c6ac0e66c6cec7606b38d9a3567305d69b41b36366c366b1b360bcc1ce3366366c6cd8370e719b31b36366c17074cd8d98d9b1b360bcc366c6cc6cd8d9b058d669b39c366c1746ccd9b1b360b035356cd8d9856b669ac29d633ac51d98aecc53a9721b36366c366c6cd82cd9b1b361b36366c163666cc6cd8d9b059b33663666cd0b0d9b1b31b36366c166cd8d98d9b1b360a6ccd9b1b342cd66cd8d985063666b1ad9b06ccd8d61d8e1acd9b1b30d6d983a706d5a366c36b46365b26d1b36835a6ab66466b356a26cb64d68d5a9ac06a6ccd8d8d9b0e70d6c6b61cc3b19d8c6c75a2bb14d9ac6cd808
  decide +kernel

theorem part_lrrrlllllllllllrrrl : start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b33663636cc6c3b1d83666cc6d46ccd98da1d8ec0d6ad466d68c6c6d68d36b46360d9a35a74e1b368d9b439c1b63354d8db19e29b04
  decide +kernel

theorem part_lrrrlllllllllllrrrr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b635b0d8ec761a366c73360dc366c6cd1b36366c170d6ccd986cd86cd99b30c36669b3b1d836c67381b1b3358d9b1b39c0b1b666c8d9b0d6ccd61b36035a6c6b4d86cd8d9a6b066e1b36366c366c6cd82e1b363668d9b1b360ccd9a6cd1b33668586b4d8d59b0d9b1ac6b36358335b35a0d9b1b361b36366c1760d99ce31b36366c19c6ccd98d9b1b360b03668d9b1b361b36366c166cd8d9b0d9a6cd82c6cd99a8cd9ad186ccd8d9b1b360b3666c6cd8d9b0536ad19b5a306cd8d9b0d9a6cd82cd9a6cd86cd9a163666cc6b6615ad368a366c6cd86cd8d9b05c6cd8d9b0d9b1b360b1b33663666cd0b3666cc6b661418
  decide +kernel

theorem part_lrrrlllllllllllrrr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.l.r.r.r (by decide +kernel) part_lrrrlllllllllllrrrl part_lrrrlllllllllllrrrr

theorem part_lrrrlllllllllllrr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.l.r.r (by decide +kernel) part_lrrrlllllllllllrrl part_lrrrlllllllllllrrr

theorem part_lrrrlllllllllllr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.l.r (by decide +kernel) part_lrrrlllllllllllrl part_lrrrlllllllllllrr

theorem part_lrrrlllllllllll : start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.l (by decide +kernel) part_lrrrllllllllllll part_lrrrlllllllllllr

theorem part_lrrrllllllllllrl : start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrllllllllllrrlll : start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1ccec6398d66c3599c3a6366c73391b36366c1cc7875a30d9c9b26cd8d86a71cd0d66c6b61d36361a6d1ad364d62c6caccd550d4
  decide +kernel

theorem part_lrrrllllllllllrrllr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6b4d35a2d5ac35970d69ad1ad35a16cd66b06b8b835a69ad16b586d2c3669b1731ab59b06aad4d6835366c6c6b360d9c6ac6ce1acd3661b331accd9a0d9ad1b3616cd9b06b1b3636c2dad0d61ad35a35a6b42dacd60dc5c366c6cd85d686ac1b6362e4d68d9c5a6c3669b1726b66c1ccd8b935b6019b36366c366c6b3606b358d59ac3669b31acd3660d98d69b336680d96b17472c6ccd9b0bb0ec5c1ad3635a6c1aad53669b360d69ad36c0d746b066ce3a3566c1ab8d58d9b4db0366c6d1acd0d4d666cd80d996c9ab4732d935a1aad99365c8d69ad06cd6366b0d6a6d066cd8d8e5a1acd8d9b0d9b1b34366c6d86ce0d4d99a6c1ab93568ab65359a566a0d4
  decide +kernel

theorem part_lrrrllllllllllrrll : start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.r.r.l.l (by decide +kernel) part_lrrrllllllllllrrlll part_lrrrllllllllllrrllr

theorem part_lrrrllllllllllrrlrl : start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6cdc36359b0d5c366c6cd86b3635a6c1cb0d5ad1b346cd96c8d9b0366c6d31acd86cb86d4d9a0d66c6b1b3619b86b4d35a31b2b3355836669a366c6cd86cd8d9b06c6cd3668d99b342c6b56c8cdad186cd3668d9b1acd83963669b31b36366c198db2d4675a306cd8d9b0d69ccd82f0d99b346cd985c356c9ad456d3628d9b1ac733619b46cd8d9b0d9a6cd833b06cb4d62cd6a6b4506b4da0
  decide +kernel

theorem part_lrrrllllllllllrrlrrl : start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b34d68e56c6b86e360d9cc6cd8d9c0e4f46d6c0d9b1b3636686cd8e673066e0d69b1ad361b36366c6b072739ad06cd8d69b0d9b1ccd833c0d69d16cd86d38b9b06b8d61b2d935b22d9b66835b26b45b360e65c6ac1ab4d6369b0d699726d38b91ad35a06cd1b36366c366c6cd81cadc3570d9b0da6c5b61b38b6c1acd8366c6cd872b4d5a366c0cd9ad1b66c06b4d8d5a6c371b1ad1b3635a0da6c366b4d9a0d69b1ad361b38d8d9b1b06cc6db00d9b1cce61b366c169ad366c36c2c6cd8d9c738366cd82e70d9b1b361b5a1706cd8d9b0d5b26cb6439c7360d36c6c3671b386cd8da6c1b3639c6ce066cd8366c6cd86b636c1b38d9c1a6b4d8d86cd8e6366c730d9b1b3639834d9b00e670
  decide +kernel

theorem part_lrrrllllllllllrrlrrr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1ab6395c3566b0d9a65ac6ccb60d9b1b360d9b18d6c6c6cd8366c6cd86d38b9b0e996e0e56e1ab81b38e70d9b1b3606d8c74d6c369b360359ac731ace1b3536686b4c6b4d366c1ad36359a9b0d9c6b46e370d68369c369b4d9b00d69a6d16b33686ccb61ad35a36b42d69b360d9c5d81ad3635a2d99b343665c1b2b4d5a355a6b41cccd1b3636366c1ace356359c35c69b34359a68d666cd80dc6c6cd86cd85cc6ce39c366c366c34f186cd8ace5366c569a836998
  decide +kernel

theorem part_lrrrllllllllllrrlrr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r (by decide +kernel) part_lrrrllllllllllrrlrrl part_lrrrllllllllllrrlrrr

theorem part_lrrrllllllllllrrlr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.r.r.l.r (by decide +kernel) part_lrrrllllllllllrrlrl part_lrrrllllllllllrrlrr

theorem part_lrrrllllllllllrrl : start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.r.r.l (by decide +kernel) part_lrrrllllllllllrrll part_lrrrllllllllllrrlr

theorem part_lrrrllllllllllrrrll : start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6cd8d8d59b0d9b1b361ad35a359b0356b46b4d99b30366c6c6cd86b58356a5aa6d333651acd6358da1acab650d5366c6cd86ccb646cd8d9b0d5a86cd96c8d6ad41b34d6366c6cd83666c6b0d6cb64756a06b39c66e30d8d66ccd986c3669b346d1ad4da0d996b1b32d466ab53665b3231b34d8d6a35b31ad01a8
  decide +kernel

theorem part_lrrrllllllllllrrrlrl : start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6b4d2d64d6c6b61d98ec16763b0d8a3665b31b633a742e99b118d9b1b361d2e9362d6991b36366c36656b4c8365b361b362b5991ab36695aca1b36366365b360d9b1b31b2d036cc6c6cd86b66c6cd8356c1ab6356c3b31d981d68f0ed170ecd86c371d2c75a381a6d38d9b1b36073356c6b60d6c6763b03c5c6b1cd872cd6398335b3635b01d8ec33718e6763b06b34d8da6c39d03669b5a83a7467331b3b1d8367381bb01d3b0e7436635a69b1b0cd6cc3b1d86c6cc6ad4d8d9ad8c19d6c6d03a761b16cc9b39d0b647591b334d9d8ec1d8ce9c0bae00d9c730
  decide +kernel

theorem part_lrrrllllllllllrrrlrr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1cae94d5a8d5a3599b1b645b1ad23a5c9b45ab5361b336366c3acd1d82da369d86e85c0d59b1b1d4ad8d586cd8d9b0eb17626b466ad4d5a80d9b1b1ad2d1b36363566c0d9b1a6c6d9a1b3635b0db0d6cd8d9b01b2db0ea1d4f0eccd8359c1b3336666cd81ae4d35a69b1c6b0d9b1b1b4e06cab36a0d6c668
  decide +kernel

theorem part_lrrrllllllllllrrrlr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.r.r.r.l.r (by decide +kernel) part_lrrrllllllllllrrrlrl part_lrrrllllllllllrrrlrr

theorem part_lrrrllllllllllrrrl : start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.r.r.r.l (by decide +kernel) part_lrrrllllllllllrrrll part_lrrrllllllllllrrrlr

theorem part_lrrrllllllllllrrrrl : start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360d9b1b361ab66c0d9b33646b65b20d9b1b361b3635a6c1b363668d9b1ad3606cd96c8dab50359d8ec34e76186d9a361ad36674e30d9b06cd3668d68d99b31b06ccd358da666b0d999b331d8e8cce74660d9a6c6d86ccd98d80e669ccd1b34e668366c6cd1ad1b34d9a35a1b56a36b41b34d9a366c6b4d83666cc6b5a6c0dab46d681b3666cc366c366ccd9868d68d6ccd986cd86cd99b30d9b06ccd98d8db31b01acd35a0
  decide +kernel

theorem part_lrrrllllllllllrrrrrl : start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x7568ead0ce9d4639c6b635b06ccd98d8db31b0ecd1b680d9b1da0db46d86c758eb0c738d8e71b636c06ec0d738ce661b33668d86b3666cc366c0e9d19a6cd36636366c36cd86da0d66c6b361d98eb01b3a781d3a3366399b636c1b3633b1d80dd06ad4d8d5a9b0ec76199d8ec328d665b361ce3339c650356a731ccd4e706cd3968d5c6b1cce606cd86d635b1b3606b4d8d5a9b0d66b46cd8d68339cd681b3636c6d86c369b1b360da6c78366c6cd1b36366c1ccc1b8d8e70ecd86e86b4d8d8d669b03671761cae1cce61b68bb0d6c5c366c0d98d66b46cd8d9b0366a731cd8e61acd635a3571ac6cd819acd9b1b3603b1d86763a31ccd8e6763b01ad363b0763b0d3a746366c6cd8366700d9b1ce0
  decide +kernel

theorem part_lrrrllllllllllrrrrrrl : start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6b635b0d6c6b60
  decide +kernel

theorem part_lrrrllllllllllrrrrrrrll : start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6cd8d8e639b361ce0d699b361b3364db360366c6c731b2d9b036b45b46e1b8ea0e5a6b46b46b26cd8d8d9b036d4d86d9b06b4d68d8d99b31b06cd8d9b0e636cd8730d99b36366c1b2d36cd806b666cc3e0d9b45d836cd8730eb1e1b5a2ec1b668dc06cd8e61b363a66c366c6cd80ea759a86749ccd561b34d4d635a6c1b568db4363ad1d618e71ad8db0738da6d80d66c6b61b56b00
  decide +kernel
