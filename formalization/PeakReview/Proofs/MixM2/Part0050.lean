module

public import PeakReview.Proofs.MixM2.Part0049

/-! Mixed root 2, leaves 880994 through 898119 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M2

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_rlrlrrll : start.r.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1b2e9d1ce199d38e63649d98ecc369b46cd86e8d8dc6c0f331dc61b69ad1b3683cc719b34e680e9d1d98d730763b383a76603a395b1b363931b3366d8db03666d38c366c6c36369b646d35b21b368d9b411d8e714e6c6d86cd871b35a366b0d9b46d821d38d9c66c6cd8db0d9b08e99cad8d9b1c904753a38aeb4d87669b341d68d6c1d63ad35839c1d66c3ad83a9c1366c6c96b66c724d9996cd8d8d9b08dca9ab5690d9b9946d086b3a6e1d3a1b386b0d956e372a3a6366c23a7156cd8a0
  decide +kernel

theorem part_rlrlrrlr : start.r.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1e663b636360d99b38d86cd8db0d9cd86ce701ce34dc6b98dce07358366c6e1b36366c366c6d8073366738dc0d99b363606d8d68db1b606ccdb1b1ce0d9b1b38738d9b0e71b36039c69cda3666366b06cd8e4d9b1b31b3360366738d39b1ce06ad9b1c8366c6b61b636c03ab46cd8e4d9b1b360d99b26cd8d9c0b671c9d3a39c135b326987568d9b1b31ce3936761d3a072bb1d8721e526ad40eb1d2b9cc6c1b599ad3a5c8d9a076668eb3340
  decide +kernel

theorem part_rlrlrrl : start.r.l.r.l.r.r.l.ok :=
  Work.join start.r.l.r.l.r.r.l (by decide +kernel) part_rlrlrrll part_rlrlrrlr

theorem part_rlrlrrrlll : start.r.l.r.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6b71b835b38c3a4da71b38366c726cd8d9b06ccd93666cc1d63b3341b38b66723d06cce60d9ae637306e9d81b8e3671b361ce360e71ccd9c39c6ce01bc70dd3a0d9b1cd8e63a6c74e01b36368e6c6d06cd8d9b0d9b1b360d9b1b1b36360e71b361ce366c1b3636366c6c0eb1d9b1b3606d8cd98eb3580d9b1b361b6361b3636366c61ccd9b0d9b360d9b1b1b36360758eccd0ec759ac0366c6d3603c9b36366c2d66b1356a58d9a6cd16ad26ad2c366c6cd86cd8d69b05b36366c366c6cd826cd8d9b0d9b1b360b669b361acd9b046cd8d9b0d9b1b360b66c6cd1b36366c13669b346cd8d9b05acd9b0d6b080
  decide +kernel

theorem part_rlrlrrrllrl : start.r.l.r.l.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6db9d18676dce39c0e7983e71b06f38e70036e79c1ba00d9b1b361b363969ac16cd8d9b0d66c6b3609b36366c366c6cd82d9a6cd86cd366c11acd8d66c365b26b46b4d682d9b1b346b3635a6c1366c6cd1b36359b05acd9b0d66cd086d368d96c9b2d90d9b1ad935a82d9726b46cb64d686b64d5b2365b26b641366c6cb4d61b368d69ad05b36366c356c9ad1ad35a08d5a6b46b4d686b4d68d9b05ad35a35a6c35a6b46d3609ad358d66c35a6b46cd82d66c6cd86b4d8d9b040
  decide +kernel

theorem part_rlrlrrrllrr : start.r.l.r.l.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1cce67387336c0e6e635cc0dc6c6cd8db0d9b06d8db0e71b361b38d9b00d9b1d38dc39d8736c06b8d8d9b1c9b36366c0369b1b4d8366c6cd86cd8d9b06cd8d8d9b1b06ce366c366c6cd8366c6c6cd8d81b38d8ecd8d9a366c6b0366c66d8c7669ac6b4d806cd8d8d9b0d9b19b30d9b1b361b36366c1b3636366c6c0eb1b361d9a66c3acd8d9a01b38d983d3a1d8738e6738733670366b635cc0736c6e60f3a0e9b61ce3670e71b360738d9ce1cce7006cd8d6c366c6b41ccd9c39c6cd8366c6c6cd8d835cc6ce706cd8d8d9b1b0366c6d86cd8d8759ac1b38d9b0d9c6cd83b039c6cd86ce366c1b3636366c6c1cce70e66ce0d9b1b1b363606d8cd98ecd8d9b0366c6d86cd8d8766c0366c6cd80
  decide +kernel

theorem part_rlrlrrrllr : start.r.l.r.l.r.r.r.l.l.r.ok :=
  Work.join start.r.l.r.l.r.r.r.l.l.r (by decide +kernel) part_rlrlrrrllrl part_rlrlrrrllrr

theorem part_rlrlrrrll : start.r.l.r.l.r.r.r.l.l.ok :=
  Work.join start.r.l.r.l.r.r.r.l.l (by decide +kernel) part_rlrlrrrlll part_rlrlrrrllr

theorem part_rlrlrrrlr : start.r.l.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1ccd9b1ce0d761b86cd8d6c39b1b40db1d86cdc366c1e6378c366c6cd86cd8d9b00e7469b38e7073a3366c6d86d8d81d8ec366d8db07336c6d80e9c6e6378c0db1b61b360dce1b7073367386ce0e71ad8d6c06e6373836731b8d8dc6e01b36366c35b1b600f38d86b66c7381ad9b1ce0dce1b1cd8e6c371b01e663b3639c37183666cd8dc1ba3366c6cd873636c00
  decide +kernel

theorem part_rlrlrrrl : start.r.l.r.l.r.r.r.l.ok :=
  Work.join start.r.l.r.l.r.r.r.l (by decide +kernel) part_rlrlrrrll part_rlrlrrrlr

theorem part_rlrlrrrr : start.r.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x7963cb0ecd8e61ada6c6ce03ccd1d6c6c6cc0eb1e5873a83cb1d61ae71c8f28cd9c6cc366c6c6cd86cce4d99b30758ecd8d906b652733981db34d9a26ad49b1b669b344d5a93607968eb0ead40
  decide +kernel

theorem part_rlrlrrr : start.r.l.r.l.r.r.r.ok :=
  Work.join start.r.l.r.l.r.r.r (by decide +kernel) part_rlrlrrrl part_rlrlrrrr

theorem part_rlrlrr : start.r.l.r.l.r.r.ok :=
  Work.join start.r.l.r.l.r.r (by decide +kernel) part_rlrlrrl part_rlrlrrr

theorem part_rlrlr : start.r.l.r.l.r.ok :=
  Work.join start.r.l.r.l.r (by decide +kernel) part_rlrlrl part_rlrlrr

theorem part_rlrl : start.r.l.r.l.ok :=
  Work.join start.r.l.r.l (by decide +kernel) part_rlrll part_rlrlr

theorem part_rlrrllllll : start.r.l.r.r.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1ad3716c9cb0d69ccb537160e70d69b361b3659a136717389cec2e7446b33663666c26ad4db1b16d388d5a91ce2b714d66c6ce1355cca6ad21b8b64e5a366b1cd61ce39c13a6d85ce89b8b646ccd98d99b30d9ac6cd608d5cd8dc37126ad66c731ce240d9ab399686b5a1cc6cd95a36cad9426cd56a3366c635a66b4c35b1ad85d327636b0b9c46ccd366cc36669b358272b536717323665b246ab99ce1936a80
  decide +kernel

theorem part_rlrrlllllrl : start.r.l.r.r.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6cb64d96c8d5a9b2e6435a9b2d91b356a0d96c9b8b646ad4d9c5b3886acd96c8d9ab50365b272e46cb9c4d96c86cb71365b88d97326e2e6c41b2cd9639d173b09b8b710d9726cb46ce2e64e7173880d9ab519b3631b355aa3366c61ccb6c6c4e716d8db08d99b361b334e67304d5a9ccb66c472d9235b1b85ad8d9b09b63730b6c6b6611b3393666cc3666c9b336609b2b653666c5b33623665b3240
  decide +kernel

theorem part_rlrrlllllrr : start.r.l.r.r.l.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1cb935a3717389b2d90d96c9cb646cb99365ce20e5c9b1ce2dc4d96c86cb71365c8e65cc9ce2e710366c6cb64d9721ae4da365b26cb641b363969b0e59b1b8b71365c80d6c6c5ad8d89b636c2db1b6611b363366366c66cc26ad4dc716b6362356ca46b6362db1b13b1b6174db08d9b19b31b333661356a6b6368b6c6c46ab521d8ec2ec6d84e9c5ce88d9c69ccc6b3366986cd3668d99b304ec7616d8db09ce2ec7611ccce6366c66cc3666cc6cce6608e745ce26e2d91b33598d66cc366b1cd826d8dac2ec6d84e76173a236699b31accd986ccd66359b3040
  decide +kernel

theorem part_rlrrlllllr : start.r.l.r.r.l.l.l.l.l.r.ok :=
  Work.join start.r.l.r.r.l.l.l.l.l.r (by decide +kernel) part_rlrrlllllrl part_rlrrlllllrr

theorem part_rlrrlllll : start.r.l.r.r.l.l.l.l.l.ok :=
  Work.join start.r.l.r.r.l.l.l.l.l (by decide +kernel) part_rlrrllllll part_rlrrlllllr

theorem part_rlrrllllr : start.r.l.r.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x6cd68d8d9b1b0d9ad1b1b36360d96c9b2d91ab5365cc86b4d96c8d9ab506cb64d96c8d5a9ccb64356a6cb646cd5a80d99b26ad4cd986ccd9356a66cc0d9b1b26b536366c1b36364d59b1b3606ccd93666c8366c6c6ccd86d8e86ab5356a6cb6435aa6cd583a9d41b3364d5a99b30d99b26accd981ad8cd6c6b60d6c3666c9acc0
  decide +kernel

theorem part_rlrrllll : start.r.l.r.r.l.l.l.l.ok :=
  Work.join start.r.l.r.r.l.l.l.l (by decide +kernel) part_rlrrlllll part_rlrrllllr

theorem part_rlrrlllr : start.r.l.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x6cd68db439c366b61cd68738369b46cd6a1b35a366c1ad366ad4359b3606cd8d726d0d9b1ad4d720d69cb3586cd59b2c0371c731b6370e61ad8d9b0d9b0db31b0d66c6cd5b21ad366c1cd6a8dad00dd8e2e711b997388356c9b361b535b06ce1ad366c35a6cd8371b06cd8d9b0d9b1ad36835a6cd86d359b0366c6cd86cd8d9b06b4d9b0d69b3601b35a39b439c35a6cd86b4d6c1b360d9b1cb64e5a1ad8d96a6cb641b3568dab41b36359b0d9b1b2d360da6b61b35a01b9c5ce23738b9c40
  decide +kernel

theorem part_rlrrlll : start.r.l.r.r.l.l.l.ok :=
  Work.join start.r.l.r.r.l.l.l (by decide +kernel) part_rlrrllll part_rlrrlllr

theorem part_rlrrllrlll : start.r.l.r.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1b35a366cd0dc35ad1b35a1c366c6e38d9272cd8e6c6e1ce3847356a86cd8e54d9b1b2c8db0359b361ad3969b07386cd68d69b34346e2d9396359b31b35873639c139d173a26e2d91b3358d99b0d9ac735823569b8ce49b8ae5359b1b1cd8e10d9b1ce363649cb3639c7386e3611ad359b8cc80
  decide +kernel

theorem part_rlrrllrllrl : start.r.l.r.r.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1b36365b272d0d66c732d9365b20d9b1acd86cd8d97272c0d9b1acd86cd8e5a6b06cd8d9b0d9b1b36036b1b6685d8db09d8ec2e7446cd8d4d9b18d9b1a6cd8c3669b26cd8d91acd4d66826b668d6cd82dac6d984db1b61763b08d9b19b31b3633661b3634d9b18d9a69b3630474ec2e744dc5b2359a6cd31b335986b4d9a366b04ec6d85d3b09ce8b9c46cd8cd98d999b30d99acc6b3660873a2dc4dc5c8d669acd46b3661acd98e6c13b1d85ce89ce2dc46ccd4d9a6a3669b343666cc6cd608d969b1cd8e70e71b826e2d93968d66b1b361cd8e7040
  decide +kernel

theorem part_rlrrllrllrr : start.r.l.r.r.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6cd8d66c366c72d358366c6cd86cd8d9b0366c6cd86cd8d9b06cd366c366c6cd80ec76173a273a2d91b363664d9b1b8d2359b26b364359a9acd46b35a09d8dac2e9d84e9d85ce2366c736349b3635a91b34d64d9a6b21b34d93669b23669b35046cb9358d69b351cd873639c139c5b26cb46cd4d668d69ad0d9ac73821b2d358d66cc7361cd8e704e716c9b2c6ccd9a366c366c7382366c738dc37189b3639c738738d840
  decide +kernel

theorem part_rlrrllrllr : start.r.l.r.r.l.l.r.l.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l.r (by decide +kernel) part_rlrrllrllrl part_rlrrllrllrr

theorem part_rlrrllrll : start.r.l.r.r.l.l.r.l.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l.l (by decide +kernel) part_rlrrllrlll part_rlrrllrllr

theorem part_rlrrllrlrl : start.r.l.r.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1b34d96c9cb0d66c6cb64d96c836a6b56728359b361ad359b073b0369c5b2763ac2dc46ccd98e709b36717388c6ad4d94d9b2c61ce8b93658d59b331b87358d84e9d85ce89b8b646ccd98d66cc359b1cd823572a72b4d9b1a40d69ac6cd96c86cd5a8d9ab506d9b28db341b34d96c9ac39669b2d9365b20f2b4755a06cd5a8cd98d9ab466cc36717389d3b0b9d11ad3358d99b09ab536717388d5a91b2e4dc5c8e6c6c4d59ccb51ab480
  decide +kernel

theorem part_rlrrllrlrrl : start.r.l.r.r.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6cb5365b236732e64366cb646cd5a8356a72e46cd96c86cd96c8d9ab503969ac73a2e7139c5b21b2d93972399732738b9c41b363716c9b2e4365c9ac6cb64dc5b880d9ab519b31b356a33661b3636c2d6c6d135b361b366c16d9a35b342366c66cc6cd8cd984d5a9b36370b66c6c46cad948db1b16d389b636b0bb1d846cd8cd98d9a66cc26ad4d6c6c5b4e23656a40
  decide +kernel

theorem part_rlrrllrlrrrl : start.r.l.r.r.l.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b3635b0b66c6d84d9b361acd9b05b366c366cd823666cc6ccd984d9b3636c2d6c6d84635b1b616d8d89ad9b0d6cd82dac6d9846ccd98d99b309b36c6c5b6388c35b361b366c16d9a36cd09b668db342ec7611b3635cc4d9b18d9b1b3626cd8c366c738e70d9b09b36366c6cd846cd8e66c6c9366c6ce35209b366c366cd82d6cd86b66c136cd1ad9b05d636b08d99b31b3635a4d9b186ccd98d9b1ac9b36304763ac2e9d84e9d16e2366c6b26cd8c6cd34d9b186b3964d9a6b2366a6cd04db31b6685d8dac2763b0b9d11b33663669a6cd8c3666cc6b34d69820
  decide +kernel

theorem part_rlrrllrlrrrr : start.r.l.r.r.l.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x72d363b1d174e273a2e710d96c9cb4732e64e9d85ce88366c738b71365b21cb4d8d96c9ce2dc40d9b1b8b64d9686cd8e716e26cb641b363966c366c6cb93580
  decide +kernel

theorem part_rlrrllrlrrr : start.r.l.r.r.l.l.r.l.r.r.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.r.r.r (by decide +kernel) part_rlrrllrlrrrl part_rlrrllrlrrrr

theorem part_rlrrllrlrr : start.r.l.r.r.l.l.r.l.r.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.r.r (by decide +kernel) part_rlrrllrlrrl part_rlrrllrlrrr

theorem part_rlrrllrlr : start.r.l.r.r.l.l.r.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.l.r (by decide +kernel) part_rlrrllrlrl part_rlrrllrlrr

theorem part_rlrrllrl : start.r.l.r.r.l.l.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.l (by decide +kernel) part_rlrrllrll part_rlrrllrlr

theorem part_rlrrllrr : start.r.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1b35a366b4366d8369ad1b4d6c1b36c0d9b1b361b36366c1b3668d66cd81b36366c366c6cd8366b46cd9a0366cd86cd9b06d8e1b4d9b0da6cd836c6c1b36359b0d9b1ad35a0d69b361ad35a6b40d9b1b361b36366c1ad366c35a6cd8036d8db0ba6d846dac6d61763a20d69ad86b64d9b06cdb06cd68d69b360d9b606cd8d9b0d9b1b360d9ad1b35a0d9a6cd86cd8d9b06cd635a6b406b64d9b0e5b26cd836c6c35b1b361ad8d9b06d8db0366c6cd86cd8d9b06b4d9b0d69b3606cd8d9b0d9b1b360d69b361ad366c01b9c5ce23738b9c40
  decide +kernel

theorem part_rlrrllr : start.r.l.r.r.l.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r (by decide +kernel) part_rlrrllrl part_rlrrllrr

theorem part_rlrrll : start.r.l.r.r.l.l.ok :=
  Work.join start.r.l.r.r.l.l (by decide +kernel) part_rlrrlll part_rlrrllr

theorem part_rlrrlrllll : start.r.l.r.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6cd8da6d0d9b1b4da0da6c6cb64d96c86d368d5b26cb640d9b1b4d86cd8dd1b81b3635b26b4366c6b64e9c80d5b26cb647336709b4d6c8d691ccb71c4e71763b08d99b1b38ce61356a6cb991ad486cb64d5b239c6ce1ce36704d6c9ad91b398d9ce08e7174e26cb9c46ccd63666cc359b1b34d9826cb9c4d97388d9c6ccd86ce359b040d9b1b361b36366c1ad35c8da6b64366b646cda06cd8dc6e0d9b1e70369b1ad93a6c86d93635b2736406ce63366c6366b519b3630e751cea1b35b09e6d0f21b2e64ec9ce236731b339c135a9d93646b480
  decide +kernel

theorem part_rlrrlrlllr : start.r.l.r.r.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360d9b1b361b36366c0d9b1b361b36366c1b36366c366c6cd80d9b19cd8c6d368e9366c686cd8cd9b18da6d1d3a26cd8d90366c7361b1b36366c366c706cd8d9b0e6366c6cd878f01b8cd8d9b19ce0d9b19b1b3634ec700
  decide +kernel

theorem part_rlrrlrlll : start.r.l.r.r.l.r.l.l.l.ok :=
  Work.join start.r.l.r.r.l.r.l.l.l (by decide +kernel) part_rlrrlrllll part_rlrrlrlllr

theorem part_rlrrlrllr : start.r.l.r.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x6ce34e6c6c6cc39b1cd86e3706cd8d9b0d9b1b3603999b33986cce4d99b303573346ccd9b1cc1ab998366c6c736361b3636366c6c1b36366d0d9b1b360d6a6d1ad4d5b21b35a366d01b3364da99b30d99b26ad4cd981b38d366c6cd8366c726cd8d9b036669b33640
  decide +kernel

theorem part_rlrrlrll : start.r.l.r.r.l.r.l.l.ok :=
  Work.join start.r.l.r.r.l.r.l.l (by decide +kernel) part_rlrrlrlll part_rlrrlrllr

theorem part_rlrrlrlrl : start.r.l.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360d9b1b361b36366c0d9b1b361b36366c1b36366c366c6cd80d9b1b361b36366c1b36366c366c6cd81b36366c366c6cd8366c6cd86cd8d9b00d9b1b361b36366c1b36366c366c6cd81b36366c366c70d9b1b361b36366c06cd8d9b0d9b1cd8366c6cd86cd8d9b0366c6cd87386cd8d9b0d9b1c0366c6cd86cd8d9b06d8d8d9b0db1b1b3606cd8d9b0d9b1b360d9b1b361b36366c06cd8d9b0d9b1b360d9b1b361b36366c0d9b1b361b36366c1b36366c366c6cd806cd8d9b0d9b1b360da6c6cd86b6366c0d9b1b361b36366c1b36366c366c6cd80d9b1b361b36366c1b36369b4369b1ad37206cd8d9b0d9b1b360d9b1b361b36366c00
  decide +kernel

theorem part_rlrrlrlrr : start.r.l.r.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1b3639c36c6d86cd8366c6cd86cd8e6c1b36366c366c6cd80d9b1ce1b639b0d9b06cd8d9b0db1b60d9b1b361b36366c0399b1b38e706d8db0db1b0d9b1cd873636c06cce71a371b1ce1b636c371b00db1b61b8dc1b6366c369b3606d8d8d9b0da6c6cd83666cd86cd86ccd9b0d9b01b36366c36c7360d9b1b361b36366c0d9b1b361b36366c1b36366c366c6d3601b36366c366d86d8366c6cd86cd8d9b06ad9366c369ad80dc6c6cc6cd8d9b0e71c1b36366c39b1cd8369b46cda1b35a366c00
  decide +kernel

theorem part_rlrrlrlr : start.r.l.r.r.l.r.l.r.ok :=
  Work.join start.r.l.r.r.l.r.l.r (by decide +kernel) part_rlrrlrlrl part_rlrrlrlrr

theorem part_rlrrlrl : start.r.l.r.r.l.r.l.ok :=
  Work.join start.r.l.r.r.l.r.l (by decide +kernel) part_rlrrlrll part_rlrrlrlr
