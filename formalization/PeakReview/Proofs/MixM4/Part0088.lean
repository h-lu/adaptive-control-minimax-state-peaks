module

public import PeakReview.Proofs.MixM4.Part0087

/-! Mixed root 4, leaves 1728950 through 1748760 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrlllllrlrrrlrlrrl : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b36366c366c6cd838d9b1b361b36366c1636c6b61ce1b636c39c1b36366c1b361b366e0db1b61e36c0d9b1b360d9b0366d36c1ce8e706cd8d9b06c6cd8d9ce8366c6cd82e1ce8d8dc6366b3738399b06cd8d9b0db361ad9c036c738369b61ce1ce361b36366cdb0d9b01b360366c6cd61ad8d9b05c6cd8d9b0d9b60b1b3635a6c366c6cd82e366c6cd86cd8d9b0586cd68d9ad0d9ad1b35a0b6c366c6cd61ad8d9b05c35a731cd39c1ad35a355aa6ce606dc1acd8d6738366c6b35a0b9e803670
  decide +kernel

theorem part_lrrrlllllrlrrrlrlrrrl : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x736c370
  decide +kernel

theorem part_lrrrlllllrlrrrlrlrrrrl : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6cd68d9cb90d9b1b35a0b9e0d9b1b35a1b36366b05b0d9b1ce361ad3635a6c1cb1b36369b0d66b1ad360d835a6cd1ad39b06b3716c8d66d8b641738e9d06cd68d66b4366b46cd9682e7381ce366c6cd86c6cd366c360d9b1ad1b1b5a361b4d8d9b1b360d99b1b66c0399cc74d87363b18ed386e6036d1b6c1e8ed80e6c738738d9b1ce1b1b3635b0d81ab53668ec66a9b98da072e7a00
  decide +kernel

theorem part_lrrrlllllrlrrrlrlrrrrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1b36c6d836c6d874db035a6c6cd8366e0d9b1b36c6d81b36366c1e0ec6d86c73a31b36d1cd839c6c6ce361b66c36cd806cd8d9b0db81b636c39c3b1d86c366c6cd9b61b36036c6c0e71ce1b361b359b1b360d6c6cd86b66c35b8073639c1d36c39c39c6e0d9b1b366c6cd80d9b81ce8d8d98e71b1b38d86b66c6e0d9b3635b01b369b0d9b60ecd86d9a0366c6cd86e8dd03b1d86e1ce386cd9b1b66c1b38d8399b1ccd86b9c6c366b4d806cd8d9b0f1e00
  decide +kernel

theorem part_lrrrlllllrlrrrlrlrrrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.r.r.r.r (by decide +kernel) part_lrrrlllllrlrrrlrlrrrrl part_lrrrlllllrlrrrlrlrrrrr

theorem part_lrrrlllllrlrrrlrlrrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.r.r.r (by decide +kernel) part_lrrrlllllrlrrrlrlrrrl part_lrrrlllllrlrrrlrlrrrr

theorem part_lrrrlllllrlrrrlrlrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.r.r (by decide +kernel) part_lrrrlllllrlrrrlrlrrl part_lrrrlllllrlrrrlrlrrr

theorem part_lrrrlllllrlrrrlrlr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.r (by decide +kernel) part_lrrrlllllrlrrrlrlrl part_lrrrlllllrlrrrlrlrr

theorem part_lrrrlllllrlrrrlrl : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l (by decide +kernel) part_lrrrlllllrlrrrlrll part_lrrrlllllrlrrrlrlr

theorem part_lrrrlllllrlrrrlrrlll : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1b36366c356a6c6cd8366c6cd86b2b643669ac6cd8d9b06cd36366c6cd80cd9b1ac6cd8d9b05b36358d9b1b360a6b38d9b1b360b666cd8d9b043a5d29ad46ad4d5a1ccdb4399b0dce346d66c0cdacd86d874e851ce362b56a6c366c6cd87663b3066d8ec39c286b536366c3ace1766274ba474ba535a8366c6cd87662ecc4e5c8d6a6b501c6b4d8d9b0e9d1b15ad3623596cd874e8d8ad9a50d9b1b361ab5356a359b06cd8d9b0d5a9b1b36030
  decide +kernel

theorem part_lrrrlllllrlrrrlrrllrl : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1b670b6ce14eb17928e95d29ab50d6c6c6cd8d9b06b4d8db3606cb66c6cd83666cd8d9b01b361b3366c6cd0b666d9a135b363616b666c230ecc5d98a74ba51cad4d5a86cd8db360d9b1b0d5b36366c1ad9b1ac0ce5b5872d87663b3050e974a6d46ad4d86ad9b1b343359b3636684eb63617666c236ccd856d670a752ea506b536a3569b0d6cd8d616b66c6b09d9a2eb311d98aecc53a5d280d8d5a9ab51b361ad9a6c2d6d84eb176622f2574a74ae506ad4d6366c36e1b61d3a15d2e935a21b36366c3b315d29d2b946ad4d5a8366c6cd874ae94d5a8d5a9ac070
  decide +kernel

theorem part_lrrrlllllrlrrrlrrllrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6cd8d9b0e56a6ad46ad4d82d9b1b361ab5356a35a6c1366c6cd86ad4d8d9b05b36366c3566c6cd82366c6cd1b36366c16cd8d9a366c6cd829b34d8d9b1b360b669b1b36366c10
  decide +kernel

theorem part_lrrrlllllrlrrrlrrllr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.r.l.l.r (by decide +kernel) part_lrrrlllllrlrrrlrrllrl part_lrrrlllllrlrrrlrrllrr

theorem part_lrrrlllllrlrrrlrrll : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.r.l.l (by decide +kernel) part_lrrrlllllrlrrrlrrlll part_lrrrlllllrlrrrlrrllr

theorem part_lrrrlllllrlrrrlrrlrl : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1b36366c366b46cd8366c6cd86cad690d9b1b31ab4d8d9b06cd8d9a35a6c6cd80d9b1ac6cd8d9b06cd8d98d9b1b3606ccd9b1b343666cd8d9a03669ce39c366c1b5b0d86b4d8d9ce1ce360d9b06b539728d5a9ab50db1b61d8db06d1b636c3a760b0d69ad16ad4d5a86d8db0e9d0ce9b4738506b4d68b56a6c39c73856e3628d9b15ad32738dc2b71b143569b1b361d2e935a2d5a9ab506b4d8d9b0e746c56b4d880d69b0
  decide +kernel

theorem part_lrrrlllllrlrrrlrrlrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1b3636730d9ad1b368366c6cd86cd68d9ac0e9d1b1b31b4d8d9d8c1b3636635a9b1b360366c6c6cd8d9b06cd8d6366c6cd81b3366c6cc3666cd8d9a035a9ad46ad4d5a873a39c38e71ce161b362b5a6b44e747386738e70b072e539728e5729ab50dcc5b989b66c335ce11b62db14ecd866e70a0d729cb946ad4d5a86d8db0ec760da36c5b629d62dcc501ab5356a356a6b4397272e4672b94e5728356a6ad46ad4d61ce39c2cd726b918356a6c6cd8762bb14ea57928e95ca6ad41ab536366c3b15d8a74ae9472b5356a00d9b1b361b6366c0
  decide +kernel

theorem part_lrrrlllllrlrrrlrrlr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.r.l.r (by decide +kernel) part_lrrrlllllrlrrrlrrlrl part_lrrrlllllrlrrrlrrlrr

theorem part_lrrrlllllrlrrrlrrl : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.r.l (by decide +kernel) part_lrrrlllllrlrrrlrrll part_lrrrlllllrlrrrlrrlr

theorem part_lrrrlllllrlrrrlrrrll : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1b36366c35a6d1ad368366c6cd86b4da35a6d036c761d38738d86cd8d9b06ce6366c366c6cd80d9cc6cd86b4d8d9b06cd8d9b0d69b1b3606ccd8d9d3a1d3a360d66c6cd8d9b00db1b61b1c762ec4e5e21cd8e6c39c368d9b86cd878f06d81ce3638e71b870db1cd86c66b6366c39b0c1ad3635c9b0d69ac72e4d6835a6c6b4d86ccce719b01d2e939748e5c9ad0d9b386cd8758dcc1b61ae70d9ce0ecc760db0397272e472e4d686b635b0ed1b60da37386dc1d63cc1b40d69b1b361da336d139723ac5d6689ae41ad36366c3b16d89ae4758bb3135c80366c6cd86d8d6c0
  decide +kernel

theorem part_lrrrlllllrlrrrlrrrlrl : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd58d9ab0d9b1b360
  decide +kernel

theorem part_lrrrlllllrlrrrlrrrlrrl : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1d8b73139723b17989ccec4366cd61b36b073c1ad86cd9a6b43399b34d684db3619b66b0c0ec5b6272e4762db1397621b36c366c39c36c366cd87336c1d8ec1b60369b1b34d872e4d68ec67689ad06b4d8d69b0e5c9ad1e2f135a03a5d89cce91d2e935a1b35b1b0cd9ad3684dad8da19ad99b30c35ad3619b35a6c31d6c6c335b3366181d8bb139748e97626b4366cd85b366c26dc6c335acd861ad9b0cd9b3613b8d866b59b0c06b4d9b1b360d9b38d36371b03ad19b5a31cce61d9633b334636720d69b1b366c6cd81d68cdad18e6723ab19d99a26b900
  decide +kernel

theorem part_lrrrlllllrlrrrlrrrlrrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1b369b1b360d9b1b361b636c0d726d1ad360d9b1b36c6d81ad368d69b035b34d86b6c1d3a1d3a361b35a6b1b1b58d836b1b1b361b336cd8359b01b636c3a743a746c366c6cd66c6b600db1d874e873361b4d8d9ad8d6c06d8ce70d9b0da6c6cd81b336399b1ad87663b307663b0e60d99b1ad8d6c3b1d83b1d1b00
  decide +kernel

theorem part_lrrrlllllrlrrrlrrrlrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.r.r.l.r.r (by decide +kernel) part_lrrrlllllrlrrrlrrrlrrl part_lrrrlllllrlrrrlrrrlrrr

theorem part_lrrrlllllrlrrrlrrrlr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.r.r.l.r (by decide +kernel) part_lrrrlllllrlrrrlrrrlrl part_lrrrlllllrlrrrlrrrlrr

theorem part_lrrrlllllrlrrrlrrrl : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.r.r.l (by decide +kernel) part_lrrrlllllrlrrrlrrrll part_lrrrlllllrlrrrlrrrlr

theorem part_lrrrlllllrlrrrlrrrrl : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b36366c3599b360d9b1b361accd98366c6cd86cd8d9b06cd8d9b0d9b1b360366c6cd86cd8d9b06cd8d9b0d9b1b3606ce70e71b0d9b1b360d9b1b361b36366c0359b1b39c366c1b361b34d8d9b1b360d9b06b39c6e1b360d6c6cd86d8d6c0d669d3b0e70e71b06d36c3606ccdc6c6cd8369b61b0d66c6ce70d9b06da360d69ad1ad36873a39c38e71b8706b4d68d69ad0e71ce1c738e70e00d6c9ad0
  decide +kernel

theorem part_lrrrlllllrlrrrlrrrrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360d9b1b361b36366c0d9b636c1b636c369d06cd8d9b06cd8d9b4da0d9b1b360367387339c1b36366c1b3636730d9b1b360738e70e71b0d9b36366c1b36335b1ad80e71ce1ce361b36366b635b0036673a39c366c1b635b0db606ccd8d9ce8738e70369b61b072e4d7235a6b436c6d874ec1b61b62db13ac5b98835a6b91ad35a1b636c3c760da36c6d874e86d01ad35a35a6b439c73871ce3638366c66b4d68738e70e39c6c7035a6d1ad361d8b6c4e97623a5d274bb106b4d68d69b43a5b62762ec472e93a5d880366ac6cd56a1b6366c0
  decide +kernel

theorem part_lrrrlllllrlrrrlrrrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.r.r.r (by decide +kernel) part_lrrrlllllrlrrrlrrrrl part_lrrrlllllrlrrrlrrrrr

theorem part_lrrrlllllrlrrrlrrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.r.r (by decide +kernel) part_lrrrlllllrlrrrlrrrl part_lrrrlllllrlrrrlrrrr

theorem part_lrrrlllllrlrrrlrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.r (by decide +kernel) part_lrrrlllllrlrrrlrrl part_lrrrlllllrlrrrlrrr

theorem part_lrrrlllllrlrrrlr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r (by decide +kernel) part_lrrrlllllrlrrrlrl part_lrrrlllllrlrrrlrr

theorem part_lrrrlllllrlrrrl : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l (by decide +kernel) part_lrrrlllllrlrrrll part_lrrrlllllrlrrrlr

theorem part_lrrrlllllrlrrrrl : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlllllrlrrrrrlll : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x74e3b331c3a6cd1d98d9b03a71b50d99b271b64e13b319b6668c76366c3b31c1d38ecc63a71d306ccd9b0d99b1b360ec36ccd86b66c6cc1e383699b361c6b66c6c3700db1c9b3661b3634d9b1cc1b3634d9b1b21b64e36cd09cd6c3a74366c731b36360db1b1b361b3636c366c6c0db3361c6b669b30e1d366c3ad1c1ad9b1a3c39b33600e966c6d46ae3709b363636366c69b360d58dc710d9b1b1b61b36366366c1cd86cad94e706ad94db09b36366366c358db3346cb0d95c6b83656a73444d5a6b472ad9935a1acd61cd688
  decide +kernel

theorem part_lrrrlllllrlrrrrrllr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1ce8e743635a35a6b464e9d1d3a1c738e70d86cd8d9b0d9b1b37038d6c6ae61c0da6e70673b0d874b987334d6c8d89b9c373833a761b0f31b98674e8d839c6d8738db06b66c366cd81ba1ce33670d96ce0dc0365731ab46d389b92b9c3563566b10dc6b46ad89ad86ccd9b0d6cc36367513a6c6e1e2136d1b468
  decide +kernel

theorem part_lrrrlllllrlrrrrrll : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.l.l (by decide +kernel) part_lrrrlllllrlrrrrrlll part_lrrrlllllrlrrrrrllr

theorem part_lrrrlllllrlrrrrrlrlll : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1ccf159cac359ac74da362cd9c58366b1d35a6c0
  decide +kernel

theorem part_lrrrlllllrlrrrrrlrllrl : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6d8db0d8ec6d9a1b0d9cd8e6c1b634d9b0da6cd80d6a6cb646b660db1b61ce1b66c36cd83706cd8d9b36366c06b5b236c0d99b26d8db0e70da73706e06d8d69ad0d9b06ccd98db1b61ce1b36366c39c0db1ad61b36036c9b366c1b86d931ce26b4d98d66ac3646b366c35a6cd83a760d6cd86b366c1ce839c6cd8d8d9b1b06ccd8d9b1b1b035b26b63569a1ce39b01acd935a6cd8339d61b0d9a6c99d30d9b1a6d1b135a6cd86b4d9b0763b06c6b9366c366cc6cd8363ac75a1ac1b363636c6c36cd86b66c0d8d9b1b1b1b3366c1b500
  decide +kernel

theorem part_lrrrlllllrlrrrrrlrllrrl : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6d99b30cd6cd8d9863b19d68c36ccc71b66c6cc38758d9b0db334703666cc6cd86ccd98d9b06c6d99a36ccd983586ccd9366c6cd83b0da9b66c1b6036ccd986b66cc1b1ce361b666c335b3636618eb1c6d99a306ccd98d9b0d9b31b60db3346d9b3039b0d99b1b361b36366366c1ce1b666cc36ccd983980e6ce1ce61f18dc8736c6c3a6cd8366c6e1b63701b6668cdb336618e674c36a6d9b0731b8d9a607398e63c9b0e6cd874d9c1b370d9b036b346d9b306c6cd86d99b30cdb336618ec676300
  decide +kernel

theorem part_lrrrlllllrlrrrrrlrllrrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6d9a36cd836366c36ccd986d9b306c6e360d9b61b4d878f06d86ad366c366cc6d83ac75a0d9b036d86db06c6cd86d9b30d6cd836371b06cd8d9b0e70db0d9a6d86cd8d87636d06d80d69b1b4e639878f0cda3ad1da1b1b3606b4d8d9c9b0e719b1d8db0d8d9b00
  decide +kernel

theorem part_lrrrlllllrlrrrrrlrllrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.l.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.l.r.l.l.r.r (by decide +kernel) part_lrrrlllllrlrrrrrlrllrrl part_lrrrlllllrlrrrrrlrllrrr

theorem part_lrrrlllllrlrrrrrlrllr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.l.r.l.l.r (by decide +kernel) part_lrrrlllllrlrrrrrlrllrl part_lrrrlllllrlrrrrrlrllrr

theorem part_lrrrlllllrlrrrrrlrll : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.l.r.l.l (by decide +kernel) part_lrrrlllllrlrrrrrlrlll part_lrrrlllllrlrrrrrlrllr

theorem part_lrrrlllllrlrrrrrlrlr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1b4cdacd863674c36c99b0d66c99cc4db346d9ac1b1b361b6668cdb336618e99d8c1b4d9b0d9a6d83a760d9b0d66c9b36366c19d3ad0d80d9b1cc6d3a1cce26cd3637273474e0ec761a6d874eb436366c036c9ad9b07386e366986d938e6cd06cd364cda989b718e730db1a6d8d8399a6cd8d0da99b6610da736c1b86d31b26b4d68d1ad99365b26b46c84d59ac6ce32cdd87161ab4db1c69686d88
  decide +kernel

theorem part_lrrrlllllrlrrrrrlrl : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.l.r.l (by decide +kernel) part_lrrrlllllrlrrrrrlrll part_lrrrlllllrlrrrrrlrlr

theorem part_lrrrlllllrlrrrrrlrrll : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6cdb0e70
  decide +kernel

theorem part_lrrrlllllrlrrrrrlrrlrl : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6b4e68d69cd8359ad1ab369a0db0d66b46b4d9b06cd8d66ad05e3740d9b636366c6c1b636366c35a6cd86cd36c06b4d8d9a7606cdb43781b3639c6cd8d8d9b1b0366c6b4d836e1b035a7386e1ab989ad61ad39b0da730d66ccd51ab369c0db606ce34d9b1b0d6c9acd9b03666c9b64369d139ad86e1e2366c6c6d8d86b4d9b0d9b1b606cd8db0d9b1b0d9b361b366c06d39a3a70e6b1d9c606db0e6e60f47600
  decide +kernel

theorem part_lrrrlllllrlrrrrrlrrlrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1b4db0e9d0e71b0d9ce36371b06cd8d9b0d9b61b36039b1cf036c6d87636c1ce39c1b36367336366c06e39c0e7619b31b3636366c6c36cd86d9b03666cd86ccdb075a36cd406d8dab0d9cc1d8dcc3639d1c366cdb0d9b06ce363671b0db361b366c0366d1b6039c6c6cc6cd8d9b0d9b873360da6d86d37301b363c70738e70d9b0d9ccd8d9b06cd8d9b0d9ce1b3700d9b1ce06cd9b0d9b360d8ecc6d6686c35b386b6706c74ecc360d9b1b1b36361b3366c36669b36073a1b334d9c6d835b26cd9b03740d9b386cdc1d98db381b61ae70d9b3834ec7661b06cd8d8db1b0d99b361b36366c0dc3671b61b38d86cd9b360d99b3606e00
  decide +kernel

theorem part_lrrrlllllrlrrrrrlrrlr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.l.r.r.l.r (by decide +kernel) part_lrrrlllllrlrrrrrlrrlrl part_lrrrlllllrlrrrrrlrrlrr

theorem part_lrrrlllllrlrrrrrlrrl : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.l.r.r.l (by decide +kernel) part_lrrrlllllrlrrrrrlrrll part_lrrrlllllrlrrrrrlrrlr

theorem part_lrrrlllllrlrrrrrlrrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1cdb0dd0d8dc4d9b1c8db1b61d3b0738dc1b3671b1b6360d9a6cd87334e71b01b363c780d99b26ccd9b06c74dacd0d86cd9336a61b3634d66c8d89ccd9b0e71b60eb46d9ac0d9b0d9b361ccd9b06c6d998db3360d8366c6c6d8d86cd9b0d69b606c6ce34d9b1b0d5b26cd366c0e700da6d86d37306c6ce386b4e5a389ae4d9b3833a76661b0d72674c3671a6ccd91b8435c9ce1ae1ad26d1b634d9b0d69b360d9b1a6b90d64dc6c684db46c68
  decide +kernel

theorem part_lrrrlllllrlrrrrrlrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.l.r.r (by decide +kernel) part_lrrrlllllrlrrrrrlrrl part_lrrrlllllrlrrrrrlrrr

theorem part_lrrrlllllrlrrrrrlr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.l.r (by decide +kernel) part_lrrrlllllrlrrrrrlrl part_lrrrlllllrlrrrrrlrr

theorem part_lrrrlllllrlrrrrrl : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.l (by decide +kernel) part_lrrrlllllrlrrrrrll part_lrrrlllllrlrrrrrlr

theorem part_lrrrlllllrlrrrrrrllll : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1adb1b30d6cd82bacc759868ec976625e4ae94366c6cd86cd86cd9b0d9b071b334d9b1b0d99a6cd9b0386ccd9366c6cd82b5b26b66c1835b361ad9b057663b30c793c8ad91b366c366c366c6d836669b366c1b334d9b036366c6cd86ce36c16b66c6cc35b3609c0eb315d98a6ba51d2b535686ccd366c6c36669b366c0d8eccd1d9b1b306c35b26b66c15d3a8c1d98af2535a8d5a9b0d99a6cd9b06ccd366c19d99a3b3350d86b6c6b0d6cd82ba9d6180da3715b29ac6b64ae926cad94d56a35b361adb05d93b3096d2e485ad2d8d8e95a4d65b1ad8764ecc2ba71356a08
  decide +kernel

theorem part_lrrrlllllrlrrrrrrlllr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x6b36366c3c9d15b26b4b56a0d6c6cd874e8ad93656c82d9b1b361ab5356a359b06cd8d9b0d5a9b1b3604d9b1b361acb4d86cd8d9b0d569ac16cd36366c6c3669b1b36366c08
  decide +kernel

theorem part_lrrrlllllrlrrrrrrlll : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.r.l.l.l (by decide +kernel) part_lrrrlllllrlrrrrrrllll part_lrrrlllllrlrrrrrrlllr

theorem part_lrrrlllllrlrrrrrrllr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1ab5356a36372569356a6b1b361d98ecc2ba744d95b282d9ad31b1ab49b363674c3a574a6ad46b4b60636c6c6ac96cd8cd92365b26ccd9b05764ed8d0c74ad1b36364cd9a6c989764bb4c4b5d4a3563669b266b64c4c4
  decide +kernel

theorem part_lrrrlllllrlrrrrrrll : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.r.l.l (by decide +kernel) part_lrrrlllllrlrrrrrrlll part_lrrrlllllrlrrrrrrllr

theorem part_lrrrlllllrlrrrrrrlrl : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6ab5a4d96c365b25b2d92355b29aad1b362b65b243569b1b361d3a2b9935a5ab506b4d8d9b0e715b26cad69038d69b61b2b64d5a1ab4d8d95b26ab415b36366c35a5a9ac366c6cd86cad4d608e7173899b2b9c61b4db0dcc6e60cd9b46cda161ce39c2b65b24db1b61b636c19b636c36c6d82c1b636c2ba761b0e95d8a792bc94399b3873366c19ad6c70d9b36831ad366ce0adc9ad9c1836c6d8574ec3474ec2b7186cd9c366e0d6cd86cd9b036366ce1b3705ad9b0d6cd827406c6cadc5356a366c54d96c96cb649b4db0da6d82cda6b4583715ad26ac6b92bc92732b653656a35b386b705b663b3099ae4ae940e0
  decide +kernel

theorem part_lrrrlllllrlrrrrrrlrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6b4b56a3568d5a4d95ad26b4b5a1ce2e712d96e243356a6ad46c6cae49ab53568d9b0dcc6e615d3a31b8ad9418d5a9b1ab495b636356923716e266ad1b368c9b4dcc2ba7986c395a39725ccd9311c4
  decide +kernel

theorem part_lrrrlllllrlrrrrrrlr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.r.l.r (by decide +kernel) part_lrrrlllllrlrrrrrrlrl part_lrrrlllllrlrrrrrrlrr

theorem part_lrrrlllllrlrrrrrrl : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.r.l (by decide +kernel) part_lrrrlllllrlrrrrrrll part_lrrrlllllrlrrrrrrlr

theorem part_lrrrlllllrlrrrrrrrlllll : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.r.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x6cd8
  decide +kernel

theorem part_lrrrlllllrlrrrrrrrllllrl : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.r.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6d9b1b30cd6cd8d9863b319d9630eccc6766689b3a43666cc6cd8d9b066cd8d9b0d9b1b360c6ccd9b1b360cd969b36366c186ccd366c6cd838d99b31b36366c18d6cd8d9b071ab66c6cd83036cd8d9866b66c6cc276633b2c476662eccd135d21b3366366c6cd83366c6cd86cd8d9b063666cd8d9b066cb4d9b1b360c36669b36366c19b3366366c6cd831ad9b1b360cd5b36366c180
  decide +kernel

theorem part_lrrrlllllrlrrrrrrrllllrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.r.r.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1b3366c6cd83366c6cd8d9b063666cd8d9b066ccd9b1b360c366cd8d9b066ccd9b1b360c6d9b1ad0cd6cd8d9860d9b1b361b36366c1b36366c36cd81b36368d9b1b360d9b1b31b36366c06ce61b36366c366c6cd83366c6cd86cd8d9b06366c6cd86cd8d9b071b36366c366c6cd8380e66cd8d6c19ce366c6b609b3366c6cd833666cd8d9b061b366c6b60ce66cd8d6c136cd8d6866b66c6b086cd8d9b0db360d9b1b361b0d9b1b1b36366c1b36366366c6cd80d9b0d9b1b361b36366c1b36366c36cd81b4d8d9b1b360d99b1b36366c06cd80
  decide +kernel

theorem part_lrrrlllllrlrrrrrrrllllr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.r.r.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.r.r.l.l.l.l.r (by decide +kernel) part_lrrrlllllrlrrrrrrrllllrl part_lrrrlllllrlrrrrrrrllllrr

theorem part_lrrrlllllrlrrrrrrrllll : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.r.r.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.r.r.l.l.l.l (by decide +kernel) part_lrrrlllllrlrrrrrrrlllll part_lrrrlllllrlrrrrrrrllllr

theorem part_lrrrlllllrlrrrrrrrlllrl : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6b98
  decide +kernel
