module

public import PeakReview.Proofs.MixZ14.Part0012

/-! Mixed root zero, proposed leaf ranks 13120971 through 13143359. Every instruction is checked by kernel reduction. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M0

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llllllrrrrrrrrllrll : start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1cb9370e6e473721ce0db0e572da466b7226b638dc70da5b36c38374a396d49cb66b11e506b5a0d66c73a38e7071ada4dc8d8f27918d96ce26b6472d939721b66c4db62397279035ad03b38ce7126d92da66cd8c6b41b954d56cdc3636718878e1d5355b38cd23e5990e46b4d668e372d1c0e574e3919cd53a5ae718c369b691c6b8d99cb10e6b06d92d99b31b6936c8d8e71b06d81e638dad8c6d90f27435b368c66d93a359b361b60e5a87a63a36b66c3686d6c6039cc7a4d68366c672c5b3638d9c6351ad8e366d870d68d9b1c6cd8d86e2d90738cd2da6c738738c6a39b1cd61ce1b6370d86a6b4d9b0d6c369b46cd839c6681d35a3a6ab5a40dc9ada1735a20
  decide +kernel

theorem part_llllllrrrrrrrrllrlr : start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1ab6722f51cb470db25ad3666c383a5b931cba61b4ba5b898f25b6c4da06cd86ab659396972d930eaa6ad2d9b19a436706ca36b6939e470d6b49d2db8c60e9c1b5b344732e791ba1cc3b2396e2672d93a1b64e8d72741ad8ce718cd6c66cd8c6b4396cd8c6b46d8b5b18d7206e39b036b1738c0
  decide +kernel

theorem part_llllllrrrrrrrrllrl : start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.l (by decide +kernel) part_llllllrrrrrrrrllrll part_llllllrrrrrrrrllrlr

theorem part_llllllrrrrrrrrllrrlll : start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x75395e336e1b90db839b691e35b4e06e3736803978c6a6da34ed4c70d71ba7470c1b93936d387346c359ce3835aba74662754ea680
  decide +kernel

theorem part_llllllrrrrrrrrllrrllrl : start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1e3c3c7839c4db35ce3073366c6ce706cd8d9b01b5c399b3635cc366b4075b8c6e43ae718e81b365d38d8399b1b361b8ce70d96e38359a9b361b339366c6cc0366b9686b6368db64ea80e6cd8d9b0d5ce31b3366c73807366c6cd86d6359b2e60039e46d9b0e1b373861b66c6d836d8d8767036b636c1b9c397380793398ece1e5a1d9c3b01b398d6c35b1ad839c738366d86cdb072e60e9c666ce39c30e71ce1b361b3359ac1ad8db0d6c6b606cd8d9b0d9b360d9b1b3606b98d6c359ad0e9c74e0d9b1ad86cd6c1ce39c0369c6b63686c6d36369b4361ab97261b36363566b61ab359ad036c6d1b6368366c6cd86cd8d9b06cd8d9b0369c74e872c6b636c35b1b4397200
  decide +kernel

theorem part_llllllrrrrrrrrllrrllrr : start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1f1c53656e35ae4f21cce439a3ae661ad8da35c9d1ab66356cd01ce5c0f49b86f21d731ad0e71cd6a36b039b00
  decide +kernel

theorem part_llllllrrrrrrrrllrrllr : start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.l.r (by decide +kernel) part_llllllrrrrrrrrllrrllrl part_llllllrrrrrrrrllrrllrr

theorem part_llllllrrrrrrrrllrrll : start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.l (by decide +kernel) part_llllllrrrrrrrrllrrlll part_llllllrrrrrrrrllrrllr

theorem part_llllllrrrrrrrrllrrlr : start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1e7273c235b8b9d868e69e30e67274ce986e8f1d403678e1b61cd8d9c6b635b06ce369b40ea3c6b5b1ae41b356b360d9b1ad86cd8d9b01b366e1b4e8e9036ba7439721c9d3792366b39635cd306d8da35b1ad80e6e939406b5e4c6e43a35b25b38e9d0cd9c6ce1c3a8734d972e70c700f38d8f1c46b798768c6f23b1d81bb439a3761cd701ccf31d0d9e4e83b47970763ad801b4d8e5c9ae46f0b7868e5e340dad1c754e8d5e326ad71900
  decide +kernel

theorem part_llllllrrrrrrrrllrrl : start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.l (by decide +kernel) part_llllllrrrrrrrrllrrll part_llllllrrrrrrrrllrrlr

theorem part_llllllrrrrrrrrllrrrll : start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1cf26793939731b80f8673878bc7072ce7919cc1b36ce18cf1b9c1b35ac39c7381b660e6e70c67368dad8da1cb0e83a96d3696c8c752d5acd68cd180
  decide +kernel

theorem part_llllllrrrrrrrrllrrrlrl : start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x7c3e0e70f1e878f03b1d1b1e636b6636c83c9b5b31d03a740ecc6b6c6d81b66c6cd836cd81d8dce0d9ad8d6c1ce39c078d9b36366c0dad9879c6e03c7335b1ad81b38d6cc36c6d86d8db00736d360db3635b079c0e71b6c6d0d83a6d9b1ad81b66c6cd835b8dc074dad8da0d6cd8d9b06cd8da6d006ccd98d6b0d6c6d86cdb0366cc6cd86cd8d9b0356b1c738c6cd68da39c6c0d9b36366c366c1ad8e8d9b1ad81ad6c6b61b835a71b3636c0366c6ce706cd8d9b06d368da6d06cd8d9b0d9b360d9b1b3606b4e8d394d6c6d1b3686c1ae718da8d9b1b361b36366c0d99b361b361b636c366c0d7331d1ad8db0e9d06ccd9b0d6c369b46cd800
  decide +kernel

theorem part_llllllrrrrrrrrllrrrlrr : start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x73e61c7b30f981cc9b968e66b635b0d69ad036b43b86d99ce31ad6074dab58c0ec6b6a369c74e81d1b67386b61ad635a6b980dd38e00
  decide +kernel

theorem part_llllllrrrrrrrrllrrrlr : start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.r.l.r (by decide +kernel) part_llllllrrrrrrrrllrrrlrl part_llllllrrrrrrrrllrrrlrr

theorem part_llllllrrrrrrrrllrrrl : start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.r.l (by decide +kernel) part_llllllrrrrrrrrllrrrll part_llllllrrrrrrrrllrrrlr

theorem part_llllllrrrrrrrrllrrrr : start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1e5cc6bc435cc6d1cd4d9733639c6239f066d9a3903ad98738d9c39f074738e1bad0f60da6d43e19f0dc803d1e1ec3d81e38f1e06d9b1ad8363a66d368d9b072d9c60f4c746d6b1ad836ad8e039ae7066cd8d5b34369b46d36836672c1b66b5836c399ad8d6c366b41cb6c6d873801ccd3ce19c8ec6e70731b66c3c8db3860d672d1ce3636cd871b9303671ce196ce3670cd46cd8d9b0d9ce0e71ce0e56366c6cd8738e706ce370c1cb32e5ce19a36c6d1b8dc1b91a9b36366c3639c6601af13c8d7a478b9a835e51b2e6a1cd680
  decide +kernel

theorem part_llllllrrrrrrrrllrrr : start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.r (by decide +kernel) part_llllllrrrrrrrrllrrrl part_llllllrrrrrrrrllrrrr

theorem part_llllllrrrrrrrrllrr : start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.r (by decide +kernel) part_llllllrrrrrrrrllrrl part_llllllrrrrrrrrllrrr

theorem part_llllllrrrrrrrrllr : start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.r (by decide +kernel) part_llllllrrrrrrrrllrl part_llllllrrrrrrrrllrr

theorem part_llllllrrrrrrrrll : start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.l (by decide +kernel) part_llllllrrrrrrrrlll part_llllllrrrrrrrrllr

theorem part_llllllrrrrrrrrlrlllll : start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x7366c3366c6cd870d7630d9b361b386d368d9b0e6cd81adb618399b3619b38d9b0e1adce11cd366d0d9c369b46d3686e7035b66c3035b1c6b1ad8cd8733639686d8cdb18db19b8c35a6b41b3636c36366c71a371c66e330d9b1b46ce361b3638e7186d33636c66c035e49ae91ab4d5a6b4366b4d0366c6cd86c73398c738d8cd986d368d9b0e71ce0da6d1b361b0d9b1b61c6cd8db0d81ce39c33663666c8da6d1b4da1cb91b36366c361b36366c38d9c738681b8b3359a8db169ad1ad35839c596ccd46cd8cd8d636c669cb01b35a6366ac366ad1cd580
  decide +kernel

theorem part_llllllrrrrrrrrlrllllrl : start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6d8db0e70d8d4da6c6cd86c738cc3566cd86acd69ad06cd8e6c1b6368da6c1b68f0d3946cd8d9b0d69b360d9b1b3835b1b61b3872c0e71996ce3670d351acd66b4366cd60e6b46d6839c7383c719a366c6cd86b635b0738e706d8db0e70d80d572d2738b4cdb16e26a1d539c5a5b363399350366cad5a1cd5a86ea3d40
  decide +kernel

theorem part_llllllrrrrrrrrlrllllrrl : start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.r.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x72d3a37385cb98c6ad90d69d1d2d93c83569ad1ce33364d666a1aad68e6666a6ad40
  decide +kernel

theorem part_llllllrrrrrrrrlrllllrrrl : start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.r.l.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6b366c36366c70d9b19ce2366c71ce361b363358366cd86c6cd68dc1b363366c61b3638d9b1b0d9b19b3630366c6cd87361b36361b38cd1b4db0d9b0e71b0d9b19b06cd8d6c6cc366c36c6d86cd836c6cd86c6cd8c35a6cd86b61b36366c1acd9b0dc366c700
  decide +kernel

theorem part_llllllrrrrrrrrlrllllrrrr : start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.r.l.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6cd8d9b30d9b1b3660d9c6cd8366b1b361b358d9b0738e7035a6d1ad35a1b6706d36c369b4397380da66ce1ad335a6c1b363666cc1ad8db0d6c6b606b4cd9b0d699b3635a0d9b1b33660d6c6d86d8db01b36366c35a6cd836c6cd8366c6cd86b4d9b06d36366c035b1ad86cd66366ac1ce366c1b3636c36c6d839721b4d8d69b60dcc369b1b4da1b41ad38e6c6b43666cd6835a71ad8d86b4da359ac6b40da6d1ad8d6c0d69a6cd35a1b3366b41acd35a6c3566cb535a06d8da36c6d0366c6b61b36366c1ccd9b06cd8d9cc366c6cd83671b3600
  decide +kernel

theorem part_llllllrrrrrrrrlrllllrrr : start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.r.l.l.l.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.r.l.l.l.l.r.r.r (by decide +kernel) part_llllllrrrrrrrrlrllllrrrl part_llllllrrrrrrrrlrllllrrrr

theorem part_llllllrrrrrrrrlrllllrr : start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.r.l.l.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.r.l.l.l.l.r.r (by decide +kernel) part_llllllrrrrrrrrlrllllrrl part_llllllrrrrrrrrlrllllrrr

theorem part_llllllrrrrrrrrlrllllr : start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.r.l.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.r.l.l.l.l.r (by decide +kernel) part_llllllrrrrrrrrlrllllrl part_llllllrrrrrrrrlrllllrr

theorem part_llllllrrrrrrrrlrllll : start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.r.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.r.l.l.l.l (by decide +kernel) part_llllllrrrrrrrrlrlllll part_llllllrrrrrrrrlrllllr

theorem part_llllllrrrrrrrrlrlllr : start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x738e70cd937319b2369b46d8da1b46ce3670d86ce366c38d9c6ce1c0e56cb46ce369b43639726399b3619cce70c0e6665ccccd46cd8cd6354d9b1c6c738b075993671a696cd8d8d8e666039b1d873568f03a9aae5c991adb287a2728e5c9d1b9c2e5cc63721ad33725b31ae41b335365a3671c69b331b33660d969ad1ce370cd98d99b206d368db1b606ad4d99a6cb4366cb4d6839aad47355a8371c7380
  decide +kernel

theorem part_llllllrrrrrrrrlrlll : start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.r.l.l.l (by decide +kernel) part_llllllrrrrrrrrlrllll part_llllllrrrrrrrrlrlllr

theorem part_llllllrrrrrrrrlrllrll : start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6e36366c6c760dcc366d1b3638db06e60dad86c6cd8d9b0db06bc61b36c366c366c6b61b66c0d6e3035a6b47339874d368db3871b4c1cce63968d69ad0d726b91cd36680e979274bc91ad358d669ad0d5a9ab535a0366c6c738d1b3638d86e338d9986cd8e366c6c366c71b38e0da66c6ccdc606cd8d9b0d8d9c738639c71c73330d9b1ad86cd8d9c1b3636c39c686cd8e38d9b1c6b01ad33663699ccd0e5a66b346b4d68da701ab3969ad0d59cb4da0d66b3586cd5a80
  decide +kernel

theorem part_llllllrrrrrrrrlrllrlrl : start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1b36366c366c3671b3839c5a366d1b361ce39c1b363360d9b1b361ad86cd8d6c366c1b4e6c36366c61b35a35b0d9b46cd8366b46c6cd8dc0366c6b61b361ce391ca9b4da366c3968d9c661b3363666cc366b436c6d86d36839b1cd86c738c366c6cd86cd86d368d9b06cd8d9b0d9b0e71ce00d56b49ad335a61aad69365a672d9350356a738e6334e666686ad4d6669b2d07355aa36ab540
  decide +kernel

theorem part_llllllrrrrrrrrlrllrlrr : start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6cd8d9b0d9ac369b46cd8366c6cd86cd61b4da366c0d9b46cd86d9b06cd68d9b0d9b1b36035c6cd86cd86cd8d9b0d9b06cd8d9b0d9b0d9b1b361b3606cd8db0dc6cd8366b1ad86cda366c0366c6cd86cd366c1b4d8d9b06cd8d9b0d9b1b360d9b1b3606b4d68d9b0e6cd835a6b46cd86ce39c06cd8d99b30d69b360d9b1b361ad35b0399b1b33661ad366c1b36366c35a6b6035a6cd86cd8738d9b06cd366c366c369b46cd803696d8c72d91cb98e5c872db18e5b235c9ae41b363366c636c5ce235b19b631b62d90d6c66cd8e1b62d9b186d336c63696d8c037316c9ae46d9b0cd9b1b3618d9c5d9c21cb64d68dc6cd85ce39c31ce2dcc41b3353568db19a6cb1cb4d60d969ab4738ccd9637199a80
  decide +kernel

theorem part_llllllrrrrrrrrlrllrlr : start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.r.l.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.r.l.l.r.l.r (by decide +kernel) part_llllllrrrrrrrrlrllrlrl part_llllllrrrrrrrrlrllrlrr

theorem part_llllllrrrrrrrrlrllrl : start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.r.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.r.l.l.r.l (by decide +kernel) part_llllllrrrrrrrrlrllrll part_llllllrrrrrrrrlrllrlr

theorem part_llllllrrrrrrrrlrllrr : start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1b36366c363671b3863671b361c738e70c35b1ad86cd686ce36706b636c366d0e71cc1b36366c3738366c6cd872c0d9b1b361c72e4c72e70cd6986b636c35b1b60e5ce0db1b46d361b0d9b1b361b46cd8d9b0d80dc5a6a6cb351b62e7135a365b31cb41ce2d34e7199a8d9b19ccc6cb46cd8cd8dc5a0366b4e86cd6986cd5a8e6ad40d56ca6d363634b66c6cd869ca876539c665ce39c33506d68dd506e38c396b31e46d8cd9b1b1c3721b2d98da3ce19b38e70e1b906b358d9a35a6b46cd83666a6b347334e58d66b01ad35a366b46cd81b2d3568e71b19b31b336435a6a7334cd93666835a9acb661b5355aa0db1b61b8d80
  decide +kernel

theorem part_llllllrrrrrrrrlrllr : start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.r.l.l.r (by decide +kernel) part_llllllrrrrrrrrlrllrl part_llllllrrrrrrrrlrllrr

theorem part_llllllrrrrrrrrlrll : start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.r.l.l (by decide +kernel) part_llllllrrrrrrrrlrlll part_llllllrrrrrrrrlrllr

theorem part_llllllrrrrrrrrlrlrl : start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1ace2dd1e1da7078635ae88ece574b437350730da6d1cdb0dd830e9d874e86d99b31ad81ccdad3a069e63b43b1d83738d8dc6c369b39c0369b36359ac6ad980e46e8ced3837a740d35b1b46ce1b66c6b61cb718d6e301c86dc8cdb636871b931ccda6c38e5ce1872d678d86cd8396d368396b663686e435b1b61b36366c1b9c1ad8db0d9b1b60e5ce01e4cd3ce19c8ed8d8798798e1cb5b1b60dc8e5b636c1c03c6d5873b01d2f38935d48d5cad3a1cae6c6d866d8db0c6b67106b5a6395b8dc3371c635ca06d3680
  decide +kernel

theorem part_llllllrrrrrrrrlrlrrll : start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x74bb893a5e712395b363369c63b21d9c2b69cd86ce1ad366c36706b66c41ab6717389b50dce15cd8e6c39c366c7361ce0d6cd8c06b4da0
  decide +kernel

theorem part_llllllrrrrrrrrlrlrrlrl : start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6d8e679c135d3b3836cd8db060dcc6ece1a0d9b1b61b36366c1ce36706d8e36c6d8361ad36c35b1ad8373836c6d86d8da1b0738e70d9b0d99b1b3366c0d6c6b61b36366c0e67386cd86ccd8d66cd81b636c36c6d80d9b1ad86cd8d9b07369b41b36366c366c6cd836c6d1b4da01b3366c6cd83738396ce18da6c6d8db071b38d9c30d9b1b3366c3666cd81b4da35b1b606cd8d66cd86cd9a0d9c7381b3635b0d9b1b360e5b4d8366c6cd86cd8d9b0738e70036ac6b71c5a6e506d8d738b4e80
  decide +kernel

theorem part_llllllrrrrrrrrlrlrrlrr : start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1d4ea36a764359ad1b36366c3666cd80db5a6b40e4ec787663b41b363666c6d86ccd8d9b01b399ad356c075c9d08eb1d98753b306cd99b3361b339c681ce71ad35a069d93b43b31e60d9ce36366c39c6c738d980d9b4d5ac6ad40dd310
  decide +kernel

theorem part_llllllrrrrrrrrlrlrrlr : start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.r.l.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.r.l.r.r.l.r (by decide +kernel) part_llllllrrrrrrrrlrlrrlrl part_llllllrrrrrrrrlrlrrlrr

theorem part_llllllrrrrrrrrlrlrrl : start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.r.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.r.l.r.r.l (by decide +kernel) part_llllllrrrrrrrrlrlrrll part_llllllrrrrrrrrlrlrrlr

theorem part_llllllrrrrrrrrlrlrrr : start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1ba37435ad3a0f0ce9b51d3a86d38d66cc6ad981dad3a068e71e91c674e8e9d0dad98d6a0de983439ad721c6cad968d9c6d8d871b2738d9b0ce5c98356a6e70cd35ce19b206f0dc0d749b46d8d5ab4e836c6ad5839c0
  decide +kernel

theorem part_llllllrrrrrrrrlrlrr : start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.r.l.r.r (by decide +kernel) part_llllllrrrrrrrrlrlrrl part_llllllrrrrrrrrlrlrrr

theorem part_llllllrrrrrrrrlrlr : start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.r.l.r (by decide +kernel) part_llllllrrrrrrrrlrlrl part_llllllrrrrrrrrlrlrr

theorem part_llllllrrrrrrrrlrl : start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.r.l (by decide +kernel) part_llllllrrrrrrrrlrll part_llllllrrrrrrrrlrlr

theorem part_llllllrrrrrrrrlrrllllll : start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.r.r.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x6cd8d99b0d9b0d69ad86cd68366c6b361b361b4db0d9b0366b1ad86cd8d9b06cd68db0d9b1b360365b31ad1ad366c366c1b2d9a368d69b361b3606cd8da366c6d8366c6d1b3636c035a66cc6b4cd6a706cd8d66b06b635b0d6c6b606acd6366ab4366e0da6d1b381ad35a366b4366c6cd835a6b61b361b36366c06cce6366c6c738d8359b360d9b1b3661ad366c0d99ac6cd3639c6c1b35a1b366366cc36736035a6cd86cd86d368d9b06b4d9b0d9b0da6d1b3600e5b26b46b935a1ae4d68d69d06b63366c635a36c5b3631cb436c66cd8c72d91d2db18e5c80
  decide +kernel

theorem part_llllllrrrrrrrrlrrlllllr : start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.r.r.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x76c9c3d4c35b358db06d9ad1c0f31e9835ce36363a761b361cce60d6cd81ad69a74cd98e66c1ada06b5a63a8d9a6ccd86cd6835acc746cd8d99b30d9b01dc9c3d4c35ab66c35b06b59b361ad80399b1ce1b693c8d726b439c74e80
  decide +kernel

theorem part_llllllrrrrrrrrlrrlllll : start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.r.r.l.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.r.r.l.l.l.l.l (by decide +kernel) part_llllllrrrrrrrrlrrllllll part_llllllrrrrrrrrlrrlllllr

theorem part_llllllrrrrrrrrlrrllllrl : start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.r.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1ad366c366c35a6b46cd60d69b361b35a1ad35a366b40d6c6d1b686cd8db0d9b1ad80d6b1b46b35a366c1cb6635b0d69b361b3606d38dc366c71b3636c036731ccda61b34d99b06b4d68d69ad81ccd98d699ad30d9b1b33660d6c6b61ad8d6c06cda366b0db360d69ad1b35a1b36366c06cd8d99cc359b3435b1b361acd9a0e66c6b638d986b4d9b06cd8d9b0d69b360366b1ad86d6c1acd9a366c369b46cd803696b631cb6c61b3939721cb6935b48e9b1ad06cd638d9ad1b60d9b19b35a3836c66b6386b6335b1c0d6c66cd8e1ad8cd9b1c1cb698da5b6300
  decide +kernel

theorem part_llllllrrrrrrrrlrrllllrr : start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.r.r.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1e9c3b93a0dad8e1b5b1b40ec760d9b3339c6c6b4359b33606cdc66738da399cc1b3359b01b64f2359b346cd836cc7646b4d9b0d9ac07a70f4e0dad63686d6b86b600e9c6d8da1d8e1b5b18db630e5b626b690e71d3c80
  decide +kernel

theorem part_llllllrrrrrrrrlrrllllr : start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.r.r.l.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.r.r.l.l.l.l.r (by decide +kernel) part_llllllrrrrrrrrlrrllllrl part_llllllrrrrrrrrlrrllllrr

theorem part_llllllrrrrrrrrlrrllll : start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.r.r.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.r.r.l.l.l.l (by decide +kernel) part_llllllrrrrrrrrlrrlllll part_llllllrrrrrrrrlrrllllr

theorem part_llllllrrrrrrrrlrrlllrl : start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1ce2eb9c4e876a61ce0d74cc3a9c6b5399b0da6734e8371b81cba661ad339c6e1ce0d6cc366cc6cd6986cd9b03666d3986c6d8db0e606e719ce361ae50dab96383a66cce635a6c6ce0d9b36074cd9b1ad36686cd806ad35ac35b8c6b6478e0d4dc71b34738e706e3399a371b1cd81b3635a6b41b35a6366b4c39b1b6073718db4c39c3c71836e370e70d9c73835a69ad4e701b5c9d1b0738cec761b835b30d9a6b4738da1cb935a36c6c6ad41b36355a73340e65d38e61b51ab5399ac3569b2d5a0dc6e006d2e5b89a8f271b64da0d696cd8ce718c6d718ce99b3631ad00
  decide +kernel

theorem part_llllllrrrrrrrrlrrlllrrll : start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.r.r.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6b66b1c35b3630da66cd8c6d2d9b183d31e986d6c636d8c0d7389c6cd8d69b34366c1b53366e186cd9b0da366c6b361b60d9ac71b39b0d81b65ace61b436ad9a3683a66b366c36874cd9b34700
  decide +kernel

theorem part_llllllrrrrrrrrlrrlllrrlrl : start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.r.r.l.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6cb939c6763a39c0e69b46e3706e370dc6e06b358d6a369d1b360dc66cc6cb646d8db0d673300d96c9ccba71cc1b4da371b8366c6e360d5a9d33661ab5369a6ccd40366c6b47339c1e370d730f1a78d81b8e366369b46cd8738d81ccd698e99ad30d99b31ad335a606e370d6c39c738371b8733986e36371b0399a6b1b4da366c39d1ae0359ad31acd69c1ab3663566b4d80378dc39c39e1ce0e71b86c74e8da6d0e701b71b873878d8e70738e70d8e9c6d36873a01b2e71c35ad30d699b8d86b98d8d9b1ad06ccd8d6c6c6cc0e719ce8d86b66986b63639c6c399cc6b46cd8d683666cc6cd8d8d6c6c00
  decide +kernel

theorem part_llllllrrrrrrrrlrrlllrrlrr : start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.r.r.l.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1d93a39c6b473398734e68e69cd06ccd98d9b1b1ce3603b271ce35a399cc39a6d1cd39a0d9b1ad399a03699ce3639c1b2d9c1b398d9b30d9a6cd81ad339c6c738365b34366cc7335a61b36359b00db339c635ce306e719ce361ae7181ccd9b1b33661acd9a0e99ccd8da71b30d69b3600
  decide +kernel

theorem part_llllllrrrrrrrrlrrlllrrlr : start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.r.r.l.l.l.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.r.r.l.l.l.r.r.l.r (by decide +kernel) part_llllllrrrrrrrrlrrlllrrlrl part_llllllrrrrrrrrlrrlllrrlrr

theorem part_llllllrrrrrrrrlrrlllrrl : start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.r.r.l.l.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.r.r.l.l.l.r.r.l (by decide +kernel) part_llllllrrrrrrrrlrrlllrrll part_llllllrrrrrrrrlrrlllrrlr

theorem part_llllllrrrrrrrrlrrlllrrr : start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.r.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1ce2eb9c4db21d7389d41ce0d9793a360
  decide +kernel

theorem part_llllllrrrrrrrrlrrlllrr : start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.r.r.l.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.r.r.l.l.l.r.r (by decide +kernel) part_llllllrrrrrrrrlrrlllrrl part_llllllrrrrrrrrlrrlllrrr

theorem part_llllllrrrrrrrrlrrlllr : start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.r.r.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.r.r.l.l.l.r (by decide +kernel) part_llllllrrrrrrrrlrrlllrl part_llllllrrrrrrrrlrrlllrr

theorem part_llllllrrrrrrrrlrrlll : start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.r.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.r.r.l.l.l (by decide +kernel) part_llllllrrrrrrrrlrrllll part_llllllrrrrrrrrlrrlllr

theorem part_llllllrrrrrrrrlrrllrlll : start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.r.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6d368d9b0e673839c668d9b1b361b1b38e70c366c6cd86cda1b36366c1cd8db0e70d9c686cd8d9b0d9c6ce0d9b1b361cce40da71ce1b16cd8d9b0d8e5986cd8d9b0e6c7360d9b1b360dc787272c366d1b368738e706cd8d9b0d80d6972d31cb9339726b41aae716939b19b266b6339c4d40
  decide +kernel

theorem part_llllllrrrrrrrrlrrllrllr : start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.r.r.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1ccb99b1ce0da359ac6acd661b360d73466e3c3435a6cd86b61ad35a366c1b366c368da6d1b60396b363671b30d6c1ad9a6cd86d81ad63a366b46cd835ac71acd9a36c03666cd1ce39c1b2e668dc66d8d81cd39b06b35639ab0db1e07a3c2e51b4cd98d699ad30d9b360d69ad1ad36c0d9ac735586ce1b4da36701ce2e71ce873836cc3669ad1ce361ccd35a36c6c6b506cd366c0d5b2e61c6cd68e6ad50e703666c6b633661b3586cd8d9b0d66cd06cd8d969ccc366c366c6cd86cd8035c96b4e86d3a3a61ab52db16d8c6a3a5b6319cb6c4d680
  decide +kernel

theorem part_llllllrrrrrrrrlrrllrll : start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.r.r.l.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.r.r.l.l.r.l.l (by decide +kernel) part_llllllrrrrrrrrlrrllrlll part_llllllrrrrrrrrlrrllrllr

theorem part_llllllrrrrrrrrlrrllrlrl : start.l.l.l.l.l.l.r.r.r.r.r.r.r.r.l.r.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1b4d68d69ad0d9c6cd835a6b46b4d686ce366c0da6cd86e1b36366c36c0d69ad86cd686cd8d9b06cd8d9b0d66cd0d9b1b3606cd8d6c3b8366c6cd8736366c035a6d1ad35b072d9b06d368d6c6d8397381b38d9b0e8d9b1b361b06cd8d9b0d9b1b398366c6cda0d9b1b361b36366cc1b36369b0366c6cd86d9b06cd8d9b439c6cd80366c66cd8e1ad8cd9c46d8cd98db16cc1ad8cd9b18db16cd8c39731cb981ad366c36c366c6e0d9b19ce30d9b1b61ce3706cd8e360d9b346d1b368db06cd8e366c61b3638d9b1c366c66cd8e00
  decide +kernel
