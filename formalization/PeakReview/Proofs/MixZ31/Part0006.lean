module

public import PeakReview.Proofs.MixZ31.Part0005

/-! Mixed root zero, proposed leaf ranks 28546685 through 28568743. Every instruction is checked by kernel reduction. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M0

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrrlrrrrlrrrl : start.l.r.r.r.r.l.r.r.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1ad368d8d5a9ad1b43671c6b4d68d83359b1ad35a1acd69b41cd8dc18da6c6c6d36368733635a71b41a6d33635a6d1b43671ad38d830d96c9ae46d86b64da36c1ab64d68d8d96c9ae46d0731b2d356c8d716a72d90d5a6b46cb4d5b20d9b46cd8361b4d8d6b0da6c6cd60da6c6b61b4d8d9ac0d9c35b26d1ad1ad9368d9ac1ad368da35b26d1b607303666b4e386ccd99866cd670d9b0d9b0c6ce3666c3666ce0cd99cce1b3366186b4d68d8d96c9ad1b0d69b471ad35a360d35a6b46cb4d6a1ad368d69ad06d8dc18d69b1b46b4d8db06d33635a6c6c1a6b4d8d8d6a6b46d0da671ad368d83035a72d1ad365a1ad365a3969b2d034
  decide +kernel

theorem part_lrrrrlrrrrlrrrr : start.l.r.r.r.r.l.r.r.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1ad368da35a6c6b60d69b46c6b4da36834d5a6b472d35a1ad35a3569ad06cda366c18d66a9acd61acd58d66b06ad4d5a8d66a6b3581c9ad4d68da35a9ad46b60d69b1b1b4da36834369b1b361b4d8d9b06d3636c369b1b60731ad4da35a6d0e5a6b46b536835b1b361b4db03986acd58d66b0d66b1acd58366c6b3586cd8d9ac0d98d6a6b51b361ad4d6a366c1b4da35b0da6d1b3581b3035a6c6c6b4da361ccce9c616b4d8d69ad0d66b4da0e71b0c6b535a35a9ad0da6c6d360b666c6b4d8d86ce3699b061ad4da38da6c70e9c674e30cd5a6b46cb4d721ad35a35a6d06cd8e70635a6b46b4da1b4d8da6c19ad36368da6c6b60d69d1b1b4e360c0d69cb46b3635a6c6cd81ad35a35a6b40c
  decide +kernel

theorem part_lrrrrlrrrrlrrr : start.l.r.r.r.r.l.r.r.r.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.l.r.r.r (by decide +kernel) part_lrrrrlrrrrlrrrl part_lrrrrlrrrrlrrrr

theorem part_lrrrrlrrrrlrr : start.l.r.r.r.r.l.r.r.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.l.r.r (by decide +kernel) part_lrrrrlrrrrlrrl part_lrrrrlrrrrlrrr

theorem part_lrrrrlrrrrlr : start.l.r.r.r.r.l.r.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.l.r (by decide +kernel) part_lrrrrlrrrrlrl part_lrrrrlrrrrlrr

theorem part_lrrrrlrrrrl : start.l.r.r.r.r.l.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.l (by decide +kernel) part_lrrrrlrrrrll part_lrrrrlrrrrlr

theorem part_lrrrrlrrrrrllllllll : start.l.r.r.r.r.l.r.r.r.r.r.l.l.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1b3638d9b470d9c731b4e36703999cdc31b2da636c8d731b4365b346b646b663680e669cd1b38d36686b4da3670d96c6d91b4da0d9c731b4e3980db1c764d86d8d8db26c1b39c366e0db386cd839c7386ce706d9c366e00
  decide +kernel

theorem part_lrrrrlrrrrrlllllllr : start.l.r.r.r.r.l.r.r.r.r.r.l.l.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x6ce70d6c35a6b439c73c1b36706b635b035ad26cd1b9361ab66c4db235b26d03c6cd87968db41d8ec3c781b639c399ce074d9b0eb1cd83b475b06da36d40dd873c39e01b33366d1cc3696cd8c359b36361cb66c60d65b4cd91b362d9b11acb599a365b362035ad27347631b4d8e61cb66c6369b0e98db26c73072e35a670da672e0d731ad0da671ad63636c1ad8cda6706cd9c365ac0d6c9b46e4d872d9b1368d6c9b4035b1b636365b21ad63a6d1b61b62d9073398d9ad1b361b363670399cc6cd68d9ad0d9b1c6ce00
  decide +kernel

theorem part_lrrrrlrrrrrlllllll : start.l.r.r.r.r.l.r.r.r.r.r.l.l.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.r.l.l.l.l.l.l.l (by decide +kernel) part_lrrrrlrrrrrllllllll part_lrrrrlrrrrrlllllllr

theorem part_lrrrrlrrrrrllllllr : start.l.r.r.r.r.l.r.r.r.r.r.l.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x6b635a369b4366e1cb61b4da0da761b386d936b4369d80e71ce1b39c1b39c366e0371ce1b39c1ad35a1cf0f1e0e71e3835a6cdc06ccd6c635c8d6cc6d0db19b3631ad986cb66c635c81cce70d9ce0d9ad35a1b39c0369b87386b4da369c1cce6399cc1ce8e6c7360d9b1b361b363673039c6d636a1ce39c06b4e730d69b8366ce1ada61ad3720da786ce1b4ec369e036c71b358dac1ce36c6d81ce36b1b5839c6d8db00396d8c7334e6721b638db1c1b638d9b470da71b386b64da369c0e6c6d86cd8d81b4cd69d0d9ad1b36366c1ce6b41b8e70e6c0d9c69b4d8e61cce4e67306b4d66b0da6cd8d9b039c78f06cda00
  decide +kernel

theorem part_lrrrrlrrrrrllllll : start.l.r.r.r.r.l.r.r.r.r.r.l.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.r.l.l.l.l.l.l (by decide +kernel) part_lrrrrlrrrrrlllllll part_lrrrrlrrrrrllllllr

theorem part_lrrrrlrrrrrlllllr : start.l.r.r.r.r.l.r.r.r.r.r.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1e4ee22f2d1d96b60765a3ad38d99b01b0
  decide +kernel

theorem part_lrrrrlrrrrrlllll : start.l.r.r.r.r.l.r.r.r.r.r.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.r.l.l.l.l.l (by decide +kernel) part_lrrrrlrrrrrllllll part_lrrrrlrrrrrlllllr

theorem part_lrrrrlrrrrrllllr : start.l.r.r.r.r.l.r.r.r.r.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1bc7a1da3b64135a71ccd35a1cdc370e6c6e06d38e6369b46ce0e6731cce60d9ce1b61b39c36c06cd3998e6c6d3686cd8738e6c36736039e869b1ce8d366873a36c6d8366c6d35a0e71b361b8e7006ae639730e99b4e1b38d9c0ecf0cd9b1b81ab63673686c6ce70db0074e36369c730e66c73360db1c73835a6b46d3a1ad35a369b41b4d8d9c369c6ce06d8dc371b80d9c6cd1acd61b39c36c367386cd81b4e398da6c730e66c73398367386ce706ce70d9b00e5a9b3586b473336718e669ccd8399cc1d35b0db1c6d8e0d5b31acd61b63636c6c00
  decide +kernel

theorem part_lrrrrlrrrrrllll : start.l.r.r.r.r.l.r.r.r.r.r.l.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.r.l.l.l.l (by decide +kernel) part_lrrrrlrrrrrlllll part_lrrrrlrrrrrllllr

theorem part_lrrrrlrrrrrlllrlll : start.l.r.r.r.r.l.r.r.r.r.r.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6af1e86e35b41e38f1b81ce3c743b1d80d5b6c6d86b4e6366c0f4ec3b1b980f4d668e9b341e6c73600f38679e0e1b34d9b1cc35a5acd0d66b3872d98369ad1b34b68736365b4079c33d8ed070d9b1b361b36366c1ad35a398d69ad1b341b34ec366c6d8366c6c6b358e6c06ccd98d9a6d343666c9ad358d9836c6b686b34d9b1b3003b36366c1d8d9b0ec7607366c6cb643a6cd8d96c80ecec3639c6c1cb64d9cd1ad86ce68d9cc07ce1e9d81b878f437035a6cd8d6c738399b60e6c6e68738db006cce9b0d9b1c76360d9b1d9361ce363b27300
  decide +kernel

theorem part_lrrrrlrrrrrlllrllr : start.l.r.r.r.r.l.r.r.r.r.r.l.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x6cb64f61eb60738d676073c39b81e8f668371bb039b1e3c0366c6c774366c0d96c9ecd83d9c0d99d86ccdb380f61ec1bb0d7680f661f306dcc35b981ec3d83d63b36006cd8d63ab51b360366b46c6cd6c361b4cd9b1b0d6cc35b4c6e435b16cd8d1cb5b186b5a635b206cd8d8dd31b3606cd68d8d9b361b0d9b1b86cd8e6c1b3638d9b1b06b4e366c760da66cd8d81b36366c366c6cd8366c69b36398359d86cd3b06cd8e366c6e00d9b1b1b56b4366c03b3636371c1b2e7187c7c1b1e3d8360d99b36381b66c6ce1b3636703666cd8378dc35b0dc6c3c6ec1adb0738dc06cd8d9b1b00
  decide +kernel

theorem part_lrrrrlrrrrrlllrll : start.l.r.r.r.r.l.r.r.r.r.r.l.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.r.l.l.l.r.l.l (by decide +kernel) part_lrrrrlrrrrrlllrlll part_lrrrrlrrrrrlllrllr

theorem part_lrrrrlrrrrrlllrlr : start.l.r.r.r.r.l.r.r.r.r.r.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrrlrrrrrlllrl : start.l.r.r.r.r.l.r.r.r.r.r.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.r.l.l.l.r.l (by decide +kernel) part_lrrrrlrrrrrlllrll part_lrrrrlrrrrrlllrlr

theorem part_lrrrrlrrrrrlllrr : start.l.r.r.r.r.l.r.r.r.r.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x76ce3670d9c6b606ccec6c1b93786e61b8d86e35b23673039c6c763606cb6c6399a73398399b30d9b1c6cda386d38d9c36c9b1b381b636366c6c0735b23b33986cb660e99d31ad86e671cce0d9b301cad9b46b61ad8d835738d970d9ce0e69ce1b380d9b19b363873398d9b06ccde1b0d6d26d1b4d86b64da8d6c9d00f335a1d9c6cb41b666cb439b36365c80f33473398766c71b30e6d36369b01ae63667360d9d31b33a6c00
  decide +kernel

theorem part_lrrrrlrrrrrlllr : start.l.r.r.r.r.l.r.r.r.r.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.r.l.l.l.r (by decide +kernel) part_lrrrrlrrrrrlllrl part_lrrrrlrrrrrlllrr

theorem part_lrrrrlrrrrrlll : start.l.r.r.r.r.l.r.r.r.r.r.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.r.l.l.l (by decide +kernel) part_lrrrrlrrrrrllll part_lrrrrlrrrrrlllr

theorem part_lrrrrlrrrrrllr : start.l.r.r.r.r.l.r.r.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6
  decide +kernel

theorem part_lrrrrlrrrrrll : start.l.r.r.r.r.l.r.r.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.r.l.l (by decide +kernel) part_lrrrrlrrrrrlll part_lrrrrlrrrrrllr

theorem part_lrrrrlrrrrrlrlllllll : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x6cd98d9ad1b61b2d90d9b31b636c365b20db1c6e70e1ad35a5ac8d69ab50d9b1c6d8e06d8e3731c359ab51ad356a1ad8cdb180
  decide +kernel

theorem part_lrrrrlrrrrrlrllllllrl : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1ad338d9ac6c78359b4ce0d66d3386b58366c71e1ad399a35b0db41cb8d9b1c781b4ce35ac6c70d66cce0365b3626e46b693686cb66c4d6c8e5ad89b40d9b31ad86b366366c1ad8cd9ad1b41e3c3c781ad8da35b1b360d99b363839c7381b34e66c366c359a6ccd86cd8366b1b1b34d9b0d9b036d686dad06db0db60366c6cd86cd8d9b06b63359ac6d81d8db0ec6d806cd8b66636c5b362366c66ccc6cb66c60d9b16cd89b362d9b11b362d9c635b16cd880
  decide +kernel

theorem part_lrrrrlrrrrrlrllllllrr : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1cd9b0e9ad35a0d726d1b36366c0ec761e3b03ad1d66b81cdad0738e7035a6cd86b4d69b341ace66358d9b1b36076a3ab5a0db46d5ad01d68eb39836c6d366c0f1d873b00d999b363631b362d9986cb366c668d696ccc1ad2d99b18d9b16b623596cce31b362d640e9b38e9c1d3671b63a06cd8d9b0d9b1b36366c0763b0db1e0766c3b39839b35873669b3603c71ce06b4e9d1d3b035a763b0ec760366c6b4d686cd8d9b1b36036ad686d5ad07356b439b5a03ccec61f19d8e06b4d69ad0d69b3636701da3b43b1d806b4d68d98d9b16cc36719ad368e60d69ad1cd1b362d9a1ad8cd35a6b46c0d69b46cc6ce2d986cd8ce71b21ad35a366366c5b30d99b19ad35a36600
  decide +kernel

theorem part_lrrrrlrrrrrlrllllllr : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.l.l.l.l.r (by decide +kernel) part_lrrrrlrrrrrlrllllllrl part_lrrrrlrrrrrlrllllllrr

theorem part_lrrrrlrrrrrlrllllll : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.l.l.l.l (by decide +kernel) part_lrrrrlrrrrrlrlllllll part_lrrrrlrrrrrlrllllllr

theorem part_lrrrrlrrrrrlrlllllrl : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1ccd9b0d699acd686d2db10e67386cb6c365b20d9b4e1b986cec7437381acd99a33569b32d64366ad19b3568c1ae636c35cc6e60dac66b35686d2d6980
  decide +kernel

theorem part_lrrrrlrrrrrlrlllllrrll : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b0d9b1b361b360d66b46c6cd8d9b0d836d686da86db0db503669b361b361b34d66b0d9b06cd63635a6cd1b3606d8db0db1b60369b46d8db06cd86d8d68db1ad8366c1ad35a36366c6d361b06cd69ad0d9ad35a0d9ad35a1b35a6b406cd8da6c366c359ac6b635a1b360d69ad1b1b36366c366c0e6b4d687356b41cd9ac39ab5a00d96c9b362d91acb59366c5b21b2d936717236c5b26cd8b640
  decide +kernel

theorem part_lrrrrlrrrrrlrlllllrrlr : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.l.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1b35a363669b361b360d9b1b363836d86da1b6c36d0366c71acd9a35b06cd8d6c61d8db0ec76035a6cd86c6cd8da6c366c1acd68d9ad1b06cd66b4366b4d68366cd87366b01acd68d8d9b1b361b360d9b1b358d836b61cd6b41b5b0dad80366c5b3626cb646cd8b66c4e5b21b362d9b1365b2366c5b3626cb9c40
  decide +kernel

theorem part_lrrrrlrrrrrlrlllllrrl : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.l.l.l.r.r.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.l.l.l.r.r.l (by decide +kernel) part_lrrrrlrrrrrlrlllllrrll part_lrrrrlrrrrrlrlllllrrlr

theorem part_lrrrrlrrrrrlrlllllrrrl : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6ccdb18d9b1b3683669b631b368d9b0359ac6b4d986cd86ccd98d99b30e6c736039b5a1b61b6b436c0d9b1b4d8da6d06cd8db1b46d8db01b333668d9b43659b3346cd8d9b01b636c36c6d80ec71d8ec1cd8e707638ec760e6c73606cd8d9b0d9b1b60d9b0d9b1b361b3639b0738e701b58d69ad0d9b0da9ad35a1b3a7406ce6369b474ec0d9b1b36c39d80d9b1b63b06d35a1b3636c6d8366c7360366b4d686cdd0735a6b439ab5a00d969b2d1ad35a1b38b66367168e6726cb41ad35a369ad0d96a732d1b3535680
  decide +kernel

theorem part_lrrrrlrrrrrlrlllllrrrr : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x733b18d9b0d99d8c6b4d68366c6cd86cd86cd8da6cc366c0e6ad687356b41cd5ad0e6ad680d9b1b361b3635a6b41acd98d9b0d99b346cd81b6a36d436d46da80ec71d9b0ec1b361d8e3b361d835a6b41b4d8db1b60d9b0d6c6d86cd8db06cd81b58d69ad0dac6b4d6836b46b4d686d4d69ad01b398d9ac36731ad8d9b03666d386cd86d38db1d8366c0d9ad35a1b35a6b41cd69ad0e6b4d680366c66cd1b362d91ce363369b46cc366c5b38c1b62d68d9b16c8d6c5ccd91b362d6c40
  decide +kernel

theorem part_lrrrrlrrrrrlrlllllrrr : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.l.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.l.l.l.r.r.r (by decide +kernel) part_lrrrrlrrrrrlrlllllrrrl part_lrrrrlrrrrrlrlllllrrrr

theorem part_lrrrrlrrrrrlrlllllrr : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.l.l.l.r.r (by decide +kernel) part_lrrrrlrrrrrlrlllllrrl part_lrrrrlrrrrrlrlllllrrr

theorem part_lrrrrlrrrrrlrlllllr : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.l.l.l.r (by decide +kernel) part_lrrrrlrrrrrlrlllllrl part_lrrrrlrrrrrlrlllllrr

theorem part_lrrrrlrrrrrlrlllll : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.l.l.l (by decide +kernel) part_lrrrrlrrrrrlrllllll part_lrrrrlrrrrrlrlllllr

theorem part_lrrrrlrrrrrlrllllrll : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1ace58e9b60d69d3683971b4ce1b35c1ad636c0da71b4e1ad936369c0d9b331b646d8d9b18da6cd8c1b58da8da6cc6cd981b35b1b60d996a6cd8cd9b18369b46b4d9a6369b36300da671b4d8e1ae366706ce6366b81b3638e366c6b61c399c6b63383671cd8e1acd99c06cb5b18dc8d6d31b436c5b3626b646cb66c635c81b536a366cd89cd90da6d1b36639b20d9b4d86ad366c5b321ad98d69b3339900
  decide +kernel

theorem part_lrrrrlrrrrrlrllllrlr : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1e38eb61c39c6ce0d731ae60ed878766c3c1b38e6c781ce3b470d9e380d6c66ccc6b6986cb9635b21b36336718d96cd88d6c66ccc6b6980e71b4e8738e706cd69ad0e6cd80ecd61c759b360e1b68e36cd87075a33ad618f19d6c3075a6cd83c3b36366c1e0da6cd8786d359ad0e0eb35871d99b360e1db0e3b361c06b6336359ad1b0d9b19b330d99b1b358db06b6336670366c719ad35a3661b363367186cd8cd8d69ad1cd0d9b19b8cd01cce70e6738366b58735b00
  decide +kernel

theorem part_lrrrrlrrrrrlrllllrl : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.l.l.r.l (by decide +kernel) part_lrrrrlrrrrrlrllllrll part_lrrrrlrrrrrlrllllrlr

theorem part_lrrrrlrrrrrlrllllrrl : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6d38db1b0d66ad1acd9686b6335a6b40e71b4e1ad6366b0d99ad80e71b4e1b39878e36c6d8366b63681b32d9366c66cc8d9b16c9b363366c4359a6d8d3661b1acb5366c66cd206ce636c399ce1b36703569b2d46cb5365b21ad9a335a6ccb500
  decide +kernel

theorem part_lrrrrlrrrrrlrllllrrrl : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b338d9b19c35b472da0d71b4ce1b635d035b19e1b358d8db072d8da6781b4ce366c71e0d71cce035b26d1ad9361b2d9b1368d6d27340d9ac6c6b35a366c1b3366c70738db1b41b3638d9b1ad835ad8c39c74e06b4d9a39c3669b361b360d6c66b35a360db1b61b68db0366b46d1acd9a366c1b3366c6c1e3c3c7806cd8b64e5ad88d6c5b331ad90d9b16c9b2d9c46cd8b664d96cd880
  decide +kernel

theorem part_lrrrrlrrrrrlrllllrrrr : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b36366c366c6cd8366c71b358d6c0f1e1e3c0e6d87366c1b4cd6c6c1ce39c0d9b1b361b358d9b06b35a363669b361b3606da8db50db46da06b4d9b0d69b36835b1b1b3635b03b1d8763b00d9b19b331ad8b66c46cd8cd998da5b36306cd8b66c4d9b16cd88d9b19b38c6cd8b66c40d9b1ad35a1b36366c6cd81acd6366c359ad1b36078e39c1cd69ad0e6cd366c0d6c6cd86b6359ad039c7381acd635a6b4359ac6cd8d9b03669acd86cd86b34d66b0d9b036c6d86d8db035a6cd8d9b06b4d9b1b3606cd8d9b0d9ac6b4d681e3c3c7806ce39369c68d996ccc366d1b1ad35a361b3336660d9b26cd1b62d91b4da36635a6d1b30d9c66ce300
  decide +kernel

theorem part_lrrrrlrrrrrlrllllrrr : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.l.l.r.r.r (by decide +kernel) part_lrrrrlrrrrrlrllllrrrl part_lrrrrlrrrrrlrllllrrrr

theorem part_lrrrrlrrrrrlrllllrr : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.l.l.r.r (by decide +kernel) part_lrrrrlrrrrrlrllllrrl part_lrrrrlrrrrrlrllllrrr

theorem part_lrrrrlrrrrrlrllllr : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.l.l.r (by decide +kernel) part_lrrrrlrrrrrlrllllrl part_lrrrrlrrrrrlrllllrr

theorem part_lrrrrlrrrrrlrllll : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.l.l (by decide +kernel) part_lrrrrlrrrrrlrlllll part_lrrrrlrrrrrlrllllr

theorem part_lrrrrlrrrrrlrlllr : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x738bb1ce0e71ce878796d89d2d6c439c7380e717639c1ce8e7439c3d2d6c4e96b9c21ce8e7403c9e710ecf45e88d8ecd8766c1ce18767a2f446c766c3b360e70c1eb367067666cd831d9b0cecd6861ae4f17688759b30eb399a0e9ad366c1d366c6b3580e71ce0eb61e67381d6c3b3581ad80f666cd833b3366c18eb366c19d99b360c397275a2eb510eb366687966ccd074d66c6ccd983a6ccd63666cc0738e7075b0ecd60eb61d9ac0e67300738bb139c67696b48ec0e71762738d8eb92d7247600
  decide +kernel

theorem part_lrrrrlrrrrrlrlll : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.l (by decide +kernel) part_lrrrrlrrrrrlrllll part_lrrrrlrrrrrlrlllr

theorem part_lrrrrlrrrrrlrllrlll : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6b6368d69b4367386cd86b6368369c6ce1b4e369c0e6da1b4d8738e706e36366c1b39ad0d9b1b383c761e3b03761b31ce39c06d2d9b135b235b49b4365b3626b646cb5a4db20369c731b4d8d9c1cb4e6686b58da35a6d0d66cce1ad86b58da0da71b31b4e36700d6c6cd8db0d99b21ad8d9b1b61b33641b638db1c35a6ab546cd686d8d8db1b036c71b6386b4d56b48d9ad439b1c6d8e00
  decide +kernel

theorem part_lrrrrlrrrrrlrllrllrl : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1ccd98d9b19b35a1b633660e66ce1b363366b436c66cc0d9b4da1b61ce3b1da0dce06ad4d666b4d0d8d5a9b32d9a4366ad471b356a381b369b436e0e6768ec1b9c0d5a9b34d3661c6ad4d9a5b321b356a3366ad4700
  decide +kernel

theorem part_lrrrrlrrrrrlrllrllrr : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6b6338d66b46c78359ad8ce0d66d3386b960d9b19e1b34d9a34db41b4ce366c67606d338d6b1a78359b4ce0365b349b46b64da1ad93a35b2740e669cce61b34733b18d9b06b6335a6cd1b06d5ac39ab5a0dad86d6b01b936366c6cd8396cd6360ec761e3b01cce6399b4358ec71d98ec1b360d9b1a6cd8d9b0d60d9ad35a1b535a6ad06cd66b0da9ad35a0366731b1b36366c1ad335a6cd1b06da8e6ad6836d1b5ac01b362d9b136696cd88d9b16cc9b2d9b10d9b16d26cb66c46cd8b64d96cd880d96b1b61ad361ad8cd970d6c396b1b41b3398da67306d338d9b1b1e0d6c6cce0d66b63386cd60d9b19d86b4d9a3636b41b2d68d6c67606d338d9b19e0d71b2e035b26d1b64e1ad9368d6c9d00
  decide +kernel

theorem part_lrrrrlrrrrrlrllrllr : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.r.l.l.r (by decide +kernel) part_lrrrrlrrrrrlrllrllrl part_lrrrrlrrrrrlrllrllrr

theorem part_lrrrrlrrrrrlrllrll : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.r.l.l (by decide +kernel) part_lrrrrlrrrrrlrllrlll part_lrrrrlrrrrrlrllrllr

theorem part_lrrrrlrrrrrlrllrlrl : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1ad36369c35a6d1b4d8366731b38e60e71ce86e39c1cd9b0d9ce035cc6b61ad3686cf1c366e0d6c6b41b64d8da70d6b49b46e4e0738db1b60e71ce0e6cd87366c0366c6c6d3639c1ce36399b06d368da6d0d9b1b636c0da6d1cd39a1ce366d01b639d8366c35a6d86d360d9d1ce1b38e60e6c9cd91b4d6366cc1b368e6c73606d4daa369b34c6d366c60e71cd39b200
  decide +kernel

theorem part_lrrrrlrrrrrlrllrlrrl : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6d8e373870d69ab4cd9a61ad359ac1b35a36366b40db1c6e70d86b4d696b235a6cb64366b471ad35a035a6d86b6366c1b39d0768eb436cd86d9b0371ad8d6c06cd8ccd9b1a6366c59b36330d966b331b2cd9a660d9a5b34d1b362d9b186cd86acd58d659b34b01b4d8d6c6d8366d360ed1d86d9b0db606ce366c6b60366c66cd89b3633366c6c61b363366c6366c666cd8cc1b36363668d9b1a6cd8d836c35696b49b3633366c6c600
  decide +kernel

theorem part_lrrrrlrrrrrlrllrlrrr : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6ce670d6c35a6d0d71ad3386cd706b636c0da72761cd386cd93b0d9a780e66cd8da1b4d9878f0f1e06dc398e71ce06b536366c6cd8366c6b63836d1b6a1b68db40d9b3686d39878ec3c7806d2d9b135b2365ad8c6d0d9b16cd89adb11b4b66c4d6c80d99b1b36366c1cc6cdad8361b4e4d6cd0f18da6d4721b8d70e69cda0d9b1d36b0359b3386ad6c6c1ad635b3039a71b386ce4f0da700
  decide +kernel

theorem part_lrrrrlrrrrrlrllrlrr : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.r.l.r.r (by decide +kernel) part_lrrrrlrrrrrlrllrlrrl part_lrrrrlrrrrrlrllrlrrr

theorem part_lrrrrlrrrrrlrllrlr : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.r.l.r (by decide +kernel) part_lrrrrlrrrrrlrllrlrl part_lrrrrlrrrrrlrllrlrr

theorem part_lrrrrlrrrrrlrllrl : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.r.l (by decide +kernel) part_lrrrrlrrrrrlrllrll part_lrrrrlrrrrrlrllrlr

theorem part_lrrrrlrrrrrlrllrr : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x72ec636975a3683717637073398bace5c87339c03c3b35a3639da1b187672f446c766c3b360e70c1d69ad1b4da1ced0dc398d6c6c0f8bcb58639768c35a6b43acd61d9b306d8e9b3581b8d8733b4760d806bb1365d8c365d89ce2eb47600
  decide +kernel

theorem part_lrrrrlrrrrrlrllr : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.r (by decide +kernel) part_lrrrrlrrrrrlrllrl part_lrrrrlrrrrrlrllrr

theorem part_lrrrrlrrrrrlrll : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.l (by decide +kernel) part_lrrrrlrrrrrlrlll part_lrrrrlrrrrrlrllr

theorem part_lrrrrlrrrrrlrlrlllll : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x7366c6cd83b1d878ec0e5b31b62d8d96c86ae6366c6cd80
  decide +kernel

theorem part_lrrrrlrrrrrlrlrllllr : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1b3ce18d9b1b3634d6c635a6b46c6b35a3606cda6d86b4d8d6c6c06cd666b31acccd9b1836cd8d666cd300d9e631b4e6a3666cc6e33660e71b63635a6c6cc0dc6ccd4e719b306cd9b1b3634d9803ccd1d9cc1e3b0f1d81ceb0e70758eb43ad1d6875ac3b3580f8ec06b4d68da6366c5b630d9b1b19ad35a3660d66c6cc6b2da6c1b34ccd69ad1b340d66c6c9b32d9986cd8b5a6b46cc86cd364d6b30d9a5ad358d901e6730f33983c761e3b03ad1d9a1ce0f334799b0768ec3b358766c07b47680d69ac738d89b3635a6b41ad35a336635a6b469ba306cd8d998d9b1ad35a0d66b46c6e31ab5a398d5ad1b01b3635939c6b4d683a7466cc6b4d68cd98366c69b3635a6b06b4d68d359c635a6b46c6b4d68c00
  decide +kernel

theorem part_lrrrrlrrrrrlrlrllll : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.r.l.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.r.l.l.l.l (by decide +kernel) part_lrrrrlrrrrrlrlrlllll part_lrrrrlrrrrrlrlrllllr

theorem part_lrrrrlrrrrrlrlrlllrl : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x7338d9b1d8371c366c6d361ad2d6c4d96d886cf0d9b1d80
  decide +kernel
