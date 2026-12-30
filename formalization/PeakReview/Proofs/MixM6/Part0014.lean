module

public import PeakReview.Proofs.MixM6.Part0013

/-! Mixed root 6, leaves 246819 through 264195 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M6

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrrlrrll : start.l.r.r.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1b36366c366c366c6cd83671cc6cd86cd8d9b0399b1b3986cd8d9b06cd366c366c6cd80d9b1b361b36366c1b36366c366c6cd81b36366c366c6cd8366c6cd86cd8d9b00d9b1b361b36366c1b36366c366c6cd81b36366c366c6cd8366c6cd86cd8d9b01b36366c366c6cd8366c6cd86cd8d9b0366c6cd86cd8d9b06cd8d9b0d9b1b3600
  decide +kernel

theorem part_lrrrrlrrlr : start.l.r.r.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x736370dc6c366c6cd8366c6cd86cd986cd8d9b0366c6ce1b36366c1cd8d8dc6c366c6cd80d9b1ce1b36366c1b398d9b0d9b1b360738e70d9b1b360dc6c6cd86cd8d9b00d9b1b361b36366c1b36366c366c6cd81b36366c366c6cd8366c6cd86cd8d9b01b36366c366c6cd8366c6cd86cd8d9b0366c6cd86cd8d9b06cd8d9b0d9b1b3600
  decide +kernel

theorem part_lrrrrlrrl : start.l.r.r.r.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.l (by decide +kernel) part_lrrrrlrrll part_lrrrrlrrlr

theorem part_lrrrrlrrrl : start.l.r.r.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b0d9b1b360d9b1b361b361b36366c0d9b1b361b361b36366c1b36366c366c366c6cd80d9b1b361b36366c1b36366c366c6cd81b36366c366c6cd8366c6cd86cd8d9b00d9b1b361b36366c1b36366c366c6cd81b36366c366c6cd8366c6cd86cd8d9b01b36366c366c6cd8366c6cd86cd8d9b0366c6cd86cd8d9b06cd8d9b0d9b1b3600
  decide +kernel

theorem part_lrrrrlrrrr : start.l.r.r.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6cdc366c366c6cd8366c6cd86cd86cd8d9b036c6cd86cd86cd8d9b06cd8d9b0d9b0d9b1b360366c7386cd8e706cd8d9b0d9b1b3606cd8e70d9b1b360d9b1b361b36366c0366c6cd86cd8d9b06cd8d9b0d9b1b3606cd8d9b0d9b1b360d9b1b361b36366c06cd8e70d9b1cd8366c6cd86cd8d9b0366c6cd86cd8d9b06cd8d9b0d9b1b3600
  decide +kernel

theorem part_lrrrrlrrr : start.l.r.r.r.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r (by decide +kernel) part_lrrrrlrrrl part_lrrrrlrrrr

theorem part_lrrrrlrr : start.l.r.r.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r (by decide +kernel) part_lrrrrlrrl part_lrrrrlrrr

theorem part_lrrrrlr : start.l.r.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r (by decide +kernel) part_lrrrrlrl part_lrrrrlrr

theorem part_lrrrrl : start.l.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.r.l (by decide +kernel) part_lrrrrll part_lrrrrlr

theorem part_lrrrrrll : start.l.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6d4ae56d294
  decide +kernel

theorem part_lrrrrrlrl : start.l.r.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6b4d7235a35a5ab989ad0e5b2762ec46b646ccd98b666cc4d6a0d69ad1ad35a1b662d6cd84eb16b66c2396d272ec41cb93968e5c9ae4366cd3985b3666cc26cd9b0b66cd846b98b66cc4d6cd85b366c20369b46d1b2d93686b4d72365b239d16d36c26b40e719b385b3636366c27336366c6cd82d9b1ce1b36366c11ad35cc2e66c9ccd9b046cd8d366c6c366c69b36360b6669b363446cd8d8d9b0b66c6c6d361366c6cd86cd8d9b05b36366c366c6cd823666c9b38d9b05b36364d9b1b3608d9b1a9b3635a1ad3635366c6b416cd8d4d9b1a886b692b5c96ccd9250
  decide +kernel

theorem part_lrrrrrlrr : start.l.r.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6cd8e369c369b46c6b4d8366c6cd86cd8d9b06d36366c35c9ae46d3680e6c71b31b3636369b0369b46d1cb474b65b313a5b339c6c2365ce88e747334e66c16da21cada50
  decide +kernel

theorem part_lrrrrrlr : start.l.r.r.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.r.r.l.r (by decide +kernel) part_lrrrrrlrl part_lrrrrrlrr

theorem part_lrrrrrl : start.l.r.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.r.r.l (by decide +kernel) part_lrrrrrll part_lrrrrrlr

theorem part_lrrrrrrl : start.l.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6b58d9b1cce60d5ac3969b3391b0d69b3391b36366c366c6e3701b334e5b21b8e3718d9b1b86cd8e0d6a0
  decide +kernel

theorem part_lrrrrrrr : start.l.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6b36730d69b33670356b0d99c9b633661b0d9b1b8d873639c366c7381b3639b1b0d9b1ce1b36366c06cd8d9b1b360e66cc6cd8e71b01b63639b1b8366c7361b3639b0366c7386cd8d9b06cd8d9b0d9b1b3603969b8d8dc6c1b3364e6c6c6cd8dc00e5a6cd8dc6c1b3366366c6cd8dc072d366721b3636369c366c6d1ad360d5a86cd8d9b1b8366c7386cd8d9b0366c6cd8e6c1ccd8d9b1b3603671b361b3639c6c1b36371b0d9b1b3639c0366c6cd86cd6366c1b36366c366c6cd81b36366c35a6b46b4d68366c6cd86cd8d9ac06e38d98d9b1cd86cd8d9b0366c6e1ad9361b36366c366b46cd6800
  decide +kernel

theorem part_lrrrrrr : start.l.r.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.r.r.r (by decide +kernel) part_lrrrrrrl part_lrrrrrrr

theorem part_lrrrrr : start.l.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.r.r (by decide +kernel) part_lrrrrrl part_lrrrrrr

theorem part_lrrrr : start.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.r (by decide +kernel) part_lrrrrl part_lrrrrr

theorem part_lrrr : start.l.r.r.r.ok :=
  Work.join start.l.r.r.r (by decide +kernel) part_lrrrl part_lrrrr

theorem part_lrr : start.l.r.r.ok :=
  Work.join start.l.r.r (by decide +kernel) part_lrrl part_lrrr

theorem part_lr : start.l.r.ok :=
  Work.join start.l.r (by decide +kernel) part_lrl part_lrr

theorem part_l : start.l.ok :=
  Work.join start.l (by decide +kernel) part_ll part_lr

theorem part_rlll : start.r.l.l.l.ok := by
  apply Work.checked _ 0x6b4ac
  decide +kernel

theorem part_rllrl : start.r.l.l.r.l.ok := by
  apply Work.checked _ 0x764cd5358d9b1b1b4da369d0d9b06b363a71cc6cd81b3636369d1b63a1b360d69cce6366c0793b236c9d9036b4d686c732764b50d66a6b63b0d9b2c79683c9d1d93b01b65b23ad41ccb664e5a6cc6d93c86cb936635a0d969ae635b03596b49b2d906ad9b13b18d9cc5b306b0
  decide +kernel

theorem part_rllrrll : start.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x72ad4
  decide +kernel

theorem part_rllrrlrl : start.r.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x72d935a8d9b4ba46ce5a1d2e4e6758e85b3a708d9ad8b6c41b3968dac3969b362dc46b697480dad34da46d99ac83a745ad26cb668d666cc2d96cc6b36136cb45b5b08d99b26cd85b36366c26b4b669074e8b69724d6c5b3626e2e711b5b0b5b621b362d9b139b17388d681b2d93696d20
  decide +kernel

theorem part_rllrrlrr : start.r.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x763364ec5b235a6ce62d6c46ce9c61b2da4ed1d86cda3b05d68e366b47608d9ad935b2306b4d6c5b623672e43696d2758e35ad1d82e99b5a3b046cd725ad2035b33b186d699b3035a5b26cb64d9b1b360b65b26cd8d9b04d96c9b2d918d9b1b1b3616cb64d9b1b3609ac86b4b64d96c9b36366c16ccd98d66c6cd826cb64bb16c91b2d9366c6cc2d9a6c9b33613655ad20762d365b20
  decide +kernel

theorem part_rllrrlr : start.r.l.l.r.r.l.r.ok :=
  Work.join start.r.l.l.r.r.l.r (by decide +kernel) part_rllrrlrl part_rllrrlrr

theorem part_rllrrl : start.r.l.l.r.r.l.ok :=
  Work.join start.r.l.l.r.r.l (by decide +kernel) part_rllrrll part_rllrrlr

theorem part_rllrrr : start.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6d9a6cd0d356a4dad35866ad2366c6d86d8f06cd8db0db1d81b36366366c6cc366c6cd86cd8d9b01ccd399a36671b3386cd8d8d9b1c06d8e3b1c3b1c7630d9b1b31b35a36686cd8d9b0d9ad1b360359a9cce3670d9b1c6d8e01b63a3b1c39c730d9b1b361b36366c1b36366c366c6b60399a6b46cd8db0d9b1d835b1d86d8e03a674c73361b36366c366c6cd8366c6b61b3636c06ad4db1c76387638ec600d75a399cc1e31e3a26e669b34363a710
  decide +kernel

theorem part_rllrr : start.r.l.l.r.r.ok :=
  Work.join start.r.l.l.r.r (by decide +kernel) part_rllrrl part_rllrrr

theorem part_rllr : start.r.l.l.r.ok :=
  Work.join start.r.l.l.r (by decide +kernel) part_rllrl part_rllrr

theorem part_rll : start.r.l.l.ok :=
  Work.join start.r.l.l (by decide +kernel) part_rlll part_rllr

theorem part_rlrll : start.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1d52d2e71b1b1aa6ae668d6c36a6d0d68d9b11aba67589b3433969a96cb4d96886b4b9c6c6c6b2355e5a6b106b43d9a52d44dad8c746a6a4
  decide +kernel

theorem part_rlrlrl : start.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1cbb31ad9a0f58ec0f1e1c36ad9a356b07a741b383a7457a650
  decide +kernel

theorem part_rlrlrrl : start.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1e663ccd0e67331b370db0dc6cd986cdb01b358d36c6ce61ccd9b0db3606e8e660d9b1b1b36366c39b1b601ccd9b383719b363606d8d68db1b6073366366da1ce1b39b0d9b80e71a6b636730d9b18d66b06cd8d366c6cc733603666cd986ae6c68366c6b61b636c03ab46cd8e4d9b1b360d99b26cd8d9c0b671c9d3a39c135b326987568d9b1b31ce34d9d1d381cae9c721d49ab503a72b731b06d66b3968d81d99a3accd0365b633354e9d1b4da366d0d9c6cc1e638db4d8e7074e33606cec6b43a7986e0746ad4d9b61b17336235b8d362d690d6cb646b5508d995d63acd0da8dc6c3a99b09ab6b26727290d66e3a6363586e669a46caa0
  decide +kernel

theorem part_rlrlrrr : start.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6ecc6b583a7583a74636b635b0759b074b8399b363986e38da71ce06d8ec366e1b360ec6d86cd8d9b0d6c6d806cce71b0d99b38e703b1d86ce6399b63701b8e9b981b636c366c1b636c36731ce36c6e039b61b635cc0d9b1ad86d8db0076635b30d6ce3986d8e369b1ce03b1d61b339c6c3666d8da39c01b8db4398e71b0da9b1cc6cd0e71ad8d9cc1ce369b606b6368da6c1b363678e0d999b63630d5b361b6660d9c7303af5b07a06d68b6b44e5a365b26b4366c6cc6cd8d9b05b34d98d726d1b4d826b4d9b1b30b5a6cd36611b33666c2d9a6ccd84db316d9880d6b1ad86e36d0d9a3671cc36a6d47386cd81d9b1b5a2dad13968e5b26b400
  decide +kernel

theorem part_rlrlrr : start.r.l.r.l.r.r.ok :=
  Work.join start.r.l.r.l.r.r (by decide +kernel) part_rlrlrrl part_rlrlrrr

theorem part_rlrlr : start.r.l.r.l.r.ok :=
  Work.join start.r.l.r.l.r (by decide +kernel) part_rlrlrl part_rlrlrr

theorem part_rlrl : start.r.l.r.l.ok :=
  Work.join start.r.l.r.l (by decide +kernel) part_rlrll part_rlrlr

theorem part_rlrrlll : start.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6cb66c6c36b4d8356b361d68366c39b1ce1b386b4d6c35a6b4366c1b38e6366c35b1ad86b4db06e3606cd8d8da6d1b4da1b360d9a6c6d368da74366c06d5b237640d99a6a6b4d636c71cc73360d69b4d358357334d686d683b26764c0
  decide +kernel

theorem part_rlrrllr : start.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1b3636366c7386cd8366c6c6cd8e70d9b0366c6c738d8e61acd8e66c6cc0dd46c369ad1b4da1b361b35a35a6b4366c1ad35a35a6b4366c35a6b46b4d6c1b39b01b4da369b4366c35b1ad86b4d6c1b360da6d1b361b361ad8d9b0d6c6b60e6c73601b65b236cb640d66c738d8d9a1ab699b06d66c36a1b346b4db0da6c39c730d6c6cd86cd8d9b06cd8d9b0369b2734734da1b3635a4d6c6c8da69b340da71cc6cd1b3635b0d6c6d0d9b1b381b4cd8da727391cd3680d96c99b2d9c4c0
  decide +kernel

theorem part_rlrrll : start.r.l.r.r.l.l.ok :=
  Work.join start.r.l.r.r.l.l (by decide +kernel) part_rlrrlll part_rlrrllr

theorem part_rlrrlrll : start.r.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1b59a8d3536b4668db1e1ce1b638e61b36366c366c6cd8366c6cd86cd8d6c0733358d9b19b631ad8e4ec681ccd358d9b1b61cc6b63b0e7037334e6681d38e6399a366c6b61b3636c1b3636c36c70359a6d8e4e68e69b40d669b638e9c3a67306d66b00
  decide +kernel

theorem part_rlrrlrlrl : start.r.l.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360d9b1b361b36366c0d9b1b361b36366c1b36366c366c6cd80d9b1b361b3636c1b36366c366c6d81b36366c366c6cd8366c6cd86cd8d9b00d9b1b361b3636c1b36366c366c6d81b36366c366c70d9b1b361b36366c06d8ec3b1c36c7474e0d9b1b361ce1b36366c366c700d9b1b361b36366c1ad8d6c35b1b606cd8d9b0d9b1b360d9b1b361b36366c06cd8d6c36c760db1b61b4e0d9b1b361b36366c1b36366c366c6cd806cd8db0d6c6d8369b46d38366c6cd86cd8d9b06cd8d9b0d9b1b36036c71cc733986cd8d9b0d9b1ad8366c6b61b3636c00
  decide +kernel

theorem part_rlrrlrlrr : start.r.l.r.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1ccd8d9a35b1b61b6386d8db0db1c0d5a6ce398e71cc0d66b1ce398e71cc1b5a6b03669b346d363670e71ce06b4e669ccd06b34e6731b360eb340
  decide +kernel

theorem part_rlrrlrlr : start.r.l.r.r.l.r.l.r.ok :=
  Work.join start.r.l.r.r.l.r.l.r (by decide +kernel) part_rlrrlrlrl part_rlrrlrlrr

theorem part_rlrrlrl : start.r.l.r.r.l.r.l.ok :=
  Work.join start.r.l.r.r.l.r.l (by decide +kernel) part_rlrrlrll part_rlrrlrlr

theorem part_rlrrlrrlll : start.r.l.r.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6cd8d9ab4366c6cd8366c6cd86cd8d6c0d9b1ab4d5a86cd8d9ad06cd8d9b0d9b1b360365a9b2d91ad3671cc26b568db3446b58db344da721ccb993c717388d9c6cd86ce399b04d96c9b2d91b398e66ce08d966cb1ccd8e71b09acd58d9a733610366c6d86d8e86d8da369c1b36366c366c6cd8366c6cd86cd8d6c06d3939a39a68d69ab51b34d9cc26cd8dad11ad636cc4db1c80
  decide +kernel

theorem part_rlrrlrrllr : start.r.l.r.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1b36366c366c6cd8366c6b4d6a1b36366c0d9b1b361b36366c1b3635a9b4366c6d360366c6a6cd8d1ad935b23a761366d46e21b3636366c70db26d91d8ec31b64db239d180d9b1b361b3636c1b36366c366c6d81b36366c366c6cd8366c6cd86cd8d9b01b3634db18db1c9cd0d9b19b3631b4da8dc6366c6c80
  decide +kernel

theorem part_rlrrlrrll : start.r.l.r.r.l.r.r.l.l.ok :=
  Work.join start.r.l.r.r.l.r.r.l.l (by decide +kernel) part_rlrrlrrlll part_rlrrlrrllr

theorem part_rlrrlrrlr : start.r.l.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1b8e398e71a366c6cd873636c1b3635b0d6c6d80d66b1ad8d3a636d4727340d5a6e38e63a71cc1b59ac0e669ac6b636c36c70db1c7306cd39c9b4734d06b4e669b3436b40
  decide +kernel

theorem part_rlrrlrrl : start.r.l.r.r.l.r.r.l.ok :=
  Work.join start.r.l.r.r.l.r.r.l (by decide +kernel) part_rlrrlrrll part_rlrrlrrlr

theorem part_rlrrlrrrll : start.r.l.r.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1b36366c366c366c6cd8366c6ce1b361b636366c0d9b1b386cd86cd8d9b07334d9b0d9b1b360366c6cd86cd8d9b06cd8d9b0d9b1b3606cd8d9b0d9b1b360d9b1b361b36366c0366c6cd86cd8d9b06cd8d9b0d9b1ad81b36366c366c6cd8366c6cd86cd8d9b01b36366c366c6cd8366c6cd86b635b0366c6cd86cd8d9b06cd8d9b0d9b1b3600
  decide +kernel

theorem part_rlrrlrrrlr : start.r.l.r.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b0d9b1b360d9b1b361b361b36366c0d9b1b361b361b36366c1b36366c366c366c6cd80d9b1b361b36366c1b36366c366c6cd81b36366c366c6cd8366c6cd86cd8d9b00d9b1b361b36366c1b36366c366c6cd81b36366c366c6cd8366c6cd86cd8d9b01b36366c366c6cd8366c6cd86cd8d9b0366c6cd86cd8d9b06cd8d9b0d9b1b3600
  decide +kernel

theorem part_rlrrlrrrl : start.r.l.r.r.l.r.r.r.l.ok :=
  Work.join start.r.l.r.r.l.r.r.r.l (by decide +kernel) part_rlrrlrrrll part_rlrrlrrrlr

theorem part_rlrrlrrrr : start.r.l.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6cd9b0db0db1b60d9b361b61b636c0d9b1b361b361b36366c1b36366c366c366c6cd80db1b61b386d8db0d9c1b36366c366c6cd8366c6cd86cd8d9b00db1b1ce1b4e39c1b36366c366c6cd8366c6cd86cd8db01ccd8e668db1b61b6361b636c36c700dac6d86d361b3639c1b36366c366c369b1b360d5b31ad86d93681b4e39c3671cc366c6cd86cd8d6c1ad8d6c36c6d80738e6366c35b1ad86d8db06d368d9b0399a6b1b636c369c369c7300
  decide +kernel

theorem part_rlrrlrrr : start.r.l.r.r.l.r.r.r.ok :=
  Work.join start.r.l.r.r.l.r.r.r (by decide +kernel) part_rlrrlrrrl part_rlrrlrrrr

theorem part_rlrrlrr : start.r.l.r.r.l.r.r.ok :=
  Work.join start.r.l.r.r.l.r.r (by decide +kernel) part_rlrrlrrl part_rlrrlrrr

theorem part_rlrrlr : start.r.l.r.r.l.r.ok :=
  Work.join start.r.l.r.r.l.r (by decide +kernel) part_rlrrlrl part_rlrrlrr

theorem part_rlrrl : start.r.l.r.r.l.ok :=
  Work.join start.r.l.r.r.l (by decide +kernel) part_rlrrll part_rlrrlr

theorem part_rlrrr : start.r.l.r.r.r.ok := by
  apply Work.checked _ 0x72ce58d66b1b38e639c7306ae669ccd06ad9a6cc3ad06cd8e71b1b360dacd60dacd87036b4669b5a3343ad19a75a33463966a6cd359b0db360db270d9b06ccd27334d48
  decide +kernel

theorem part_rlrr : start.r.l.r.r.ok :=
  Work.join start.r.l.r.r (by decide +kernel) part_rlrrl part_rlrrr

theorem part_rlr : start.r.l.r.ok :=
  Work.join start.r.l.r (by decide +kernel) part_rlrl part_rlrr

theorem part_rl : start.r.l.ok :=
  Work.join start.r.l (by decide +kernel) part_rll part_rlr

theorem part_rrl : start.r.r.l.ok := by
  apply Work.checked _ 0x1b5ac33536b4d9a1b46ad48d9a6d8cec61cdb06e1b334da68d86d8ec36c70e6c6d86d8e0d9b1b3638d9b1c0d9a73361d8d9b03b1c78c6d8e3b1c1b3399a366c6c6cd68d81ab58d9b3600da74eb0761d88f169d8cd91b35d23635b689b0d69b4b5cc46cd686b64e66e385d8e366c7608d9ad69806d366cd06b4d95a36c6cd9b05a6b4a6b4d96c8d9b1b360b9ad18d9b1b36160eb06a34
  decide +kernel

theorem part_rrrl : start.r.r.r.l.ok := by
  apply Work.checked _ 0x1d3ac34d359b38d8ec1ccce86e30dccd1ad9b1cc1ab661ad4c738e70dc6c369b0d9b1cd8738e706cd8d9b0e70371b87386cd8d873639c371b8366c6d4db21b36700d9a761b8d8d9c366c1aba36669b4d8037199b68d8d8738d68e4d5b32732d9b86d84732e71b1366c785ce366b0dc73821b4dcc8d9ab71c601b33668db31b6616ccc9a6cd3668e71b361b1b360b669ccd84d6cc6606ba356b4d0eb0371cb3ac1b61d89a8
  decide +kernel

theorem part_rrrrllll : start.r.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6da334dacd61b1b235b346b4d9c6cc1d36b06d356cd0e1ce398dc71ce0e6c6d86d8dc1b36366c366c6d80d99ccd1b8ce639b19b8c0d69ccd1b638d8e6c6e1b06cd69ccd00
  decide +kernel

theorem part_rrrrlllr : start.r.r.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1b35a399cc6e38dc70369b366835a7336399cc1b6b0399a7334736370db1c366c6d86d8e06b58e66c738e606b639c731ce39836b3580dc71cd8e1b3636c366c73606cd8e6c366c7360d9b1b361b36366c06cd8d9c6ce0dc71b8e1b36370d9b1b807363636366c7361b0d9b1b361b1b36366c360d69ccd86e38d8d9b1b86c06cd8d9b0d9b1b360d9b1b361b36366c0d9b1b361b36366c1b36366c366c6cd80e6c6e1b6386cd8db0d9b1b606cd8d9b0d9b1b360d9b1b361b36366c0366c6cd86cd8c6cd8d9b0d9b1b606cd8d9b0d8d9b1b361b06d8e3636c71b0d9b1b361b1b36366c3600
  decide +kernel

theorem part_rrrrlll : start.r.r.r.r.l.l.l.ok :=
  Work.join start.r.r.r.r.l.l.l (by decide +kernel) part_rrrrllll part_rrrrlllr
