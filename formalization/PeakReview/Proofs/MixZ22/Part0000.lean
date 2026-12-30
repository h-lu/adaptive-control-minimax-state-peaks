module

public import PeakReview.Proofs.MixM0Base

/-! Mixed root zero, proposed leaf ranks 20165605 through 20187539. Every instruction is checked by kernel reduction. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M0

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrlrrlrrllllrlrr : start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1b36366c366c366c635b1ad86cd86cd8c358d9c6cd86cd86cdc361ce366c366c366c6c1ccdc60d6c6b61b361ce26b635b0d9b0e7186b1b36366d8366c371b86c366c6cd86cd86cdc360e6738c0d5a96ad4d686ad4b56a6d03a5ce2b714c74b9c5738a618d9ad1cd86e31ce36391a6b4d68d9b0d9b1c366c6cd8738c3986b4d68d9b0d9c6366c6e1b30d35a6b46cd86cd8d86cd8d9b0e6c61cc1ab533572c6b4356a66ad635a06b4b56a635a5b2b530c358
  decide +kernel

theorem part_llrlrlrrlrrllllrrlll : start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1b366b4d683b360db359ac1d9b0366cd8d69ad0766c1b366b3583b360371b8d69ad06e3706b4d69ad356839c7381b368d9d1ad4d5b20e71ce0d66b4d969b2d81ce39c06ad6359ac35a6b60d69ad1b839c6cd87363839359b1acd86e36706b63670d9b06d35a35a6b4369ad1ce078c359ac6b3586b635b06b635b0e706cda369ad0da6b46c1c9acdc359b83671b3a0d9c6cd86cd835a6b46b4d686b4d68e6c0f180
  decide +kernel

theorem part_llrlrlrrlrrllllrrllrl : start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1e71c738e0d9c78e1b38f1c1b34d8d9a6c36c760397272e873398e6730d65acc6b2d6680e733936ce6399cc06ce66c6b4da35a7403ce38e71c1b38e70d669acd1d3a072e399c399ce1cce706b4b6668d9a5b20736799ce1b33c700dacd69d1ad3c8036c6d86d8ecc1b3b0d9d81ae8d760d9b06ccd9a3666cd0d9b1acda0d5b31b2d61b4da0738ce1e63cc3b31e703b1d8763b03b1d8763ac1ce39d0369d1b4e874e8ec7606d3a369d8371b80dc6e1d3a31b81b63b30db1d9c0d9d86cec0d746b86cd8359a6cd1ad2d9a1b3368d99b606cb58d96b0da6d039c670ece1db07670f60763b0ec760758ecc3ad1d9839c7381b4e8da790ec761d8ec0db1d86d8eb06e3701b8dc3a7463700
  decide +kernel

theorem part_llrlrlrrlrrllllrrllrr : start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1e6730d8ec761e63c1acd3668e9d1d3b01ad35a36669b346ccd36680e73398d5d8ec3b1d80d69b4da369b403ccd86798f0f31e0d9a6cc74ec3a760399a733986cd8d3668d9b1a6cd01b5a6ec761d8ec06cda746d3a00
  decide +kernel

theorem part_llrlrlrrlrrllllrrllr : start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.l.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.l.r.r.l.l.r (by decide +kernel) part_llrlrlrrlrrllllrrllrl part_llrlrlrrlrrllllrrllrr

theorem part_llrlrlrrlrrllllrrll : start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.l.r.r.l.l (by decide +kernel) part_llrlrlrrlrrllllrrlll part_llrlrlrrlrrllllrrllr

theorem part_llrlrlrrlrrllllrrlrl : start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1b36d3a0f0d9b35a6b41d837a741d1b39c6b4d683cd80e5b3d3a0e7072de9d07381ce32e6335a6b46cda1ce26cdc36468d5a66b58d5ac3a74394dc73a1ca340
  decide +kernel

theorem part_llrlrlrrlrrllllrrlrr : start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1b746e8335b1ad86b635b06b6635b30c6b4d68d5ac9ab5903763b0ec7607361ad8db0d731b98366c6cd86cd8d9b06e37035a6b46ccb6663665b33403b8dc16b635cc35b1ae60d6cc6d98635c9ae61ab664d5ac81bb1d8763b03670e731b987398dcc1acd8d668d66c6b34371b073398e6730d996cd8d1b362d9b1a00ed8ec1ce346d86d99b386ccd9c0d9b361b366c1b35a36b4235c9ae46b4e8d96c9ad901e9c34da36b3670d9b381b63636b47446b935c8e9d1ad64d6b201e4e8ccec9d198cd96cd1acb59a1ad35a1d3a31b2d9365b235a6b43a7461b0e9d1974e8cc66b4b598d696cc35a6b43a718d96b26b2d691ad935b21d3a30d80
  decide +kernel

theorem part_llrlrlrrlrrllllrrlr : start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.l.r.r.l.r (by decide +kernel) part_llrlrlrrlrrllllrrlrl part_llrlrlrrlrrllllrrlrr

theorem part_llrlrlrrlrrllllrrl : start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.l.r.r.l (by decide +kernel) part_llrlrlrrlrrllllrrll part_llrlrlrrlrrllllrrlr

theorem part_llrlrlrrlrrllllrrrll : start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1e6b4d683b83da6b070e6cd69ad079b079acd60eb6039b69b41ce1b39c6b4d6839c7381b366b4d68366e0d69ad35a6b41ce39c06d368d9b0e718d9ce1b30e4d669acd86cdc1b4da3706d9b4366c70730d69ad86cd86cd8d86e39b0dc61c9acd8d66c371b835a6b61ce0d6c6b4d686d368d83980
  decide +kernel

theorem part_llrlrlrrlrrllllrrrlrl : start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6e67387339c0d9c7386ce39c1b36359b0da6b40d726b91ad35a356c9b2d903ccd1ce38e71c35a6b4d6c072d399c7331b2d8d66c03738e70e71d81b38e70d9c73835a6c6b4d86b4da06b9397235c9cb986cb64d96b301d639c71cc6b4d9b1b3980d9ccce6359b46b368035a6d1ad36c1b38d9c1ae35c366c1ab64d96c8d69ad835a6b46cd81ce338763b0ec760e71d3a0e71ce86cdc0d66d1b3686ce39c1ae3670d9b0366c738c781b636c36c6d83671b3a0d71ae86cd8365b31b33661b36366c1ad8d6b0d9b40e719c3b1d8798f3074ec3b1d81d3b0ec760e71ce06cda369b439c73a0d9c6ce86cd81b370e718f00
  decide +kernel

theorem part_llrlrlrrlrrllllrrrlrr : start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x7a71d30d8ec761d8ec1b334d668e71ce06b35a365b31accd66035d3398d69ce8e9d03a6d368da6d00f4ce61b1d8ec3b1d8359a6b3473a3a740d69ad1accd9a36666cd01ae6731ad3a7474ec06ae4d69b46b4da00
  decide +kernel

theorem part_llrlrlrrlrrllllrrrlr : start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.l.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.l.r.r.r.l.r (by decide +kernel) part_llrlrlrrlrrllllrrrlrl part_llrlrlrrlrrllllrrrlrr

theorem part_llrlrlrrlrrllllrrrl : start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.l.r.r.r.l (by decide +kernel) part_llrlrlrrlrrllllrrrll part_llrlrlrrlrrllllrrrlr

theorem part_llrlrlrrlrrllllrrrrl : start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1bcd8336d9b41c36d9b41c6ce6b4d683b0396db83872db9d06c1ce33398b66c6c6c9b3468e7199cc66cda39b0dc4dc72340
  decide +kernel

theorem part_llrlrlrrlrrllllrrrrr : start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1ce71ce0cdb1ad86b635b06cd98d66cc39c1ad35a356c9ab640dd3a3a741b1ad8db0d6c6d83666cc6ccd986e37035a6b46cb593596b2035ce8e7419ad8d6c35b1ad8365b31cb661c8d69ad1ab64d5ac81ba7474e83635b1b61ad8db06ccd98d9a6cd8371b81ad35a3596b26b2d998036b635b0763b0e711ce8dd3a06b4d9cc6cd98366cc6cd9c1b36366c30d69ad1ad35a35a6b501db1b60ec71a3a7470d9ccd98d99b381acd9c366cd8366b1b35846b4d68d69ad1ab64d5b201ad4d6c8e70cd69ad1ce18cd99b31b336686b4d686d368d1ad4d5a8da6b4369b461b0db276473866d3a8e70c66ccd9a365b3435a6b4369d18d5b26cb646b4d686d3a30d80
  decide +kernel

theorem part_llrlrlrrlrrllllrrrr : start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.l.r.r.r.r (by decide +kernel) part_llrlrlrrlrrllllrrrrl part_llrlrlrrlrrllllrrrrr

theorem part_llrlrlrrlrrllllrrr : start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.l.r.r.r (by decide +kernel) part_llrlrlrrlrrllllrrrl part_llrlrlrrlrrllllrrrr

theorem part_llrlrlrrlrrllllrr : start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.l.r.r (by decide +kernel) part_llrlrlrrlrrllllrrl part_llrlrlrrlrrllllrrr

theorem part_llrlrlrrlrrlllrll : start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x755ca8eab6542
  decide +kernel

theorem part_llrlrlrrlrrlllrlr : start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1b9563ac32e96ce392da747384c72e5974e39261d24e3a66ad4759b1ce1ca6b399b0d9ccd83a9d0e5075a8ecce70d366cd86d874e8681abab50d5d5a81ce273a374366c39c4e761ceb06e3706ce23568e5c9ad1d8e8eb1d0e71ce06b4d8dc6e1ce06cd6366cc3b276434e9d1d3a1a0dc6e1b361cea39d90d9b072b9c46ad1d8e8ec70e9c738366c738366b1b358764ec869d3a3a74340d95ce299b3366c6c3356a1ab9c52d9b199ab40ed29d511ce2b439c5ad3a1ab99c58daa3271d3b339c74e0d0e9f31835756a1bb20e64dd1b86cd8d9b0738c6b47638e9399c8d9a6c35b1b8764ea1a74e8e9d0d06cb670d35a3a572d1ab61cce9c34e99d3a1a06ae714b66999ab435b256b4ccd681d53a88e715a0
  decide +kernel

theorem part_llrlrlrrlrrlllrl : start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.r.l (by decide +kernel) part_llrlrlrrlrrlllrll part_llrlrlrrlrrlllrlr

theorem part_llrlrlrrlrrlllrrllll : start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6b636c334e9d168
  decide +kernel

theorem part_llrlrlrrlrrlllrrlllrl : start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1cce4d63669b0ec761d8e86ce61ce39c366c0d9cc6ce61b4da1d3a26b4d6c369b43a744399c9b1ad361cce6399ce0d6d1ada0d96cc6cb586ce8366c6cd86b4d686cb64d96c8e700e5c9b1ad361d8e8ec70e6730e9c76386cd06ce6367383a743a744d6c6b61d3a1d3a21cb93635a6c39c7386ce39c1ada35b41b2d6365b0e706cd8d9b0d69ad0d96c9b2d91d3a00d5b2d1ab51ad39c5738b06ad968d5a8d66cd8b366c580d656cd8c9ad1ad3364e9d15d3a2c1b2b66c64d68d699b274e2ba74581ce0
  decide +kernel

theorem part_llrlrlrrlrrlllrrlllrr : start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.r.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1b35b1ae1b361ce31acd9b0d69b360da6d0e9d183d8ec3b1e0de1bc0dd86ec1b360d9b1b361b36366c1bb0dd81adb0d760d9b00d9acd639c39c4d69b361ad366c1d3874e21ec71ce1b8dc1ba370d9b06cd8d9b0d9b1b60dd86f035d86bb06cd8036ad479c5738a1b5a8f38ad9b140d7479c5738a1acf38ae7141ce0
  decide +kernel

theorem part_llrlrlrrlrrlllrrlllr : start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.r.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.r.r.l.l.l.r (by decide +kernel) part_llrlrlrrlrrlllrrlllrl part_llrlrlrrlrrlllrrlllrr

theorem part_llrlrlrrlrrlllrrlll : start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.r.r.l.l.l (by decide +kernel) part_llrlrlrrlrrlllrrllll part_llrlrlrrlrrlllrrlllr

theorem part_llrlrlrrlrrlllrrllr : start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1ad33371b1cc68da399c9b1ad31d3a2cf1c583566cd8d1d1c6b4d8d9395738a0da9d43a9c4dc6e1ce1ce26b635b0d9b0e9c46b4763b0ec74366c371b18ec761d8ec1b361b8dc39c0e9c59ab06e3639c399356c6b61b387388da3b1c76386cd86cd8c763b0ec760dc6e0dc6c7381ce2b581ad5b298d6ad948756a93ab5223568
  decide +kernel

theorem part_llrlrlrrlrrlllrrll : start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.r.r.l.l (by decide +kernel) part_llrlrlrrlrrlllrrlll part_llrlrlrrlrrlllrrllr

theorem part_llrlrlrrlrrlllrrlrll : start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1ad8d6c334e9d168
  decide +kernel

theorem part_llrlrlrrlrrlllrrlrlrl : start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1cce635a399cc6c39c763a1ad8738e70d8366c6cd86d3686d3a31b4d68da6d0e9d1835a673398d86ccd731c1b36366c35b1ad8365b31b2d986cd835a6b46b4d686b4d68e700e6731ad1ccd8d8763b0ec760d9b0e71ce1b06cd8d9cc369b43a74635a6b46d36874e8873398d8e5b1b0e6731cce61ada35b41b2d98d96cc366c1ad35a35a6b4356c9b2d91ce00d5a9ad1ad335a61ab5356a35ce2672e713035a56cd8c9ad1b2d698d6c8e9d15ce2c1ad2b66c64d68d699b274e8ae9d1606e0
  decide +kernel

theorem part_llrlrlrrlrrlllrrlrlrr : start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.r.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6acd4d96c6cb61b361b4e8c733670d99b38369b4369d9183b63b0db1d8371b83761bb06cd83671b386ce36706b8d706cb6c365b60d9b00d9ab6356c366c3a718d99b386b366c1b4da1d3a307b1d8763b06ec37606ec3760d9b06cd8d9b0d9b1b360d761aec0d6d86b6c1b3600d6b4764cdb261b56a3ce2679c4c0d5ad1e715d38a1ad68f38ae7141b0
  decide +kernel

theorem part_llrlrlrrlrrlllrrlrlr : start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.r.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.r.r.l.r.l.r (by decide +kernel) part_llrlrlrrlrrlllrrlrlrl part_llrlrlrrlrrlllrrlrlrr

theorem part_llrlrlrrlrrlllrrlrl : start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.r.r.l.r.l (by decide +kernel) part_llrlrlrrlrrlllrrlrll part_llrlrlrrlrrlllrrlrlr

theorem part_llrlrlrrlrrlllrrlrr : start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1b363634dc6e1ce1ce235a356738e635a1ab66c61d93b23336c76198366c669b8dc39c3646b473398d6366c63b27466763b0cc0dd29b543ca751371b86cd87389ad8d6c366c366c46b4738e760d9b0dc6e1b0e71cec1b361b8dc360db1d866738cc1b8dc39c39c4d6c6b61b361ce88d68ec761d8ec1b361b8dc361d8ec3b1d8366c371b86c1d8ec3339c66074b56a63a5ab5306b5738a4dab65223568
  decide +kernel

theorem part_llrlrlrrlrrlllrrlr : start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.r.r.l.r (by decide +kernel) part_llrlrlrrlrrlllrrlrl part_llrlrlrrlrrlllrrlrr

theorem part_llrlrlrrlrrlllrrl : start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.r.r.l (by decide +kernel) part_llrlrlrrlrrlllrrll part_llrlrlrrlrrlllrrlr

theorem part_llrlrlrrlrrlllrrrlll : start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1b3e671ce381b59ac6b3670d66ce01ec761d8f039726b473a36731b398078ed9c6ce1b3639c03ac7673398e673007ce33b1836cd66cd86b366c03e638f31c1ab539c6ce6367300e76cd8e70d9b1b601cee6738738e7000f9c687d8ec07cc787938395b2d476c7601bb66c6cd86cd8e6c039b66ccd9c3671b3801be703cce4754f63b00e7b63639c0ed69b61b4db001d69cd1ad3683b4da0f3870eb366c359b36076c6d81ec70e0ecb6475a1d9ac6c6cd6360ecd36681d68ec3acd6365ac1d9b00eb635b076707938759ccd86b399b03b636c0f3861d9723ad0ecd8d8db1c1d9a6cc0eb4761d96c6cb60f38035ce31d3a36b1b583b1d868dd1ba1d3a21ae713a71b58dac1d8ec26e8dd0e9d100
  decide +kernel

theorem part_llrlrlrrlrrlllrrrllr : start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x767334eb3583999cc6cd66cd86b366c01dec787381b6cd8e70d9b1b600766766c36b6635b00ef38e4d9c6ce003bce07d9b1b807c31d6c6b60f383a6363d871b0d5a6e3369d0e9c4e9c6d63ac1d8e21ad3ce1ca6eb1d60e7100
  decide +kernel

theorem part_llrlrlrrlrrlllrrrll : start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.r.r.r.l.l (by decide +kernel) part_llrlrlrrlrrlllrrrlll part_llrlrlrrlrrlllrrrllr

theorem part_llrlrlrrlrrlllrrrlr : start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x773a3741b2d9c1cb387972395ad0dc6c6c74e8e0771a3cc358f29d46ae700e761ce1b2e9c68d5b3439c0ee8e1d6869b38e70d99b31d3a0d96c6b61b5a36c8639c738738e706cb668d96cd06b4d9b0d9b360db1b60c36799cc6ce607336364d66a3ce06b369d86d3b0366c6e1b363706cd366879c035acd39c1d38da7431d3a363596cc6b4b64366b46b661b63b061bb39c367380d95ab4790d9b4ec369e606cd8d8d9b0d69a6ccd0f3801cd3ad4da1b23e61e4c765d1aba0d96b63a18399e70d1b8ecdc1e98c0d697638b49ec70e34d66b1d8e1acc6cb06ae5693c99a6b3539c364d50763b00
  decide +kernel

theorem part_llrlrlrrlrrlllrrrl : start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.r.r.r.l (by decide +kernel) part_llrlrlrrlrrlllrrrll part_llrlrlrrlrrlllrrrlr

theorem part_llrlrlrrlrrlllrrrrlll : start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.r.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1f38e70e71ce03656a9d3a36b1b580dd3c8f27906e38dc70d99b30db636c03d687966c6ce366c366c6cd80799a36cd8d9b1b36600f9c761d8e0736d636b01f2798793d03671b26ccd91db1b601e3b366c6cd87336366c03ac6d5a733663666ce003ad3668d69b360766c6d81ec760e1ad366b1b358366d36c0d9ce86c1d9b1a6d343b360eb3587583acd9c3666ce0766c6cd81d9b1b360ecd807569b361ad366c0ed8da0f63a1c36b366359b3606db1b606ec760d83b33647668759a8ec1d9b1b361b36366c0ecd8d9b03b358d66cc1da6c01cce718e9d1ad8d6c1d8ec346e370e7460e6738c74e8d6c6d60ec761a371ba1d3a300
  decide +kernel

theorem part_llrlrlrrlrrlllrrrrllr : start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.r.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x763393799cc733981ab4d69ad1b398d9b301ba7474e83666cc6b46e35b1b3601f3360eb3671b386ce36700f4cf186d69b36366c01f3398e6740dad35c359b386b36700dd3a3b1d81b2e4d68e71b36366c03d61d9b38d9c3671b380799a36b366c7339800
  decide +kernel

theorem part_llrlrlrrlrrlllrrrrll : start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.r.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.r.r.r.r.l.l (by decide +kernel) part_llrlrlrrlrrlllrrrrlll part_llrlrlrrlrrlllrrrrllr

theorem part_llrlrlrrlrrlllrrrrlr : start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6d9e63c3cc70e71c76386ad8d5b035a6b46b935c359b386b366c01d66ec798763cc06cd9b36366c366c6cd801b3c71e386b356c6ae06b8d6359ac6b366c359b3600edd8f30ec7a035b66c6cd86cd8d9c00366e33753a0f2746bac7601db746e81b359b36366c366c6cd801d79c3d3a03bb8d86d99b1b3600756a3b0ec63ab5366c356a6b41da6d07a70e0ecb6475a1d68ec0ead4761d666c6ccd83b36074cf3861d53a8ea740e9c569b39c3673835b26b50ec9d4635a6b46d636b0763b08738ad367386e1ad4da874e89ad3a36b1b5a0ec76100
  decide +kernel

theorem part_llrlrlrrlrrlllrrrrl : start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.r.r.r.r.l (by decide +kernel) part_llrlrlrrlrrlllrrrrll part_llrlrlrrlrrlllrrrrlr

theorem part_llrlrlrrlrrlllrrrrrll : start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1b2d6c6d18e673135d1c6b2d69365ad21d8ec39c235aad731ad81b398d6c35a6c6b431ccd365b46cb6835a6cd86b4d9cc1b35a366b41c0f4a6c9b65b326b50e66476d8db0356b4da18db2e8d9741b3635cc366b46cd98303671696d8db0b4c6b4dac760d98d53666cc6d8ec1b3631ce2c1ce2d2ec761698dd8ec1b1a9b33663b1d8366c639c581b58ec0
  decide +kernel

theorem part_llrlrlrrlrrlllrrrrrlr : start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1bb6370db1b80dd3a3a7603f1c67307a71d3037666e06e761cec07cb4733980d9b1ce1b3639c1b336636c6d81ad366c35a6cd8366c6cd831cce6399cc3666cd1b2d9a0d69b346b4d9b06cd8d9b061cce635a6cd8d9cc0d9b1b1ce361b33661aec7603999cc6d368da6d06cd8d9b0d9b1b360d9b1b360f4e806ce39c3671ce0d99b31b63b035a6cd86b4d9b06cd8db06399cc733986cb668d96cd06b4d9b0d69b360d9b1b60c3969b99cc733981ce3639c6c3666cc3763b01ccd8da6d1b4e8366c6cd86cd8d9b06cd8d9b07a7400
  decide +kernel

theorem part_llrlrlrrlrrlllrrrrrl : start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.r.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.r.r.r.r.r.l (by decide +kernel) part_llrlrlrrlrrlllrrrrrll part_llrlrlrrlrrlllrrrrrlr

theorem part_llrlrlrrlrrlllrrrrrr : start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x7ce238b9e1c9d38e9c1b8d366c1d3cc3a7a0ec761d8eb40e75a1cec86e360738ce1cb4ec71d383b1c7638738e703a761cec1b6363a741ad3a373806ce398e9c6e1d3b0e9d80dd1b86cd8d9b039c670d74e3a47638e9399c873b0e760e674e0e9d1e7003b361c6c7a761ce83b360e6670793363b381ab6593d3871a7b1d838d0d5ac9ce34f63a1c683b1d80
  decide +kernel

theorem part_llrlrlrrlrrlllrrrrr : start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.r.r.r.r.r (by decide +kernel) part_llrlrlrrlrrlllrrrrrl part_llrlrlrrlrrlllrrrrrr

theorem part_llrlrlrrlrrlllrrrr : start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.r.r.r.r (by decide +kernel) part_llrlrlrrlrrlllrrrrl part_llrlrlrrlrrlllrrrrr

theorem part_llrlrlrrlrrlllrrr : start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.r.r.r (by decide +kernel) part_llrlrlrrlrrlllrrrl part_llrlrlrrlrrlllrrrr

theorem part_llrlrlrrlrrlllrr : start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.r.r (by decide +kernel) part_llrlrlrrlrrlllrrl part_llrlrlrrlrrlllrrr

theorem part_llrlrlrrlrrlllr : start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.r.r.l.l.l.r (by decide +kernel) part_llrlrlrrlrrlllrl part_llrlrlrrlrrlllrr

theorem part_llrlrlrrlrrllrl : start.l.l.r.l.r.l.r.r.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1cdb0db60e718da6d1cb0d6ce2e51e70ba6d8736c1b4e26b4d68d6a6b406b9c5a3ce1735b0e760e7135a6b474e806ce670d9cce0e5ad49ad69072f18e5e30d69ad1ad6935ad20371b869b4e346b958f25bb0dd839c4da6d1d3a036b1cb71b869d3a3a40d9ac73586b5a4ed20d726b91b4da35ad276403b49e456b5a4d6d23266ad4b69b4731a6cd68e70d1b0d6a5b4da33369b4698e0e9d0d3956b16cda3634e668d1ab52d69b46c69b8d8d11ad6935ad21e4e88d874e8aec9e452d6974e8ccda746631ad2e9d199d3a331873869ad2da7466738d318d6974e8cce7198c36b49e90e946c0f2974aba74531e95b3a3a47a9462d5d2a468
  decide +kernel

theorem part_llrlrlrrlrrllrrl : start.l.l.r.l.r.l.r.r.l.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x74b9c3d28cda6e46cdcc1b361ab59a3b4b0ec70e66d8f06ab671a1ad8eb01ad5cb40eba63a3a4da791e98e8395d94a390f3a339c63d286f2a479235b63a39366b91ad81e1d8b673a1e33b4781b37435b06ce99d3839b1ce700f33a4dc6ce8074b3d28b66d1b3c86cd86ad718f28eca4f19d8e1ab5c61adc63ca06ba81d3a366c7393366e387903caf163d2a0eba8703aba668a56ae94ad6c9d1cc72ec4d73235e2741caea6721d23aba668a3ad9291e50
  decide +kernel

theorem part_llrlrlrrlrrllrrr : start.l.l.r.l.r.l.r.r.l.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1cced2790cda746d68ec1ca39f30672cba747263371b1b8d87331ab4d635c6b0e9c7381b0d72c65ad9c366e1acd835ccc3606b9636a3d1c473376b1d81e70399bd8e0f380ec71a9a72e9346b3670d66cd8366c6cd863b1d86936731ae61b2d9365b21d8ec3621cb4b668d9b361b366c1cd8db09ce326b98d6c396c9ad90e7190369b4d35d2686ce5b21d68eb420f49bd246bc70c755ad9c36361abc99b03671a379871ab5366c6c6d8e89ca9b63a35b26b64396435a733a64d3699d93c86a0735a36b43d1c40f4a974b9c56cd8a635ce2b9c522b56a5b4da32da6d1a68c6b4b69d15b4e8cc61938752eae7149d72a4574ba715d3a324d72ae9c523260
  decide +kernel

theorem part_llrlrlrrlrrllrr : start.l.l.r.l.r.l.r.r.l.r.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.r.r.l.l.r.r (by decide +kernel) part_llrlrlrrlrrllrrl part_llrlrlrrlrrllrrr

theorem part_llrlrlrrlrrllr : start.l.l.r.l.r.l.r.r.l.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.l.r.r.l.l.r (by decide +kernel) part_llrlrlrrlrrllrl part_llrlrlrrlrrllrr

theorem part_llrlrlrrlrrlrllll : start.l.l.r.l.r.l.r.r.l.r.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1d355ca8e9b2adc542
  decide +kernel

theorem part_llrlrlrrlrrlrlllrl : start.l.l.r.l.r.l.r.r.l.r.r.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6ad4b5a6b473866cda3631b0d696b4da39c3369b46e18d83d27a42d5a5ce333626b4b9c6c673186b5a4d6b4868d8d9c6ce1b361b3631ad35a39c37186b1ce8e760d9b8366c6e0e71ace1b361b36360ec6a6d06ce3674366c366c635a6b61b361ce30d63a761d8ec1ce39c1b8dc366c1b38d9d0d9b0d9b1b06e70d3681b2b5336c59b29ab439c56ca66cd8e339c668d5a06b57298d6cad94c26d368d8e4d9a34d9ac6cd8738c6dc364730da6b47386cc7363469acd68d9b4366c636c6cd86e30e60d5a672b53586ad33659ac6b40d6b4c6b569861ce2d0
  decide +kernel
