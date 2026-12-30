module

public import PeakReview.Proofs.MixZ20.Part0032

/-! Mixed root zero, proposed leaf ranks 19061885 through 19083571. Every instruction is checked by kernel reduction. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M0

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrllrlrrllllrrlllrl : start.l.l.r.l.l.r.l.r.r.l.l.l.l.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1b366c366b4368e66ce1d9c1b0d9b1cb661b5a1acd9b0db360d8366cd86cd86c74e361b3636c3635b31d986c0d9b1b361b36366c1b1b38e70d9c738361b34db0da69b360d8d9b1b361b36366c1b41b36366c366c6cd8363969cb46c35a6cd86b4d9b06c6ce366c3671b360d80e5b31cb5a706ccd935a6c6b4d81d3361b4cd69c3699ad36835a71b4c6b4da35a6b40ec66c1b6368db0d70d9d1ad721d3360734e6c369c730d6d38c3671cc6e46c35a6c6d3686b635a35b1b41b2cd69b46d381b36366c3671b360e60d69b361b361b1cb38d86cd9a399cc36b0d9c6ce1ad9c1b00
  decide +kernel

theorem part_llrllrlrrllllrrlllrr : start.l.l.r.l.l.r.l.r.r.l.l.l.l.r.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1b36366c6c6b0ecd8366b361d9b0366c6cd8d8d1d9b06cd9b0ecd80d69ac6b633668d6c66cd075a6b41ad35a35b1ad835a6b46b4d6c0d66b1acd61ad35a35a6b40738d726b43ce06e69b4734da0eb4d68369d1b4e86d4e8dac76606cd8d9b0d69b46b4da0366c6cb64d96c875a6b406b358d6c66cd1ad8b66836b4d6835b1ad1ad3686cd35ac359a6b6606b358d66b0d69ad1ad35a035ad35a1e43734da39a6d075a6b41b4e8e9d0db31d986d98eb0366c6cd1ad368d69b4073396c9ad90eb4da00e5c9cb91b36366c6c3ce0d9b3630d9b1b36361d9b06d9b18366c6cda366c1e46b66c46cd8d9ac6b43b360db36300
  decide +kernel

theorem part_llrllrlrrllllrrlllr : start.l.l.r.l.l.r.l.r.r.l.l.l.l.r.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.l.l.l.l.r.r.l.l.l.r (by decide +kernel) part_llrllrlrrllllrrlllrl part_llrllrlrrllllrrlllrr

theorem part_llrllrlrrllllrrlll : start.l.l.r.l.l.r.l.r.r.l.l.l.l.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.l.l.l.l.r.r.l.l.l (by decide +kernel) part_llrllrlrrllllrrllll part_llrllrlrrllllrrlllr

theorem part_llrllrlrrllllrrllrl : start.l.l.r.l.l.r.l.r.r.l.l.l.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1ba7438
  decide +kernel

theorem part_llrllrlrrllllrrllrrl : start.l.l.r.l.l.r.l.r.r.l.l.l.l.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b36366c366c6cd8363668d9b1b361ad366c1b1b4e8d8366c6cd86ce366c1b1b31b36366c366cd836366839c6738d19b26cd8dc366c7360d8d698738ce718ce4d9b1ce1b3639c1b1b30369b86d86e5a1ac6cda35cc3966d38da7035b06b3670db0d8d4d9ac6d86c6b06cd8d9a36366371b1b361b51acd83999b31b1b26cd8e70d9b0d8d980
  decide +kernel

theorem part_llrllrlrrllllrrllrrr : start.l.l.r.l.l.r.l.r.r.l.l.l.l.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6b4d68d9b1b3618dad35a0d9b1b36366c361d69ad035a6b4738d9c275a6b41b36366c6cd863ad35a03a71cbb13974879c1ab58d5ac35ac6b50d5a9ad46b58d6a06c6b4d68d6c5ad89b62d6c43b4da0d66b46b35a1ad35a359ad06b358d66b0d66b46b35a0374e861ae5c9ae43a356b1ad46b535a86b535a8d6a6d03635a6d1d8b5b13b16b621da6d06b358d99b30d66cd1acd9a0d66b1ab586b358d5ac074c0f176272ec46cd8e71b0b6e2366c6cd8d867366c43671ac5b991b36366c7383366cd880
  decide +kernel

theorem part_llrllrlrrllllrrllrr : start.l.l.r.l.l.r.l.r.r.l.l.l.l.r.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.l.l.l.l.r.r.l.l.r.r (by decide +kernel) part_llrllrlrrllllrrllrrl part_llrllrlrrllllrrllrrr

theorem part_llrllrlrrllllrrllr : start.l.l.r.l.l.r.l.r.r.l.l.l.l.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.l.l.l.l.r.r.l.l.r (by decide +kernel) part_llrllrlrrllllrrllrl part_llrllrlrrllllrrllrr

theorem part_llrllrlrrllllrrll : start.l.l.r.l.l.r.l.r.r.l.l.l.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.l.l.l.l.r.r.l.l (by decide +kernel) part_llrllrlrrllllrrlll part_llrllrlrrllllrrllr

theorem part_llrllrlrrllllrrlrll : start.l.l.r.l.l.r.l.r.r.l.l.l.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1b3a635b0d5b29ab650db1d1ad4d6a0
  decide +kernel

theorem part_llrllrlrrllllrrlrlrlll : start.l.l.r.l.l.r.l.r.r.l.l.l.l.r.r.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1b36635b0d69ad0d99ccc6cd986cd8d6c0d6a6b4731acd4d6b0d9b40da6c6cd8738e6c1ad439c69b38d86cce71a1b358d9b06cd8d8d9b1b0e666cd8d83666cc6b36606b4d5a8d9b0d69ab51b35a06b4d68d9b0d69b46d360d9c66d368c0d6c6d1b4d86b635a35a6d06d38cd6c6b46d381b363670e71ce0da1b366366c35b1ad0d99ccc6cd986cd6366c0d6a6b47386b358d9ac35a6b40da6c6cd86cd8d9b06ae580
  decide +kernel

theorem part_llrllrlrrllllrrlrlrllr : start.l.l.r.l.l.r.l.r.r.l.l.l.l.r.r.l.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x6ccd98d6cc3666cc6cd9839789cb91b336c6399b30359ac6ccd61acd6366b06b358d99ac359a9acd603b361c72ce5835b1a6b6361b337186cd8d8d9b1b83666cd8d81d8cec639762366c71b36361b8cd9b1c06ccd98d66b0d99b31acd60d99b31acd61b2d98d66b301d69b43c8da71b4e1b4e369b00d69ad1ad8d686b4d68d731ad06b635a35b1ad0d9b31ad1b36635a07670cd86b98d68d99b31ad835c9ad1b336635cc0d9a9ad1acd4d6c1acd6366c359ac6cd603b361c6d80
  decide +kernel

theorem part_llrllrlrrllllrrlrlrll : start.l.l.r.l.l.r.l.r.r.l.l.l.l.r.r.l.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.l.l.l.l.r.r.l.r.l.r.l.l (by decide +kernel) part_llrllrlrrllllrrlrlrlll part_llrllrlrrllllrrlrlrllr

theorem part_llrllrlrrllllrrlrlrlr : start.l.l.r.l.l.r.l.r.r.l.l.l.l.r.r.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1b3635b0d6c6b4399b31b361b36635b035a6d1b386b35366c35a9ad0366c6cd86b66c1ace5a0d9b46cd86cda366c1ce33671b0d99b30d9a6cd8d86ccd9a06b4d68da6c399c9ab51ae4d5a81b4d8d69b4396b4da0da6731ad38da700da66d361ad3635a6d06b35a6c6cc1b36366c36cd836706b3635b1b0d9b1ad1b3635a0d99c9ad368d69b0366c6cd86d9b06cd80d69b46c6cd8d6c369b06b6711b36366c366c6cd835a1b3635b0d9c3666cc6b3661ad8d68365b3630d9b86cd86d368d9b06b941b3636369b1cc368d9b1ce1b3636706c371b1b1b358d6c369b06b67186e370d9b0d9b1b360d680
  decide +kernel

theorem part_llrllrlrrllllrrlrlrl : start.l.l.r.l.l.r.l.r.r.l.l.l.l.r.r.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.l.l.l.l.r.r.l.r.l.r.l (by decide +kernel) part_llrllrlrrllllrrlrlrll part_llrllrlrrllllrrlrlrlr

theorem part_llrllrlrrllllrrlrlrr : start.l.l.r.l.l.r.l.r.r.l.l.l.l.r.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1ad36366c731ce0dad4d68359b1acd98d9b06ad96c9ab640d9b1b363639b0769b06cd3666b0eb4da0366c6ccd98d666cc1d9b06b4da35a6b4369b46d36836731b361b36369b406cd8d69ad0ecd81b3669b360ecd8369b1b4da1b4d8e9d06ccdc63666cc366c6cd80d9b1ad35a1d9b01acd68d6c66cc6b6336683b4d6835a6b46b4d686b4da35a6b41b36366c35a6d1ad35a0366c6b4d721d9b036cd8da6d0766b41b4da369d0e9d1b4e8366cc6cd86d368d69b406cd8d6a6cb643ad35a00f3176a6c272f246e36366c730ed83671b3630f1b61cf06cd8dc6c1e6c1ad4da8e71ce18366c6cd8d876706d9b186e36366c7383b360d9c6e36300
  decide +kernel

theorem part_llrllrlrrllllrrlrlr : start.l.l.r.l.l.r.l.r.r.l.l.l.l.r.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.l.l.l.l.r.r.l.r.l.r (by decide +kernel) part_llrllrlrrllllrrlrlrl part_llrllrlrrllllrrlrlrr

theorem part_llrllrlrrllllrrlrl : start.l.l.r.l.l.r.l.r.r.l.l.l.l.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.l.l.l.l.r.r.l.r.l (by decide +kernel) part_llrllrlrrllllrrlrll part_llrllrlrrllllrrlrlr

theorem part_llrllrlrrllllrrlrrl : start.l.l.r.l.l.r.l.r.r.l.l.l.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6d38e9d0d8
  decide +kernel

theorem part_llrllrlrrllllrrlrrrl : start.l.l.r.l.l.r.l.r.r.l.l.l.l.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b36366c369c730d6d38d0e5a71b0da6c6d361ad8d68d69b41cb35b1b46d381b36366c36cd835a0d9b1b361b3639b06d1b38d86cd8d9b0e9a6cd8372c39c7386e706c0d9b1ccd871ad2738d8da6c730da8d9c66ce318738d371b0e364d9b1b1cd8d86c7333963035a6d1ad361ad368d69ad06b4d68da6c35a6b46b4d681ccd86b98d68d6c6b435c9ad1ae635a0d9b31ad86b635a1b358d9ac35ac6b40f319ad073398d99b38369c69ad368da6c0d6c35a6c6d386b4d8d69b41ad368da70d6c6b46b4d681d33606ce398da6c730d5ce30d98d69b46d361ad8d68d69b41b4e335a6b47381ce336360d9b1ccc6e51b31b38e6369b1b38356d38c39669b00
  decide +kernel

theorem part_llrllrlrrllllrrlrrrr : start.l.l.r.l.l.r.l.r.r.l.l.l.l.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b36366c6c6c3b360d9b1b3636361da6c0d9b1b363631b66b41b36366c6c6c3b3580d9b1b2d9396c8766c1acd6359ac366d1acd6835a6b61b36366c0731b36365b26b4b5a60ecd8359ad1acd686d368d69ad06cd8d9b0d9b1b3680e66b4d68706cda396d272da43b360d66b1acd61ab58d5ac1ad8d6c35b1ad6039369ad1ad8b5b18d6c5ad8c1d9b06b35a359ad0d69ad1ad35a0d9b1acd61ad35a359ad01b5a74380e5c9cb91b36366c6c336c8d9b1b36361d1b6710d9b1b363619b646cd8d9b1b0e373880
  decide +kernel

theorem part_llrllrlrrllllrrlrrr : start.l.l.r.l.l.r.l.r.r.l.l.l.l.r.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.l.l.l.l.r.r.l.r.r.r (by decide +kernel) part_llrllrlrrllllrrlrrrl part_llrllrlrrllllrrlrrrr

theorem part_llrllrlrrllllrrlrr : start.l.l.r.l.l.r.l.r.r.l.l.l.l.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.l.l.l.l.r.r.l.r.r (by decide +kernel) part_llrllrlrrllllrrlrrl part_llrllrlrrllllrrlrrr

theorem part_llrllrlrrllllrrlr : start.l.l.r.l.l.r.l.r.r.l.l.l.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.l.l.l.l.r.r.l.r (by decide +kernel) part_llrllrlrrllllrrlrl part_llrllrlrrllllrrlrr

theorem part_llrllrlrrllllrrl : start.l.l.r.l.l.r.l.r.r.l.l.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.l.l.l.l.r.r.l (by decide +kernel) part_llrllrlrrllllrrll part_llrllrlrrllllrrlr

theorem part_llrllrlrrllllrrrl : start.l.l.r.l.l.r.l.r.r.l.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x7336399b0e66c73360d98d6cc9b46d53a1ad64e8da9d06cd8d9b0d9b1b3606d3839c6cd86cd86cc7339ad0e66d35728399b1ccd8390e66c6cdc1ccd8d706b4d86d4e369c36a71b4e0d9ad1b35a1b3639c0d9b1b606cd8d9b0d9cc366c399ad4d5b2874e35729b2b6641ccdb0e673606b63680
  decide +kernel

theorem part_llrllrlrrllllrrrrl : start.l.l.r.l.l.r.l.r.r.l.l.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6b664ed30d9c66cd8c6cd8d366c720db32759c1accd69a35a69b363640e66d356ca1ce35a9ab650399cc6cd83665cb64c6d339c6c46cd2d99b38635a6c73c37086d63ca35a6d9906cb4cd99a63671b3619cd8d8d9b0c359a66cd34d1b3636363671b1ac6b40d69b4cda61b358da672d301b4e369c399ce0356c9b32d9b1a1ad8b59c6cd6074d696cd839b6074da8d996d43a6b51acb681b3635a1ad368e71b84ead4d683669cd1b31b34d9a36706b4d68d9c35a6cd1b3603569ad1d8f0e709d5a9ad41ad8d8d9b0d6c6b46cd835a6b46cd86b635a366c035b3276986cd8b66c6366c66e36341b2d9b13ad360d9b19b36346cd8d35a6c720399d31b3980
  decide +kernel

theorem part_llrllrlrrllllrrrrr : start.l.l.r.l.l.r.l.r.r.l.l.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x73a356a6ccb6710ea7661b2b664d9b19ccd8d0399b61cce6b50366c6d0d6ccc6b9472b6698d96cd886b664da36cb1d06b6397266b4c35a672cc6ccdc70cd99b3860d9ad1ad35a06ce635b035b326cad9c61b362d99b21b2d993665b3630d9b16ccd9981ce3665d0e6d46ccb6a06b4da1b4e366c4eb4d839b1b1c9b36346d3634d9b1835a6c738d89d69ad06cd8dc364d9b1b86cc3669b4731ad35b0e603a9d1b2b65366c5b3621b653b236716ce26cd8b66c6035b1b40
  decide +kernel

theorem part_llrllrlrrllllrrrr : start.l.l.r.l.l.r.l.r.r.l.l.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.l.l.l.l.r.r.r.r (by decide +kernel) part_llrllrlrrllllrrrrl part_llrllrlrrllllrrrrr

theorem part_llrllrlrrllllrrr : start.l.l.r.l.l.r.l.r.r.l.l.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.l.l.l.l.r.r.r (by decide +kernel) part_llrllrlrrllllrrrl part_llrllrlrrllllrrrr

theorem part_llrllrlrrllllrr : start.l.l.r.l.l.r.l.r.r.l.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.l.l.l.l.r.r (by decide +kernel) part_llrllrlrrllllrrl part_llrllrlrrllllrrr

theorem part_llrllrlrrllllr : start.l.l.r.l.l.r.l.r.r.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.l.l.l.l.r (by decide +kernel) part_llrllrlrrllllrl part_llrllrlrrllllrr

theorem part_llrllrlrrllll : start.l.l.r.l.l.r.l.r.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.l.l.l.l (by decide +kernel) part_llrllrlrrlllll part_llrllrlrrllllr

theorem part_llrllrlrrlllrlll : start.l.l.r.l.l.r.l.r.r.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6d368b4d6c9ad916a2d96b526cb6917389ad2d5a9365ab48cd726d113a715ad35a2d172d935c8b5365b26b645b4e230c
  decide +kernel

theorem part_llrllrlrrlllrllr : start.l.l.r.l.l.r.l.r.r.l.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1ad3568e36717326ce2e646d0d6b19ad3568e0e4da96ad626cb5a9139969ad1ab586cd8b64d68d5ac1ad35a36a365a6b46b5066ad4cd66b1c3596ad4c30da366c5b3626cd8b66c46d1b362d9b1366c5b362361ccb993671732368d9b16cd89b362d9c46b506cd86cb4d968b66c5a6cd8b644d66ad1732d3996a30e46cd8b6713573235ac366c5b362732d9c46b43996a6b46ad686ccb9935a8d66b40d93569ad1c6ce2d39968c6b4d638d5a6b46c1b381b4365b4c6b645cb64d7226ce359ac6d0d99b382d96c9ad911ad46b4d68e356a6cb646d0d99b35a3834d6a5acd5a31b2da44d69ad1ad46ad35a356ac1acd368d69b46b5066ad335a6b1c365acc30d5ac0c
  decide +kernel

theorem part_llrllrlrrlllrll : start.l.l.r.l.l.r.l.r.r.l.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.l.l.l.r.l.l (by decide +kernel) part_llrllrlrrlllrlll part_llrllrlrrlllrllr

theorem part_llrllrlrrlllrlr : start.l.l.r.l.l.r.l.r.r.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1b2da4d722d726c4d6b19acd5a31b2dac619cb6935b22335ad16cd5a89b2da61d26cb6b1397231ab4d9c5cc8e36719cc9b363366c470d66ad1c6ad3665cc8d83670d5ac5ab4e71689b4b56ad11a18d9969cb9368b69c471ae4e2da64da66d68e1cb9172da4dc88da0e4d5ce296e4da2cd6c9ad91689ad4b55b938b444
  decide +kernel

theorem part_llrllrlrrlllrl : start.l.l.r.l.l.r.l.r.r.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.l.l.l.r.l (by decide +kernel) part_llrllrlrrlllrll part_llrllrlrrlllrlr

theorem part_llrllrlrrlllrrl : start.l.l.r.l.l.r.l.r.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b4cd6a74366d30d66d1ad35a1b3359ad04dae4d6835b389d1ab66c4e86b538d6cc9d06cb5a35a365ab46cb90d6d1ad1cb5a35a0e46e99d31d2e980d6c6c6ce635b09d69b0733a70d9b0d9b46b35a1b39c136b935a035b2733591ae4d6c86cb64d5b235b26b641b2d99365b235a6b46d35a069b4cd66c635b389d1b38d8e66360e66b4c6d339c66cc60d9972d3a26ccb6711ad3359b1b0d65ad8c0d999b33631b32d9c61ad93a5acc35b274b640d1ad35b2369ad0d6c9ad46b93a0d5b26b646b68d6d034e66d274cd66c61ad9399b21b2d9c4d96cc8d96b4c72d906ccb664d973235a6b646b4d6c81a0
  decide +kernel

theorem part_llrllrlrrlllrrrll : start.l.l.r.l.l.r.l.r.r.l.l.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6ce98d6c365ad89ad90d6c6d636a0d999b331aad9987526ccb666365b330d5aa6b5034d7271ad368d6c4ed3a06d38e9c6c9e607335a2eb4e866b4da3a70da7474c1a35ad16e9d0ce9d1a74e30c1b93a39672cba1acd9701b3638d3671ce1b38e61b1b30d9a669ccd8e58d8d43656b4cc72b5a660d9a6c69b8d8e68da351b363359b1b1a1b3335a71a36666b4cd01b0
  decide +kernel

theorem part_llrllrlrrlllrrrlr : start.l.l.r.l.l.r.l.r.r.l.l.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1ccd69c366d30d716cd689b2d6c436b358d5ac0d999ad38d1b3335a6686b94f286ce335a6d18d999b38c356cb1ab6580d8d9b1b276706cd8d9b1b13b360738d93cc366b4738d89b66b4075a743369d1c9b4e8e4339c72e4e5c87986b58d6b0d69ad0d69ad1b4da068f499ccce5866d726b90e35a9ad46d3a1ad35a369d0341cb935c8d65d1b3639c62db21b2ce71b16d901ce36366c36366366c7361b361b46cd83999b31b1b31b3639c366c6e0d8d9835a59b33663346cad5b319a0d9b1ad1cae661a6cce6369c6d38369c726b4da36703586b36368d366c6d86b699c86b06b4e336672c6d1c8d999acd8d8d01b0
  decide +kernel

theorem part_llrllrlrrlllrrrl : start.l.l.r.l.l.r.l.r.r.l.l.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.l.l.l.r.r.r.l (by decide +kernel) part_llrllrlrrlllrrrll part_llrllrlrrlllrrrlr

theorem part_llrllrlrrlllrrrr : start.l.l.r.l.l.r.l.r.r.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b4cd68da71b360e66c74ce60e4d69c6b53686d335a6d06b4d9ac366b606366b1ce3570738d9b0726cda8da66b35a0d9b1ccda830da71b356873369cad941b4e3670e67381b4e1ad99368d6cc9b4365ac9b91ad993720d66b46b4e6686cd8d9ad0369c1cda3665b436a6ae51b362e5a8366b1b3570369c369c72b539c5cc872e53b30d9b19b389b363366c606d38d9ab43a71ab4d9973206cc0d9b1ccd86b35b05ccd69c3674c366b46cd826ce635b0b5b1b361acd68474cd8e66c366c73360d356c9d1ad9936c86d38d6a741b36366c366cd818e67386cd8674cd8e99cd8366c73360c0
  decide +kernel

theorem part_llrllrlrrlllrrr : start.l.l.r.l.l.r.l.r.r.l.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.l.l.l.r.r.r (by decide +kernel) part_llrllrlrrlllrrrl part_llrllrlrrlllrrrr

theorem part_llrllrlrrlllrr : start.l.l.r.l.l.r.l.r.r.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.l.l.l.r.r (by decide +kernel) part_llrllrlrrlllrrl part_llrllrlrrlllrrr

theorem part_llrllrlrrlllr : start.l.l.r.l.l.r.l.r.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.l.l.l.r (by decide +kernel) part_llrllrlrrlllrl part_llrllrlrrlllrr

theorem part_llrllrlrrlll : start.l.l.r.l.l.r.l.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.l.l.l (by decide +kernel) part_llrllrlrrllll part_llrllrlrrlllr

theorem part_llrllrlrrllrllll : start.l.l.r.l.l.r.l.r.r.l.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6cb5a356a5ad23639365b361ab4b5a46cd86d88b56a5ab49cb4ae59ac46d86ad2d6935a56b35236c1356b16cd89acd68b5a6b446ce1b35a26b352d6935a6b45ad35a2366c35a6cb5a445ccd8b969ac3969cb45b3638d9c2369b43674ba44d9b16b3586b4d68b671b11b4da1ad68d696b2308e70
  decide +kernel

theorem part_llrllrlrrllrlllrl : start.l.l.r.l.l.r.l.r.r.l.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6ad935a8
  decide +kernel

theorem part_llrllrlrrllrlllrrl : start.l.l.r.l.l.r.l.r.r.l.l.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6d33a63a5d238da6d1b361b0d6c66b631ad8cd6c61c6d33698e9748e0d5b26b50e5a72d16ce3989b62e4db1722da67274b911ad936835c9b1b1b3361b62db13748d8e5c9b46c1b3635a1ad35a2d9b18e97272d172e4d688d6a6d038d69ad86cd86c6b64d686d2da4e5c8d8d69b361b361b06ad935a86b636366c2d96c9ad0da5b49cb916cd8d9b0da6d08d96c9ad906ccd369b0dc9c6c6e3360d6c6d0d9c6c66b4da1cb4d68cd9b1b186ad936a070
  decide +kernel

theorem part_llrllrlrrllrlllrrr : start.l.l.r.l.l.r.l.r.r.l.l.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1b38d8d8d69ad0da6749d2e466b636c39b0d8356c9ad4366c5ad35a1cb4d68b667311ad935b20da6c6ce1b938cd9986b63686cd2d66c35a6b45b36235a9b40b6c5b3626b646c72d9b1368d86cd8d9b0dad83363696cd89ad91b07362d9365c8b66c5c9b362e44d9b1b1b8d86c5b362d9b1366c5ce221b4cb6a6c36659b4cc35a6d16b93626ce362cd96c9b4604
  decide +kernel

theorem part_llrllrlrrllrlllrr : start.l.l.r.l.l.r.l.r.r.l.l.r.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.l.l.r.l.l.l.r.r (by decide +kernel) part_llrllrlrrllrlllrrl part_llrllrlrrllrlllrrr

theorem part_llrllrlrrllrlllr : start.l.l.r.l.l.r.l.r.r.l.l.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.l.l.r.l.l.l.r (by decide +kernel) part_llrllrlrrllrlllrl part_llrllrlrrllrlllrr

theorem part_llrllrlrrllrlll : start.l.l.r.l.l.r.l.r.r.l.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.l.l.r.l.l.l (by decide +kernel) part_llrllrlrrllrllll part_llrllrlrrllrlllr

theorem part_llrllrlrrllrllrl : start.l.l.r.l.l.r.l.r.r.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6e8e5d2334e5ad1b4b5a4668b5a96ad49ad2b572919ab52d5a93972572ce588e1365b49b4b5a919a6b52d69356a5ab588e70dc45ad2e59cb0d66b45b339c623a743c4e66cc5b2d39686b4d68b9b1c6cd8e11b4da1b6888c
  decide +kernel

theorem part_llrllrlrrllrllrrl : start.l.l.r.l.l.r.l.r.r.l.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6cb95a64d96c8
  decide +kernel

theorem part_llrllrlrrllrllrrrl : start.l.l.r.l.l.r.l.r.r.l.l.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6b634d98d6c69b4c2d9ac6cd86cd6366b063666cc6cd8d8d6c616b4d36635b1a6b6342365b26ad90d69cb45b336c626b4d968b65a6cce446b64d6c835b19b631b4cda619b358d9ac366c6cd8386cd8d366c635b19ad8c335b19ad8c6d8cdb1861b2d935b21ccd399a2db1c6d8e136c669b633916d33936c67308d6c9ad40b66c6cd86cd8d9b05b362d9b135b16cd886b4cd698d6c66b630b66c6cd86cd8d9b061b2d9b1365b21b3636366c6e0b66c5ce26cd8b9b10d969b633645b36366366c6cd82365acd89b2d906cd8d9b0d9b1b360cd96b49b2d90d6c66b631b6336c619b36366c366c6cd830d96c9ab64366c7361b3636c16cd8b9b1365b21ad8cd98db19b22d9b1b361b36366c11b2d9356c818
  decide +kernel

theorem part_llrllrlrrllrllrrrr : start.l.l.r.l.l.r.l.r.r.l.l.r.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b3636366c6d82d9b16c9b62d90d6c69b31ad8cd985b358d9b0d9ac6cd608d96ad26cb64366c5ad39686b35a2d99b8c46b64d6c8366c6c6d8d866cb9365a1b633698db19d30b66b1b3586cd6366c186cb64d96c873362d69ad0e5a72d16d8e36708d6c9ad902d9b16cd89b362d9b119b363369b18d9b16cd8c361b36366c366c6cd8363366c5b3626cd8b66c46c1b362d9366c5b88b66c66d89b36336c44d9b1b1b3639c1b16cd8b66c4d9b16cd8886cd8b66c4d9b16cd88e366c5b3626cd8b66c46c366c6cd86cd8d9b06c71b362d9b1366c5b362360d9b16e26cd8b645b36336c4d9b16d226cd8e6c366c6d8362d9b16cd89b362d9b1104
  decide +kernel

theorem part_llrllrlrrllrllrrr : start.l.l.r.l.l.r.l.r.r.l.l.r.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.l.l.r.l.l.r.r.r (by decide +kernel) part_llrllrlrrllrllrrrl part_llrllrlrrllrllrrrr

theorem part_llrllrlrrllrllrr : start.l.l.r.l.l.r.l.r.r.l.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.l.l.r.l.l.r.r (by decide +kernel) part_llrllrlrrllrllrrl part_llrllrlrrllrllrrr

theorem part_llrllrlrrllrllr : start.l.l.r.l.l.r.l.r.r.l.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.l.l.r.l.l.r (by decide +kernel) part_llrllrlrrllrllrl part_llrllrlrrllrllrr

theorem part_llrllrlrrllrll : start.l.l.r.l.l.r.l.r.r.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.l.l.r.l.l (by decide +kernel) part_llrllrlrrllrlll part_llrllrlrrllrllr

theorem part_llrllrlrrllrlrllll : start.l.l.r.l.l.r.l.r.r.l.l.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x75399ce863d0d69ad1b386cd68e706cd8cd9b1b0372b9c899ad35a366c366c6c366c66cd8c0d5a9ab51ce8d9d831d9b446b4d5a35a6b4359ad1b35a0d9c7386e606d58e9cc763b07383d435a6b46cd86b4d68d9b06cd634d69ad1b38039c74e86b35a359ad074d9b069cb39c8eb1b360dad8391b4e8da6d435a6b46b4d68359ad1b8e70393b1d1b663b06ad356a366c6cd981d6399d381c86cd8cd39636c666b0d6c669ac6d8b358359ad871b631acd68cdc46b3586cd9b0e36636c58d9b34669cb00e9731e46b5b1386cd8ec70dad8398d6c5b8c76c41b66c4b6c5a6d2d0f4972cd60e5b3625b3638d9b1c3586d9b12d9b19c9ad8b4035a6b46b535a870
  decide +kernel

theorem part_llrllrlrrllrlrlllr : start.l.l.r.l.l.r.l.r.r.l.l.r.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x6b4d68dc6c4f32366d1b361b36366c1b30d69ad4738e709d6c46d35a398d9b18d9b19b3630369b46cd89d1b36366c366c6cd83586b4d68e71cd84ece235a6b51b4da1b4da366c1acd80dc6e1ce361b366c174e8e9d0da6b46cd835b1b360d1b36399cc36cd82e7473a1b4da369b41b4e366c1a1ce334d99a35a366b4669b368cd1acd836669b346b46d368e366369c66c359b00d9b1b1cd9b069ad8d8db60e46cd8d8dcc34d9b1ccc7366c1a1ad9c4b719b31b0d6cd896b62d36c5a0d73899acd8d86b66c4e366c6c6ce31b00e7198
  decide +kernel

theorem part_llrllrlrrllrlrlll : start.l.l.r.l.l.r.l.r.r.l.l.r.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.l.l.r.l.r.l.l.l (by decide +kernel) part_llrllrlrrllrlrllll part_llrllrlrrllrlrlllr
