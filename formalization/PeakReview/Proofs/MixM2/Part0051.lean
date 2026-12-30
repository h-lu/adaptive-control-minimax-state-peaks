module

public import PeakReview.Proofs.MixM2.Part0050

/-! Mixed root 2, leaves 898120 through 914602 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M2

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_rlrrlrrllll : start.r.l.r.r.l.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6cd8d5b26b64366c6b64d68366c6cb64d96c86d36365b26cb640d9b1ad3686cd8da6c1b36365c9ad0d9b1ad935a03b1c5b63b09ce2ec7611cccd98d9b19ce30d99b31b363399826cb9c4d97388d9c6ccd86cd8d99b3046d9c36c2d6cd86b66c136c7616d637308d9b19b3631b3634d9b186cd8cd9b18d9b1a6cd8d04ec7616e70db09d8e8b6c7611b363398d9b19b30e719b31b3634d9b1821ccbb1c4e65ce23666cc7333661acd8d99b304d97326cb646ce3666b0d9c6ccd830ec761763b09d8e8ba7446cd8cd9c6366c69b363436666cc6b3359a09d38bb1d84e7174e23666cc6ce34e6686ccd98d9a6cd040
  decide +kernel

theorem part_rlrrlrrlllrll : start.r.l.r.r.l.r.r.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6e70ec2db361b6704ec7617663b08e67387339c1b363366c61ae635cc36719b38c13b1d85d8ec27638bb1d847339c366366c66cd8c35b1ad86ce3399823ac7585d3a2763b0b711b363366c635a66cd3436699b34c6ccd9826d8ec2ec7613b1d85ce2366c66cd8c6cd34d9a686cd8cd9b18d99acc10
  decide +kernel

theorem part_rlrrlrrlllrlr : start.r.l.r.r.l.r.r.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1b366c35b360b66cd86cd9b04d6cd86e705b366c35b3608d9b19b38c6cd8cd9b18738d9b0e718d9b19b36304db1d85ad9b0dcc2763b0b7387611b38cd9c6366c66cd8c39c6738c6cd8cd9b182366cd86cd9b05b668db3426d9b0db360bb1d846cd8cd9b18d9b1a6cd8d4366c66cd8c6cd8d366c6826cd9b0d6cd82db346b66c136cd86d9c1758dac2366c66cd8c6cd8d4d9b1a1b363366c6366c69b363410
  decide +kernel

theorem part_rlrrlrrlllrl : start.r.l.r.r.l.r.r.l.l.l.r.l.ok :=
  Work.join start.r.l.r.r.l.r.r.l.l.l.r.l (by decide +kernel) part_rlrrlrrlllrll part_rlrrlrrlllrlr

theorem part_rlrrlrrlllrr : start.r.l.r.r.l.r.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x6cd8d97326cb64366c6cb64d96c8366c738b64d9686cd8e65b26cb640d9b1b2d9356a1b3635b26b41b36359b0d9b1b2d3580
  decide +kernel

theorem part_rlrrlrrlllr : start.r.l.r.r.l.r.r.l.l.l.r.ok :=
  Work.join start.r.l.r.r.l.r.r.l.l.l.r (by decide +kernel) part_rlrrlrrlllrl part_rlrrlrrlllrr

theorem part_rlrrlrrlll : start.r.l.r.r.l.r.r.l.l.l.ok :=
  Work.join start.r.l.r.r.l.r.r.l.l.l (by decide +kernel) part_rlrrlrrllll part_rlrrlrrlllr

theorem part_rlrrlrrllr : start.r.l.r.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1b36366c366c6cd8366c6ad935b21b3635a9b40d9b1b361b36366c1b3635a9b4366c6d360366c6a6cd8d1b2dcc76135b63b08d6b636c1ba741365d8e26bb1c46db1b60f3821b3636366c70dce26d91d8ec31b9c4db23b1d860366c6cd86cd8d9b06cd8da6c366c6cd81b36366c366c6cd8366c6cd86cd8d9b01b3634d9b1a357326b646e9c3ce09b64da8db3610d9b19b3631b64db23b1d8636a6d4763880
  decide +kernel

theorem part_rlrrlrrll : start.r.l.r.r.l.r.r.l.l.ok :=
  Work.join start.r.l.r.r.l.r.r.l.l (by decide +kernel) part_rlrrlrrlll part_rlrrlrrllr

theorem part_rlrrlrrlrll : start.r.l.r.r.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6d368d9ab64366c6cd8356a6cb646cd97321b35a8d9ab50366c6cb64d96c86cd8d6a6b641ad935a39c5d389b2e710d6c9b46cb64d97320366ad466cc6cd5a8cd98732dc713b1c5b63b08db19b1b3633661356a6cb991ad48e6c6c5b3636c26cd9b0dce0b66cd86cd9b046cd8cd98d9b19b309ab5371c5b36388e56ca40
  decide +kernel

theorem part_rlrrlrrlrlrl : start.r.l.r.r.l.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1b3636c2d9b1cd84e71b361b366c16cd8d9b0d9c6cd823666cc6ccd984d9b638b9b1b846366c6cd85b36366c26cd8d9b0d9b1b360b669b361b36366c11b33663666cc26cd6c6c6d85b34d8d6c230d9b361b366c16cd8d9b0e66cd826cd9b0d9b360b99b361b366c11b363366c6366c66cd8c366c66cd8c6cd8cd9b1826b9c36c2d9b361b366c137386d85b366c35b3823666cc6cd8cdb186ccd98d9b19b363046cd366c3669b360b66cd86cd9b04d66cd86cd9b05ad9b0d9b3608d9b19b3631b35a34d9b186cd8cd9b18d9b1b26cd8d04e66cd86cd9b05acd9b0d66cd826cd9b0d9b360b66cd86cd9b046ccd98d9b19b3630d99b31b3634d9b1820
  decide +kernel

theorem part_rlrrlrrlrlrr : start.r.l.r.r.l.r.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6ad935b23b1c5b63c27638bb1d8435b26d1b2e64d97388365b26cb91b668db0b6c6d84db1d85d8ec21b2d9365b23996cc9d8ec2ec761035a9b4738bb1d139974e21b4d8d97389b2e641acd8ec7617389ce2dc43569ac7638ba744e7173880
  decide +kernel

theorem part_rlrrlrrlrlr : start.r.l.r.r.l.r.r.l.r.l.r.ok :=
  Work.join start.r.l.r.r.l.r.r.l.r.l.r (by decide +kernel) part_rlrrlrrlrlrl part_rlrrlrrlrlrr

theorem part_rlrrlrrlrl : start.r.l.r.r.l.r.r.l.r.l.ok :=
  Work.join start.r.l.r.r.l.r.r.l.r.l (by decide +kernel) part_rlrrlrrlrll part_rlrrlrrlrlr

theorem part_rlrrlrrlrr : start.r.l.r.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1b36369b4366c6cd8369b1b2e64d97321b3635a9ad90366c6d3686cd8d9b06cd8d96c9b2d90d9b1ad935a80da6d1a6cd8c732db1c4ec716cd9b0dce08d9ce344d9ab99186d36364d9b1a3a716cd9b0dce09b2d7386d846ce71ce1b38366ce70d9ce026cbb1d84d976388d69b38dc6c10366c6cd8738e6c1b36366d0d9b1b3606cd8d9b0d9b1b360d9b1b4da1b36366c06cd8cd98d9b519b30d9b19b3631ab64d5cc8dcc4d9b5180
  decide +kernel

theorem part_rlrrlrrlr : start.r.l.r.r.l.r.r.l.r.ok :=
  Work.join start.r.l.r.r.l.r.r.l.r (by decide +kernel) part_rlrrlrrlrl part_rlrrlrrlrr

theorem part_rlrrlrrl : start.r.l.r.r.l.r.r.l.ok :=
  Work.join start.r.l.r.r.l.r.r.l (by decide +kernel) part_rlrrlrrll part_rlrrlrrlr

theorem part_rlrrlrrrl : start.r.l.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b0d9b1b360d9b1b361b361b36366c0d9b1b361b361b36366c1b36366c366c366c6cd80d9b1b361b36366c1b36366c366c6cd81b36366c366c6cd8366c6cd86cd8d9b00d9b1b361b36366c1b36366c366c6cd81b36366c366c6cd8366c6cd86cd8d9b01b36366c366c6cd8366c6cd86cd8d9b0366c6cd86cd8d9b06cd8d9b0d9b1b3600d9b1b361b361b36366c1b363670d9b0db1b1b3606cd8d9c366c366c6cd8399a6cd86cd8d9b01b36366c366c6cd8366c6cd86cd8d9b0366c6cd86cd8d9b06cd8d9b0d9b1b3601b36366c366c6cd836c6c6cd86d8d8d9b0366c6cd86cd8d9b06cd8d9b0d9b1b360366c6cd86cd8d9b06cd8d9b0d9b1b3606cd8d9b0d9b1b360d9b1b361b36366c00
  decide +kernel

theorem part_rlrrlrrrrl : start.r.l.r.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b36366c366c3669b361b360d66cc6cd86b66366c0d9b1b361b361b636366c1b36366c366c3669b361b360366c6cd86cd8d9b06cd8d9b0d9b1b3606cd8d9b0d9b1b360d9b1b361b36366c0366cd86cd86d6366c1b6366c36c6cd81b636366c36c6c6cd83666cd86cd86ccd9b0d9b01b36366c366c6cd8366c6cd86cd8d9b0366c6cd86cd8d9b06cd8d9b0d9b1b3600
  decide +kernel

theorem part_rlrrlrrrrr : start.r.l.r.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6d8d9b0d9b0d9b1b360d9b1b361b361b636366c0d9b1b361b361b36366c1b36366c366c366c6cd80d9b1b361b36366c1b36366c366c6cd81b36366c366c6cd8366c6cd86cd8d9b00d9b1b361b636c1b4d8d9b0db1b3606cd8d9b0d9b1b360d9b1b361b36366c06cd8d9b0db1cd8366c6cd86cd8d9b0366c6cd86cd8d9b06cd8d9b0d9b1b3600
  decide +kernel

theorem part_rlrrlrrrr : start.r.l.r.r.l.r.r.r.r.ok :=
  Work.join start.r.l.r.r.l.r.r.r.r (by decide +kernel) part_rlrrlrrrrl part_rlrrlrrrrr

theorem part_rlrrlrrr : start.r.l.r.r.l.r.r.r.ok :=
  Work.join start.r.l.r.r.l.r.r.r (by decide +kernel) part_rlrrlrrrl part_rlrrlrrrr

theorem part_rlrrlrr : start.r.l.r.r.l.r.r.ok :=
  Work.join start.r.l.r.r.l.r.r (by decide +kernel) part_rlrrlrrl part_rlrrlrrr

theorem part_rlrrlr : start.r.l.r.r.l.r.ok :=
  Work.join start.r.l.r.r.l.r (by decide +kernel) part_rlrrlrl part_rlrrlrr

theorem part_rlrrl : start.r.l.r.r.l.ok :=
  Work.join start.r.l.r.r.l (by decide +kernel) part_rlrrll part_rlrrlr

theorem part_rlrrrll : start.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1b63398e6cd86d8738366c6cd86cd8d86cd366c35b036669ab4355b4cd1c3656ca56cad28
  decide +kernel

theorem part_rlrrrlr : start.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1b36363666c366b46cd9a1ad8db0366c6c6cd86cd8d8d9b0366c6c6d31ab50e65d389b34d8d6c36986ad4366b46cd686d8db06cd68d9ad0db1b606cd8d9b0d9b1b360d69b361b36366c0d9b1b361b36366c1b366c35a6cd806cd9b0d9b360db1b60d9b361b366c1b63a0d9b1b1b36361b36363669b06cd8d9ad0d9b1b360d9a6cd61b34d9b00732d9366cd86b366c1d4ea1ad635b34360d95acd8da34db346d6840d9b1b1b361b3636366c1ab5365b236732e64366ad46cd83569b2e46cd96c86cd5a366c06cd8cd98d9b19b306cd8d8d9b0d9b1b1b360d95b286cd8d8d9b0d9b1b1b360d69ac6cd96c86cd68d9b06b366a35a6cd80d9b19b31b3633660d9b1b1b361ad3635b06cad940
  decide +kernel

theorem part_rlrrrl : start.r.l.r.r.r.l.ok :=
  Work.join start.r.l.r.r.r.l (by decide +kernel) part_rlrrrll part_rlrrrlr

theorem part_rlrrrrl : start.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b358d9b1ce360e666ce34359ac6d0d99b38d1b36366c366e1b3701b8dc398d9b1b361b8e06ccd39b18d6a0d6a572b6528
  decide +kernel

theorem part_rlrrrrrl : start.r.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6cd8d8e70d9b1b1b360d9b1b3686cd8d9b06cda366ad90d9b1b360366c66cc6cd8cd9839b1b1cc6cd8d8d9b072b650d9b1b1b361b3636366c1ab5365b236732d990d9ad46cd8365b2732d91b36c65b321b356c8d9b01b363366366c66cc1b3636366c366c6c6cd83656ca0
  decide +kernel

theorem part_rlrrrrrr : start.r.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1acd98e6c6c6cd8dc0d9c69b636360d66b1ad0d999b36361b370d9b0d9b361b3701b36363670d9b1b1b3607333671a356a0d9b87361b39b0d9b0736366c36c6d835a6cd86cd86d6366c0738e6c366e0d9b1b361b6366c0d9b1b361cd8e6c1b36366c366c6cd806cd8e6c6c366c7386cdb0d9b03999b36346e370e6c39b1b361b37006cd9b0d9b8366cd86ce6c0d9b346cd86d8d9b06d366c366cd80d9b1b361b36366c1b36366b0d9b1b3606cd8d9b0d9b1b360d9b1ad361b36369b40366c7361b370d9b06cdb0d9b0d9b361b36c06e36398d9b1b1b8d8366c6cd8736366c1b36366c366c6cd800
  decide +kernel

theorem part_rlrrrrr : start.r.l.r.r.r.r.r.ok :=
  Work.join start.r.l.r.r.r.r.r (by decide +kernel) part_rlrrrrrl part_rlrrrrrr

theorem part_rlrrrr : start.r.l.r.r.r.r.ok :=
  Work.join start.r.l.r.r.r.r (by decide +kernel) part_rlrrrrl part_rlrrrrr

theorem part_rlrrr : start.r.l.r.r.r.ok :=
  Work.join start.r.l.r.r.r (by decide +kernel) part_rlrrrl part_rlrrrr

theorem part_rlrr : start.r.l.r.r.ok :=
  Work.join start.r.l.r.r (by decide +kernel) part_rlrrl part_rlrrr

theorem part_rlr : start.r.l.r.ok :=
  Work.join start.r.l.r (by decide +kernel) part_rlrl part_rlrr

theorem part_rl : start.r.l.ok :=
  Work.join start.r.l (by decide +kernel) part_rll part_rlr

theorem part_rrl : start.r.r.l.ok := by
  apply Work.checked _ 0x1b5ac34d4da6cd399b06b586ad68c3669b633b18736c1b86ccd369a361b636c36c70d9b1b61cd8db0366c6cd8e366c70366c6d8e39876366c0db1c78c7363c36c781b3399a366c6c6cd68d81ace668d9b3600dcb1d3ac1b361b3630f169b638d91b35d23635b689b0d69b4b5cc46cd686b64e66e385d8e366c7608d9ad69806b5366cd81ad3659a36c6b66c169ad29ad365b2366c6cd82dad18d9b1b36160eb06a354
  decide +kernel

theorem part_rrrl : start.r.r.r.l.ok := by
  apply Work.checked _ 0x1d3ac34d4d9a74738e70d8ec1b334e86e8d60dccd1ad9b1cc1ab661ad4c738e70e71b0da6c366c7361ce39c1b36366c39c0e71b86cd86ce6361cd8e70dc6e0d9b1b536c86cd9c0366c761ce363670d9b06b3a36669b4d8037199b36a36366c1ce35a39356ce2732d9b86d84732f1c6c4d9b1e1738d9ac371ce086d3732366adc71806ccd9a36cc6d985b33269b33668e71b361b1b360b669ccd84d6cc6606ba356b4d83ac0dd1cb3ac1b361b3631a8
  decide +kernel

theorem part_rrrrllll : start.r.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1cda38e4d6cc6cd366c7306b4d66cd074d6b0e835b346b4d9c6cc1d36b06d356cd0e1b36398e6c7361cd8dc0e6c7361cd8dc1b36366c366c6cd80e669ce33661b8cd98d9b19cd8c0e669b8e361b63636366c7361b06b99a399a6e33600
  decide +kernel

theorem part_rrrrlllr : start.r.r.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1b3668e6731b8e371c0db1b366835b1ccd8e71cc1cdac0e71b1b38e70736370db1b8366c6cd873636c06cd39c6c3671cc736370db1b01acd9a371c731b6370d9c0d6b1ccd39c6c0371c736386cd8db0d9b1cd81b3639b0d9b1cd8366c6cd86cd8d9b01b363671b38371c6e386cd8dc366c6e01cd8d8d8d9b1cd86c366c6cd86c6cd8d9b0d835a6ccd86e38d8d9b1b86c06cd8d9b0d9b1b360d9b1b361b36366c0d9b1b361b36366c1b36366c366c6cd80e6c6e1cd8dc1b36366c366c6cd81b36366c366c6cd8366c6cd86cd8d9b00d9b1b361b3631b36366c366c6cd81b36366c36366c6cd86c1cd8dc36366c7361b0d9b1b361b1b36366c3600
  decide +kernel

theorem part_rrrrlll : start.r.r.r.r.l.l.l.ok :=
  Work.join start.r.r.r.r.l.l.l (by decide +kernel) part_rrrrllll part_rrrrlllr

theorem part_rrrrllrl : start.r.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6ce6c6c399a6e370d9b035b3361ad9b1b3036c6b66874dac0dc7361b361b36366c39b1cd81b36366c39c7360d9b1b361b36366c07363366366c66cd8c366c673631b363366c60738d8dc6e1ce0d9b1ce1b36366c371b80e666e33986cce6366c66e300d9c731cd8e70dc6e06cd8d9c366c7361b3639c06b371b1b383669ce36371b01b34d9b1cc366731cd8e70dc6c0db3346ad9c6cc06cd8d9b0d9b1b360d9b1b361b36366c0d9b1b361b36366c1b36366c366c6cd80d9b1b361b3631b363366c61b36366c366c6cd8366c66cd8c0e6c7361b8dc1b36366c366c6cd81b36366c366c6cd8366c6cd86cd8d9b01cd8cdc6366c66cd8c366c673631b363366c600
  decide +kernel

theorem part_rrrrllrrl : start.r.r.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b36366c39b1cd873639b039b1cd873639b06cdb0d9b0d9b1b360366c6ce1cd8e6c371b81cd8e70dc6e0d9b1b361b36366c0371b1b8d873636c366c6d81b3639b0d9b1cd8366c6cd86cd8d9b01cce6371b1b360dc6c6e361b3639b0d9b1cd80366d86cd86cd8d9b06cd8d9b0d9b0d9b1b3606cd8d9b0d9b0d9b1b360d9b1b361b361b36366c06cd8d9b0d9b1b360d9b1b361b36366c0d9b1b361b36366c1b36366c366c6cd806cd8d9b0d9b1b360d9b1b361b36366c0d9b1b361b36366c1b36366c366c6cd80d9b1cd873639b06cd8d9b0d9b1b3606cd8d9b0d9b1b360d9b1b361b36366c00
  decide +kernel

theorem part_rrrrllrrr : start.r.r.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6cd8e71cc39c731b36366c0d99ce361ce36366c6cd80d69b361cce6366c6ce06b58d6738d80d9b1b361cd8e6c39b1cd81cd8e6c39b1cd836c6cd86cd86cd8d9b01b8dc366c366c6cd873639b039b1b361ce39c1b36366c366c6cd806cd8d9c39b1b86d8dc0e6c6e1cd8dc1b36366c366c6cd80e71b1b8dc366c1b8d8d9b0d9b1b361cd8e6c00
  decide +kernel

theorem part_rrrrllrr : start.r.r.r.r.l.l.r.r.ok :=
  Work.join start.r.r.r.r.l.l.r.r (by decide +kernel) part_rrrrllrrl part_rrrrllrrr

theorem part_rrrrllr : start.r.r.r.r.l.l.r.ok :=
  Work.join start.r.r.r.r.l.l.r (by decide +kernel) part_rrrrllrl part_rrrrllrr

theorem part_rrrrll : start.r.r.r.r.l.l.ok :=
  Work.join start.r.r.r.r.l.l (by decide +kernel) part_rrrrlll part_rrrrllr

theorem part_rrrrlr : start.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6d8ce4db1b366c1b4dac1b4d6b439b40db1b5b06c6b5a386cd8e71cc399cc6cd8d9b0366cd86b4d9c6cc0d69cce61ccd98dc6c6d8d81b5a359cce600db471c9b359b34368d6a60d9b5a1c6d68c6b4dc6723666ce1cd8dc366c6e03572d0dc66c6cd8d8d86d41ae50
  decide +kernel

theorem part_rrrrl : start.r.r.r.r.l.ok :=
  Work.join start.r.r.r.r.l (by decide +kernel) part_rrrrll part_rrrrlr

theorem part_rrrrr : start.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1ae663969b8dc371c0d963964e747469ad366ce0d9b30d69c1ad8d9b360db1b3660da6b587368366c736398738e6366c6cd81b3366c6e0e6c6c6e39c366c06cd98d9b1b38e7035ac6cce71b006d35b30d6cc3a63666e38d1b36370e6c6cd86e3701b8cd8d9b19b306b3998d6a06db0e39369acd9a1ad61ad30d74a0
  decide +kernel

theorem part_rrrr : start.r.r.r.r.ok :=
  Work.join start.r.r.r.r (by decide +kernel) part_rrrrl part_rrrrr

theorem part_rrr : start.r.r.r.ok :=
  Work.join start.r.r.r (by decide +kernel) part_rrrl part_rrrr

theorem part_rr : start.r.r.ok :=
  Work.join start.r.r (by decide +kernel) part_rrl part_rrr

theorem part_r : start.r.ok :=
  Work.join start.r (by decide +kernel) part_rl part_rr

theorem part_top : start.ok :=
  Work.join start (by decide +kernel) part_l part_r

theorem checked : verifyTree (mixNode 2) 120 (mixRoot 2) = true :=
  from_source 2 part_top (by decide)
