module

public import PeakReview.Proofs.MixM2.Part0044

/-! Mixed root 2, leaves 793009 through 810350 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M2

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrrrrrrr : start.l.l.r.l.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6d8d9b0ec6cd836c6bc61b36366c366c6cd80db1ccd86d8d9b06d8d78c366c6cd1acd68d69ad00dcc6e61b61d8e367386ce703a71b39c367380d6874e8dc35b6386b6c706d681ce70db836c6d86ce70d9ce074da35cc6ce700d9d368739c1b636c367386ce7036c6d86ce70d9ce00d9b1b361b36366c06e9c3b0d8e9c6cd9c367381b35b1ae6063b1c6c6cdb1b60dd8e8360e738786d36c35cc6ce70371d3681b3a6d8373835cc6b9c1ccd9c399b3606d36c35cc6ce7006b4d8d66b1ab500
  decide +kernel

theorem part_llrlrrrrrr : start.l.l.r.l.r.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r (by decide +kernel) part_llrlrrrrrrl part_llrlrrrrrrr

theorem part_llrlrrrrr : start.l.l.r.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r (by decide +kernel) part_llrlrrrrrl part_llrlrrrrrr

theorem part_llrlrrrr : start.l.l.r.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r (by decide +kernel) part_llrlrrrrl part_llrlrrrrr

theorem part_llrlrrr : start.l.l.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r (by decide +kernel) part_llrlrrrl part_llrlrrrr

theorem part_llrlrr : start.l.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r (by decide +kernel) part_llrlrrl part_llrlrrr

theorem part_llrlr : start.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r (by decide +kernel) part_llrlrl part_llrlrr

theorem part_llrl : start.l.l.r.l.ok :=
  Work.join start.l.l.r.l (by decide +kernel) part_llrll part_llrlr

theorem part_llrrll : start.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1f8a2b57358b91d35ac2d3599b34c6e1cd6214d5d35ac38c74d8e3356cd1b1d361b8856b3668d9a6cd839ad60e9ad61366c66cd8d1ab366986b336698db0366c6cd86c6b3668d86ad9a3639c1b36358d9b364366c66e8366c66e1ab3603e29cd8ad59b19e20f38a78ad66c78610
  decide +kernel

theorem part_llrrlrlll : start.l.l.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6ad3666cc39726ccd98335a6ccd9872e4d99b306366c6b361ccd2ec71e311b36366c35ac86b4dca8db078b4d8ec5e26b0da6c7361cd8ec16b4cda366c366c7608d9b1acd878cd2e6c761e2435a762aec651ad36a035a9acd9873a19b33663666cc3566ccc386cd366c3635b31b0ec4d9b1b361ab546cd3361b639b00
  decide +kernel

theorem part_llrrlrllrl : start.l.l.r.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1b36366c366c6cd8366c6cd86cd8d9b0366c6cd86cd8d9b06b3668d9a6cd80d9b1d1b363ab506cd8d4d9b1b341b363366c74366c66cd8c0d9b1b361cb2e66986cd8d9b0d5aa1b36366c35a8d9b1b361b06b358dad35a0e71e386c7638db1c350d9b1b35a1ad34e6731b320d9b1d69a1ccd2db1c78c46cd8da356b3500
  decide +kernel

theorem part_llrrlrllrr : start.l.l.r.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1b36366c366c6b358366c6cd86cd8d9b0366c6cd86cd8d66c1b36366c366c6cd80d9ac6cd61ae8e5a39746e2e41b363ac3a71cc75a72d01b36359b0e5a6b1d8bc4e5a0d9b1b361acd8d66c03969cb472e4ec5c86cd8db0e6c760b66c6d86cd8e6c11acd8d69ac3b1e1e316d8ec3b1e0c1acd8f169ad0ec7878c5cd8db0e6c782366c6cd86b2f19a41e2e4db1788db1791cd8b6c4366c7361b8d8d9b05b36366c399b1b3608e5a72d1e5c9b8b906d8ec36c6d8339b1b61b3636c1836c5e26da2f11b362e6c4d9b16d886b636366c36c6c7360b699b473361ad3368d99b0472d358db174762e439b1e1d8e16cd8e6c366c736080
  decide +kernel

theorem part_llrrlrllr : start.l.l.r.r.l.r.l.l.r.ok :=
  Work.join start.l.l.r.r.l.r.l.l.r (by decide +kernel) part_llrrlrllrl part_llrrlrllrr

theorem part_llrrlrll : start.l.l.r.r.l.r.l.l.ok :=
  Work.join start.l.l.r.r.l.r.l.l (by decide +kernel) part_llrrlrlll part_llrrlrllr

theorem part_llrrlrlr : start.l.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1b36366c366c6cd83669b361b36366c0d66cd1b34d9b06d356cc0d9b1b361b36366c1b36366c366c6cd81b36366c366c6cd83666cd86cd8d9b00d9b1b361d8cd2ec71cc46cd8d9b0d5ac86cd8d9b0daa3669b361b06b3635a6b0ec761d8c5b63b0ec782366c6cd87332f1c690d9b1b361ad2f19a46cd8d9b0d6a0356cc6cd366c1d35a86e89b34d9b0d9b1b360d66cd1b34d9b035ac6b366873a81b36366c36365b346c35ac6c6d8366c6cd86ad46cd8d9b0d86cd366c36356cc6c03a6b51e19ad3666cc369ad9831acd9a36369b0f18d9b1b361b546ccd9a361b4d8ec06f453c56d4d8f0e40
  decide +kernel

theorem part_llrrlrl : start.l.l.r.r.l.r.l.ok :=
  Work.join start.l.l.r.r.l.r.l (by decide +kernel) part_llrrlrll part_llrrlrlr

theorem part_llrrlrrl : start.l.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360d9b1b361b36366c0d69ccd86b4d99b30366c6cd86cd8d9b06cd8d9b0d9b1b3606b4d9b0e6731b33660366c6cd86cd8d9b06cd8d9b0d9b1b3606ccd98d9b1b360d99b31b36366c06cd8d9b0d9b1b360d9b1b361b36366c0d99b31b3636706ccd98d9b1b3600d9a6cd86cd366c1b5356cd06b58d6cc3c1b363366c636699b3630d99b31b38d9c1ab35981b36366c366c6cd8359b361b34d9b0359b346cd366c1d4d6b0366c66cd8c6cd8cd9b1a86cd8cd9b18d9a66cd8c0396e275a36b4336b46d35a1878aeb4784e9d199ad35a366b0c0
  decide +kernel

theorem part_llrrlrrr : start.l.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1b635ac39b439d18d9a6cd86cd8d9b06cd9a359b3606b4d5c8e9ad40d66cd1b34d9b06b58d66cd06d35ac3706cd8d9b0d9b1b360d9a6cd86cd8d9b03666cc6cd366c1ad98d66cd00e56d35ac3c391cda38d366cd1b3366c1d35ac1d36a380d69e2bad1e847a0
  decide +kernel

theorem part_llrrlrr : start.l.l.r.r.l.r.r.ok :=
  Work.join start.l.l.r.r.l.r.r (by decide +kernel) part_llrrlrrl part_llrrlrrr

theorem part_llrrlr : start.l.l.r.r.l.r.ok :=
  Work.join start.l.l.r.r.l.r (by decide +kernel) part_llrrlrl part_llrrlrr

theorem part_llrrl : start.l.l.r.r.l.ok :=
  Work.join start.l.l.r.r.l (by decide +kernel) part_llrrll part_llrrlr

theorem part_llrrrllll : start.l.l.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360d9b1b361b36366c0d9b1b361b36366c1acd9a3669b360366c6e33926cd8e71b86cc61b3635366c6b21b3635366c6b2366c66cd8c0d9b1b361d3ad306cd8d9b0dd06cd8d9b0d6d0d9b1b361b074e8e639c7386cd870db2d935a1b9c7386e3704399b1b8e392765a6a3ce39c371c20d9b1ccd346cd98d9b363621b36353a6e66900dac6b35a17689b34cd9b18e70d66b4c46b4d68d69ad0b56b46c6366c6a6cd8dc547386cd33639b00
  decide +kernel

theorem part_llrrrlllrl : start.l.l.r.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6b35a366b42da6b46d35a1366c6e3639272cd8e6c7386e3611b536e2a1b3635366c72c8e70366b4735a16d35a369ad09ce8b4d96359b31b361cd8e704e716c9ce2c6cd3370d9b0d66e1ce08dce2a6e65b24366c6e3639272cd8d9b1ce1ce311b3680
  decide +kernel

theorem part_llrrrlllrrl : start.l.l.r.r.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b4d8d96c9d390db26c6cb713a6e20d9b1b2d93961acd8e716c9b8b640d9b1d3a3987563b2d9397206cd8d66c366c6cb36039c5ce89dc4e711acd63666cc366c6b3582738b66c4f327362359b1b3361b363666c11d36c2e6d84e716e23667331b335986b366366b04d9b16b3627362e6c46ce3370d9b19ce0d99b86ccdc08764ec8ec9d90e6c6cd8738e7063b8b9c4d96e21d9b1b361ce39b04365c9e4d1cd8e70e71b82738b9c4ec9b88d66c6b361b3639b040
  decide +kernel

theorem part_llrrrlllrrr : start.l.l.r.r.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1b36359b0d9b1cb93a68366c6cd86cd8e59b0366c6cd86cd8d9b06cd8d9b0d9b1b36039c5b89b2e46ccd98d9ac366c7382738b9c4d96c8d99ac6ccd986cd8d9b0472d3639b1ce1ce3613716c9b2e46cd639b0e6c73821cb358e71ce1ce361365b26b4738e70e71ce0c366c6ccd26b3639c6e1b3840
  decide +kernel

theorem part_llrrrlllrr : start.l.l.r.r.r.l.l.l.r.r.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.r (by decide +kernel) part_llrrrlllrrl part_llrrrlllrrr

theorem part_llrrrlllr : start.l.l.r.r.r.l.l.l.r.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r (by decide +kernel) part_llrrrlllrl part_llrrrlllrr

theorem part_llrrrlll : start.l.l.r.r.r.l.l.l.ok :=
  Work.join start.l.l.r.r.r.l.l.l (by decide +kernel) part_llrrrllll part_llrrrlllr

theorem part_llrrrllr : start.l.l.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1b36366c366c6cd836d1b60d9b1b361b36366c1cd68e6b40d9b1b361b36366c1ad366c35a6cd81b36366c366c6cd835a6cd86b4d9b00d9b1b361b36366c1b8dc1b36366c366c6cd83a6b46d35a06cd8d9b0d9b1b360d69b361ad35b0366c6cd86cd8d9b06b4d9b0d69b3600f2738b9c472d939c5b3620d9a6cd1b36366c1b4d66b41b5356cd0f06cd8d9b0d9b1b360d66cd1b34d9b0359b346cd8d9b074d5ac06cd8d9b0d8d69ad86b4d6c0d9a6cd86c6ad4d8366c6cd86c6cd8d9b0d86cd8d9b0d8d9a6cd86c078adb17239c5e26cdc2da6c40
  decide +kernel

theorem part_llrrrll : start.l.l.r.r.r.l.l.ok :=
  Work.join start.l.l.r.r.r.l.l (by decide +kernel) part_llrrrlll part_llrrrllr

theorem part_llrrrlrl : start.l.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360d66cd1b34d9b03669b361b36366c1b58d9ad0366c738dc39c709acd8e71ce1ce3611b36354d9b1b2c86cd8d964d9b1b8cd236699b36340d9b1b361b36366c1b36366c366c6cd81b36366c366c6cd835a6cd86cd8d9b01b2cd8e6c738738dc13717272c6cd639c39b1ce08d9b1b8e3926cd8e71b86ce10d9b1ce38d926cd8e71b8738e11b3635366c6b203a6b585e26b33669a370d9ac706cd68d9ad0b69ad684d9b1a9b3639646cda1ad336698e700d5b346b4d9b06e874d6b09b363366c6a359acc35a66cd31ce06cd366c366c6cd835ac6b3668359b346cd366c1b6a0d9b1aa6cd8e591b34cd9b186cd8cd9b1a3566b4c06dc537456cd58e3c40
  decide +kernel

theorem part_llrrrlrr : start.l.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6d366b0db0e6d1c359b346cd366c1b4d6b06b58d66cd0dc0d9a6cd86cd8d9b06d636d06cd63669b360e6d41b36366c366c6cd835a6cd1ad366c0d9a6cd86cd8d9b06b58d69b340378a6e71788395cda3391b35ac38dc4d9ad1b34d9b0736a1d35ac381e0
  decide +kernel

theorem part_llrrrlr : start.l.l.r.r.r.l.r.ok :=
  Work.join start.l.l.r.r.r.l.r (by decide +kernel) part_llrrrlrl part_llrrrlrr

theorem part_llrrrl : start.l.l.r.r.r.l.ok :=
  Work.join start.l.l.r.r.r.l (by decide +kernel) part_llrrrll part_llrrrlr

theorem part_llrrrrllll : start.l.l.r.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1b36366c366c6cd8366c6cd86cd8d9b0366c6cd86cd8d9b06cd8d9b0d9b1b360366c7638d86cd8ec71b06cd8e71ce1b3618da6c6ce70d9b0d81b3635b0d9b1b35a0d9b1accc6cd8d9b1b00d9b1b361d3636c6c1b36366c36c736981b36366c399cc673398d8366c6cd86b4cd69b01b8d8db1d86cd60d6c6d3686cd8db1b610e9d1ce1b39c366c368735c9ad0da6ce70d9b08366b1ccd69ad07339c398e71ce1ce21b3636c6c6b435a6d31b398d9b1b100
  decide +kernel

theorem part_llrrrrlllr : start.l.l.r.r.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360d9b1b361b36366c0d9b1b361b36366b06cd8d9b0d9b1b360366c76c1b39c3b606cd8db0d9b1b6c06cd8eb583a71d3a1d69ad0366c75ac1cce63ad35a00d66b46cd68738ec760cd9ce186cd6366b0d74e1a6ce70d81ad3968d69cb436c6d86cd8db066d8ec36c6d830d66b1ad35a1d8e8ec760ce9c763b0681b35a3b35a0d9ce19cd88d9ac6b66b41b398d8d9b1b20d69cb91d69cb9074e8db1b60b9c6d8db046b4d68eb4e5c839c6d8ec1a738db1b60d00
  decide +kernel

theorem part_llrrrrlll : start.l.l.r.r.r.r.l.l.l.ok :=
  Work.join start.l.l.r.r.r.r.l.l.l (by decide +kernel) part_llrrrrllll part_llrrrrlllr

theorem part_llrrrrllrl : start.l.l.r.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b8d8366c6d361b363a7473a0366c6cd86cd8d9b06cd8d9b0d9b1b36035b26b64738e70d9ce0c6b64d68d9ce1b39c186cb64d96c8d9b1acd8738d9b06365b26cb64738d9b0e71b38306b4da367386e706c369b46ce636c360d96c9ad1ce39c39c73831cb64d68e71ce1ce39c1b00d9b1b8dc1e70f4e81b363a7474e83b4e1d6c9ad901b36366c3b1e9c0d9b1ce8d875a70eb935a01d3a39d0d6c6b618ed36876c6d843b2764764ec8738d9b0e71ce09d96c9b2d90f33670e673820e7473a1ad8d6c361b69b439b636c21d93b23a790e71ce1cce7070ecb64e5b21b99ce1b39c100
  decide +kernel

theorem part_llrrrrllrr : start.l.l.r.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360d9b1b361b36366c0d9b1b361b36366c1b36366c366c6cd80d9b1c6cd8e1b363998d9b1b306cd8ec366c760d9b1ad86cd8d9b00d9b1b361ce1b36366c3b1d81b36366c399cc366c6cd86d8db01b3638e70d9b1b31d8ec8366c761cce61b36366c39b1cd900
  decide +kernel

theorem part_llrrrrllr : start.l.l.r.r.r.r.l.l.r.ok :=
  Work.join start.l.l.r.r.r.r.l.l.r (by decide +kernel) part_llrrrrllrl part_llrrrrllrr

theorem part_llrrrrll : start.l.l.r.r.r.r.l.l.ok :=
  Work.join start.l.l.r.r.r.r.l.l (by decide +kernel) part_llrrrrlll part_llrrrrllr

theorem part_llrrrrlrll : start.l.l.r.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1b36366c366c6cd8366c6cd86cd8d9b0366c6cd86cd8d9b06ccd9b0d9b1b360366c6cd86cd8d9b06cd8d9b0d9b1b3606cd8d9b0d9b1b360d9b1b361b36366c0366c6cd86d1b36366c361b36366c35ac8d9b1b361b06cd8d9b0e674d0d9b1b361cda0d9b1b361ccd2e673186cd8d9b0d6c80
  decide +kernel

theorem part_llrrrrlrlr : start.l.l.r.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360d9b1b361b36366c0d9b1b361b36366c1b36366c366c6cd80d9b1b361b36366c1b36366c366c6cd81b36366c366c6cd8366c6cd86cd8d9b00e5a762e472d3a5c872d9b1b60b99b3635b061b358d9ac3a5bc63072d363969ac39b1d8763b05b3636c36c7608d9b1acd87638e4bb1d878c41ad3968d69ad0e66b636c19ccdb1d830d66b1b3586ec70cd763860e5a72d1cb4e5a1b3635b0e6c6d82d6c6d86cd8db046b36359ac36c761d8f05d8ec3b1d8300
  decide +kernel

theorem part_llrrrrlrl : start.l.l.r.r.r.r.l.r.l.ok :=
  Work.join start.l.l.r.r.r.r.l.r.l (by decide +kernel) part_llrrrrlrll part_llrrrrlrlr

theorem part_llrrrrlrr : start.l.l.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360d9b1b361b36366c0d9b1b361b36366c1b36366c366c6cd80d9b1b361b36366c1b36366c366c6cd81b36366c366c6cd8366c6cd86cd8d9b00d9b1b361ce1b36366c39d06cd8d9b0d9b0d9b1b361d3681b36366c39c366c6cd8763b0366c6cd8733986cd8d9b0da6d80366c6cd86cd8d9b06cd8d9b0d9b1b3606cd8d9b0d9b1b360d9b1b361b36366c06cd8d9b0d9b1b360d9b1b361b36366c0d9b1b361b36366c1b36366c366c6cd806cd8d9b0d9b1b360d9b1b361b36366c0d9b1b361ce86cd8d9b0d9b18366c6cd8763b06cd8d9b0d9b1b3606cd8d9b0ec760d9b1b361d3cc00
  decide +kernel

theorem part_llrrrrlr : start.l.l.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.r.r.r.l.r (by decide +kernel) part_llrrrrlrl part_llrrrrlrr

theorem part_llrrrrl : start.l.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.r.r.r.l (by decide +kernel) part_llrrrrll part_llrrrrlr

theorem part_llrrrrrll : start.l.l.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360d9b1b361b36366c0d9b1b361b36366c1b36366c366c6cd80d9b1b361b36366c1b363a366c7606cd8d9b0d9b1b360d9b1b361b3630366c6cd86cd8d9b06cd8d9b0d9b1b3606cd8d9b0d9b1b360d9b1b361b36366c06cd8ec366c760d9b1d86cd8ec0d9b1b361b36366c1b363b0d9b1da00d9b1b361b36366c1b36366c366c6cd81b36366c366c6cd835a6cd86cd8d9b01b3635369b1cc8d9b1cb26cd8e71c64366c66cd8c6cd8d366c6a06cd8d9b0d9b1b360d9b1b361b36366c0d9b1b361b36366c1b36366c366c6cd80d9b1ccc6cd8ec66c1b3639c6e1b8c4d9b1ce39c399b0c1b36358d9b1ad0d9b1b26cd8d9900
  decide +kernel

theorem part_llrrrrrlrl : start.l.l.r.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd8d69b0d9b1b360d9b1b361b36366c0d9b1b361b36366c1b36366c366c6cd80e9d1763b09b2e9d11d3a3999ce30d9ad8d7302738ba71365ce23a747333661b3666cc18738b93658d99acc6cd86b358e704e9d16c9ce2d1accd98d66b0d66cc736086b9936c8dce87135b26d46da6d83b830d66c738e70e71b826cb358d9b1ce1ce39c10366c6cd86cd8d9b06cd8d9b0d9b1b3606cd8d9b0d9b1b360d9b1b361b36366c06cb99365b23a746ccd61b359b06365b26ad91ce366c366ce0c39c5ce26cb646ccd98d99b30d99ac6cd826cb9c4d96c8d99ac6ccd986cd8d66c10d6c9b46d9c3ce0c6b535a39ce1e70706cb4d6366c738738e704d96c9ad1ce39c39c738300
  decide +kernel

theorem part_llrrrrrlrr : start.l.l.r.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360d9b1b361b36366c0d9b1b361b36366c1b36366c366c6cd80d9b1d86cd8f06d36399c369b1cce06cd8ec366c760d9b1ad86cd8d6c0366c6cd86cd8d9b06cd8d9b0d9b1b3606cd8d9b0d9b1b360d9b1b361b36366c06cd8e366c70da6c7331b4da3998366c761b363b06cd8d6c366c6b600
  decide +kernel

theorem part_llrrrrrlr : start.l.l.r.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.r.r.r.r.l.r (by decide +kernel) part_llrrrrrlrl part_llrrrrrlrr

theorem part_llrrrrrl : start.l.l.r.r.r.r.r.l.ok :=
  Work.join start.l.l.r.r.r.r.r.l (by decide +kernel) part_llrrrrrll part_llrrrrrlr
