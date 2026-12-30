module

public import PeakReview.Proofs.MixM6.Part0009

/-! Mixed root 6, leaves 176403 through 193734 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M6

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrrrrrrr : start.l.l.r.l.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6d8d9b0ec6cd836c6bc61b36366c366c6cd80db1ccd86d8d9b06d8d78c366c6cd1acd68d69ad00dcc6e61b61d8e367386ce703a71b39c367380d6874e8dc35b6386b6c706d681ce70db836c6d86ce70d9b81d368d731b39c036738739c1b6370e6c6d836c6d86ce70d9b80366c6cd86cd8d9b01ba70ec363a71b369c3674e81b35b1ae6063b1c6c6cdb1b60dd8e8360e738786d36c35cc6ce70371d3681b3a6d8373835cc6b9c1ccd9c399b3606d36c35cc6ce7006b4d8d66b1ab500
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
  apply Work.checked _ 0x7e28ad5cd8b1cd6a2b566b4c66e214d5d35a8a7362b56cc6c6e1c856b35a35a6cd0db0e75136699b363473586acd6623669b361b1ad4d86d4d89b36358d9ad435a66c36699b1cd80fa50f9c510
  decide +kernel

theorem part_llrrlrlll : start.l.l.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1ab4d99b30e5c9b33660cd69b33661cb93666cc18d9b1acd87334bb1c78c46cd8d9b0d6b21ad372a36c1e2d363b1789ac369b1cd87363b05ad3368d9b0d9b1d82366c6b361e334b9b1d87890d69d8abb1946b4da80d6a6b3661e866ccd98d99b30d66ac31b34d9a3636a6c3b1366c6cd86ad51b33361d8c0
  decide +kernel

theorem part_llrrlrllrl : start.l.l.r.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1b36366c366c6cd8366c6cd86cd8d9b0366c6cd86cd8d9b06b3668d99b340d9b1d1b363ab506cd8d4d9b1b341b363366c74366c66cd8c0d9b1b361cb2e66986cd8d9b0d5aa1b36366c35a8d9a6cd86c1acd636b4d6839c78e1b1d8e36c70d4366c6cd686b4d399cc6b20d9b1d69a1ccd2db1c78c46cd8da356b3500
  decide +kernel

theorem part_llrrlrllrr : start.l.l.r.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1b36366c366c6b358366c6cd86cd8d9b0366c6cd86cd8d66c1b36366c366c6cd80d9ac6cd61ae8e5a39746e2e41b363ac3a71cc75a72d01b36359b0e5a6b1d8bc4e5a0d9b1b361acd8d66c03969cb472e4ec5c86cd8db0e6c760b66c6d86cd8e6c11acd8d69ac3b1e1e316d8ec3b1e0c1acd8f169ad0ec7878c5cd8db0e6c782366c6cd86b2f19a41e2e4db1788db1791cd8b6c4366c7361b8d8d9b05b36366c399b1b3608e5a72d1e5c9b8b906d8ec36c6d8339b1b61b3636c1836c5e26da2f11b362e6c4d9b16d886b636366c36c6c7360b699b473361ad3368d99b0472d358db174762e439b1e1d8e16cd8e6c366c736080
  decide +kernel

theorem part_llrrlrllr : start.l.l.r.r.l.r.l.l.r.ok :=
  Work.join start.l.l.r.r.l.r.l.l.r (by decide +kernel) part_llrrlrllrl part_llrrlrllrr

theorem part_llrrlrll : start.l.l.r.r.l.r.l.l.ok :=
  Work.join start.l.l.r.r.l.r.l.l (by decide +kernel) part_llrrlrlll part_llrrlrllr

theorem part_llrrlrlr : start.l.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1b36366c366c6cd83669b361b36366c0d66cd1b34d9b06d356cc0d9b1b361b36366c1b36366c366c6cd81b36366c366c6cd83666cd86cd8d9b00d9b1b361d8cd2ec71cc46cd8d9b0d5ac86cd8d9b0daa3669b361b06b3635a6b0ec761d8c5b63b0ec782366c6cd87332f1c690d9b1b361ad2f19a46cd8d9b0d6a0356cc6cd366c1d35a86e89b34d9b0d9b1b360d66cd1b34d9b035ac6b366873a81b36366c36356cd1b0d6b1b1b8366c6cd86ad46cd366c361b34d9b0d8d6a6c03a6b51e19ad3666cc369ad9831acd9a36369b0f18d9b1b361b546ccd9a361b4d8ec06f453c56d4d8cc0
  decide +kernel

theorem part_llrrlrl : start.l.l.r.r.l.r.l.ok :=
  Work.join start.l.l.r.r.l.r.l (by decide +kernel) part_llrrlrll part_llrrlrlr

theorem part_llrrlrrl : start.l.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360d9b1b361b36366c0d69ccd86b4d99b30366c6cd86cd8d9b06cd8d9b0d9b1b3606b4d9b0e6731b33660366c6cd86cd8d9b06cd8d9b0d9b1b3606ccd98d9b1b360d99b31b36366c06cd8d9b0d9b1b360d9b1b361b36366c0d99b31b3636706ccd98d9b1b3600d9a6cd86cd366c1b5356cd06b58d6cc3c1b363366c636699b3630d99b31b38d9c1ab35606cd8d9b0d9b1b360d66cd86cd366c0d66cd1b34d9b07535ac0d9b19b3631b363366c6a1b363366c636699b34c0396e275a36b4336b46d35a1878aeb4713a7456b4d68e6b0c0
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

theorem part_llrrrlll : start.l.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6cd8d6c366c6d8369b46d38366c6cd86cd8d9b06b4d68d69ad80db1b274e4734da1b36369366c6d235a69b4d035b1b46d8e1b4e3986cd8d9b0e9d835a6b46b4da0734d35a35b1b49d8f21cd39a0366c5b3626ab5a4738b66c4d6b48366c6cd86cd8d9b06b35a35a6cd06cd366c366c6cd8369acd681b36359366c6b4c35a66b634366c6a6cd8d91accd6981b36366c3a760d9b1b361b8366c6cd86b61ad3668d8366c6b4c6d8dad21ad34e7641b3636636c73590d9b1a73a01b62d35b172366c5b3626cd8b66c40
  decide +kernel

theorem part_llrrrllr : start.l.l.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360dc6e0d9b1b361b36366c1cda39b40d9b1b361b36366c1b368d9b41b36366c366c6cd835a6b46b4d680d9b1b361b36366c1b8dc1b36366c366c6cd83a6d1b4d681b36366c366c6cd839b1ce0d9b1b361b36366c1ad35a35a6b403c9b2dc472d9365b3620d9a6cd1b36366c1b359ac1b5356cd0f06cd8d9b0d9b1b360d6b1ad35a0d66b46cd366c1cda06cd8d9b0d8d69ad1ad35b03669b346c6b5360d9b1b361b1ad35b0d86cd8d9b0d8d66b46c072b6c539c5c9b362e6c40
  decide +kernel

theorem part_llrrrll : start.l.l.r.r.r.l.l.ok :=
  Work.join start.l.l.r.r.r.l.l (by decide +kernel) part_llrrrlll part_llrrrllr

theorem part_llrrrlr : start.l.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1b4d9ac36c39b470d66b46b4d9a1b3686b58d66b43703669b361b36366c1b4dc1b358d9a6cd839b41b36366c366c6cd8366c6d3683669b346cd8d9b06d366c03729b65c8395cda3391b35ac38dc4d9ad1ad36687361d35ac381e0d9a6cd86cd8d9b06b6366c1ad366c3669b360d9b41b363569366c6b48d699ad34366c6b26cd8d646b35981b36366c366c6cd8366c6b4da0d9b1b361b36366c1b36359ad0366c6d26b63646d34d9a1b36359366c6b48d699ad34072b65c8d9b16d89ad2da41ab5a35a6cd0f0e9ad44d9a66cd8d1cd86acd698e0d69b361b36366c1b4d6c1acd68d69b343b06cd8d4d9b1b2359ad30d9a66cd8d1cd6039b940
  decide +kernel

theorem part_llrrrl : start.l.l.r.r.r.l.ok :=
  Work.join start.l.l.r.r.r.l (by decide +kernel) part_llrrrll part_llrrrlr

theorem part_llrrrrllll : start.l.l.r.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1b36366c366c6cd8366c6cd86cd8d9b0366c6cd86cd8d9b06cd8d9b0d9b1b360366c7638d86cd8ec71b06cd8d9b1b3618d9b1b34d98d81b3635b0d9b1b35a0d9b1accc6cd8d9b1b00d9b1b361d3636c6c1b36366c36c73581b36366c399cc673398d8366c6cd86b4cd69b01b8d8d9c6b5835b1b4da1b6366c4399cc6cd8d87359ac39b3620d9ac7335a6b41cce70e6399ce1ce21b36366c6b435a6b1ad8d9b100
  decide +kernel

theorem part_llrrrrlllr : start.l.l.r.r.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360d9b1b361b36366c0d9b1b361b36366b06cd8d9b0d9b1b360366c76c1b39c3b606cd8db0d9b1b6c06cd8eb583a71d3a1d69ad0366c75ac1cce63ad35a00d66b46cd68738ec760cd9ce186cd6366b0d74e1a6ce70d81ad3968d69cb436c6d86cd8db066d8ec36c6d830d66b1ad35a1d8e8ec760ce9c763b0681b35a3b35a0d9ce19cd88d9ac6b66b41b398d8d9b1b20d69cb91d69cb9074e8db1b60b9c6d8db046b4d68eb4e5c839c6d8ec1a738db1b60d00
  decide +kernel

theorem part_llrrrrlll : start.l.l.r.r.r.r.l.l.l.ok :=
  Work.join start.l.l.r.r.r.r.l.l.l (by decide +kernel) part_llrrrrllll part_llrrrrlllr

theorem part_llrrrrllr : start.l.l.r.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1b36366c366c6cd8366c6cd86cd8d9b0366c6cd86cd8d9b06cd8d9b0d9b1b360366c71b36386cd8d98d9b1b306cd8ec366c760d9b1ad86cd8d9b00d9b1b361ce1b36366c3c781b36366c399cc366c6cd86d8db01b3638e6366c731e3a0d9b1d8733986cd8d9b0e6c73640366c6cd86cd8d9b06cd8d9b0d9b1b3606cd8d9b0d9b1b360d9b1b361b36366c06cd8d9ad18d9b1b8c366c6b58c6b63690d69b46d8db0d86cd8d9b46c1acd6366c6cd86366c6cd6301b36366c3b1d8366c6b61d8ec0d9b1b361d8ec1b36366c3b1d80d6c7278f21b4e4f1d06ce70db1c36e1b710d9cc6b631da3b6200
  decide +kernel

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
  apply Work.checked _ 0x1b36366c366c6cd8366c6cd86cd8d9b0366c6cd86cd8d9b06cd8d9b0d9b1b360366c6cd86cd8d9b06cd8d9b0d9b1b3606cd8d9b0d9b1b360d9b1b361b36366c0366c6cd87386cd8d9b0e741b36366c366c366c6cd874da06cd8d9b0e70d9b1b361d8ec0d9b1b361cce61b36366c369b600d9b1b361b36366c1b36366c366c6cd81b36366c366c6cd8366c6cd86cd8d9b01b36366c366c6cd8366c6cd86cd8d9b0366c6cd86cd8d9b06cd8d9b0d9b1b3601b36366c366c6cd8366c6cd86cd8d9b0366c6cd873a1b36366c366c60d9b1b361d8ec1b36366c366c6cd81b36366c3b1d8366c6cd874ec00
  decide +kernel

theorem part_llrrrrlr : start.l.l.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.r.r.r.l.r (by decide +kernel) part_llrrrrlrl part_llrrrrlrr

theorem part_llrrrrl : start.l.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.r.r.r.l (by decide +kernel) part_llrrrrll part_llrrrrlr

theorem part_llrrrrrll : start.l.l.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360d9b1b361b36366c0d9b1b361b36366c1b36366c366c6cd80d9b1b361b36366c1b363a366c7606cd8d9b0d9b1b360d9b1b361b3630366c6cd86cd8d9b06cd8d9b0d9b1b3606cd8d9b0d9b1b360d9b1b361b36366c06cd8ec366c760d9b1d86cd8ec0d9b1b361b36366c1b363b0d9b1da00d9b1b361b36366c1b36366c366c6cd81b36366c366c6cd835a6cd86cd8d9b01b3635369b1cc8d9b1cb26cd8e71c64366c66cd8c6cd8d366c6a06cd8d9b0d9b1b360d9b1b361b36366c0d9b1b361b36366c1b36366c366c6cd80d9b1ccc6cd8ec66c1b3639c6c6e31366c7336399b0c1b36358d9b1ad0d9b1b26cd8d9900
  decide +kernel

theorem part_llrrrrrlrl : start.l.l.r.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1b3635a6c366c6cd8366c6cd86cd8d9b0366c6cd86cd8d9b06cd8d9b0d9b1b3603a717389b2e711ce366730d9b635b02732d9365cc8e66cd86cd9b061b2cd963671cc6cd8e704d966cb1ce3639c6c21ae64db2373a1c4d6c9b51b69b43b830d66c738e70e71b09b2cd639c6c738d840d9b1b361b36366c1b36366c366c6cd81b36366c366c6cd8366c6cd86cd8d9b01b2d9365b2367386ce70635a6b46cd8d9cc30d59b2c733639c6c26b358d99b3610d6c9b46d9c3ce0c6b535a3731e61c1b2cd639c6c738d84d66b1ccd8e66c300
  decide +kernel

theorem part_llrrrrrlrr : start.l.l.r.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1b36366c366c6cd8366c6cd86cd8d9b0366c6cd86cd8d9b06cd8d9b0d9b1b360366c761b363c1b4d8e670da6c73381b363b0d9b1d8366c6b61b3635b00d9b1b361b36366c1b36366c366c6cd81b36366c366c6cd8366c6cd86cd8d9b01b3638d9b1c369b1ccc6d368d98366c761b363b06cd8d6c366c6b600
  decide +kernel

theorem part_llrrrrrlr : start.l.l.r.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.r.r.r.r.l.r (by decide +kernel) part_llrrrrrlrl part_llrrrrrlrr

theorem part_llrrrrrl : start.l.l.r.r.r.r.r.l.ok :=
  Work.join start.l.l.r.r.r.r.r.l (by decide +kernel) part_llrrrrrll part_llrrrrrlr

theorem part_llrrrrrrl : start.l.l.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b34d9b0d9b1b360d9b346cd366c0d9b346cd366c1b6366b0366c6cd86cd8d9b06cd8d9b0d9b1b3606cd8d9b0d9b1b360d9a6cd86cd8d9b00d9b1b361b36366c1b36366c366c6cd81b36366c366c6cd83669b361b36366c06cd8d9b0d9b1b360d9b1b361b36366c0d9b1b361b36366c1b36366c366c6cd8036c6cd61cda1cda386cd366c366c6cd835b346b366c0d9b346b366c1b4dac06cd366c366c6cd835ac6cd366c0d6b1b34d9b06cd6b0366c6cd86cd8d9b06cd366c366c6cd81b34d9b0d9b1b360d9b346cd366c00
  decide +kernel

theorem part_llrrrrrrr : start.l.l.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b0d9b1b360d9b1ce1b361b36366c0d9c731b361b36366c1b34d9b0d9b1b360366c6cd86cd8d9b06cd8d9b0d9b1b3606cd8d9b0d9b1b360d9b1b361b36366c0366c6cd86cd8d9b06cd8d9b0d9b1b3606cd8d9b0d9b1b360d9b1b361b36366c06cd8d9b0d9b1b360d9b1b361b36366c0d9b1b361b36366c1b36366c366c6cd80399a6cd86cd8d9b06cd9a3669b3606cd9a3669b360db1b3581b36366c366c6cd8366c6cd86cd8d9b0366c6cd86cd8d9b06cd366c366c6cd806cd8d9b0d9b1b360d9b1b361b36366c0d9b1b361b36366c1b34d9b0d9b1b360366c6cd86cd8d9b06cd8d9b0d9b1b3606cd8d9b0d9b1b360d9b1b361b36366c00
  decide +kernel

theorem part_llrrrrrr : start.l.l.r.r.r.r.r.r.ok :=
  Work.join start.l.l.r.r.r.r.r.r (by decide +kernel) part_llrrrrrrl part_llrrrrrrr

theorem part_llrrrrr : start.l.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.r.r.r.r (by decide +kernel) part_llrrrrrl part_llrrrrrr

theorem part_llrrrr : start.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.r.r.r (by decide +kernel) part_llrrrrl part_llrrrrr

theorem part_llrrr : start.l.l.r.r.r.ok :=
  Work.join start.l.l.r.r.r (by decide +kernel) part_llrrrl part_llrrrr

theorem part_llrr : start.l.l.r.r.ok :=
  Work.join start.l.l.r.r (by decide +kernel) part_llrrl part_llrrr

theorem part_llr : start.l.l.r.ok :=
  Work.join start.l.l.r (by decide +kernel) part_llrl part_llrr

theorem part_ll : start.l.l.ok :=
  Work.join start.l.l (by decide +kernel) part_lll part_llr

theorem part_lrll : start.l.r.l.l.ok := by
  apply Work.checked _ 0x1b4ad696d68e364c52b666c6cd8d8d686b51ad6266d3639d4366c5b235b49af11d93b3c21b4ec3669cd82e6cd10f4575b228dc566d3668ac495b398b59b3613b45cd7308ecd39b8275b2766c10e71a6e361b3634e6c6d05b38d366c6a235b345d49d6a2d1e9d13a1b36394d9b1ae43669a9ad35b20b669ca6ad510f4b4574a39c69b3635159b3634d9b1a2b12d66c6c6ad3b0d8ba646b61ab1ad34e2ad49294
  decide +kernel

theorem part_lrlrlll : start.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1ce3751375c6c3acd8d83ca7650ea6d442b66c6c6cd869b3636366c346cab6546cab549a6cd36358cd993655aa356494e69735a6358d6a9ad0d591aad6a615acd632d28
  decide +kernel

theorem part_lrlrllrl : start.l.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1b66c74c6b43a3ad3668ea1366c798758d4da68d5399d6351aad41ad6974833a55aa6b4ba4b18
  decide +kernel
