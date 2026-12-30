module

public import PeakReview.Proofs.MixM4.Part0124

/-! Mixed root 4, leaves 2452580 through 2472402 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrlrrrrrrllrr : start.l.r.r.r.l.r.r.r.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6b392e71c73135a6cd85ccd8e71ce08d6725ce339c239c71b16ce3636709aae542d9b1b1b385b363366c26cd8d9b0d9b1b360b66c6c6cd8d9b04738cd9c2d5b246cd8d8d9b0b66c6d86cd84d956ca84d69b3616cd8e71ce09ad366c2d9b1ce39c11b366c2d99ce39c1366cd85b339c73821ccd8d9cc2e71ce1b36366c1399b1b361738e70d9b1b3823671b1738d8db1c26cd8d9b0b9c7386ce39c105ce39c366c6cd82e669b36366c139c731b36366c16ccd9b1b3608d99b3639c16b671a26b366c7382d73344366c6cd86cd8d9b05b36366c366c6cd826cd8d9b0d9b1b360b66c6cd86cd8d9b046cd8d9b0db1b0b66c6b1b36361366c6cd86cd8d9b05b3639c366c6cd8208
  decide +kernel

theorem part_lrrrlrrrrrrllr : start.l.r.r.r.l.r.r.r.r.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.r.r.l.l.r (by decide +kernel) part_lrrrlrrrrrrllrl part_lrrrlrrrrrrllrr

theorem part_lrrrlrrrrrrll : start.l.r.r.r.l.r.r.r.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.r.r.l.l (by decide +kernel) part_lrrrlrrrrrrlll part_lrrrlrrrrrrllr

theorem part_lrrrlrrrrrrlr : start.l.r.r.r.l.r.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1ab5356a356a3696d0d56c9b2b6c51aad946b2d693568356a6b49ab535a46d8b66c4da5b6286cadb14d95b628d95b29b2b69436c5b3589b362d9ac46cad693656cd880b56a6ad46ad51b362b691aad53656d8a3656ca3656b626ad4135b16d366c29b3629ad8d9b42da46b4ad724d9ac56cd9b08d6c56cda235a6cd86b4e673816cd6216caad5a948
  decide +kernel

theorem part_lrrrlrrrrrrl : start.l.r.r.r.l.r.r.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.r.r.l (by decide +kernel) part_lrrrlrrrrrrll part_lrrrlrrrrrrlr

theorem part_lrrrlrrrrrrrlllll : start.l.r.r.r.l.r.r.r.r.r.r.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlrrrrrrrllllrl : start.l.r.r.r.l.r.r.r.r.r.r.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b0b66c6cd86cd8d9b04d9b1b361b363616cd8d9b0d9b1b3608d9c6c9b36366c16cd8d8d9366c6cd86cd82366c6c9b36366c16cd8d9366c6d3609b36364b66c6c90d9b1b361b36366c16cd8d9b0d9b1b3609b36366c366c6cd82d9b1b361b36366c11b36366c366c6cd82d9b1b361b36366c1366c6cd86cd8d9b05b36366c366c6cd821b36366c366c6cd82d9b1b361b36366c1366c6cd86cd8d9b05b36366c366c6cd82366c6cd86cd8d85b36366c366c6cd826cd8d9b0d9b1b0b66c6cd86cd8d9b040
  decide +kernel

theorem part_lrrrlrrrrrrrllllrr : start.l.r.r.r.l.r.r.r.r.r.r.r.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1b4d8d9c2d6c6d1b36366c1366c6d86cd85b36366c366c6cd82399c9ce36705b3364d9c6cd823671a6cd8d86cd8d9366c6cd816ce34d9c6c88da6c6cd8d9b06b636366c6cd81b4d8d9b1b360d69b1b36366c05b3635b1ad82d9b1b3635b04d6c6d1b36366c16b6368d9b1b36086cd8d9b0d8db361b0d9b1b361b36366c1b36366c366c6cd80b66c6b61b61b36366c361b36366c366c6c366c6cd86cd8d9b010
  decide +kernel

theorem part_lrrrlrrrrrrrllllr : start.l.r.r.r.l.r.r.r.r.r.r.r.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.r.r.r.l.l.l.l.r (by decide +kernel) part_lrrrlrrrrrrrllllrl part_lrrrlrrrrrrrllllrr

theorem part_lrrrlrrrrrrrllll : start.l.r.r.r.l.r.r.r.r.r.r.r.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.r.r.r.l.l.l.l (by decide +kernel) part_lrrrlrrrrrrrlllll part_lrrrlrrrrrrrllllr

theorem part_lrrrlrrrrrrrlllrl : start.l.r.r.r.l.r.r.r.r.r.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlrrrrrrrlllrrl : start.l.r.r.r.l.r.r.r.r.r.r.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b36366c366c6cd82d9b1b361b36366c1366c6cd86cd8d9b05b36366c366c6cd82366c6cd86cd8d9b05b36366c366c6cd826cd8d9b0d9b1b360b66c6cd86cd8d9b04366c6cd86cd8d9b05b36366c366c6cd826cd8d9b0d9ad1b35a0b66c6cd86cd68d9b046cd8d9b0d9b0b66c6cd86cd8d9b04d9b1b361ad4d85b36366c366c6cd820d9b1b361b36366c16cd8d9b0d9b1b3609b36366c366c6cd82d9b1b361b36366c11b36366c366c6cd82d9b1b361b36366c1366c6cd86cd8d9b05b36366c366c6cd821b36366c366c6cd8366c6cd872e4366c6cd86cd8d9b06cd8d9b0d9b1b3602d9b1b361b36366c1b36366c366c6cd81b36366c366c6cd8366c6cd86cd8d9b010
  decide +kernel

theorem part_lrrrlrrrrrrrlllrrr : start.l.r.r.r.l.r.r.r.r.r.r.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1b36368d9b1b360d9b1ad86cd8d9b0366c6d1b36366c1b3635a366c6cd80b5a6c6cd8d9b05ad8da366c6cd826cd8d6c366c6cd82d9b1ad86cd8d9b04366c6cd86b46d9b0d686cd8d9b0d9b1b360d9b1b361b36366c05b363636c366c6cd86b0d9b1b361b361b36366c366c6cd808d9b1ad1b36366c1b3635b0d86b4d8d9b1b360d9b1b46cd8d9b016d36366c6cd835a6c6cd8d9b0366c6cd8d9b06d36366c6cd809b66c35a366b4366c6cd86cd8d9b06cd8d9b0d682d9b1b361ac6d9b0d61b36366c366c6cd8366c6cd86cd8d9b010
  decide +kernel

theorem part_lrrrlrrrrrrrlllrr : start.l.r.r.r.l.r.r.r.r.r.r.r.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.r.r.r.l.l.l.r.r (by decide +kernel) part_lrrrlrrrrrrrlllrrl part_lrrrlrrrrrrrlllrrr

theorem part_lrrrlrrrrrrrlllr : start.l.r.r.r.l.r.r.r.r.r.r.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.r.r.r.l.l.l.r (by decide +kernel) part_lrrrlrrrrrrrlllrl part_lrrrlrrrrrrrlllrr

theorem part_lrrrlrrrrrrrlll : start.l.r.r.r.l.r.r.r.r.r.r.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.r.r.r.l.l.l (by decide +kernel) part_lrrrlrrrrrrrllll part_lrrrlrrrrrrrlllr

theorem part_lrrrlrrrrrrrllrll : start.l.r.r.r.l.r.r.r.r.r.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlrrrrrrrllrlrl : start.l.r.r.r.l.r.r.r.r.r.r.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1b4d8d9b1b360b69b1b36366c1366c6b61b36366c16cd8d6c366c6cd82369b1b36366c16cd8d9b1b3609b3635a366c6cd82d9b1ad1b36366c10d9b1b361b36366c16cd8d9b0d9b1b3609b36366c366c6cd82d9b1b361b36366c11b36366c36c6c2d9b1b361b36366c1366c6cd86cd8d85b36366c366c6cd820d9b1b3635b05b36366c6b609ad368d9b1b360b69b46cd8d9b046cd8d9b1ad82d9b1b3635b04d69b1b36366c16d36366c6cd821b36366c366c6cd82d9b1b361b36366c1366c6cd86cd8d9b05b36366c366c6cd82366c6cd86cd8d9b05b36366c366c6cd826cd8d9b0d9b1b360b66c6cd86cd8d9b040
  decide +kernel

theorem part_lrrrlrrrrrrrllrlrr : start.l.r.r.r.l.r.r.r.r.r.r.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x7339c2e71b384e71ad8da1738db1b42399ce17339c2738da6c2e71b4d84366c6b636c16cd8d6c6d826b6368d9b1b360b5b1ad1b36366c11ce3670b671b4da135b1b1b385ad8da366c6cd820e67385ce36709ce369b0b9c6d3611b39c2e67384e71b361738d9b086cd8d6c6d0d9b1b68366c6cd8d9b06cd8d9b1b3602e71b4d85b38da6d09b4d8d9b1b360b69b1b3635b040
  decide +kernel

theorem part_lrrrlrrrrrrrllrlr : start.l.r.r.r.l.r.r.r.r.r.r.r.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.r.r.r.l.l.r.l.r (by decide +kernel) part_lrrrlrrrrrrrllrlrl part_lrrrlrrrrrrrllrlrr

theorem part_lrrrlrrrrrrrllrl : start.l.r.r.r.l.r.r.r.r.r.r.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.r.r.r.l.l.r.l (by decide +kernel) part_lrrrlrrrrrrrllrll part_lrrrlrrrrrrrllrlr

theorem part_lrrrlrrrrrrrllrrl : start.l.r.r.r.l.r.r.r.r.r.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlrrrrrrrllrrrl : start.l.r.r.r.l.r.r.r.r.r.r.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b36366c6cd82d9b1b36366c135b1ad1b36366c16b635a366c6cd82366c6cd8d9b05b36366c6cd826b635a366c6cd82d69b46cd8d9b04366c6cd86cd8d9b05b36366c366c6cd826cd8d9b0d9b1b360b66c6cd86cd8d9b046cd8d9b0d9b1b360b66c6cd86cd8d9b04d9b1b361b36366c16cd8d9b0d9b1b3608366c6cd8d6c16cd8d9b1ad826d36366c6cd82d9b1b36366c11b38d6c6b42d9c6cd8d684d9b1b36366c16cd8d9b1b36086cd8d9b0d9b1b360b66c6cd86cd8d9b04d9b1b361b36366c16cd8d9b0d9b1b3608d9b1ad86cd8d9b05b36366c366c6cd826cd8d9b0d9b1b360b66c6cd86cd8d9b040
  decide +kernel

theorem part_lrrrlrrrrrrrllrrrr : start.l.r.r.r.l.r.r.r.r.r.r.r.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x738da6c2e71b4d84e71ad8da16ce35b1ad08e66ce1738d9b09ce369b0b9c6b4d8435a6c6cd8d9b06b6368db3606b4d8d9b1b360d69b1b36366c05b3635b1ad82da6c6cd8d6c135b1b46cd8d9b05ad8da366c6cd820e71b361738da6c2738d69b0b9c6b4d84733670b9c6cd84e71b361738da6c21b4d8db360d6c6d1b0d9b1b36366c1ad36366c6cd80b66c6b636c1b3636b606cd8d9b1ad8366c6cd8d9b010
  decide +kernel

theorem part_lrrrlrrrrrrrllrrr : start.l.r.r.r.l.r.r.r.r.r.r.r.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.r.r.r.l.l.r.r.r (by decide +kernel) part_lrrrlrrrrrrrllrrrl part_lrrrlrrrrrrrllrrrr

theorem part_lrrrlrrrrrrrllrr : start.l.r.r.r.l.r.r.r.r.r.r.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.r.r.r.l.l.r.r (by decide +kernel) part_lrrrlrrrrrrrllrrl part_lrrrlrrrrrrrllrrr

theorem part_lrrrlrrrrrrrllr : start.l.r.r.r.l.r.r.r.r.r.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.r.r.r.l.l.r (by decide +kernel) part_lrrrlrrrrrrrllrl part_lrrrlrrrrrrrllrr

theorem part_lrrrlrrrrrrrll : start.l.r.r.r.l.r.r.r.r.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.r.r.r.l.l (by decide +kernel) part_lrrrlrrrrrrrlll part_lrrrlrrrrrrrllr

theorem part_lrrrlrrrrrrrlrl : start.l.r.r.r.l.r.r.r.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd8d8d9b0d9b1b1b360b66c6cd86cd9b06cd8d9b0d9b1b3604d9b1b1b3616cd8d6c366c2366c6b1b3636396c16cad948d9b1b1b3616cd8d8d9b09b36366c366c6cd82d9b1b361b36366c11b36366c366c2d9b1b361b3611b363635a6c369b1b46cb64d82d956ca82e55b2a56cab654a4
  decide +kernel

theorem part_lrrrlrrrrrrrlrrl : start.l.r.r.r.l.r.r.r.r.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6cce62e71c6ce1366c738e705ce39c3671ce08d99cc5ce38d9c239c71b385b3636366c26ab950b66c6c6cd85b3636366c26cd8d9b0d9b1b360b66c6cd86cd8d9b046cd8db0d9b0b66c6cd86d8d846cd8d8d9b0b66c6cd86cd84d956ca84
  decide +kernel

theorem part_lrrrlrrrrrrrlrrrl : start.l.r.r.r.l.r.r.r.r.r.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlrrrrrrrlrrrrl : start.l.r.r.r.l.r.r.r.r.r.r.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6cd8d8d9b0b66c6cd86cd8d9b04d9b1b1b3616cd8d9b0d9b1b3608d9b1b1b3616cd8d8d9b08d9b1b1b3616cd8d8d9b09b2ad950d9b1ad86cd8d9b05b3635b0d9b1b3609b36366c366c6cd82d9b1b361b36366c11b3635b0d9b1b360b66c6b61b36366c1366c6cd86cd8d9b05b36366c366c6cd821b36366c366c6cd82d9b1b361b36366c1366c6cd86cd8d9b05b36366c366c6cd82366c6c6cd85b36366c366c6cd826cd8d8d9b0b66c6cd86cd8d9b040
  decide +kernel

theorem part_lrrrlrrrrrrrlrrrrr : start.l.r.r.r.l.r.r.r.r.r.r.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1b3398b66c6b636c135b1c6ce16b6368d9b1b3608e66731738e36708d9b1b1b385b3636366c272ae543671b63685b38db1b426d36366c6cd82da6c6cd8d9b04738da6c2e71b4d84d9b1b3635b05b36366c6b6086b635b0d9b1b360d6c6b61b66c0d9b1b361b36366c1b36366c366c6cd80b6c71b385b6368d9b1ad826cd8d8d9b0b66c6cd86cd8d9b040
  decide +kernel

theorem part_lrrrlrrrrrrrlrrrr : start.l.r.r.r.l.r.r.r.r.r.r.r.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.r.r.r.l.r.r.r.r (by decide +kernel) part_lrrrlrrrrrrrlrrrrl part_lrrrlrrrrrrrlrrrrr

theorem part_lrrrlrrrrrrrlrrr : start.l.r.r.r.l.r.r.r.r.r.r.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.r.r.r.l.r.r.r (by decide +kernel) part_lrrrlrrrrrrrlrrrl part_lrrrlrrrrrrrlrrrr

theorem part_lrrrlrrrrrrrlrr : start.l.r.r.r.l.r.r.r.r.r.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.r.r.r.l.r.r (by decide +kernel) part_lrrrlrrrrrrrlrrl part_lrrrlrrrrrrrlrrr

theorem part_lrrrlrrrrrrrlr : start.l.r.r.r.l.r.r.r.r.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.r.r.r.l.r (by decide +kernel) part_lrrrlrrrrrrrlrl part_lrrrlrrrrrrrlrr

theorem part_lrrrlrrrrrrrl : start.l.r.r.r.l.r.r.r.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.r.r.r.l (by decide +kernel) part_lrrrlrrrrrrrll part_lrrrlrrrrrrrlr

theorem part_lrrrlrrrrrrrrll : start.l.r.r.r.l.r.r.r.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlrrrrrrrrlrl : start.l.r.r.r.l.r.r.r.r.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6d36c39b4371b0e66c6e361b3670e66d81ad366e0da6b980d35cc6cdc1b635cc1b4db0e6c1ad3671b1b6360e66c6cd86cd9c399b6018d9b385ccda6c273366c2e71b4d846ce70b67384d9ce16cd9c21b3636b60d69b1b0d9c6cd8d686cd8d9b1b3602e66cc6ce36d07336639c6cd8d811ccd9b0e71b60d9b3873366c0b67386cd9c1ae636738135a6c6c6d8d86ce366c6cd8366c6d9b016ce36c366c6c39c6b4d86ce366c6d020d9b46cda16cb646b68d9ad0b691b635b0db1b60b66c73684d9b1b361b39c399b816d35b0da6b9821b4b5cc4d696ce708db16e235a6ce616b4d9b309b2d90d7316ce709b39c2d9ce11b62dcc4db16b98873366c3671b60e66cd8738d69b02d9cc7336706ce6366ce040
  decide +kernel

theorem part_lrrrlrrrrrrrrlrr : start.l.r.r.r.l.r.r.r.r.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1ae4d7235a6b43696b626d8b6c472d9396d20e5b6272da46b935c86b6366c36c6b60b69b61b3684397272e46b4d721b62d73136c5ae623696d89b62db1072da4e5b48d7272e435cc5b39c26b98b673846d8b6c4db16d880d5a9ad46b5356a1ad35c8d5a9ab506ad4d6a356a6ad4396c9cb691ab5395ca06ad4d6a356a6b50e5b26cb691ab94e5728356a6b946ad4d5a86cb6c4da5b62395ca72b6500
  decide +kernel

theorem part_lrrrlrrrrrrrrlr : start.l.r.r.r.l.r.r.r.r.r.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.r.r.r.r.l.r (by decide +kernel) part_lrrrlrrrrrrrrlrl part_lrrrlrrrrrrrrlrr

theorem part_lrrrlrrrrrrrrl : start.l.r.r.r.l.r.r.r.r.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.r.r.r.r.l (by decide +kernel) part_lrrrlrrrrrrrrll part_lrrrlrrrrrrrrlr

theorem part_lrrrlrrrrrrrrr : start.l.r.r.r.l.r.r.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1ad35a35a3569b435a6b46b4d686cb693696d88d726b9035a6b91ad1b2d935a1ae4e5c8d69ad0db16d89b62dcc472da4d96d880d5a6ad1ab51ad361ab4d5a356a356c9ab40d66b45b358d9b3426b35a26ccd8d99b0b5a46ae4b5c9366738d85ace71b08d725ae48e71c6e1ce38d9c16ad486b4ad6942
  decide +kernel

theorem part_lrrrlrrrrrrrr : start.l.r.r.r.l.r.r.r.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.r.r.r.r (by decide +kernel) part_lrrrlrrrrrrrrl part_lrrrlrrrrrrrrr

theorem part_lrrrlrrrrrrr : start.l.r.r.r.l.r.r.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.r.r.r (by decide +kernel) part_lrrrlrrrrrrrl part_lrrrlrrrrrrrr

theorem part_lrrrlrrrrrr : start.l.r.r.r.l.r.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.r.r (by decide +kernel) part_lrrrlrrrrrrl part_lrrrlrrrrrrr

theorem part_lrrrlrrrrr : start.l.r.r.r.l.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.r (by decide +kernel) part_lrrrlrrrrrl part_lrrrlrrrrrr

theorem part_lrrrlrrrr : start.l.r.r.r.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r (by decide +kernel) part_lrrrlrrrrl part_lrrrlrrrrr

theorem part_lrrrlrrr : start.l.r.r.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r (by decide +kernel) part_lrrrlrrrl part_lrrrlrrrr

theorem part_lrrrlrr : start.l.r.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r (by decide +kernel) part_lrrrlrrl part_lrrrlrrr

theorem part_lrrrlr : start.l.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r (by decide +kernel) part_lrrrlrl part_lrrrlrr

theorem part_lrrrl : start.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l (by decide +kernel) part_lrrrll part_lrrrlr

theorem part_lrrrrlllllll : start.l.r.r.r.r.l.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x7356a3b0dc70b9724d6b46d1ad395ca35ac1b336c705ba8e371c235a9ad1b535a1b8c6cd8d16cdab6439c366c6c26b4d996ca366b4356a732b7191b35a0d9ad1b46b4e0b572b46ad4d996cc86b535a9ad06d35ac39b410
  decide +kernel

theorem part_lrrrrllllllrll : start.l.r.r.r.r.l.l.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6ce36c70e66cc33666d8e1ccd986356a6cb546ad539a86cd6366cb5069b35a38d6a6b51b43671b3834366cd8d8366d1c6cd8e1b38d9c1a6cd68e35a9b470d99b38391ad4d68d69ad0d69ad46b5368364d6c9b91b61b93636c1b35a368d6a6d46d06cc1b366c7380d9b1b16b63626d8d6b0e6c2d9b386b611b35a1b36362d9b1b1366b1b35a1b4dac16ce3670d9ce08d672d03399b386cd85cb926cd8d9ad1b43671b38339c6d8e1b39c186d8e366b51b0d9c6ce0e4e6b5a1b8738dc1c8d5a9ad46d872d64dc8dac1b8da369ad1b606cc6b4d5a8da3665b326cb6711b60d9c6cd68da0d981d38b5366c6d85d8e2366c6c5b38e49b38d9b0d9b82e66ce1b36106ad5a359ccb435ac6cd6818
  decide +kernel

theorem part_lrrrrllllllrlr : start.l.r.r.r.r.l.l.l.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x6b4d2e719366c6c5b3635a235a65b36349b39c39a2e71b386b610d5a9ab991ab65395b320d6b1ad686d8db02d95d8cb646ce34b66371ce1ad85b38d98c1b53596c9ad38b641ad635ab4369b6068
  decide +kernel

theorem part_lrrrrllllllrl : start.l.r.r.r.r.l.l.l.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.l.l.l.l.l.r.l (by decide +kernel) part_lrrrrllllllrll part_lrrrrllllllrlr

theorem part_lrrrrllllllrr : start.l.r.r.r.r.l.l.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1ab953a56c9ad8d8ba50da9ab56835a6b586cdb02dd46c6e8d84d6c6b45d29b58d9ac39b0b6731ad846d61b336635b0b6731ad1366b1acd96a1b58d9ac16ce3670d9b38235b3072b4d9c5d28d6b0d9c5ca736362d6c6c46b5816ec54ec55ccd9c366c2ec50e6ae95a0da6d61cda08
  decide +kernel

theorem part_lrrrrllllllr : start.l.r.r.r.r.l.l.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.l.l.l.l.l.r (by decide +kernel) part_lrrrrllllllrl part_lrrrrllllllrr

theorem part_lrrrrllllll : start.l.r.r.r.r.l.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l.l.l.l.l (by decide +kernel) part_lrrrrlllllll part_lrrrrllllllr

theorem part_lrrrrlllllrll : start.l.r.r.r.r.l.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1caf239c6cb64d5b21db26d9035d88e59b1bb13976381b32ec5c9b0e5c9c9b31b8d8d9b839b1b0ec5c836c9b32ec6731b0365cb9361cb39b46ce1c86da4d973398d806d8e36764ec87603a6ce399cc6c366c3a5d26d336ce1836cd86d68768e07366c6da6730738e701ae71d63ae070e6c6c6cc763b0e706b4d8d9b8366399ba1b360738dc39c35ad1ad874d8d6c1cdb0d9d01acd358d6c6cd1b343c9b26d8e391adb1b0e71b0db1b61b63a01aad363999a6cd8ec3660d9b1acd4d9b303566a6ccd351ad6a03cb93986cbc761ce1b0d738c359b386b1b31b370e6c6c3a6d1b835c6e386e380d96c9ab646b4d8d9b1d1b386c36734d800
  decide +kernel

theorem part_lrrrrlllllrlrl : start.l.r.r.r.r.l.l.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1cd39c358e786c366c6cce70734e70e71b80d96c72d61ad98d99b8d80f38c761b71b1b0dce3607633ac63c6b1d9b0d80d973398d86b3399b3706cec06ec4e99cc7670d8e6039999cb6c366c1e635cc69b4dcc06b9d1c63d199d3636399e01d35b3630dd076c7361cd8738e703cda370e71b80eb4e6c366e839b1b61ad39b01d71ad86cd8e6c1b68da36c6d80369b2e7075a369c7381b3366c6ce0d9ce86c6cdcc366c01cce70e6c6e0e5c8f1ae98d36b46ce9b01e70e6c6e80e66db0d9b06cd9b81ae99e868d9b5cc35a03ce39c1d87a6b61ba1d368dd03ce39c079b1b0e71b83b386ce0eb361b366c398d6b46b6076a6e0e9ad86e800
  decide +kernel

theorem part_lrrrrlllllrlrr : start.l.r.r.r.r.l.l.l.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6d8bcb913cb4761dd1b1b8d83cb90369b64762dcb91b6037b11b30ee8d8dd1b079721e5d9c3c87638f1d81d3a8d6c6b6603b8dd4367380757361b361d3a35ad03b3c8d9b03b4dd0f18d69cd8734e9ad80765ce1ce39d81b64d5b36006bb1726c738dc36730e746e0ec5c83ba36371b079721d6c6cd87953572d06d8db0e9b603cda370e6d1b801bcb913cb91771ba46cdc0f2e40dc762f2e47600
  decide +kernel

theorem part_lrrrrlllllrlr : start.l.r.r.r.r.l.l.l.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.r.l.l.l.l.l.r.l.r (by decide +kernel) part_lrrrrlllllrlrl part_lrrrrlllllrlrr

theorem part_lrrrrlllllrl : start.l.r.r.r.r.l.l.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.l.l.l.l.r.l (by decide +kernel) part_lrrrrlllllrll part_lrrrrlllllrlr

theorem part_lrrrrlllllrr : start.l.r.r.r.r.l.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x766b60ecd83ec0f1d789b3607d80dcd8e1ce478f0d9c760d5d1b381cf23b3c361b671b37200
  decide +kernel

theorem part_lrrrrlllllr : start.l.r.r.r.r.l.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.l.l.l.l.r (by decide +kernel) part_lrrrrlllllrl part_lrrrrlllllrr

theorem part_lrrrrlllll : start.l.r.r.r.r.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l.l.l.l (by decide +kernel) part_lrrrrllllll part_lrrrrlllllr

theorem part_lrrrrllllrll : start.l.r.r.r.r.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1ad38d8d4d699ad386b42d6b49ad91b53686c9ad9368d72d26b64369c73813699a56b54da39c3648
  decide +kernel

theorem part_lrrrrllllrlrl : start.l.r.r.r.r.l.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1ad2e65cd8d136c3572a6367135c9738d8d69b09b61cb64b671a6b4d84db06cb64da35a9c0b5a71a6b4b5a35a19ad8d8d935a6b61ab64d60d86b61b334b66726386ab69c64e26d33598d68da66b4c6b433571cb46ad935721b2b94d5a35a9ab6506c366cc35a6c72d1b335a396c866b636359b0d69b361ab535a0d686cd9c0d99b316d36c8e6366d1b826cd686cccb5ad1b473136818
  decide +kernel

theorem part_lrrrrllllrlrr : start.l.r.r.r.r.l.l.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1b2b6539b1b173636235ac355b29cccb9b1b11ad8366b46b586d382d95ca6e362d69b11ad61b32d699366c6c5b3636235ac1ad35a36c35a6ad46b58135ac6cd61b3859b6366c39b0b1ab5396c8d5a9b4366ad1ad90ccd69b2d46ad4e5aa1b358d9ad0661ad8d8d2d69ad91b3613635a9b46c6d266b4b6a365ad0d6c9ab650c6c1aada64da71a5cda362366b43595b4e349b416d36c39b0b6731ad1359ab51acd96c86d635ad05b358d9ab4369b58235b30d9b1b35a1b36c16ccd98d9b09ad396c8d6a6e4366b46b356a0cd66cb51ab5365aa1b358d9ab061b36c6c0d9c5b32736362e71b11ad686e362d69b136c6d687385b36c3708d66b408
  decide +kernel

theorem part_lrrrrllllrlr : start.l.r.r.r.r.l.l.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.r.l.l.l.l.r.l.r (by decide +kernel) part_lrrrrllllrlrl part_lrrrrllllrlrr

theorem part_lrrrrllllrl : start.l.r.r.r.r.l.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.l.l.l.r.l (by decide +kernel) part_lrrrrllllrll part_lrrrrllllrlr

theorem part_lrrrrllllrrl : start.l.r.r.r.r.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x72e4ec5c8d9ab91ad4726b4d8db1ccd0e9cc0d9789b2f461b36363569ad1b0d96cc3b3135a69b36361b3633669b346c1d69b0d99b300f4f21c6738ec89e62cdb1e1d8eccc1ce8eb01ce34dc6c35b30d6a6cd0ec761b1d89b4ec3b1e0e9d47606b4e36364da6b46c6cd80e599ac6cb9399c68366cb1ad5a84e667331e39c370de1c396cc1b393639c6e873a3586e38dc701ce34d9c366cc39c69b3839c6c6e387b0e63c6e06ccdc61b4da399c39c6cd806cd8d999ac3669b3336660d69b3351b359a803cd63347536ac38f44771365a6a72c6cb6636d1c69ccd06cf286b358da20
  decide +kernel
