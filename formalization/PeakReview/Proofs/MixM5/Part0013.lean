module

public import PeakReview.Proofs.MixM5.Part0012

/-! Mixed root 5, leaves 282563 through 304530 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M5

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrlrrrlrrrlrl : start.l.r.r.r.l.r.r.r.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6d368d68d69ad0b66c6c6b361366c6cd86d3635a6b416cd8d9b0d9b1b3608d69b1b34d9b0d86b4d68d685b36366c366c6c2366c6b3586cd8da16cd8d66c369ad09ad2ad950b66c6c6cd85b3636366c26cd8d9b0d9b1b360b5a6cd1b36366c11b36366c366c6c2d9b1b346cd846cd8d9b0d9b0b66c6c6cd84d956ca84d956ca956cab654a8
  decide +kernel

theorem part_lrrrlrrrlrrrlrrl : start.l.r.r.r.l.r.r.r.l.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b34cd9b0b6699b361359b36366c16cd366c6cd8235b25ad692366c6cd86cd8d85b36366c366c6c26cab6542d9a66cd85ad34d9a26ccd9b1b360b59a6b4d6846b692d6b246cd8d9b0d9b1b0b669b31b3613655aa84
  decide +kernel

theorem part_lrrrlrrrlrrrlrrrl : start.l.r.r.r.l.r.r.r.l.r.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b3636366c2d9b1b361b36366c136669b345ad4d9a6cd08d9b1b1b3616b4d36688d9b1b1b3616cd8d8d9b09b2ad542d9a6cd1b36366c16ad6366c6cd826b4d5a8b66b446cd35b0d9b1b360b59b1b36366c135a6ccd985ad356a21b36366c366c6cd82d9b1b361b36366c13666cc6cd8d9b05ab53669b3608d9b1b361b3616cd8d9b0d9b1b3609b34d8d9b0b59b31b36366c104
  decide +kernel

theorem part_lrrrlrrrlrrrlrrrr : start.l.r.r.r.l.r.r.r.l.r.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b36366c366c6cd8366c6cd8369b0b66c6cd86cd8d9b06cd8d9b0d9b1b3606cd8d9b04d9b1b361b1b36366c1b3616cd8d9b1b361b0d9b1b3608d69ad8763b06e86cd85b3636366c235a6b1b46b4d685b3636359b09b2ad950b5b1d86cd8d6c1d8ec3b1d81b36366c1763a3635d30d9b1b3609b363b1d86c366c6cd82d9b1b361b36366c11d8cec7435a366c6cd82da6c6cd8d9b04ec66c6b46cd8d9b05ad36366c6cd821b36366c35a6b472d35a0b66c6cd86b4d8d66c1366c6cd86cd8d9b05b36366c366c6cd82366c6cd366c361ad3616cd8d9b0d9b1b3609b36366c366c2d9b1b361b36366c104
  decide +kernel

theorem part_lrrrlrrrlrrrlrrr : start.l.r.r.r.l.r.r.r.l.r.r.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r.l.r.r.r (by decide +kernel) part_lrrrlrrrlrrrlrrrl part_lrrrlrrrlrrrlrrrr

theorem part_lrrrlrrrlrrrlrr : start.l.r.r.r.l.r.r.r.l.r.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r.l.r.r (by decide +kernel) part_lrrrlrrrlrrrlrrl part_lrrrlrrrlrrrlrrr

theorem part_lrrrlrrrlrrrlr : start.l.r.r.r.l.r.r.r.l.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r.l.r (by decide +kernel) part_lrrrlrrrlrrrlrl part_lrrrlrrrlrrrlrr

theorem part_lrrrlrrrlrrrl : start.l.r.r.r.l.r.r.r.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r.l (by decide +kernel) part_lrrrlrrrlrrrll part_lrrrlrrrlrrrlr

theorem part_lrrrlrrrlrrrrlllll : start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x78cd6c760ec6763a0d9b1b36366c360b5d8c6d1b36366c135b1d86cd8ec1d8e8ec7606cd8d9b05d8cd8d68d9b1b3608d74c6d1b36366c36366c6b61b05b34d9b1b3609d2ec635a366c6cd82da69b36366c10d9b1b361b1b36366c361b36366b05b36366c7361b0d9b1b3609b36366c35a6b46b4e5a0b66c6cd86cd68d66b046cd8d9b0d8d9b1b361b36366c0d9ad1b0b66c6cd86c6cd8d9b0d86cd8d9b04d9b1b361ad35a3616cd8d9b0d9b1b36082
  decide +kernel

theorem part_lrrrlrrrlrrrrllllr : start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1b36366c366c6cd83669b361b34d9b03669b361ac6c2d9b1b61b36366c1b363b0d9b1ad81b36366c6cd86c1366c6cd86cd8d9b06cd366c3669b3606b358d85b36366c36366c6b61b36366c0d9b1b3608e9d86b4ec1b1b34d9a2763a3b1d835d2366c6cd86c6cd8c16b4d6c35a6b60dd0d93b1d87631d33a61b363608d9a6cd86cd366c1b34d9a1b49b36366c36366c6cd86cd8d9b0366b46d05ad35a368d6a4d69ad1b361b2e7135d209b36366c356a3692d9b1ad242
  decide +kernel

theorem part_lrrrlrrrlrrrrllll : start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.l.l.l (by decide +kernel) part_lrrrlrrrlrrrrlllll part_lrrrlrrrlrrrrllllr

theorem part_lrrrlrrrlrrrrlllr : start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x6d368db1b0b66d3684e66cd8db06cd9a73606b4e6c3669b360d69b3416bb1c35b63c0db1c6c7363b0d9b1b36023699b25b8db1b09b8d69d83635a6cd12d9d8ec1ae91cd8db0d9b1b360d69b360436c71b626d36c36c6d816b4db0d9a6cd8369b34364ec786cd8d9b06d8ec366c6cd81b363609b38d92d6c6cd86b51b242db85e26d368d6d8f06ce6c7602dc6d8dcc11b3a6d0b6c4dc9b1e3366c6cd836c71b3635b016b35b1aec74087368db1b60b673684e66cd8db073366c6d81b36366c16d8d7638366c6cd82369b61ad8d85b8da6d826d8f0d9b1b360da761b36366c0d9b1b0b67363b073366c6d81b36366c104
  decide +kernel

theorem part_lrrrlrrrlrrrrlll : start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.l.l (by decide +kernel) part_lrrrlrrrlrrrrllll part_lrrrlrrrlrrrrlllr

theorem part_lrrrlrrrlrrrrllrll : start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6d3730d9b1ccd82e71b635b04d99b1b63b0d9b1b3606cd8d9b05b36399b0d9b1b3608d76386b6c781b638d8db1d86c16d36c366c733609b3636c366c6cd835b1d86cd8d6c0d9b1b360bb1c6c7633b1d81b36366c10e66c7638d86cd8d9b05ad8d6c366c6cd826cd8d9b0d9b1b360b66c6cd86cd8d9b047363b0d8d9b1b61b36366c0d9b1b360b99b1d8e361b36366c1366c6cd86cd8d9ac16cd8d9b0d9b1b36082
  decide +kernel

theorem part_lrrrlrrrlrrrrllrlr : start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1d8e366c6cd836c786cd8d9b0366c6cd86c6cd8d9b0d82d6d8ec1b366c6d81b36366c6d86c1366c6cd86cd8d9b06cd8d9b0d9b1b3606cd8d9b05b3639b0d8d9b1b361b36366c0d9b1b3608d9b1b61b36366c1b3639b0d9b1b3606cd8d9b0d8d9b1b361b36366c05e3366c6cd83b1c6cd8d9b0366c6cd86c6cd8d9b0d826cd8d9b0d9b1b360d9b1b361b36366c0d66b46b4d682d9b1b361b36366c1b36366c366c6cd81b358d9b04366c6cd86c6cd8d9b0d9b1b3606cd8d9b05b3639b0d8d9b1b361b0d9b1b3609b36366c366c6cd82d9b1b361b36366c11b36366c363669b361b34d9b0366b46d0b66c6cd86c6cd8d9b0d86cd8d9ad04d9ad1b34d9b0d686b4d68d685b36366b4366b1ad35a082
  decide +kernel

theorem part_lrrrlrrrlrrrrllrl : start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.l.r.l (by decide +kernel) part_lrrrlrrrlrrrrllrll part_lrrrlrrrlrrrrllrlr

theorem part_lrrrlrrrlrrrrllrr : start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1b9b42ec4da6d86cd9b1d8399b3636c05b8db1aec702366d37305b9c26f18d76383b1c6cd8d9b06d8ec366c6cd80b69b46b6c760e66cd8db010da6d1ad8d6cd8ec05b369b609e3366c7360ec71b36366c0d9b1b360b5d8e1adb1d81b36366c11b98db0d6c6d82e6d1b635b04db1d86cd8d9b06d3b0d9a6cd81b3636173366c6d83c66cd8e6c0d9b1b36082e5a739b42ec478b4d9b4dcc1739c21b70bb1369b46b6366c16e36c6d82366d3685b626e637638366c6cd82da6d1ad8d6c104
  decide +kernel

theorem part_lrrrlrrrlrrrrllr : start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.l.r (by decide +kernel) part_lrrrlrrrlrrrrllrl part_lrrrlrrrlrrrrllrr

theorem part_lrrrlrrrlrrrrll : start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.l (by decide +kernel) part_lrrrlrrrlrrrrlll part_lrrrlrrrlrrrrllr

theorem part_lrrrlrrrlrrrrlrl : start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1d8b4ecc5d235a6b4371b4da173709aec70d68db1c6c7363c366c6cd80b69a6b6366c11acdb18b5d36136673a35a760d85ae5b1b420b5a6b46b4d6878b4d6d8da179a23b169d9a2e904ecd1749da68bac474b4ea5a1d8e8ec760d748d9b1b36366c360b5a6c6cd8d9b04ec746c74b61b36366c16b4d8d9b1b3608da69b363616b366c6b426b4d366c6c2d66cd8d9b0416b4d68d69ad0d66cd8d6c175a6c26b366c6cd82d6b63684769b0bac4eb63685d9a208
  decide +kernel

theorem part_lrrrlrrrlrrrrlrr : start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1ad36e1788e5a769b0bb10ec5c9ce36c6bb1c0b66d36847370bb1369b61ae6c760e66cd8db01738db1bc6082d69ad1ad35a1ad36c5c8d69ce6d0bb104d66bb1c35d8e81769b426ccd6c761b1d8e8d82d6cd8d68475d26c2ecd135d2d8da1769a21ae6c760e66cd8db0366c6cd8e6c360b731af186cd8d9b04d9b1b361b1b3635b0d9b1b3606cd8d9b05cd8ec363b1d86c366c6cd823b1c6cd8ec1d8e3b1d81b36366c6cd86c16bb1d0d68d9b1b3609ad8ec366c6b60ec761d8ec0d9b1b360bb1d1b1ae986cd8d9b041762e93b345d88e969d2d0e6d1ad8d6c16cda6d09b3635a366c6cd82da6c6cd8d9b046cd366c73360b5b635a1369a6cd8d9b05acd9b1ad8208
  decide +kernel

theorem part_lrrrlrrrlrrrrlr : start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.r (by decide +kernel) part_lrrrlrrrlrrrrlrl part_lrrrlrrrlrrrrlrr

theorem part_lrrrlrrrlrrrrl : start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r.r.l (by decide +kernel) part_lrrrlrrrlrrrrll part_lrrrlrrrlrrrrlr

theorem part_lrrrlrrrlrrrrrl : start.l.r.r.r.l.r.r.r.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b338db46c2da6cd876366c1b4d99b06cd5a84d6c6e38dc6e05cd9b0db60e6b4d86db0366c6cd8d9b0d9b1b3602399d1b70d85b4d99b0f1ad366c0e71b34d9b03669b361b1b34d9a08db46f06dc1b3636b416ccd8d99b0d8d9a6cd86cd366c0d9b1b09b2ad9a6cd150b666c6cd86cd8d8d9b06ccd8d99b06d3616d368d99b1b3360d69ad09b3636366c369b1b360d9b1b1b6361ad36366c0d9b1b360b66c6cd8d9b0da1b4d8d69b411b3363666c366c6cd86cd8d9b03669b361b34d9b03669b361b1b0b666c6ccd61b46cd366c3669b3606b4d68d6846cd8d9a6cd86c366c6c2d9b1b35a1b363684d956b4a84e55b3668a956cd3668ab654a8
  decide +kernel

theorem part_lrrrlrrrlrrrrrrl : start.l.r.r.r.l.r.r.r.l.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1ab662d65cd68d13b3616ae761b1ad08e9748d99b46d8d85ad3666c36c6b4d9b0371d3a0d9b1b09aad542d65ad356c345b34cd9b09aec761d31b342d66cd8d9b04752d6c91b3363666c359b361acd9b03a7474ec0d9b1b0b66c6cd86cd8d84d956ca84
  decide +kernel

theorem part_lrrrlrrrlrrrrrrrll : start.l.r.r.r.l.r.r.r.l.r.r.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x78cd6c760ec6763a0d9b1b361b36366c1b36366c366c6cd80b5d8c6d1b63c3639b1b61b36366c04d6c761b363b0763a3b1d81b36366c36366c6cd86c17633b1d0d68d9b1b36366c3608d749b46cd8d9b0d9b1b360d9b1ad86cd8d9b016cd35b1d86cd8d6c1d8ec3b1d809d2ec74368d9b1b361b1b3635b0d82d9a6cd8ec66c10d9b1b361b36366c1b36366c366c6cd81b36366b05b3636c366c6cd8366c7361b36366c0d9b1b3609b36366c36366c6cd86c35a6b46b4d682d9b1b36366c361b35a359ac11b36366c366c6cd83669b361b34d9b0366b1b0b66c6cd86cd8d9b06cd8d9b0d9b1b3606cd8d9b04d9b1b361b1b34d9b0d9a6cd81acd63616cd8d9b0d8d9b1b361b0d9b1b36082
  decide +kernel

theorem part_lrrrlrrrlrrrrrrrlr : start.l.r.r.r.l.r.r.r.l.r.r.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360d99b1b3360d9b1b361ab50b66c7361b36366c1b363b0d9b1ad81b36366c366c6cd8366c6cd86cd8d9b01366c6cd86cd8d9b06ccd8d9b06d356a16cd8d9b0d9b1b360d9b1ad86cd8d9b0366c6cd8d9b0d823a6b4758ec1b1b3363666c356a16b635b0ec6b60dd0d9b08d9b1b361b36366c1b3363666c1b4d85ad35a368d6a6b426ad4ab6542
  decide +kernel

theorem part_lrrrlrrrlrrrrrrrl : start.l.r.r.r.l.r.r.r.l.r.r.r.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r.r.r.r.r.l (by decide +kernel) part_lrrrlrrrlrrrrrrrll part_lrrrlrrrlrrrrrrrlr

theorem part_lrrrlrrrlrrrrrrrr : start.l.r.r.r.l.r.r.r.l.r.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6d33670b66d36c1366b636c1b5b06b4d9b0da85aec70d6d8f036c71b36366c1b4ec366c6cd808d99b316d6c3760d8d69b3361ad423671b1b63616b6366c36c6cd835a6ccd8366c272ad6a542db85e26d368d6d8f06ce6c7602dc6d8dcc11b369b42db13726c78cd9b1b360da71b3635b016b35b6386bb1d021cda3731b982d9cda1399b3636c1ccd9b1cd81b3636c36366c6cd86c16f18d7638366c6d8e3608da6d1b6361738da6e609b4f0d9b1b360e71b34d9b03669b361b1ad36682d9cd8ec1ccd9b1b607363c36366c6d86c104
  decide +kernel

theorem part_lrrrlrrrlrrrrrrr : start.l.r.r.r.l.r.r.r.l.r.r.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r.r.r.r.r (by decide +kernel) part_lrrrlrrrlrrrrrrrl part_lrrrlrrrlrrrrrrrr

theorem part_lrrrlrrrlrrrrrr : start.l.r.r.r.l.r.r.r.l.r.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r.r.r.r (by decide +kernel) part_lrrrlrrrlrrrrrrl part_lrrrlrrrlrrrrrrr

theorem part_lrrrlrrrlrrrrr : start.l.r.r.r.l.r.r.r.l.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r.r.r (by decide +kernel) part_lrrrlrrrlrrrrrl part_lrrrlrrrlrrrrrr

theorem part_lrrrlrrrlrrrr : start.l.r.r.r.l.r.r.r.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r.r (by decide +kernel) part_lrrrlrrrlrrrrl part_lrrrlrrrlrrrrr

theorem part_lrrrlrrrlrrr : start.l.r.r.r.l.r.r.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r (by decide +kernel) part_lrrrlrrrlrrrl part_lrrrlrrrlrrrr

theorem part_lrrrlrrrlrr : start.l.r.r.r.l.r.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r (by decide +kernel) part_lrrrlrrrlrrl part_lrrrlrrrlrrr

theorem part_lrrrlrrrlr : start.l.r.r.r.l.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r (by decide +kernel) part_lrrrlrrrlrl part_lrrrlrrrlrr

theorem part_lrrrlrrrl : start.l.r.r.r.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l (by decide +kernel) part_lrrrlrrrll part_lrrrlrrrlr

theorem part_lrrrlrrrrllll : start.l.r.r.r.l.r.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1b35a366b4359ad1ad0b5b1ad61b35a366b4135a6d2e46b4d9721ad35a5b6235b216b4d68d69ad0d69cb46b4db17208d9ad1b46d26d8d6b0da6d05ab67135a35b24d6c9ad46b69c4d6c8235a6d1ad26d368d69ad06ada6d84d6c8d6b4935cc9ada711ab6731b6135ad205b4da3692d6c9ad1ad490da6d1ad8d6c16e369b426cd68d66b435a6b46b4d682d6c6cd61b35a366b411b636c35ac6b582e71b636c135a6b46b4d686b4d68d69cb416cd68d9ac359ad1ad35a086b635ac366b46cd68369b61ad8d6c0d69ad1ad35a1ad3c5a35a6d8b906cd68d66b435a6b46b4d680b66b46cd686b35a3686d8db0d9ac6cd681ad3c5a35a6cb90d69ad2db11ad690d69ad1ad35a1ad3968d69e2d010
  decide +kernel

theorem part_lrrrlrrrrlllr : start.l.r.r.r.l.r.r.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1b4b9399b6385b3a708d96b4e7308e71d3364e71b3605b2d72435a6d8b91ad36c5c873366d3686dc0b99b369c373810
  decide +kernel

theorem part_lrrrlrrrrlll : start.l.r.r.r.l.r.r.r.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.l.l (by decide +kernel) part_lrrrlrrrrllll part_lrrrlrrrrlllr

theorem part_lrrrlrrrrllrll : start.l.r.r.r.l.r.r.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1b369b42e6c4d6c6b61b358d9ad05b4da35b1ad8239c6d36c16ce6c26cd8d9ac366b46b35a0b6c6b61b358d9ac10da6d1ad8d6c1b369b606cd68d9ad0d69ad1ad35a0d6c6b61b358d9ad016d8db0d9ac6cd60e6d1b635b0359ad1ad35a1ad35a35a6b41b358d9ad0d66b46b4d6808
  decide +kernel

theorem part_lrrrlrrrrllrlr : start.l.r.r.r.l.r.r.r.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x6d8d6c366b1b35a0b69b46b635b04d69ad1ad35a1ad35a35a72d05b35a366b435a6b46b4d68235ac6cd61b35a359ad05b636c366b1b35826b4d68d69cb435a762e46b4e6c5e20b59ad1ad35a1ad35a35a6b410d9ad1b35a1ad35a35a6b41ad8d6c366b46cd681ad3968d69d8b90d69cb472d366cda17370835a6b46b4d686b4d68d69cb405acd68d66b435a6b46b4366b1b35a1acd68d66b40d69b98bb11ad35a5b621ad399c96cda6d08d6cd21ad35a35a78b435a6d8bc46b4d9ce16d8808
  decide +kernel

theorem part_lrrrlrrrrllrl : start.l.r.r.r.l.r.r.r.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.l.r.l (by decide +kernel) part_lrrrlrrrrllrll part_lrrrlrrrrllrlr

theorem part_lrrrlrrrrllrr : start.l.r.r.r.l.r.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6d8bb1366cda16d88db1749b369b60b6738436c761b4da35b1b360dc6d8db016d3b0db1b61b36361ce36c6d808e5a72d1cb4ec5c86b66cda1b60b99b369b436c10
  decide +kernel

theorem part_lrrrlrrrrllr : start.l.r.r.r.l.r.r.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.l.r (by decide +kernel) part_lrrrlrrrrllrl part_lrrrlrrrrllrr

theorem part_lrrrlrrrrll : start.l.r.r.r.l.r.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.l (by decide +kernel) part_lrrrlrrrrlll part_lrrrlrrrrllr

theorem part_lrrrlrrrrlrl : start.l.r.r.r.l.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1ad3968d69d8b90d69b62db11ad366c5b620d69ad1ad35a1ad3968d69cb40e66d36c16b9c26b4d359ad1b3582d66cd8d684769b0bac4d6b636176621b636c366b46cd682e9b46d8db04d69ad1ad35a1ad3968d69cb416cd68d66b0d69ad1ad35a08d6b1ad86cd68da16d3635ac6b5826b4d68d9b0d69ad1ad0b66c6b46b4d68d69ad041d8b935b4d17588d69d2d0d9d3a16d89ad8d6c366b46cd682da6c6b635b0473369b42d7384da69acd68d9b05acd9b1ad080
  decide +kernel

theorem part_lrrrlrrrrlrr : start.l.r.r.r.l.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6b4e5a35a72d0d69b62e46b4db1720d69ad1ad35a1ad35a35a6b40d9ce16d89b4db0d6c6cd60b9b1b4db046cda6d0b9b135b1ad86cd68d9ad05b4d8d6c6b5821cd8db1b60b66cda1366b1b35a1acd68d66b416d8d6c366b1b35a08da6d86b635ac1738da6d826cd68d66b435a6b46b4d682d6b1b3586cd68d66b41072d3673616d88f1726cda6d0b5b8436c5c9b368db1ad82d9b4da11b370b6c4da6d86b635ac1736369b6080
  decide +kernel

theorem part_lrrrlrrrrlr : start.l.r.r.r.l.r.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l.r (by decide +kernel) part_lrrrlrrrrlrl part_lrrrlrrrrlrr

theorem part_lrrrlrrrrl : start.l.r.r.r.l.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.r.l (by decide +kernel) part_lrrrlrrrrll part_lrrrlrrrrlr

theorem part_lrrrlrrrrrl : start.l.r.r.r.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6ccd98b66c6c6d36135a733985b398d9b1b3608d5cc5b38e8d6c6c2359cc6d3636c366b1b05cab65435a6b46b46b4d685ad673135b5b08d6ad88e5cce36c709ad509b4da369b435a6b46b4d682d789ad1aeb44d721ada6ce6135d688d6b36989ae6b61046b4da359ad0d69ad1ad0b5ab49adb446b4d97486cb5a736135ad211ad35a35a6b435a6b435acd626b9ad846b4d725ce9c21ce2d9ce84d6ccd482d6956b5a4a835aa56d2ad6c9528
  decide +kernel

theorem part_lrrrlrrrrrrl : start.l.r.r.r.l.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1ad5a4d735a235ab48d6cce989ad4369b86c6d3685ad35a368d69ad09ce366369b1b4da0b69b1b346b4d68d69ad046cb5b18b596cd63446d368d6b4366b46d0b5b26b91ad35a1ad365c8d6c84da55ad2a0
  decide +kernel

theorem part_lrrrlrrrrrrrl : start.l.r.r.r.l.r.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6cd69b60dad0d69b42d76386cdb1c1acd68d66b4135a6b46b4d686cb91ad91ad6935a16b4d68d9ad1b361cb435a78b46b4d97208db1bc1b61ad3685ad935c8d68d6b26b4235a6d1ad1ad35a16b5a4d6da235ad235ace626b509b4ab5a950da6d86b6366b05ce369b609acd68db1c6b435a6b46b4d682d6b1b35a1acd68d66b411b636c366b46cd682da6d1ad8d6c139b1b61ad1b3636c35a1ad3968d69cb416cd68e66b435a6b46b4d6821b358d9ad0d66b46b35a0b6c6b61b358d9ad04d69ad1ad39686b4db17235a6cd8b6c416b35a35a6b435a6b46b4d682366b46cd686b4d68d685ad635ac366b46b35a09ad365c8d69b2e4356cda26b642d69ad1ad39686b4f168d69b4b9040
  decide +kernel

theorem part_lrrrlrrrrrrrr : start.l.r.r.r.l.r.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6cb93699b316cda6d08d6cce6235a5b38e369b09ad50d69b62db11ad367385b621d8b939c6d8db05b36742397274cdb18b66d36840
  decide +kernel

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

theorem part_lrrrrl : start.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b34e71b0d9b636c3b1d836c6d8763b01b36c6d8763b06d8db0ec7601bb1d874ec1d8ec39c0dd8ec3b1d0ec761ce01b4ec761d8ec1d8ec3b1d80da6d8db0ec760ec6d8763b00e763a39c39c7381ce9d1ce1ce39c00d99ce361ad36b1ad61d8db06d8db0ec760366d8db0db1d836c6d86d8ec03763b0e9d0ec761ce06ec761d38763b0e74035a6d8db0ec760db1b61d8ec06d36c6d8763b06d8db0ec7601ba761ce1ce39c0e763b0e70ec71ce0035b361b9c6c6cd83738d8e66c0eb475a0db36366c1b66c6cd81b5a36b406b637334d9b0756cc1cc6d9a6cd836ccd983ad1da00
  decide +kernel

theorem part_lrrrrr : start.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1ab663569b35a368dc9d0d9ad1b35a1ae5a35ad01ada6d1b46d3a07a9d1d1ce0f286b366b46cd686d636b41b58dac36c6d80d66cd68d9ad0dad1b5a0dac6b5a1b636c03763b0ec760ec761d8ec06eb1d1ce1d8ec3b1d800d5ada6d1b474e835b4da369b43a71d3a0356d368db0dad1c0f38ec3b187940de671a3b36360f338d0ea61ea50
  decide +kernel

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

theorem part_rll : start.r.l.l.ok := by
  apply Work.checked _ 0x1ab7586748d9b1b99b0d738d8dc703ac766c0ecd873671ce073ad00d5bac38e4356d4d738dc0dd6836b47581d0ecd866b272c6cd8d9b0d6c6d86d368738d835a6b1b638e70e66c0d9a6c6e36366c1ad366c6cd80d96cd8c6cb66c686cb998dad301b5a6b4363993ac96a1ad3671b383ad1d835a6a6cd0d5cc9d8c6b50d60e958
  decide +kernel

theorem part_rlrl : start.r.l.r.l.ok := by
  apply Work.checked _ 0x1d99a36cd8d9b03a8d6ccd18ec9696cd354d99cc6cd88d6b48d96cd3591d0eb41cb49b59a8d353a88
  decide +kernel

theorem part_rlrrlll : start.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1ad358db1c6d31b3360dad35835a6cd8d9875a0d96cd89d91ab64c366b1b3686cd8d6c1ad8d6c369b41acda369b4366c6cd8366c6b3586b6366c06da34e9a39a73435c9b4da346b64d6b1a06d8db0d9c39c6c366c6cd86cd8d9b06d35a366d039a69ad1b3634db1a36c69b4d01b3634d9b1b86c369a5ad3668d8366c5b36346b2da6d1b00d99a6a6ad4d64d969cb473362359acd3590d5ad3535a46d60eb4a67594c0
  decide +kernel
