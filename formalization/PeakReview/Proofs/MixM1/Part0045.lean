module

public import PeakReview.Proofs.MixM1.Part0044

/-! Mixed root 1, leaves 883429 through 903390 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M1

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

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
  apply Work.checked _ 0x1b338db46c2da6cd876366c1b4d99b06cd5a84d6c6e38dc6e05cd9b0db60e6b4d86db0366c6cd8d9b0d9b1b3602399d1b70d85b4d99b0f1ad366c0e71b34d9b03669b361b1b34d9a08db46f06dc1b3636b416ccd8d99b0d8d9a6cd86cd366c0d9b1b09b2ad9a6cd150b666c6cd86cd8d8d9b06ccd8d99b06cd85b363666c6ccd8366c26cd8d8d9b0da6c6cd8366c6c6d8d86b4d8d9b0366c6cd82d9b1b36366c361b36366c11b3363666c366c6cd86cd8d9b03669b361b34d9b03669b361b1b0b666c6ccd86d1b34d9b0d9a6cd81ad35a35a11b363669b361b0d9b1b0b66c6cd86cd8d84d956ca84e55b3668a956cd3668ab654a8
  decide +kernel

theorem part_lrrrlrrrlrrrrrrl : start.l.r.r.r.l.r.r.r.l.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1ab662d65cd68d13b3616ae761b1ad08e9748d99b46d8d85ad3666c36c6b4d9b0371d3a0d9b1b09aad542d65ad356c345b34cd9b09aec761d31b342d66cd8d9b04752d6c91b3363666c359b361acd9b03a7474ec0d9b1b0b66c6cd86cd8d84d956ca84
  decide +kernel

theorem part_lrrrlrrrlrrrrrrrll : start.l.r.r.r.l.r.r.r.l.r.r.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1e335b1d83b19d8e8366c6cd86cd8d9b06cd8d9b0d9b1b3602d7631b46d8f0d8e6c6d86cd8d9b0135b1d86cd8ec1d8e8ec7606cd8d9b0d8d9b1b361b05d8cec7435a366c6cd8d9b0d8235d26d1b36366c366c6cd8366c6b61b36366c05b34d6c761b3635b0763b0ec760274bb1d0da366c6cd86c6cd8d6c360b669b363b19b04366c6cd86cd8d9b06cd8d9b0d9b1b3606cd8d9ac16cd8db0d9b1b360d9b1cd86cd8d9b0366c6cd826cd8d9b0d8d9b1b361b0d69ac6b4d682d9b1b36366c361b36359ac11b36366c366c6cd83669b361b34d9b0366b1b0b66c6cd86cd8d9b06cd8d9b0d9b1b3606cd8d9b04d9b1b361b1b34d9b0d9a6cd81acd63616cd8d9b0d8d9b1b361b0d9b1b36082
  decide +kernel

theorem part_lrrrlrrrlrrrrrrrlr : start.l.r.r.r.l.r.r.r.l.r.r.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1b36366c366c6cd83666c6ccd8366c6cd86ad42d9b1cd86cd8d9b06cd8ec366c6b606cd8d9b0d9b1b360d9b1b361b36366c04d9b1b361b36366c1b336366c1b4d5a85b36366c366c6cd8366c6b61b36366c0d9b1b36366c3608e9ad1d63b06c6ccd8d99b0d5a85ad8d6c3b1ad8374366c2366c6cd86cd8d9b06ccd8d99b06d3616b4d68da35a6b426ad4ab6542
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
  apply Work.checked _ 0x1b635b0d9ac6cd682da6d1ad8d6c135a6b46b4d686b4d68d69cb416cd68d9ad0d69ad1ad35a08d6b1b3586cd68d66b416d8db0d9ac6cd609ad35a35a72d0d69d8b91ad39b17882d66b46b4d686b4d68d69ad04366b46cd686b4d68d69ad06b635b0d9ad1b35a06b4e5a35a762e435a72d1cb4d9ada17370835a6b46b4d686b4d68d69cb405acd68d66b435a6b46b4366b1b35a1acd68d66b40d69b98bb11ad35a5b621ad399c96cda6d08d6cd21ad35a35a78b435a6d8bc46b4d9ce16d8808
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
  apply Work.checked _ 0x1b33662d9b1b1b4d84d69cce616ce6366c6cd82357316ce3a35b1b08d6731b4d8db0d9ac6c172ad950d69ad1ad1ad35a16b59cc4d6d6c235ab62397338db1c26b5426d368da6d0d69ad1ad35a0b5e26b46bad135c86b69b3984d75a235acda626b9ad8411ad368d66b435a6b46b42d6ad26b6d11ad365d21b2d69cd84d6b4846b4d68d69ad0d69ad0d6b3589ae6b611ad35c973a708738b67384d6ccd482d6956b5a4a835aa56d2ad6c9528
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

theorem part_rlll : start.r.l.l.l.ok := by
  apply Work.checked _ 0x752b5a6576514
  decide +kernel

theorem part_rllrll : start.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6b4d9c6ce0d6d8d1ae60d69a9b34357326b631ad43999b315aa8
  decide +kernel

theorem part_rllrlr : start.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x6b4d8cd6c635a6cd86d686b66c368366c6c6cd86cd8d8d9b036669ab43699a6d389b363635a36c61ab50d69b361ad6c1ad9b0db06cd8d9b0da6cd8366cd86d81ad35a366d0d9b1b360d66b1b35a1b36366c0da6c6d3686cd8da6d06cd8d69ad0d9b1ad35806cd8e636d1b1b360d69b361ac6cd9b0d1b36366c367360da6cd86da01b4e3369b18d69b35a1b366c1b5a386b4d69ad0d9b360da70365ccc6d6334db46c7300d99b1b3361d2e93a5d69c2369ba435a5ae626ec66d8c46d36d206cd3a5a6c361b339359b30d99a9acd98366986ccd8d99b0d69733989b6671b33846d536b486b4b99a4d696b38d66236a6d50366d436666cd986b336706c0
  decide +kernel

theorem part_rllrl : start.r.l.l.r.l.ok :=
  Work.join start.r.l.l.r.l (by decide +kernel) part_rllrll part_rllrlr

theorem part_rllrr : start.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6af38e361e71ce1b3981e71c721d98c366c6e71ce1b360d738e639c6c0ecd8d98766c6cc0ed8d87366c7381d68ecd80357658eccd83b0eb460d5b535ce37036b5a0dad1d60750
  decide +kernel

theorem part_rllr : start.r.l.l.r.ok :=
  Work.join start.r.l.l.r (by decide +kernel) part_rllrl part_rllrr

theorem part_rll : start.r.l.l.ok :=
  Work.join start.r.l.l (by decide +kernel) part_rlll part_rllr

theorem part_rlrlll : start.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6d33635359b1acd873398eb0e669ccd1c3566c399a73398746c2359ad1b9c7243669acd86d5c546b0d6af454ed8d8d98766c6c6cd81d99b1b36360de3c26ece216b4cd8d9b1b301d63b43ad1e8ad681d999b33660ece393671b380ea7581766b51b361b360ecd634d9a0ecd8c76673076663b36066cb5a4cd8d6a6b46cc1d9b0ed5a0ea70e9c7383556b4d4d03ad1c764eb4398cea39c6c7890ecd8d935a6c6cd81d9b1b23ad35a35369a6d01d68ee808dac6c6ce16e54db332356366c23b29d991576718ecd30e9d0a6c0e57655a50
  decide +kernel

theorem part_rlrllrlll : start.r.l.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6b4ad5ac94b5a5b25a4
  decide +kernel

theorem part_rlrllrllrl : start.r.l.r.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1e718fa16b5a366998d5a3c4370
  decide +kernel

theorem part_rlrllrllrrl : start.r.l.r.l.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1ab38b368bca6ad1e178adca6d61cda1369a73471b38b5b135336716b46a235a5ad24f15b4d4e68f06b4b50d686b2ad4b5a5d256b2d69291ad3a29cd5b23c34d655a935518
  decide +kernel

theorem part_rlrllrllrrr : start.r.l.r.l.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6e538e719ec6ba0e3eb0703f216f2d9c0dad9c1b9ce1e1b34d9b00f91b96d8d807c9c758d87c0f91ad9c39b941f2706b66c399c6cd8369ab90d9b1ad1b363a1ad943b361cda1d6366c6b43668079c63c74d87c1aad68cda60de2e7387381e2bc5ac6d8e716b60e6d0ec67301e8de2d606d64dce33c48e636b31ce072d9c36366c6cd872e93583671ad1a6d3636c35a364396ce1b1d4d8d9c6b46c835a56b4a5aad35b14d01fa13e4e3b31b0f80f38f078ea6c3e0d95ad1a6d340738b6366731354e99a36ce26d46e3687366c6b44d39b38d9b09b505acd68b4b55a68e955ad32d226b4e8a6d99a36d90dc6c3a63669c6b64d35a684d9ad1680
  decide +kernel

theorem part_rlrllrllrr : start.r.l.r.l.l.r.l.l.r.r.ok :=
  Work.join start.r.l.r.l.l.r.l.l.r.r (by decide +kernel) part_rlrllrllrrl part_rlrllrllrrr

theorem part_rlrllrllr : start.r.l.r.l.l.r.l.l.r.ok :=
  Work.join start.r.l.r.l.l.r.l.l.r (by decide +kernel) part_rlrllrllrl part_rlrllrllrr

theorem part_rlrllrll : start.r.l.r.l.l.r.l.l.ok :=
  Work.join start.r.l.r.l.l.r.l.l (by decide +kernel) part_rlrllrlll part_rlrllrllr

theorem part_rlrllrlr : start.r.l.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x6cd8ec36c70
  decide +kernel

theorem part_rlrllrl : start.r.l.r.l.l.r.l.ok :=
  Work.join start.r.l.r.l.l.r.l (by decide +kernel) part_rlrllrll part_rlrllrlr

theorem part_rlrllrrlllll : start.r.l.r.l.l.r.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1b36364b56a9a6c9356cd8d9c26e370e70b6c9b5c91b346cdb32366d046d64dad921ccd996da8da366c2366d6905b4d8d3668b56a4e5696ad35a58d45d48d58d5aa9b35968d68d9b0b596d311ad308
  decide +kernel

theorem part_rlrllrrllllrlll : start.r.l.r.l.l.r.r.l.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_rlrllrrllllrllrl : start.r.l.r.l.l.r.r.l.l.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x7c4ecd8c3ce27660ce5699ab4d69748d60ecd871ce1e3c1d50f336366d0e71b0769ad1b91ad39076cc9b66c7311ab4d86cdccc8da6b40d6b4d8d68d69ad1b2d01d9ad1b46cc3acd60d6b34d8d69ad1ad078e70b5ab01e71b19b8d68e71b40ecce61d69a6c9b4d3640ecce475a69b4c1d9b0eacd5806b591d6b1a6d9343ad30f47385ab3666a6a1ce398f0e90e9c733633366cc43b361d61db1b346a6cd8d43ab5360738ec9ac08e9c715b36327568f43c5d46cd8c8d9b3632d9b10eb4d6c1d68f41cc2da6cd8b51ad35a1ccd5a366b410
  decide +kernel

theorem part_rlrllrrllllrllrrl : start.r.l.r.l.l.r.r.l.l.l.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1d8cd673628d9cad643ad1d1b0b66cce2d1b351b368db413b1b61ce16cd8d9b0d9b09b36366c39b1b360b56729ac6cd963668473636366c2d96c4d666cd345d21ae8d9b1936c7361cd85b36366c366c239c56ce26cd8d9a366c2d9b105b3362d356b3168d58d9b169ad33698b51ad3508
  decide +kernel

theorem part_rlrllrrllllrllrrrll : start.r.l.r.l.l.r.r.l.l.l.l.r.l.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1d9ad83b1e8399cc3b31d61ce0e8e66c6cdc1ce36e04ed1a9ab991ab99365b36c21d66c38eb51ac399ab67105ccb5a4d69b616399b0da9b8e2e1ab63982366c6cd86cd85b363366c626cb35b163668da6ce2e1b360b666d3310f85acd9a61ce36331d98ecd0ecce6c1c39c730f3387873b035a399cd46d8d9b07639c399b6046cd8ccd99cc4e69b46cd61cda366b05b368d366d1882
  decide +kernel
