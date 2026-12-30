module

public import PeakReview.Proofs.MixM4.Part0042

/-! Mixed root 4, leaves 843590 through 863421 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrrrlrrlrllrrlrllrrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.l.r.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1b968b966cd8d9135b1d8db0dc16cccd9c6366c6cd86cd8d8237273392d9b36336610da6d62e5a6cd8d11b376520d99c9ad35a36366c1b3636370d69ad1ad1ad35a06b63a366c6d8369b46cd86cd8d9b0366c6ce1b36366c1ad36366c35a6b46cd805b652e59b363644e5c9b3636366c6c16ce3366c6366c6ce1b3636086d9c6c8d969b29b2d9365b21b2e4d94d96c9b2d902db3636472cd9b1b210
  decide +kernel

theorem part_llrlrrrlrrlrllrrlrllrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.l.r.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.l.r.l.l.r.r.r.r (by decide +kernel) part_llrlrrrlrrlrllrrlrllrrrrl part_llrlrrrlrrlrllrrlrllrrrrr

theorem part_llrlrrrlrrlrllrrlrllrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.l.r.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.l.r.l.l.r.r.r (by decide +kernel) part_llrlrrrlrrlrllrrlrllrrrl part_llrlrrrlrrlrllrrlrllrrrr

theorem part_llrlrrrlrrlrllrrlrllrr : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.l.r.l.l.r.r (by decide +kernel) part_llrlrrrlrrlrllrrlrllrrl part_llrlrrrlrrlrllrrlrllrrr

theorem part_llrlrrrlrrlrllrrlrllr : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.l.r.l.l.r (by decide +kernel) part_llrlrrrlrrlrllrrlrllrl part_llrlrrrlrrlrllrrlrllrr

theorem part_llrlrrrlrrlrllrrlrll : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.l.r.l.l (by decide +kernel) part_llrlrrrlrrlrllrrlrlll part_llrlrrrlrrlrllrrlrllr

theorem part_llrlrrrlrrlrllrrlrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x74e8e9d4366c3b12d6cce49ae6762472d6b1366c5ab36761b086b4d6a366b6906ce70d9b04e6753a1b361c96b67893665b92366c5acd9b1d826cd8b9b34ec10d69ad1ad69356d20d9b86cd823a76646cdaa1ce39c1b363b05ba4e669735688d9b2ad690d9aea46cd835a6c6cda09d993ca36cd89d9a6d8436753a8366c760b99b174d689b362f11b362d9b135b1c763685b3621ad673384d9c5cd9c235a5c9b8d8b66c41ce36610d9b196ce8d9c373836c61b4cba7474e87339c1d885b338d2d9b1b361ce386ce70e61366c7196d368d9ad690e74738366c6d820
  decide +kernel

theorem part_llrlrrrlrrlrllrrlrl : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.l.r.l (by decide +kernel) part_llrlrrrlrrlrllrrlrll part_llrlrrrlrrlrllrrlrlr

theorem part_llrlrrrlrrlrllrrlrr : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1b638e6366366c6c6e1ce368dc0e71ce1cce61d89b368d9b0d9b1b360e71b361b39c02e56b16cb3669c89b36363b1c3671c2d9b1b61b36361ad366371b0435b638e61b3666d3816ad365a6e3423671b27363c7606cd8d9b0d9b1b0d9b46cd87366c06cd8b64d9b16c8d696a6b4b50d9b32d645b355a26cd68b66c46b52d6935b16b48172cd9c6c8d9c69b3636c3666c0d969ab1b32d993665b321b3635a6b409b339399c9cd8e60e5b26a6cb64d721b2d4d4d96c9ad902db3391b2d9365a8d5a6ac10
  decide +kernel

theorem part_llrlrrrlrrlrllrrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.l.r (by decide +kernel) part_llrlrrrlrrlrllrrlrl part_llrlrrrlrrlrllrrlrr

theorem part_llrlrrrlrrlrllrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.l (by decide +kernel) part_llrlrrrlrrlrllrrll part_llrlrrrlrrlrllrrlr

theorem part_llrlrrrlrrlrllrrrlll : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6cd8b4d6c5b36235a9b3626da435a6cd8b46b62d35a9ad882b5a6cd8b46b62d3a5a1ad35a35a6b62d053696b626e47931b362d3a5ad88e5ad89d056b62d3968d69c35a6b62d1ad8b4d74828e9ad27469b2d3a6b48e615ad2d35a398d69ad2d1b4e0a732d4dc996a2e99a72d38d850d69b362d1ab4d5ac6cd886b4d9b168d9ab415ad35a35a6b62d0d69ad1b35a0a6cd8b4d696cd88e96b626e90d69b362d1ad8b4e96b620ad69b362d1ad8b4e5ad886b4d68d69ad8b4146d369ad23670d9b46cd82b5a6cb46ce86cd68d9b05396b49d1a6b4b4d6b48e9856b4b4da398d69ad2d1b4e0a0
  decide +kernel

theorem part_llrlrrrlrrlrllrrrllr : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1ab56366c4e6b582e9ab587139969b38b46cd89ad4d6d116b5359ad0dad422d6d16cd89d4d6c4735a4f06cd8b4e5b16cd88d5ac6cd89cda414dd465b361d35b13c2d749b05d35b13a2f464d6c5b3626da45cd693888da6c5b362768cad9b11b64cb53a6b279178c89b362d99366c5b362356cc74cb4439725b349ab6968da6c45ab6359b0da6ab5826d3969ac6cd88b66b635116cd2d3a66c5b36235b1aa735a4369b34b46cd6c6b20c9ab56369b139b522e9ab58713999ccc5b3626b5356d116b535b136d422d5b16cd89d35b11cda4e1b362d396c5b362356b1b3627369051d35b0f42f1935a6735a16e48b673645b5a389b35a62e6711369b1b361b4cb66c16da4cb5369ad27917a3220
  decide +kernel

theorem part_llrlrrrlrrlrllrrrll : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.r.l.l (by decide +kernel) part_llrlrrrlrrlrllrrrlll part_llrlrrrlrrlrllrrrllr

theorem part_llrlrrrlrrlrllrrrlrl : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b3630d9b1b60cb66d1b361b36366c14d69b362d1ad356b1b3621b4d68d9ad056b4d68d69ad2d0d69ad1b35a0a366c6c6ce15b3636c36c6c29b369ac8d9c366d1b3360ada6cb46b4ce1b368d9b050db1c6c996cd8d8d9c326cda366c366c6cd838b66d1b361b36366c191ab954d9b1b1b63856cd8db0d9b1b0a0
  decide +kernel

theorem part_llrlrrrlrrlrllrrrlrr : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1b366c6366cd366c0d9b1ac32d9b1ad335b186cd8db064d69ac6cd26ada5a366c45ad8d66c3a6ab5826cd66b1b348b66c66b4d116cd2d35a6b46cd88d6c6a7356b0369b34b46cd6c6a0a366cd35b05a6ca5b38d8e35929d35b0f42e64d699b5a17922d6c673916d68e26cd698b67110d96696cce4c9b366c63671b66c0d9b1ac362d9b1b35b186cd8db06c46d366c5c9b296b3a3638d98a0
  decide +kernel

theorem part_llrlrrrlrrlrllrrrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.r.l.r (by decide +kernel) part_llrlrrrlrrlrllrrrlrl part_llrlrrrlrrlrllrrrlrr

theorem part_llrlrrrlrrlrllrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.r.l (by decide +kernel) part_llrlrrrlrrlrllrrrll part_llrlrrrlrrlrllrrrlr

theorem part_llrlrrrlrrlrllrrrrllll : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1cd8b5a99396c8d69b362d0d9ac5ab93589cd8b6a6c46b4d9b16835b0b6a6c5ab998c9b2da946b94d686ae4d62e666ce31ad1369b16ae66388d729ae506d84d69b362d1b362d35b16cd886cba535a366c5a6cd8b41c5ae94d68d69b362d0e996b529ae51ad35a0c8
  decide +kernel

theorem part_llrlrrrlrrlrllrrrrlllrl : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_llrlrrrlrrlrllrrrrlllrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.r.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b5366c6b4d82d5d3346b366c136d174d88ec5d389b362e4359d3346cd8d68e71ad816d334d69b474c35a6b46ad635a09b4d5a73642d5d3346cd359b0474e66cc2d6a6cd84d9cc5cd88359ad360d5d3346cd359b05b4cd35a7474c366ce09d362d5d331c474d8b5a9c4e5a86d334d69d1d30d66b1ad86b358d6c0d69b474c6cd8b5a741ad35a35a6b40d6d4c6cb4d99b21d334d69d1cc359b3602d6a6ce617333699a366c27362da9c41ad60
  decide +kernel

theorem part_llrlrrrlrrlrllrrrrlllrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.r.r.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6b4e8e6366d1b38366c6cd86cd8d9b02d69ad1b4e86d35a366d06cd8d9b0d9b1b3604da99ad6386cd8d9c366c6ce05ad3a34d69b46d30d69ad1ad8d682357331ad3635a6d05d334d9c730d9b1b4d826d35a6b42d5d331b3610d9b1b386cd8d9b06d36366c366c6cd81b368d9b0db360d66b1b361acd6359b01ad68e366b46d0d69ad1b361ad35a366c0d69ad1b4e1b4d68d9b41b36366c366c6cd805cccdb18d9b1b31b36360b66c731b36361ad35a35a6c1396d31b33663666cc174ccd9c72369b1ad360835a6c6b4da0
  decide +kernel

theorem part_llrlrrrlrrlrllrrrrlllrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.r.r.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x74ccda7468d9b1b361b36366c0b5a74731b4d68d9c1b36366c366c6cd8135d31b36366c35a6d1b3605d33369c68d6c6b46b358d68236a6b4d8d69ad05ab998da6c6d3609cce9c2da9b39843671cc6ce36c1b36366c366c6cd816cda3670d9b1b360d9b1b361acd8d9b026d4cdad1c366c6cd86cd68d9b02d69d1cc6b4d68d986cd8d9b0d69ad1b36046ae9366c6c6cd8d0b999b38c6b636635b1b04da6ccd63666cc16ae6635a6c6b4da0835a6b46ad635a0
  decide +kernel

theorem part_llrlrrrlrrlrllrrrrlllrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.r.r.l.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.r.r.l.l.l.r.r.r (by decide +kernel) part_llrlrrrlrrlrllrrrrlllrrrl part_llrlrrrlrrlrllrrrrlllrrrr

theorem part_llrlrrrlrrlrllrrrrlllrr : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.r.r.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.r.r.l.l.l.r.r (by decide +kernel) part_llrlrrrlrrlrllrrrrlllrrl part_llrlrrrlrrlrllrrrrlllrrr

theorem part_llrlrrrlrrlrllrrrrlllr : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.r.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.r.r.l.l.l.r (by decide +kernel) part_llrlrrrlrrlrllrrrrlllrl part_llrlrrrlrrlrllrrrrlllrr

theorem part_llrlrrrlrrlrllrrrrlll : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.r.r.l.l.l (by decide +kernel) part_llrlrrrlrrlrllrrrrllll part_llrlrrrlrrlrllrrrrlllr

theorem part_llrlrrrlrrlrllrrrrllrl : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1ad366c5a366c5a6cd8b66c43574a6b46b4d9b16832d74a6b46b4d9b16874ad72c535d28d6a6b419366c5a6b62d1ad8b66c4e6b486b4d9b168d9b169ad8b66c415ad366c5a366c5a6d2d0d6a6b46b4d9b16828
  decide +kernel

theorem part_llrlrrrlrrlrllrrrrllrr : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1ad4d66cd82e56d3346cd84db16d4e23c5d326cd8b43999b4e346b4d68d69ad05b4e34d69b474c35a6d1ad35a09b935a6b42d5d3346cd98474d9b0b57331ad13b174e20db0b56d3346b366c16d38d35a6d1d30d9b309b4d8b574cd1c474d8b5a9935ca1b4e34d69b474c35a6b46b4d682d69b474c6b4d68d69d06b4d68d69ad04e5b531acd685b4cd35a7474c366cc235cb1b361733369c68d689d362d6a7106d135ca6cd8b46cd8b4d9b16cd8874e2d729935a8d6a6cd8b41972b6a535a35a6cd8b435ca7172b699a326ada946aea535a0c8
  decide +kernel

theorem part_llrlrrrlrrlrllrrrrllr : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.r.r.l.l.r (by decide +kernel) part_llrlrrrlrrlrllrrrrllrl part_llrlrrrlrrlrllrrrrllrr

theorem part_llrlrrrlrrlrllrrrrll : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.r.r.l.l (by decide +kernel) part_llrlrrrlrrlrllrrrrlll part_llrlrrrlrrlrllrrrrllr

theorem part_llrlrrrlrrlrllrrrrlrll : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1b362d9b13746c5b36236c5a72d1b36272ce5a3671c9b6610e573589cad9b11aad6935a746cd88366cc2d9b174d89b362e46cd8b4d6c5c9ada46cd886d68b5a6b44d9cc5d362355a6cd8b66c41b3613731b616cd89b38b6cc6c45ccd399cc2d9b135ac7333722272b66c4d6cd88cd9b1d85b3626b4e3731b1116cd8b4d6c71b5a16cd88e669b985b3626b5366c4366c5b26cd8b46cd8b4da66e16cd88388
  decide +kernel

theorem part_llrlrrrlrrlrllrrrrlrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x732da4d5c8db1c5d8e3782732e66c4369d1ad36cd88366c7360b56d1b39c36c16d334e9d1cc366c6cd874e8d9b026cdd1b0b574cc6cd8d68e71ad047638db1d82d6a6d3635a6c1399cc5ce673086bb12e6731b3986ce70d9b04dc96cd366c367386cd82359b38e172ce6635b1b31ce3609ce370b5a9ad368d9ad041ad35a371ad04d69b66c46cb66c4dcce636c21d3a8db389d9c41b363b05cd9a760b5a9acd9b04d9b16d88d9cc5b626b6368dad82d9b10da5b335a366c6d826cd8b66cd8ec11e38dc2da9b3984d9b16d883669b3608
  decide +kernel

theorem part_llrlrrrlrrlrllrrrrlrl : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.r.r.l.r.l (by decide +kernel) part_llrlrrrlrrlrllrrrrlrll part_llrlrrrlrrlrllrrrrlrlr

theorem part_llrlrrrlrrlrllrrrrlrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b670d8b66c4da5a6b62e91b3622d99a6e616cd89ae58d6a6b9904d9b16cd89ad8da36d82d9b116e636ce0b66c4e969ad8b91b98d888b66c5a6e8d8b66c46b535cc8d9b135cb1b4d886cd8b5366c5a366c5a6d33742d9b1071356ccd16cd89cd5b1175356b50f09ce34dcc2d9b1356b1b4dcc22d5732d1b362735a9116d362d9b136a6cd88da9ad89e8366c5a6cdd0b66c472b68b66c4e9ad8828
  decide +kernel

theorem part_llrlrrrlrrlrllrrrrlrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6cd8ba6cd9b04e9d86e85b362366c6ce1b66c16cd89d2d3b1748db386c4366c5ab8d9b1d826cd8b9ad3b046cd8b99cc4e9d1b16cd883666cd82e9b3366c16b5366b09b362e711b362dc4db46d6c16cd886ae6635a6b46e35a0b999b4e346b4d68d6a6b413a6b3685ad4d9b3608e67316d35b09b362dc41b3661399cc6d85b3626b4da3731b11ab3996a3731b13a6ab996a06ce2dc4d96cd88d9cc6d85b3626b3a3731b67041b16cd8b4dd1b16cd88dc9b16cd89aba58d9b10db174c9b362d1b362d35b1c6da16cd88388
  decide +kernel

theorem part_llrlrrrlrrlrllrrrrlrr : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.r.r.l.r.r (by decide +kernel) part_llrlrrrlrrlrllrrrrlrrl part_llrlrrrlrrlrllrrrrlrrr

theorem part_llrlrrrlrrlrllrrrrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.r.r.l.r (by decide +kernel) part_llrlrrrlrrlrllrrrrlrl part_llrlrrrlrrlrllrrrrlrr

theorem part_llrlrrrlrrlrllrrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.r.r.l (by decide +kernel) part_llrlrrrlrrlrllrrrrll part_llrlrrrlrrlrllrrrrlr

theorem part_llrlrrrlrrlrllrrrrrll : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b60ec5b361cd9b035b6526d730cdb35a18b99726cd8d8d9b1b046cd966c733921b396d948d9b072b65b22d99c9ad3635a44d6c66d8c6cd8d9b0d9b1b05b3639c366c6c366c6cd86b4d8d8235d949b3666c8ba5c9b363636684369cad96c8b66726b4d8d6911b35d9480d9ac5ad89b362d6c472d39686b4b366c5a2d59b4b13659b362d16b35962365c9b2d902d9b1b361b36361b36369a16e36371b0dc6c6c399cd09b936c5ad3588d9aad0d9ae91b360d9cc2d749b358ba5c9ac46cd686cd6d2366c1b3610
  decide +kernel

theorem part_llrlrrrlrrlrllrrrrrlrl : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6d3696cd2366b4366e46cd835b0b6d4734b969b11b8d686e35c8dc6c1b13996b5326b946b4d9b1686cd2d5c9b139b16b53235a6b41b16b532d5ccd19395b528d729ad0d69b1738cd98d89b9362d5ccc646b535ca0d88
  decide +kernel

theorem part_llrlrrrlrrlrllrrrrrlrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_llrlrrrlrrlrllrrrrrlrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.r.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6b4b64d696d2366c35a5ad26b52d691acd60
  decide +kernel

theorem part_llrlrrrlrrlrllrrrrrlrrrrll : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.r.r.r.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1b4e34d9b4730d9b1b361b36366c0b69b4731b35a36706cd8d9b0d9b1b3604e5b531b36366c366c6cd816d334d69d1d30d9b1ad86cd8d6c08d6a6b4d635a6cc17333671a35a6d1ad36827359ac2d6a7336610d9b1d1b36386cd8d9b0d9b1b05b363670d9b1b60d66c6cd86b358d9b026d6335b474366c6cd86cd8d9b02d69b4731b35a36706cd8d9b0d9b1b360472d366c69b342d9c66cc6cd8d8d9c684d726ccd63666cc172cd99a35a6d1ad36820
  decide +kernel

theorem part_llrlrrrlrrlrllrrrrrlrrrrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.r.r.r.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6da6b46e0e8d6cd8d9b0d69ad81da0b573346cd8d9b0d9b1b3604e6cd876385b5366c6c6cd8d98235b36272d1d8cdac709b362dac366c5ad88d9cc43969b3636366c16ce336c6366c6cd86cd8d826e5b4c3c39b3635a366c6b607682d5ccd1b36366c366c6cd811ad2e6ccd9135b36272d91d8ceb1c20
  decide +kernel

theorem part_llrlrrrlrrlrllrrrrrlrrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.r.r.r.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.r.r.r.l.r.r.r.r.l (by decide +kernel) part_llrlrrrlrrlrllrrrrrlrrrrll part_llrlrrrlrrlrllrrrrrlrrrrlr

theorem part_llrlrrrlrrlrllrrrrrlrrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.r.r.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x7652d6cb644e5a6cd8d8d9b05b38cdb18d9b1b1b363608d9ad2e6ccd910d9d94b5b2d911b3683966b4d8da45b38e4d69ad1ad1ad35846cd8e8d9b1c366c6cd86cd6360b66c6cd86cd8db06b36366c359ac6cd811cb6cb648d69b3634d9a16ce336635b1b1b3421b65a355b2b49b2d3658b66c5b26cb644371cb6ca40
  decide +kernel

theorem part_llrlrrrlrrlrllrrrrrlrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.r.r.r.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.r.r.r.l.r.r.r.r (by decide +kernel) part_llrlrrrlrrlrllrrrrrlrrrrl part_llrlrrrlrrlrllrrrrrlrrrrr

theorem part_llrlrrrlrrlrllrrrrrlrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.r.r.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.r.r.r.l.r.r.r (by decide +kernel) part_llrlrrrlrrlrllrrrrrlrrrl part_llrlrrrlrrlrllrrrrrlrrrr

theorem part_llrlrrrlrrlrllrrrrrlrr : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.r.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.r.r.r.l.r.r (by decide +kernel) part_llrlrrrlrrlrllrrrrrlrrl part_llrlrrrlrrlrllrrrrrlrrr

theorem part_llrlrrrlrrlrllrrrrrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.r.r.r.l.r (by decide +kernel) part_llrlrrrlrrlrllrrrrrlrl part_llrlrrrlrrlrllrrrrrlrr

theorem part_llrlrrrlrrlrllrrrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.r.r.r.l (by decide +kernel) part_llrlrrrlrrlrllrrrrrll part_llrlrrrlrrlrllrrrrrlr

theorem part_llrlrrrlrrlrllrrrrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360d9ce1b360b66d1b361b36366c1b358d9b0d9b1b3604d6b49b32d7246ba93665ce37086d368d9ad06ce70d9b05ace71a2d99c9b3636369b04d9b1cdb0d85b38d3671d0d9b1b361b36366c08d6d949d8cf18b569b36363671a10d7949ae4b99a76363611b396d948366c6cd86cd8d9b02366c6c6d8e1ad34e685b3636c366c6c35a69ad3426cd696cd2366cd8d950d9b46cd8369b1b360b69b34b9ac46cd686cdc8d9b06ccd9c10
  decide +kernel

theorem part_llrlrrrlrrlrllrrrrrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b35a5c8d9b19b3634366c6cd8399b30b672da46cda1b368d9b06cd84d9b1726cd8b5b135b362366c46cb4d968d9b13966d2d1ae64d6ce206cd2db1367316cd88d6a9acb4d968d9b106b6178b99366c5a366c5a6b62e4d6d2366c43696b4d89b362e646ab4d9b1683688
  decide +kernel

theorem part_llrlrrrlrrlrllrrrrrrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6d8ec3760b574cd1b36366c39d1b3604e71b85b535a6b1b35a08e676385d3671b3609b362d9b135b362399cc43696cd366367386c26cd8b56d1b39c3b0473362d69ad34e6139b61b17638db1e0835a6b46cd682d5ccd1b36366c366c6cd816d334da74730d9b1ad86cd8d9b026d3671ac6b4d8d982d5d331ad35a356a6b411d8e36d1d0b5a9b336704d9cc5cd9b086ce34e71c366c6cd8738d9b02d9b1cc6cd8d9c1b36366c366c6cd813974c6cd8d9b0ed1b3605d334da74730d9b1b361acd68d9b0235a6ccd36685cada635a726ccd09d38db31d0b5a9b36366c106b4d8d69ad04
  decide +kernel

theorem part_llrlrrrlrrlrllrrrrrrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1ad62e59b3639136787385ccce718d9b1b361ce366c08da6d8d2eb19d310da74b59b8d11b37548366c6b61ce366c0b56cb645b339366c6c89d336c6366c6cd86cd8d82d9c69b36386cd8d9b0d9b1b36046baa4e6725ad36669b3086d356cb916cce4d9b1b22366baa41ad8d68d9b1ad04
  decide +kernel

theorem part_llrlrrrlrrlrllrrrrrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.r.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.r.r.r.r.r.r (by decide +kernel) part_llrlrrrlrrlrllrrrrrrrrl part_llrlrrrlrrlrllrrrrrrrrr

theorem part_llrlrrrlrrlrllrrrrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.r.r.r.r.r (by decide +kernel) part_llrlrrrlrrlrllrrrrrrrl part_llrlrrrlrrlrllrrrrrrrr

theorem part_llrlrrrlrrlrllrrrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.r.r.r.r (by decide +kernel) part_llrlrrrlrrlrllrrrrrrl part_llrlrrrlrrlrllrrrrrrr

theorem part_llrlrrrlrrlrllrrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.r.r.r (by decide +kernel) part_llrlrrrlrrlrllrrrrrl part_llrlrrrlrrlrllrrrrrr

theorem part_llrlrrrlrrlrllrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.r.r (by decide +kernel) part_llrlrrrlrrlrllrrrrl part_llrlrrrlrrlrllrrrrr

theorem part_llrlrrrlrrlrllrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.r (by decide +kernel) part_llrlrrrlrrlrllrrrl part_llrlrrrlrrlrllrrrr

theorem part_llrlrrrlrrlrllrr : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.r (by decide +kernel) part_llrlrrrlrrlrllrrl part_llrlrrrlrrlrllrrr

theorem part_llrlrrrlrrlrllr : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.r (by decide +kernel) part_llrlrrrlrrlrllrl part_llrlrrrlrrlrllrr

theorem part_llrlrrrlrrlrll : start.l.l.r.l.r.r.r.l.r.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.l.l (by decide +kernel) part_llrlrrrlrrlrlll part_llrlrrrlrrlrllr

theorem part_llrlrrrlrrlrlrl : start.l.l.r.l.r.r.r.l.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x766b5546cd87366c0e56cab66d0d8356e2e4ecd1c7a8738c19f149b36364ad69a6b45366c6cd86cd8d9b056b4d6c35b1b360a36556ad4a6cd8d8d9b0ad9b1b361b363614356aa9b36366c2b5b1b1b3451b36556cb5281aece390ea761e1b89d6c3ad83b361d80ecb4357671a18da6d166d68dad0b45ad352b535a6cd86b63615b286d34b6c6c4da2d9b1b45b240ecd873b076c3b0766c6cd86cd8d81ce395a9b8b36439c7383b361ce39c0db38e46b366c5a1cd9ab06d9aac3b3600f366c361d9b07655b2a5b361cc3c56cd2d2d564d581d968ed8d0ecd873b076c3b0766c6cd86d80369b1b4da0
  decide +kernel

theorem part_llrlrrrlrrlrlrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1ace56356ac359cac6b3560
  decide +kernel

theorem part_llrlrrrlrrlrlrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x766c39c3b1e0ed8d8366d1b361cd9b06d9aad95a43b360e766c036c6c6c9ce3c3c4e71ce1ce3700
  decide +kernel

theorem part_llrlrrrlrrlrlrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x738dc39c6e0ecd8738dc0db355b2a8766c1d9b0ecd80d6b4a5cad696b226cd9b18e56cd836c70d65a6ce2e46b4b46cda3560b66c6cd361b36361acd635b26c359ad1ac11b4db3459b34d45accce4d99a6a21b395cb45b2cd69b1b488d9b41cad9699c6c8e71c6e27339c3b34738399ce1ce0365b26cb16ce2d4d96a26cd8b66c4d9b16cd88b66b16cd89b362d9b110db2a6d96a46d8e364d99a6b0b9c6e1ce1ce386b4d35a68836e2d1aad55366c5b26cb645b362d9365b221ce3aa5ad96c900e7386e1b89ce39c39c39c6e06cd66c723669b361b66c36366c0d9b1b34d839c6acbc59a1ce370738dc39c6e00
  decide +kernel

theorem part_llrlrrrlrrlrlrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.l.r.r.r (by decide +kernel) part_llrlrrrlrrlrlrrrl part_llrlrrrlrrlrlrrrr

theorem part_llrlrrrlrrlrlrr : start.l.l.r.l.r.r.r.l.r.r.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.l.r.r (by decide +kernel) part_llrlrrrlrrlrlrrl part_llrlrrrlrrlrlrrr

theorem part_llrlrrrlrrlrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.l.r (by decide +kernel) part_llrlrrrlrrlrlrl part_llrlrrrlrrlrlrr

theorem part_llrlrrrlrrlrl : start.l.l.r.l.r.r.r.l.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.l (by decide +kernel) part_llrlrrrlrrlrll part_llrlrrrlrrlrlr

theorem part_llrlrrrlrrlrrlll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6b4d68d5aa6ad50
  decide +kernel

theorem part_llrlrrrlrrlrrllrlllll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.l.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x6b5a4da5ad22d365ad26b4b5a45a356a6acd586b52d672b416c9ab53566ad0d5a972b4d95a0b710d69b26cb456a6b4d6a35a6ad60ad46b2d64d58b9b1359cb16cb36589cb3658b56c9b11736a20c
  decide +kernel
