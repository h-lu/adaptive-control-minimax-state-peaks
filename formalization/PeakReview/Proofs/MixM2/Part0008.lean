module

public import PeakReview.Proofs.MixM2.Part0007

/-! Mixed root 2, leaves 140506 through 158297 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M2

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llllllrlrlrllllrrrrll : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1d9b0cde1ae61c8e94e719cce70cd1a366cd686738e760e69b360dc61aad5331b35a8ce71b361b51b48d0e5a733346ab4d55aa0
  decide +kernel

theorem part_llllllrlrlrllllrrrrlrl : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1e38f1d1cf03c78763b0e76039b1ce3a6c1e39c39c74da0366c69b36346d8d8d9ab1a1b34d5a6b41b2d93665cc8e0e9d1cec1d363b1b41d8ecc3b1d9b03b1b47636c06ce6366b0e9d874db06b6681ad962db29356cb645ada523ab43566ad460f1c738f0e71ce07b0f0e761e1ce3b1c06cd8da6a39b360d66b4d836717326ce2dc991d5a81cec370f1d87383b1d9b073b0763b0e740e69d361b34da6a1d8dcc3b31b660da69b4d603678cb6469ad9b1626d9b134d6ce2d11cd9b06ad4e65a8c0dcc6d1ba3686b46d3639d0c6acd5a2d6a46e931acd3668b5693534738e70d68e71b1c366a6d316ce6236c98e99cc5b3626d2c6c0
  decide +kernel

theorem part_llllllrlrlrllllrrrrlrr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x76363b361ad0ec76360f1ad35a356c46da46d59ac68e1cd9b1b239ad8d0db3634740
  decide +kernel

theorem part_llllllrlrlrllllrrrrlr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.r.r.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.r.r.r.r.l.r (by decide +kernel) part_llllllrlrlrllllrrrrlrl part_llllllrlrlrllllrrrrlrr

theorem part_llllllrlrlrllllrrrrl : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.r.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.r.r.r.r.l (by decide +kernel) part_llllllrlrlrllllrrrrll part_llllllrlrlrllllrrrrlr

theorem part_llllllrlrlrllllrrrrr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6fb03f6036d987636cd81b366cc7335a1ce36399b1c07b0eb60ed6366c6c03676c6d81f636c0763b30ec7436733635b13669ad20eb47587666c6cc035f1872f9c3074f1a363a71b46d6930e787369b1b41cb986d358dad2701ce33763b0e60f1c78f06e6c737076303b19c9a6cd3561b66c636c8da68d669b4b9300
  decide +kernel

theorem part_llllllrlrlrllllrrrr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.r.r.r.r (by decide +kernel) part_llllllrlrlrllllrrrrl part_llllllrlrlrllllrrrrr

theorem part_llllllrlrlrllllrrr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.r.r.r (by decide +kernel) part_llllllrlrlrllllrrrl part_llllllrlrlrllllrrrr

theorem part_llllllrlrlrllllrr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.r.r (by decide +kernel) part_llllllrlrlrllllrrl part_llllllrlrlrllllrrr

theorem part_llllllrlrlrllllr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.r (by decide +kernel) part_llllllrlrlrllllrl part_llllllrlrlrllllrr

theorem part_llllllrlrlrllll : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l (by decide +kernel) part_llllllrlrlrlllll part_llllllrlrlrllllr

theorem part_llllllrlrlrlllrll : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6ccb4d9b16b49ab58ba43574ac35acd8d3591ab596a0
  decide +kernel

theorem part_llllllrlrlrlllrlrl : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x7d3a1ead476717363c21ec1b1d5a8f38f0b6710f60d0676364e98763d5a3ca3d82d90ce9a6c0f93a3caf147699739a3621eae5072b94d699734d8d69ac2366c5b326d5a50ead9c46ad4d5b363a20747c56a3cb92d0f5683569ce39c35a2d946ae951d996c8d6b2b5030f596b623656ad30eb51da82ea5d4c4758ea3c358d98d996c9ea46b4ac72b31b36b235698d59b05ab729a483d8ed90cbb1d6864733d47a1e1aea363c6c17538f0d973820d9c6ab4da0d74b8d7522d47531e9c65c8d6ce8a1ace80
  decide +kernel

theorem part_llllllrlrlrlllrlrrllll : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.r.l.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6aad5ad2b512
  decide +kernel

theorem part_llllllrlrlrlllrlrrlllrl : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.r.l.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1cad4ad55a8
  decide +kernel

theorem part_llllllrlrlrlllrlrrlllrrl : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.r.l.r.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1d5a8ee34d0f56a0d9b0ea671b0d9ce3c2d9a7344ec761f05ab4d6a3558f51b30878e3c2d64da69cd16d2e626ad68b55a90767178f0f08d9b38b5a6c4e71e16cce6c206c6ba671754ba989a8d72a3d3a8f42e46b65d24278dd0e70ba751ce84d9b1cd85b4bb1c23569ad45b4cd3535aa69b226ea90db1a6cda1749ab529ac39b47385ce8e709ad362e6c74d1cda135aad6a21cd8d8b96c4d69b16b48d6ab5260d8d95a9d2a5ad2cdaa5d4e85a7528d5460f299e86b952ece2c61b3a1cc9acb5a4d4e958d4e67169ad8b5a4d686b4b42e93555ab62b4d250
  decide +kernel

theorem part_llllllrlrlrlllrlrrlllrrr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.r.l.r.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1d5a3b330f568366c36cb64e51ae547666c8d6cce4d06ba60d666ba48f1d87b05d68d8ec6c272e2d7491accb535a69b22d656ad351356a5d521d2e62d35a94d61d8eb0fa0ba6784d9d31b3478e6c16cd98d8eb46b609b5334ea6722d595b2d4d8d4439c785b33989b2e46ab52e93506c6ab2d5ae92b5189b4b6c6a3393a5358d53cc6d1d68dcc174ba989b2d9a33a91aad52ea931ab592b5343a3aa43aa5d4c71a6ad6929ab5a56a692b50
  decide +kernel

theorem part_llllllrlrlrlllrlrrlllrr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.r.l.r.r.l.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.r.l.r.r.l.l.l.r.r (by decide +kernel) part_llllllrlrlrlllrlrrlllrrl part_llllllrlrlrlllrlrrlllrrr

theorem part_llllllrlrlrlllrlrrlllr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.r.l.r.r.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.r.l.r.r.l.l.l.r (by decide +kernel) part_llllllrlrlrlllrlrrlllrl part_llllllrlrlrlllrlrrlllrr

theorem part_llllllrlrlrlllrlrrlll : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.r.l.r.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.r.l.r.r.l.l.l (by decide +kernel) part_llllllrlrlrlllrlrrllll part_llllllrlrlrlllrlrrlllr

theorem part_llllllrlrlrlllrlrrllr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x7e2bc51d9b16b487cad41ec71e1b334ec6c1738f0d669d8d82399c5a6ad3a8ba643e38f0bb1c7847671ab985ae35c881d1d53a3d43b3a299d65a3aa0c359a765a3a3ab4742d936715ac5b2b6969a8d1683f32b9942bd451eb35a2d9c4753561d5a8ead05ae483566c3b38a6754c70
  decide +kernel

theorem part_llllllrlrlrlllrlrrll : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.r.l.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.r.l.r.r.l.l (by decide +kernel) part_llllllrlrlrlllrlrrlll part_llllllrlrlrlllrlrrllr

theorem part_llllllrlrlrlllrlrrlr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1eb3233a5c364
  decide +kernel

theorem part_llllllrlrlrlllrlrrl : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.r.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.r.l.r.r.l (by decide +kernel) part_llllllrlrlrlllrlrrll part_llllllrlrlrlllrlrrlr

theorem part_llllllrlrlrlllrlrrrll : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1d8f5338b43d83a66c3a6763b2c3d8363b346a763b2e4870d99d21b32ea975317491ec765a1ec1b1ce3439754e8f50b5ca99d963aa18d97206b52d6cc60
  decide +kernel

theorem part_llllllrlrlrlllrlrrrlrll : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.r.l.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1cce36359356c9b0d9c6b61a6a6c399b361acb4d0
  decide +kernel

theorem part_llllllrlrlrlllrlrrrlrlrl : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.r.l.r.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x7b1e65cc87b06cd8763ccb990f60d983c9e4795ca3cd8e70bb1b35b41cf043e57c2836356a6e3c2e69cd13761e1736639b0873b0f0b9d87a1399a6cd16ad49b3a35b463746cc2e99a6b4cd10771c5bc3c23c578a6d362d69b13c73a1ce17339366c206cd0f2b947b1ada6873b05ad21fb0ad41a6acdd8785cd98e6d09ba3c2e5cc4399c5a6b5354db346b542d5ab24e943bb0f0b71e11cad3b1b5a1ce85b34da9b09cce62f240d80
  decide +kernel

theorem part_llllllrlrlrlllrlrrrlrlrrll : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.r.l.r.r.r.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1ab53761b85cd9d0e6e09bb0dc2e6cd8736c10e761e173a3c26cd68da6d18dad86ce82d6c669ad8cea61366b46cd31b66c366b416cd334d9b1ad1aa883bb0dc2dd878478af14ec6ce873c16ccd6c63747309d8d9b360e760b66b61b4da31b66c366b410366c3c65b278cb646ce4d9cc2d69ad1371b31b36616cd36688738e70b9ce1399ce85b92356b459ab552d078cbc64e6cc73616b4d689cd9c39b60b6731b36610e761e1738e709ce8f0b99ce8474b4e968ba9366c669b363a356a616ad6881b360d9bb0f0b9ad1cda135c5e486cb35a96d931755247761e16cf08d5a763a8e742d6a5b668d6a1365a06c732d935356cd45d493a553c65a9cd68e6d82da5b3584d7251acba4cead4950e0
  decide +kernel

theorem part_llllllrlrlrlllrlrrrlrlrrlr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.r.l.r.r.r.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x73b0f60e761b0dd1e86b60
  decide +kernel

theorem part_llllllrlrlrlllrlrrrlrlrrl : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.r.l.r.r.r.l.r.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.r.l.r.r.r.l.r.l.r.r.l (by decide +kernel) part_llllllrlrlrlllrlrrrlrlrrll part_llllllrlrlrlllrlrrrlrlrrlr

theorem part_llllllrlrlrlllrlrrrlrlrrr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.r.l.r.r.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1e4f23b1e717321ec1b361b366c356a738b66c4e716e37083b1b3997389ccb9c40d9b0763ccb990f60d98ecd86ce716cf09b8b907636732e713996e206cd80
  decide +kernel

theorem part_llllllrlrlrlllrlrrrlrlrr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.r.l.r.r.r.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.r.l.r.r.r.l.r.l.r.r (by decide +kernel) part_llllllrlrlrlllrlrrrlrlrrl part_llllllrlrlrlllrlrrrlrlrrr

theorem part_llllllrlrlrlllrlrrrlrlr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.r.l.r.r.r.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.r.l.r.r.r.l.r.l.r (by decide +kernel) part_llllllrlrlrlllrlrrrlrlrl part_llllllrlrlrlllrlrrrlrlrr

theorem part_llllllrlrlrlllrlrrrlrl : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.r.l.r.r.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.r.l.r.r.r.l.r.l (by decide +kernel) part_llllllrlrlrlllrlrrrlrll part_llllllrlrlrlllrlrrrlrlr

theorem part_llllllrlrlrlllrlrrrlrr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.r.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1e9d0f95ca3d8d9b360e760bb1b3661cec10fe15ec28363cad47a751ce85c87e8ad41a0f60ec747630
  decide +kernel

theorem part_llllllrlrlrlllrlrrrlr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.r.l.r.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.r.l.r.r.r.l.r (by decide +kernel) part_llllllrlrlrlllrlrrrlrl part_llllllrlrlrlllrlrrrlrr

theorem part_llllllrlrlrlllrlrrrl : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.r.l.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.r.l.r.r.r.l (by decide +kernel) part_llllllrlrlrlllrlrrrll part_llllllrlrlrlllrlrrrlr

theorem part_llllllrlrlrlllrlrrrr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x74e8
  decide +kernel

theorem part_llllllrlrlrlllrlrrr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.r.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.r.l.r.r.r (by decide +kernel) part_llllllrlrlrlllrlrrrl part_llllllrlrlrlllrlrrrr

theorem part_llllllrlrlrlllrlrr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.r.l.r.r (by decide +kernel) part_llllllrlrlrlllrlrrl part_llllllrlrlrlllrlrrr

theorem part_llllllrlrlrlllrlr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.r.l.r (by decide +kernel) part_llllllrlrlrlllrlrl part_llllllrlrlrlllrlrr

theorem part_llllllrlrlrlllrl : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.r.l (by decide +kernel) part_llllllrlrlrlllrll part_llllllrlrlrlllrlr

theorem part_llllllrlrlrlllrrl : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1ce3ad0ce66c399d19ac39b26c6b46d36386ccb5a4d65ac8d3569a4d699ac8cd6696c9b2d10ea71e1a9ccc9ad362d66c4d65a9ad16ab520e9c6cb53635635a6c686cd3666ad16b35a20
  decide +kernel

theorem part_llllllrlrlrlllrrrl : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1fc27d0f8f0f0ec0cec73361d8c0ebb1d1b83c9e478f0f0dab1b651e3a0dd07c7568738639c71b3875b23b543c3661d53a3a63a7474c307c58e9d1ce6398c1b38d5a96b26d00
  decide +kernel

theorem part_llllllrlrlrlllrrrrlllll : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.r.r.r.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x6cd8d366c635a6c5ad88cd9b1726b4a4d9b19b325acb4d48
  decide +kernel

theorem part_llllllrlrlrlllrrrrllllrl : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.r.r.r.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1ced0f0f1c7383ab51e66a78e36701eb3581d8e8e7036d646e71c5b2c1e8db41d86b39c716ce6268d73362da48db362d1ad9c5ad243b03b1d5878734d74cd18e6d30738e3669cd0799a6ce343b3363536710f56b20da6b334e5b1b1a1d38cd35a87666733630d5a6ad6503671b33981b399c5ccd89a35ad2d236ce2d1b59ac6433ad2a675a54c60
  decide +kernel

theorem part_llllllrlrlrlllrrrrllllrr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.r.r.r.r.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1cece0f60e761cf03b1b961e36b306e363d1b03ad1d9b1e33607acd681d8ec3741b65a6cb90e6cb9366720eccd986d9b1b26cd8d980db1b1d68da80d5cc9b9c3b82dd1b1b8dd04e99a733617521b4d8b693669b3616cd98e1a86ad9b8761736362d5a90d5a9b363b0b666ce1356a581d61b4b399b385ad268d74a8d966ce3670b66c4d1ad6c6690dad03ce363b18738d8e71b0f1c7307663b38cd981b5a369b0f1b079c6c6cd86cda343656d334d43ce363598759c6d31ad0372674c1b4d39c6738d86b6468d9cc9cccce71b1b88d0d9a6cc6d3660d6a72d31b2b5346b4da6c6b931b43666c9a9ab06ab69074b35a5933566ccd98b5a4d1ad43c35d4c60
  decide +kernel

theorem part_llllllrlrlrlllrrrrllllr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.r.r.r.r.l.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.r.r.r.r.l.l.l.l.r (by decide +kernel) part_llllllrlrlrlllrrrrllllrl part_llllllrlrlrlllrrrrllllrr

theorem part_llllllrlrlrlllrrrrllll : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.r.r.r.r.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.r.r.r.r.l.l.l.l (by decide +kernel) part_llllllrlrlrlllrrrrlllll part_llllllrlrlrlllrrrrllllr

theorem part_llllllrlrlrlllrrrrlllr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.r.r.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1d8db8e1ad839c36ce351b669b4686d9b18ed21b59b34c36b27540
  decide +kernel

theorem part_llllllrlrlrlllrrrrlll : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.r.r.r.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.r.r.r.r.l.l.l (by decide +kernel) part_llllllrlrlrlllrrrrllll part_llllllrlrlrlllrrrrlllr

theorem part_llllllrlrlrlllrrrrllr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.r.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1bc6d998783af4e8f09d64e5729ab4873b3886b607d60bc4f59a172374d69a39c26ce2d66b45acd689a9ad326ad4e5a356a61a07e163aea6b4d873841ccb569360
  decide +kernel

theorem part_llllllrlrlrlllrrrrll : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.r.r.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.r.r.r.r.l.l (by decide +kernel) part_llllllrlrlrlllrrrrlll part_llllllrlrlrlllrrrrllr

theorem part_llllllrlrlrlllrrrrlr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1f3e6707c1f0f00ced36879c6c78e307b340fe71cc738d81f2d39681ea8f07a8f50dc067668f32d0f580
  decide +kernel

theorem part_llllllrlrlrlllrrrrl : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.r.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.r.r.r.r.l (by decide +kernel) part_llllllrlrlrlllrrrrll part_llllllrlrlrlllrrrrlr

theorem part_llllllrlrlrlllrrrrr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1d3a396f19d63650eb1cd9b1ac83e1b96a07e43e77191e0ecc0fd03b51d876383e27c478f0f835b360db61b56cb641e36da81acd69b01b8f0e7873839d87b073b0e76036ae65b63b086adce1c5ce398e730b5a6cd107ca372bc57334da206cd9b06ce65b26ada2c3659b362e6c4d0dccb69d161ab4db1c5b3626a0d9b3601f1e1e1ad9b03e27c478f50f83b0dab5721adc716b2c1e8dcad606b668078f0f0e71b0e9c71b34366cb590e671cd3986cd35a1b38d9b0d46cd83c9d1b356c86ccd3666366c00
  decide +kernel

theorem part_llllllrlrlrlllrrrr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.r.r.r.r (by decide +kernel) part_llllllrlrlrlllrrrrl part_llllllrlrlrlllrrrrr

theorem part_llllllrlrlrlllrrr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.r.r.r (by decide +kernel) part_llllllrlrlrlllrrrl part_llllllrlrlrlllrrrr

theorem part_llllllrlrlrlllrr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.r.r (by decide +kernel) part_llllllrlrlrlllrrl part_llllllrlrlrlllrrr

theorem part_llllllrlrlrlllr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.r (by decide +kernel) part_llllllrlrlrlllrl part_llllllrlrlrlllrr

theorem part_llllllrlrlrlll : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.l.l (by decide +kernel) part_llllllrlrlrllll part_llllllrlrlrlllr

theorem part_llllllrlrlrllr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1d730fce1e5cc7380f5cc3ccd3980f63cc1f38e7079680775a6c36c1bb186ec70f300ed1f3b07c1f4760f03e4ce980e71f73878f0f1c07cd81cf38d3643d6681f8f0e63983d9b039d47a00d9d1b1db346d60db0ec61ccecd836760f3a370e70e6c603c75c8e19ccf8f4363641ad4e65d40
  decide +kernel

theorem part_llllllrlrlrll : start.l.l.l.l.l.l.r.l.r.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.l (by decide +kernel) part_llllllrlrlrlll part_llllllrlrlrllr

theorem part_llllllrlrlrlrlll : start.l.l.l.l.l.l.r.l.r.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x738ce5395ab35ad18d0d6a9ab666859a6ad3599a8ea2b546b4d5aa6ad42d395359a9ad1acd5a15ad2a0
  decide +kernel

theorem part_llllllrlrlrlrllrl : start.l.l.l.l.l.l.r.l.r.l.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1b2f1ce61e3a1d6383b275ac3b278dc3c6e0dc78366c6b4d680ed1cf1b878d878f06cd36c03d1e716cd073ce2d980eccd46d478d86b35b31365c8d726a1b598da8d9b00dcad1d4e6e71b1cc6ae073aa1cea8e1cd8d3693640d9a6cd1d2b7519a1b3636c71b4c6da3c0e9b398d6c1ad99cc366c6a6cdc36686b41b66c70eb1ad3366c621e35b136746b48dd26875ad360ea6e370da6c366e0d66cc0eb51d3c71ad1b386b503b1b39c36872cd6a366b4c46d724dc6b481acae5354cd6749aa6b51d2a81b6ad1b4e6b522e39b95466c20
  decide +kernel

theorem part_llllllrlrlrlrllrr : start.l.l.l.l.l.l.r.l.r.l.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1b36366c3e31d1d31e63b0ec740f63b81dc1ad38d8e71ce39c1b39c7381b362d9b10e71b1ae71ce0f38e7035b20d6761ad1ace718d9a738e0d5ac86cec3636a6e661d01e8e35b1ec760f38365b21d8f63b079c1ab07638d58d9b1ce3706ce71ce06ccb6690ec71b1ae71a3ce398356b201b58da36b49b439b31b60e669cc5a6ab5629b4ada51ad2a9b2b53594d66a8d5a574a72a0369d2ba51cce799a3cce60d86f11cdd13435d3e38761b0dd2d83b1d4f330e1b710399a6cc6aad6a50359b346b51ec38d8d9d1d1ad36689e2e91aa3b9c1ec1cc763b0d68d9a6cce61d43a761c6b688dd1752683966d938d1ad06d5aa6ccdc94720
  decide +kernel

theorem part_llllllrlrlrlrllr : start.l.l.l.l.l.l.r.l.r.l.r.l.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.r.l.l.r (by decide +kernel) part_llllllrlrlrlrllrl part_llllllrlrlrlrllrr

theorem part_llllllrlrlrlrll : start.l.l.l.l.l.l.r.l.r.l.r.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.r.l.l (by decide +kernel) part_llllllrlrlrlrlll part_llllllrlrlrlrllr

theorem part_llllllrlrlrlrlrll : start.l.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1ada6d0e67c36c363436b1acd6618d99ab4d46cd3666c74ac1cd688f276646e274d6a23669b4e31cd91b334d6b44d95ca1ae3998f1a73630e674c6cad507334e6686b3589b8b9363569a36669b8b472d354356ab34346ccd637269b30ccd66ad143a761e3c1e8e3a70f1c78e06cd8d69a366b1acd60d5ad074e3c70e99b1aad4e5473363669ab40d66b1b34d611b38f1e1b0d69ad0d69b3344d99b3346ad3568686da3b1b0d9a9ccd90d9cc6cd0e99cc738e60d669acd18e69b1ad3587334d686ad334d69aa6ac1ab588da6a6d1ab5346d36636a356a686b51d49ab334d969a9ab0ea20
  decide +kernel

theorem part_llllllrlrlrlrlrlr : start.l.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6ce70dad1b34e7035b1cd683666ccd874d6cc1ad98e0d9d86b6cc1bb0f60738b6cd360d9b346b661ce3b1d06e3669acd80e716d686d8e8d9ce0f1d00
  decide +kernel

theorem part_llllllrlrlrlrlrl : start.l.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l (by decide +kernel) part_llllllrlrlrlrlrll part_llllllrlrlrlrlrlr

theorem part_llllllrlrlrlrlrrl : start.l.l.l.l.l.l.r.l.r.l.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1afc6db06f00d79d8c371b3a60f1d9d01d93d1e8ee26da3639c74e01e7cc07ac3a63ccd61cd4396cc66d8e358c6cb6399cc4d9a66c839c74c7399ac39a803a6e79878f81e8d74363c6e874e806cd8fa273661d3a1e98e6cd90f26b0366c73670db3835ae8d1b90db8d9a1b9ad01d8ec6b60ecc72f1b1e06d34da68d83d8678d9ad0c3e61d3c8db46c6e81cec371d0eb4738e5cd07520e671b466b629b3362d35a51ad3951cb63399c4d669ad26b2d0d95ca6b4ad400
  decide +kernel

theorem part_llllllrlrlrlrlrrr : start.l.l.l.l.l.l.r.l.r.l.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6d378eb4764d6b603e1ea36cd860f1db07b0f60ee1b600d9b1eba23d6a30e760f631ec61ed13e8c07b1d83763b80dc758738e70d9ce0d9b1b2d906ceb4366733474d5a80f61f21ec3c78733968359b5a1ce3936730d96cc732e6403b1b2eb0735741ba36673a1b8366b398d0763c71b5839ce3a06cb9399d3136c65b626b48e71ce1ce16b49b34d366c6b0b0d5ca69ab526b3662b5a50d9b389cb4d64738ad64d9b1ac5b21d2e4d69356c936666d36169ad58a00f791c736d838d906b4e5d3a30f87b81b86cd8d6a70d87b83b9d03c7c0d9d686ad9386c1b5a4dc8e637474e8d1add1a1b9360d9a99b3695300
  decide +kernel

theorem part_llllllrlrlrlrlrr : start.l.l.l.l.l.l.r.l.r.l.r.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.r.l.r.r (by decide +kernel) part_llllllrlrlrlrlrrl part_llllllrlrlrlrlrrr

theorem part_llllllrlrlrlrlr : start.l.l.l.l.l.l.r.l.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.r.l.r (by decide +kernel) part_llllllrlrlrlrlrl part_llllllrlrlrlrlrr

theorem part_llllllrlrlrlrl : start.l.l.l.l.l.l.r.l.r.l.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.r.l (by decide +kernel) part_llllllrlrlrlrll part_llllllrlrlrlrlr

theorem part_llllllrlrlrlrrl : start.l.l.l.l.l.l.r.l.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6aee91da1e383ad8f3879c1b36583a79c3b0d9b01f47a06cb66c6cd878f06ab64d9a6c5aa369acb4366d1b3600f68ec39c1de63a35b06d60fa38365b3639a3c70d9a9a9b3635a00fce39c21f9c6c40e667638e70f60e5ab4d60d731c6399b1b993635a1ccd8d9ab35941d389ab53588eb4d68d9b06e1d669ac31b358d9a35a669ad353560e4d66ad5843b358e874d46c6b59ac6b4363a40
  decide +kernel

theorem part_llllllrlrlrlrrrl : start.l.l.l.l.l.l.r.l.r.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x768ec33e707d066b62d5a6cb46d346b4d81e70f30eb47583e60da5ad35358d69b01ee0e39d31e70db183e70f81d3a3c70359acd61b3635a1acd35a6683b8786c736c7139b4e235c6ada26ba41ce8e70e71cb396366c5b36206b668d69b0d5ac0771b5a1e383665b33583b3635a399b06ad5a0dd1cb87638ec61ce39c1b66c68ead48db349c36c6d646d3a06b35358d668e86b36399a399b0d656a6ad2b51ab4c6cd355a8d69aa0d66a41f1e1f03b4d8d986cd8d9b0d5a99b4d80f38d9b0f307669ac366c6b46acd6035b63a39c1d68d66c6b41ad9a6b46cd60eb1ad3a00
  decide +kernel

theorem part_llllllrlrlrlrrrr : start.l.l.l.l.l.l.r.l.r.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6efc70f68e03f40379e50f3ad1839e07d87c3c366ce580fd0365cd8d9b0f1e0d9b363626cd963666c46cb36669366c7385acc8735a8d9b5003f9c7a3840
  decide +kernel

theorem part_llllllrlrlrlrrr : start.l.l.l.l.l.l.r.l.r.l.r.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.r.r.r (by decide +kernel) part_llllllrlrlrlrrrl part_llllllrlrlrlrrrr

theorem part_llllllrlrlrlrr : start.l.l.l.l.l.l.r.l.r.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.r.r (by decide +kernel) part_llllllrlrlrlrrl part_llllllrlrlrlrrr

theorem part_llllllrlrlrlr : start.l.l.l.l.l.l.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.r (by decide +kernel) part_llllllrlrlrlrl part_llllllrlrlrlrr

theorem part_llllllrlrlrl : start.l.l.l.l.l.l.r.l.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l (by decide +kernel) part_llllllrlrlrll part_llllllrlrlrlr
