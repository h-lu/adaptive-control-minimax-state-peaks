module

public import PeakReview.Proofs.MixM4.Part0000

/-! Mixed root 4, leaves 19661 through 39304 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lllllrrrllrllllrlrrrrrr : start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.l.r.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x72d8e718d96c6ccd360dcb61d8ce60d9b1b361ad366c3569acd80dc7386e8e703b33646b358d9ad075a8d9b1b80d572cd8ec66c366c74cd81b36366c366c6b46ad358d69b301dd0d9b0d69c6e3701d92d59acc6b535ac0ea9b3636d00d96c6ccd98d61ab63665ac1b2d98db1b1b38356b1b32d99b01ad3635a6b361b4d5b01ce34e71ce06ad6365ac356b1b33668366b46cd68369b46d3686ce39c06ce36635a36e1c6cc6cd0d99c9ad1b98ce4d9a0d6c71ce1b4e8e706cd8d8d6c3671b0d9a69ae61ad86b63580d9b1b1cb4d639726b43969ac72e4d680dd46ea1cc6e8dd90dd1ba03666b1b3351b3359a3599b33606b535b30d6a6b581ad4d6a359acd60d9b1b4da00
  decide +kernel

theorem part_lllllrrrllrllllrlrrrrr : start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.l.r.l.r.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.l.r.l.r.r.r.r.r (by decide +kernel) part_lllllrrrllrllllrlrrrrrl part_lllllrrrllrllllrlrrrrrr

theorem part_lllllrrrllrllllrlrrrr : start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.l.r.l.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.l.r.l.r.r.r.r (by decide +kernel) part_lllllrrrllrllllrlrrrrl part_lllllrrrllrllllrlrrrrr

theorem part_lllllrrrllrllllrlrrr : start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.l.r.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.l.r.l.r.r.r (by decide +kernel) part_lllllrrrllrllllrlrrrl part_lllllrrrllrllllrlrrrr

theorem part_lllllrrrllrllllrlrr : start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.l.r.l.r.r (by decide +kernel) part_lllllrrrllrllllrlrrl part_lllllrrrllrllllrlrrr

theorem part_lllllrrrllrllllrlr : start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.l.r.l.r (by decide +kernel) part_lllllrrrllrllllrlrl part_lllllrrrllrllllrlrr

theorem part_lllllrrrllrllllrl : start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.l.r.l (by decide +kernel) part_lllllrrrllrllllrll part_lllllrrrllrllllrlr

theorem part_lllllrrrllrllllrrll : start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x769ad1f21395762753361b2d9a365ad360d9a7360e9d847636c39b1cd81dc64d9b1a726cc8e9cd698e6b6301b4d5a8f34ad06b4d68ec669ccd08ecb93b1d83b1d1da41b2d9393972738365b26cd986cd8d9b0db1b00d5b26ea1a78c6b2d5ad30d36e1b0733a78366c74f0d8d937181ad49ab64e573c26cb64d9b1b20d5b2794d5a9b2d403d915da6a3d8d60cf24d699b26ce3919ab59b23847aad0abd857a29b36366c36c6cd82b5b2a46b66ad4d60ad540
  decide +kernel

theorem part_lllllrrrllrllllrrlrll : start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6ab656b35a3660d9ab66b3603d2783d1ba1d1a365a9ab535a9ad41ab366cd81e31ab56d3436d9a8361acd6356c8db1b435a6b51b360d9ad1b35a1cd8db036668d69a6b364d9b06cd9b5a07a30d669cc9ad366687334d4d69ad06ad66a359b35a06ce6036dc1c69b8ea2c6b6c38d3d8718da6e1b386c69b8cd1b36366c35b60d9c3640
  decide +kernel

theorem part_lllllrrrllrllllrrlrlr : start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1d98e3a66b635a3a746b607399b3b203a71e1b5a70db0ec0e9af18758da5b4e0e9d1d9a3cc0739d81ce39c39c730d66c738d86b4d9b0d9a6b1ccd80d6c6b47358d9acd601b363a35ccc746d386b3986cd8d66c39c7383666cc0d6e8d9d940e71b1a738d8d9a3669b1ce361acd81ad3359a9acd6365b006cea7433674e863635a6b61acd6399cc1b8dc1cd8d69b360e6c1b35a7439ce0db361b6037271d38e9ad87839e8e03ad3466731d5ac333986e998dcc1b34d68d66b0d968d9b13a74768ed0356b1b46b4e1b278ec39e0396cd8d391d3399ce800f279e8472e4e5c8ec9e46ce2d9c6ce00
  decide +kernel

theorem part_lllllrrrllrllllrrlrl : start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.l.r.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.l.r.r.l.r.l (by decide +kernel) part_lllllrrrllrllllrrlrll part_lllllrrrllrllllrrlrlr

theorem part_lllllrrrllrllllrrlrrl : start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x7a5d89b363366c60ecc5b36366361d98b66c6cc6c0eb6393ec8c721ad33a723669b26cd3640
  decide +kernel

theorem part_lllllrrrllrllllrrlrrrll : start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1b2d366732356c9ab64356b616d36c30f32d1b2d9365a1e66c2d9b1b36183666b4c6b46b5361ad636c370e9c61ad3635399b31b398370d5a69b4d8c0
  decide +kernel

theorem part_lllllrrrllrllllrrlrrrlr : start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6cb66c6e0ecd8371735a3c1ec71b039c6e1d398e7306d36359b361b366035a9acd8d9b1cc1d69ccd06cd8d69a6b60d66cd36036ce1b9749e641b369ad475a0371b1e1d8ec1b3639c3666c1cf0f0d698d6c6cd874ec1b366c075a3a6a3a7435a6b46cd8d9a1ad36c06cd8e636cc6d8738366c6cd86d368d9b03666c6cd8e706cd8d9b035a726cd61acd635a6b06b3635a6b0d66b01e4ec8d5ab50ddb11cad6c5acd6883b2764764ec86ad9365ac8d5b26cb5900d69b3366cd0f06b5ad870793d923d886cacd699d8c366c566cd68d6c366c364ecd860d56ca6c6b635b0d3b36180
  decide +kernel

theorem part_lllllrrrllrllllrrlrrrl : start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l (by decide +kernel) part_lllllrrrllrllllrrlrrrll part_lllllrrrllrllllrrlrrrlr

theorem part_lllllrrrllrllllrrlrrrr : start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.l.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1ddc706bc70766ce1b4da03b1e8e43ec78738f074c3d2879a90db631ae5d386cb701ad366cc6cd8d9b1cc1b4da074e3a7ad89072b39d43cc7469b983671d9c33b3861b38d92cd66b1b5b07386b626ce398d9b100d955ad9c38d9ce1b346c3ad9b071b39b0d6b0f03d1770974cd64d9b1ad8d6c0dd00
  decide +kernel

theorem part_lllllrrrllrllllrrlrrr : start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.l.r.r.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.l.r.r.l.r.r.r (by decide +kernel) part_lllllrrrllrllllrrlrrrl part_lllllrrrllrllllrrlrrrr

theorem part_lllllrrrllrllllrrlrr : start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.l.r.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.l.r.r.l.r.r (by decide +kernel) part_lllllrrrllrllllrrlrrl part_lllllrrrllrllllrrlrrr

theorem part_lllllrrrllrllllrrlr : start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.l.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.l.r.r.l.r (by decide +kernel) part_lllllrrrllrllllrrlrl part_lllllrrrllrllllrrlrr

theorem part_lllllrrrllrllllrrl : start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.l.r.r.l (by decide +kernel) part_lllllrrrllrllllrrll part_lllllrrrllrllllrrlr

theorem part_lllllrrrllrllllrrr : start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x7dc5a732d0d96c73b0d86ad8d996b40d69a6b4d96cc35b16d8e03ce1b8356ad96cc6cb507b46b340f64a5f0e33d853671ce1b31b1ae6366c36639c06acd9b3616d8e0d6b668678f01ee839ad07ad2d90f5a6a00f95cb91cad40da53d96b1e9b06e360f1ad0e7861ecf135a3a506a9a4
  decide +kernel

theorem part_lllllrrrllrllllrr : start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.l.r.r (by decide +kernel) part_lllllrrrllrllllrrl part_lllllrrrllrllllrrr

theorem part_lllllrrrllrllllr : start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.l.r (by decide +kernel) part_lllllrrrllrllllrl part_lllllrrrllrllllrr

theorem part_lllllrrrllrllll : start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.l (by decide +kernel) part_lllllrrrllrlllll part_lllllrrrllrllllr

theorem part_lllllrrrllrlllrl : start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1e4d36766c43b27646cb64d96b21b3b27640
  decide +kernel

theorem part_lllllrrrllrlllrrll : start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x762f12f2a7b17891e2ae6c699b0ec5e25d4ec8d5a9b2d90d9b0dd1b61ce0d81cec8e9d681b8e6d6839c1d8ec3b1e03b1725e97493a397625d99365a6cb4366c3a9d1ab535a86b4361ada60ea675a383a96ad9968d6b06b90ec7474e03a9d91d8ec19ce2762ec472b36366668d95ca6c753b23633c718d8366a6cd683a76136ad61c723a9d91ab5365b21d4ec8d66b1ad35a06e36c39c0764e8ecc335a4e5d2356ca6c794ccea751b18d86ce5986ccd698763b09ad3568d5ad0d69b43a711d93a365a6cb43b2746b4d68d66ad0399b5386ce9c00
  decide +kernel

theorem part_lllllrrrllrlllrrlrll : start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6cce6d1a3696b8d668db20d6a791b4b9536b20d5a96ad689b538d6a60dad874da0ed1ad1b1d6c36730db06cd8da6727360d9b360d5a9d4b5ad11b1cba98d748d6c636b46c1ba36c6d6806b4b665a35ab8d34366c66cd8b646d2d69ad1ce1ad206b4dc6c5a368d5a72d3346d0d69acb46ad686cb64d6c81be6236798c396d49ccda980
  decide +kernel

theorem part_lllllrrrllrlllrrlrlrl : start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6b5a35a366ad46b59ac0da6c36356b3636706cc7630dab551cce61b36366c366ad46cd9b01b31b55a6b4399ce0d9b1ad1b59ac35b3603746cce6c0356b66c31acd1d9b8366c1d92d3aa686cd8d366c66b46c366b39836699b34b5a346ccd969b300d6ad46b56b41b568e1a9b1ad353598d98cd9b186cb64d68d969b334365b272d91d3c0d9ab51b56b41b56a38363666c6b98cd8733ac61b34d8d69b06cd359a366c6b4d835a7381b35a6b436b4d6836ad4706ccd9b0d9b1ce01b568e393c636396669b361b0d69c6c9cc6d5a8e393c61ad363a784dd1b360dab471c9ce39c00d666ce2d3665a1accd9969aad06cd5a6ad0d6cb640f2791cb935a1d93b2365b26cb641cea366ad43751ad5a80
  decide +kernel

theorem part_lllllrrrllrlllrrlrlrr : start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.r.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x7a9d0f3b20f878363a746b4d6873a8d9ab50738e706c374793ce071cd7239c6ce1cea366b40e0d69c6b61b35a370763a391b1acd8d366b61b43a71c8f61e381ad3635a6672335b1b1ad8cda351ce80ec5a5cea3750cd98d872ec4bb274794673a8e750c6c1acd6367199ac359ac6cccd99980d66b1ab4d9b1686b4d6355a6ccb506cdab4366ad903d93a1b3b27641e750d9ce80
  decide +kernel

theorem part_lllllrrrllrlllrrlrlr : start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.r.r.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.r.r.l.r.l.r (by decide +kernel) part_lllllrrrllrlllrrlrlrl part_lllllrrrllrlllrrlrlrr

theorem part_lllllrrrllrlllrrlrl : start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.r.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.r.r.l.r.l (by decide +kernel) part_lllllrrrllrlllrrlrll part_lllllrrrllrlllrrlrlr

theorem part_lllllrrrllrlllrrlrrl : start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1d3b2376c43a5ad626ba98363c66ba6b431ad38b674c6b4687362d6e874ea3d0c6d0dd1ba8f650db606d86cde46366d69c30d5b26cb9c686ad993656d8ce41e8e6730366dd006b4da6c5a3a39969ada35a3347435732d1d1ab4d6c6d19a3572d01d8e9ad80
  decide +kernel

theorem part_lllllrrrllrlllrrlrrr : start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1d93b2365d8ec3c78361cbc763b07036764ec839d46d4d5ccb41b3750363b1d87386c74d68ea6ad434d873b0ec760d8f6272e4764f2365b26b41cea366ad43746cd5a81b06e8d6b439d46cd5a8366c3635a6b1ab5356c1b31b0e99d94e572873a366b439d46cd5a81b1ad34d996cc9acd2d669a0d9ad1b35a1b356a366ad680d81b2e9d46e19b0d9753a8ec9d90d9d93b20dd1ba873740d8366ea1dd41b31b1ab5356a3566ac3361b3b2790f64ec8366ea1dd40d8d96c9cb6991b2e67866c396adc381b2d9365b2365e33346cba67a31b01b56a36ad6836ad46d5a81b01ab3569cad0d66732d3665a0e6ad686cd69ad01d8d9b0ec6cd80
  decide +kernel

theorem part_lllllrrrllrlllrrlrr : start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.r.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.r.r.l.r.r (by decide +kernel) part_lllllrrrllrlllrrlrrl part_lllllrrrllrlllrrlrrr

theorem part_lllllrrrllrlllrrlr : start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.r.r.l.r (by decide +kernel) part_lllllrrrllrlllrrlrl part_lllllrrrllrlllrrlrr

theorem part_lllllrrrllrlllrrl : start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.r.r.l (by decide +kernel) part_lllllrrrllrlllrrll part_lllllrrrllrlllrrlr

theorem part_lllllrrrllrlllrrrl : start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x72ec4be49e47932eb61d3c1ce0764ec8eb475a079724f62ec48ec5d89764d9b16c8d8ec9b2d46c361cbb12ece274ba46cd8764ec8d96c9b2d90d9b06c0ec9d91d68eb4073b0ec7603c974cf9274b5e935a3661c1d93c8eb4e40dce03d266765b23b3831ae474b93a1d3a3cd12ece1356a6c6ad4d879333a998d8f4999d96c8cc6c1b38da6b41d9b08f65c8d696b4e81d972365c9b2e43b2d91ad35a35a6b40366c6b361d3b3606b49b796836eb400
  decide +kernel

theorem part_lllllrrrllrlllrrrr : start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6cf29d2f8c741b3b2740e35f0dd0e4fc9e472b504fc9ca35a614d97790ec9d91bb20d872dd1d94f48d9d93c81c1b2f93c836753b21ea7640d8f38b939c5e21b32e4e5ce0d996c9b32e999b01c3747750674ba4d7a30d69ad35a1b2d9365d68ce340c07b3603745f8a3527698b6799e12f4e9137076606b4ba4f88d9a5ad9347d3841cd68796b3b0bb361359ad1ab53a439d89ec7818ec9d4ea86c1d9ba07b1e70749b362db1356cd81d4bd1d06ae64ea9ab65a8360f38dad00f64d91eb4d87487a9b23d69a35a40fb246a0
  decide +kernel

theorem part_lllllrrrllrlllrrr : start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.r.r.r (by decide +kernel) part_lllllrrrllrlllrrrl part_lllllrrrllrlllrrrr

theorem part_lllllrrrllrlllrr : start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.r.r (by decide +kernel) part_lllllrrrllrlllrrl part_lllllrrrllrlllrrr

theorem part_lllllrrrllrlllr : start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.r (by decide +kernel) part_lllllrrrllrlllrl part_lllllrrrllrlllrr

theorem part_lllllrrrllrlll : start.l.l.l.l.l.r.r.r.l.l.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.r.l.l.l (by decide +kernel) part_lllllrrrllrllll part_lllllrrrllrlllr

theorem part_lllllrrrllrllr : start.l.l.l.l.l.r.r.r.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1d8f272f8706f2e4838e70e9ee83c3da84fa6914e5c9c9b361d8da6c361b3635b0d6ac07cf901ce0de45ba896d9c36c33671c86f4e0dce0ceb4d87618e5f6227764239d17389b636351ea6b4e8356c9b59a8036ada1b85b31b38cd8e8d6699b1e435a746b4e834ec9d476a1b3606cad3999752d9d0d03c9e47ce21d5e321e713b23d40
  decide +kernel

theorem part_lllllrrrllrll : start.l.l.l.l.l.r.r.r.l.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.r.l.l (by decide +kernel) part_lllllrrrllrlll part_lllllrrrllrllr

theorem part_lllllrrrllrlrlll : start.l.l.l.l.l.r.r.r.l.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1bb14ec366cad94760
  decide +kernel

theorem part_lllllrrrllrlrllrll : start.l.l.l.l.l.r.r.r.l.l.r.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1e8b92dac71a728f1574d66b0f23a4f143cad1cb93635a36c6e1cc6b4c1d3665cccd07356b0dc1b3a750ec371c1accd9c69ccc6359ab4c35b26d0d5aa6d46d381d5a35969b5a3c39339643a5ae563835b589e43d47463959a6cc6d4da398ce66636686b4e8d9c669cb1ad06ad666a35ab06b4d568d6a8e980
  decide +kernel

theorem part_lllllrrrllrlrllrlr : start.l.l.l.l.l.r.r.r.l.l.r.l.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1d63665b38d3583a756839ad86e0ec5c8d99b34c6b5986d4e86b536a39839b46e87a4c6a6b39935b1b3360d6a9ad439b51c8371b1cdc1cce46cd86b536c369b0e666c1ab4e5b0d66ad8366b4d6c0d6c6d86cd68dad0366c3566b3586cd8d9b06b636366072e4d2db1b1c9b30e6b46e1d35a3741b4e3b1c1b361ad35a8d9ad836c6d83671b386b01ab4d5a365c9b38b435b1b2d395a073b23a9d90e751d4ec83a751ce81d336339c639c6699b3638e718c365ac9ab590d5ca6ab651ad4d681ae63c6730d5cd346da3998da39ad1ce31b340d6b173334e719a31d2d672b4740d9d3a1ae93c8365a9cd8d8d8e69b1ad1b06b2b5998d659accd41ad5cb0d6a6b500
  decide +kernel

theorem part_lllllrrrllrlrllrl : start.l.l.l.l.l.r.r.r.l.l.r.l.r.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.r.l.r.l.l.r.l (by decide +kernel) part_lllllrrrllrlrllrll part_lllllrrrllrlrllrlr

theorem part_lllllrrrllrlrllrrl : start.l.l.l.l.l.r.r.r.l.l.r.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1dc4bb1d0ec96b5a3a0fa43d1ec897c673835b1b38e61d69b40fa20e786e1b7839dad603c781ad8b9c7c93d21b3607938f2788d69ac736c2e9c68d72c0738d98d9b366c3b41b3731d0738e0d97c4f23660d5a6b1b63a3c369b4369c673306b4e59cc72cd01d68bbb113cb6986ccd698d6b301de18e5b366ce83a0f8d70d86cf45c3a39b3986d68db0dad06e8e71c0764e8d96dc36c371c361ad980e6f48ec0db61f07c3c1b6cd9b036dad03d6a1f4078e5c368e70e6c9b4da39b341b539c6c1ec38399a69acd1b398736c36c36c70d9c730d69b46c723673d06c6ed4301ae4f85a365a7362d1d3a3965a6b400
  decide +kernel

theorem part_lllllrrrllrlrllrrr : start.l.l.l.l.l.r.r.r.l.l.r.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x7a72d874ec1ccf27c700eb43b999f0e307ce580fb3703b0f13d5b1aa14dc9734e68792db63686e701dd0e6ad1ba0d8db875c0e71d35a36741c6ad5a9b366c0eb7001f4f21f48d681f687b067a8f423d53940
  decide +kernel

theorem part_lllllrrrllrlrllrr : start.l.l.l.l.l.r.r.r.l.l.r.l.r.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.r.l.r.l.l.r.r (by decide +kernel) part_lllllrrrllrlrllrrl part_lllllrrrllrlrllrrr

theorem part_lllllrrrllrlrllr : start.l.l.l.l.l.r.r.r.l.l.r.l.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.r.l.r.l.l.r (by decide +kernel) part_lllllrrrllrlrllrl part_lllllrrrllrlrllrr

theorem part_lllllrrrllrlrll : start.l.l.l.l.l.r.r.r.l.l.r.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.r.l.r.l.l (by decide +kernel) part_lllllrrrllrlrlll part_lllllrrrllrlrllr

theorem part_lllllrrrllrlrlr : start.l.l.l.l.l.r.r.r.l.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x7b136d85cf2762fb0706ec86cd6cf4303b80fb17624f3920ec9d91b2ec9d91b2d9c69b0d96cec366c760d81b3a9d906ea366ad68366ea06c365d35b8c37690e96b5627a43607d8bc49e974902
  decide +kernel

theorem part_lllllrrrllrlrl : start.l.l.l.l.l.r.r.r.l.l.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.r.l.r.l (by decide +kernel) part_lllllrrrllrlrll part_lllllrrrllrlrlr

theorem part_lllllrrrllrlrr : start.l.l.l.l.l.r.r.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1b725e0f50dcad1c398
  decide +kernel

theorem part_lllllrrrllrlr : start.l.l.l.l.l.r.r.r.l.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.r.l.r (by decide +kernel) part_lllllrrrllrlrl part_lllllrrrllrlrr

theorem part_lllllrrrllrl : start.l.l.l.l.l.r.r.r.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.r.l (by decide +kernel) part_lllllrrrllrll part_lllllrrrllrlr

theorem part_lllllrrrllrrlll : start.l.l.l.l.l.r.r.r.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1b2b5a6b1ad360d738e60eca7543b32759a18f55b358d9b03e360e4eccd161ad8e3364eb19d88ec66b1b0d99b3366c19b626ad6356b0b66c46ccd6cd833761359a6b3585b3620d69ad1d8cd39a6c3a56a74b3501ea6b475395a8733a6ab5406e2cd699ad31ad3364d9697320ea5ab535a3b4079c726cd1d2e90ea74635a6c6cd1ad3535a6a0d699cad4e59a8d69ac0eb358d66ac1ad56a9ad036669d4ba4ce998d9a6c1ab4d569aa035d5a8e56a0
  decide +kernel

theorem part_lllllrrrllrrllrl : start.l.l.l.l.l.r.r.r.l.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6cec793a0
  decide +kernel

theorem part_lllllrrrllrrllrrll : start.l.l.l.l.l.r.r.r.l.l.r.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x768e4aba9b370d9b81c766c6d8386b6743365ce35a18752d69b0eb46c39b0f1d8c78d80d5a6b46b6334d6c5a1b32d35a3b19a74b906b4d6366c5a6cd8b435a6b46cdc2d366c5cc80f1d8ec0fb0eb4d8398eb4d1d350ea9d35186cb64e97235a6c3696c9b32d1b8b64d65a81e9ad1d4e57280d5ac6ad472d3ac668ce5a74b47073a1ad358d66c36b619a75b0cec46d1d8cd3b19c8da0e9b1d4b56a40
  decide +kernel

theorem part_lllllrrrllrrllrrlr : start.l.l.l.l.l.r.r.r.l.l.r.r.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x72abd3a1ccbb86e1c833de1b86c79d0f91ad0d83e6b0e6b0731eb342135a69ad35a1ad9d18d8d6ce8c6b41d33a70d6b1a6bb1e4635a066ce8d9c36399ab1b0d6366b1d86c6d8d86cc3a674e86c72f13972361b1ad38e5a72d90d8e5a9cb91b0d60ecc76606ab54d5ab0e9c9abc5a30ce56a74ad46ad4d5a873a3399d38d918d69b435ad68669ae5ad0cd1b41ce80
  decide +kernel

theorem part_lllllrrrllrrllrrl : start.l.l.l.l.l.r.r.r.l.l.r.r.l.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.r.r.l.l.r.r.l (by decide +kernel) part_lllllrrrllrrllrrll part_lllllrrrllrrllrrlr

theorem part_lllllrrrllrrllrrr : start.l.l.l.l.l.r.r.r.l.l.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x79953656a6ad872b53656ad035a6c6ab54d5ac0e63b34d98d59ad341b33566ac6b3581f0f0399b1b31d2ad98e99c6c1b2d66b1b3606e3c1b32d9a6b46b4d83cd61db00
  decide +kernel

theorem part_lllllrrrllrrllrr : start.l.l.l.l.l.r.r.r.l.l.r.r.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.r.r.l.l.r.r (by decide +kernel) part_lllllrrrllrrllrrl part_lllllrrrllrrllrrr

theorem part_lllllrrrllrrllr : start.l.l.l.l.l.r.r.r.l.l.r.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.r.r.l.l.r (by decide +kernel) part_lllllrrrllrrllrl part_lllllrrrllrrllrr

theorem part_lllllrrrllrrll : start.l.l.l.l.l.r.r.r.l.l.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.r.r.l.l (by decide +kernel) part_lllllrrrllrrlll part_lllllrrrllrrllr

theorem part_lllllrrrllrrlr : start.l.l.l.l.l.r.r.r.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1ed636b03dca0
  decide +kernel

theorem part_lllllrrrllrrl : start.l.l.l.l.l.r.r.r.l.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.r.r.l (by decide +kernel) part_lllllrrrllrrll part_lllllrrrllrrlr

theorem part_lllllrrrllrrrll : start.l.l.l.l.l.r.r.r.l.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x752fc2a72ae68e569cc3956c6b46ce2d36399a079c6e06ad3666cc35a73581d69cc6b31ad34d9a359a9ad03b366e036cce646b56a07332e70ece38731e383596cd1b38cd8d68ec7386c0d5b1b2d3586b359ac0d69ad872d69c0d9b1b361b390d5ccce7186b335a68d5a6b2d41d5a8d69b460ed35a1d873a1e9ac331ad9ac369c6ce0d9ac3a6cd879c0ead3561ad8da366b581cc75a6b43b3601b362e4d5a366c5c9b362d0d9c5a6b46cd8b939c5a06b363a6730e69a73347634d39a681f2790dc738374733a07997388d5a69ad346b2d4d699a83ab51ab535a8ec00ecd9b2b940
  decide +kernel

theorem part_lllllrrrllrrrlr : start.l.l.l.l.l.r.r.r.l.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x7c5dd823cc5e48d997c9ccb90ea6ad475356a0ea6b4764d5b20e61de6437651bca0dd1baa0e63ca9ab4d5b0d5a9ab5a06b4d68d97326ab56a07306cb66ec8761ba8e1b0d96ce375474360d9d93c8761b39d43b06c6ce2f63b04e65d96cd83983b326cd8b5ba1ade41b370e706cd80e56a72b5a1d4e56b40d86e8dd474363b276c47d0cd735a35b061aad5355ab0ea5ab5a3a06cc038
  decide +kernel

theorem part_lllllrrrllrrrl : start.l.l.l.l.l.r.r.r.l.l.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.r.r.r.l (by decide +kernel) part_lllllrrrllrrrll part_lllllrrrllrrrlr

theorem part_lllllrrrllrrrr : start.l.l.l.l.l.r.r.r.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1e6723da0f60
  decide +kernel

theorem part_lllllrrrllrrr : start.l.l.l.l.l.r.r.r.l.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.r.r.r (by decide +kernel) part_lllllrrrllrrrl part_lllllrrrllrrrr

theorem part_lllllrrrllrr : start.l.l.l.l.l.r.r.r.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.r.r (by decide +kernel) part_lllllrrrllrrl part_lllllrrrllrrr

theorem part_lllllrrrllr : start.l.l.l.l.l.r.r.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.r (by decide +kernel) part_lllllrrrllrl part_lllllrrrllrr

theorem part_lllllrrrll : start.l.l.l.l.l.r.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l (by decide +kernel) part_lllllrrrlll part_lllllrrrllr

theorem part_lllllrrrlrll : start.l.l.l.l.l.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1ab4d58e66725b3348d5a9d3a33a9d462392d6b1d46acd99728d5aea743a2e506b9d04d9b1ad469d36a316d359ab436c3ad8626cd8d9b0d59ac352d99c6ad34d9a1ad9b04738b5693968e4d56b349b2d64722d6966cb1aad61ab491aad9496da38e4b994d5b2d46d45d328d69ad1ad35a1b4d6a1ad58d5a6ad43a6d505b363636d1e826b4b64d5a5acd0d96a6ab42d69ac6d4e10d5cad1ab9352d667108d5c96ad989ab2da9d469a6d3611aad4d5aa1ba896ad334d9b0d696cd26b646b526d4d6a3a9d02d56ac751d26ad6a9ac13574a5d523572975248
  decide +kernel
