module

public import PeakReview.Proofs.MixZ31.Part0004

/-! Mixed root zero, proposed leaf ranks 28525129 through 28546684. Every instruction is checked by kernel reduction. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M0

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrrlrrrlrlrrrllrl : start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d66c6cc6d8d8cd8da6c668798e3b1c3669b1b61b3636360734e63665b1b2c39c731b33668d66c0366c6cd8366c6cd872d39999a8e99c9b334cd660d5ab46cd3667206cdc0ec5d89d66cc33b366186cf1788758ceb18ecd8d9b071d9b1b360e0d9da33b441b362e68d9b16c35a6b47346cd8b60d69b466d86b635b0d3686b4d68db0d9b19b60366c5b31b362d1ad35a36636716c1b4d8cd9b0da6c66c35a6b46cd86cd8b9a01b4d8d69ab5078b93ad8675b08d9cb90e972799b60cecd861b3b45d88366c666ca6cd8b4d9c5873636c34d8d9b198da6c66c6cd8cc1ce2cd4e7169b28dc6c669cccc6cd8cd8d9b1980e71cd80
  decide +kernel

theorem part_lrrrrlrrrlrlrrrllrr : start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6cecc6748d9d8ba43673346e360d56a732b51accd4d9b169ce286ab55a8d5a6ccb4d940e71b835a9b35874d86d5aa3d5068f3636c19d9b0c6d366c6b60e369b36187669b360cf336863b36366c1c7671b360c1b71b0cdce18d6cc6d8db071ad366c30ecd361c7668c6d9b1b360e373636c1c0732d365399a6a8d9b16c6ce2c6b4d68d8d9c5a0d56a6b4d4738b4e653a71a732d01b36366c1d8b939ce16c8ecd85d89d9b0cf384395b362d91d8b936cd867620d56ad1b2b539c56a86d5355aad40d9c0
  decide +kernel

theorem part_lrrrrlrrrlrlrrrllr : start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.r.l.l.r (by decide +kernel) part_lrrrrlrrrlrlrrrllrl part_lrrrrlrrrlrlrrrllrr

theorem part_lrrrrlrrrlrlrrrll : start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.r.l.l (by decide +kernel) part_lrrrrlrrrlrlrrrlll part_lrrrrlrrrlrlrrrllr

theorem part_lrrrrlrrrlrlrrrlr : start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6cbb2d8762e9d04
  decide +kernel

theorem part_lrrrrlrrrlrlrrrl : start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.r.l (by decide +kernel) part_lrrrrlrrrlrlrrrll part_lrrrrlrrrlrlrrrlr

theorem part_lrrrrlrrrlrlrrrrllll : start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1b36366c36d276a0da6d1d8ec0e99d31b361b35b18d9ab5a06cd8d9b0d9b26cd80
  decide +kernel

theorem part_lrrrrlrrrlrlrrrrlllrl : start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x763c3ac760f1e1d8ec0dc7383ac7668768ed0eb5876b01b8e71ce0366c6cc6b4d68d986cd8cd9b1cc1b3639b0d69ad1b360d9b1c6cd8d81b38da635a6d1b30d9b19ce3660d9b1b31ad358d9a1b363366c6cc03b34766c1d9b0ecd81e38f1e075a3b360e70799b0f33983b1d8768ec0eb1d98738e701ad35a36635a6b46cc35a6d1b31ad368d9835a6b46ce61ad35a366c1ad35a39b0d69ad1b36035a6d1b31ad3635874e3663a71b306b4d8d9b0d69b1b30d69ad1b31ad35a36600
  decide +kernel

theorem part_lrrrrlrrrlrlrrrrlllrr : start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.r.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1ccf3863666b4d86ccd9a1acd8d9b0d66c6cd81adb360d6e70366c6cdc1b36366ce01b5a6c36cc366c6cd8c6cd8d983b9c1db06cd369b0d9a6b4d80399e631b66c39a8d99a6ccd836cd87351b636369cc6cd036c6d1b334d99a1b338d9b1b363636600
  decide +kernel

theorem part_lrrrrlrrrlrlrrrrlllr : start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.r.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.r.r.l.l.l.r (by decide +kernel) part_lrrrrlrrrlrlrrrrlllrl part_lrrrrlrrrlrlrrrrlllrr

theorem part_lrrrrlrrrlrlrrrrlll : start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.r.r.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.r.r.l.l.l (by decide +kernel) part_lrrrrlrrrlrlrrrrllll part_lrrrrlrrrlrlrrrrlllr

theorem part_lrrrrlrrrlrlrrrrllrl : start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1ae6366c6cb6439b1b8366cd86d36a365b486cd8e6c6b640
  decide +kernel

theorem part_lrrrrlrrrlrlrrrrllrrl : start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1da6c3ce39c0d9b1b361b36366c0ed68761b6b436d40ecd1b366c1e6730d69b360763b0ec7603b346cd8d9b0799b0d9cc6cd81cd69ad0db0d9ad35a1b35a6b40758d9b0ecd1acd9b03b35875ac1b59ad0dab5a00d9b26cd1ad935a1b38d98d69b46cc3672738d906d368da9b4399b273351b364d9b203ce39c1e71b06cd8e71ce0d9b1ce39c0738db1b0799cc35a738e703cce61ad39c7380ec71d8f01e66c36731b8dc0ecc6cd8dc6c0dc6c6cd8d83ccd86b371b81d9b0d66e3701d8e36c6d806d4d8d5ab43a67389ad86ccd3666b0369c6ad46cd93635a6ccd00
  decide +kernel

theorem part_lrrrrlrrrlrlrrrrllrrr : start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x74ec3b1c76c3b03d8ec0f63b0ecd876079d87380e669ad86ccd3999a1b334e66b3839c66cc6b4da3636606b3635a6b34366ce61b334e9c66cc03a71cce7079c1e5cc3ce3606b4d9b235a8d69ad3636646b359a0d6b4746ce71a356b00
  decide +kernel

theorem part_lrrrrlrrrlrlrrrrllrr : start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.r.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.r.r.l.l.r.r (by decide +kernel) part_lrrrrlrrrlrlrrrrllrrl part_lrrrrlrrrlrlrrrrllrrr

theorem part_lrrrrlrrrlrlrrrrllr : start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.r.r.l.l.r (by decide +kernel) part_lrrrrlrrrlrlrrrrllrl part_lrrrrlrrrlrlrrrrllrr

theorem part_lrrrrlrrrlrlrrrrll : start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.r.r.l.l (by decide +kernel) part_lrrrrlrrrlrlrrrrlll part_lrrrrlrrrlrlrrrrllr

theorem part_lrrrrlrrrlrlrrrrlrll : start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1ae4dc7638366b4371e3873b0eb4781b366c0d9b1c6cd8db06ccd9b186cd8cd9b1b0d96b6306cd8d366c6cc35b19b3630d9b1b1b3639b06ccd9b1c035a6b46b4d6874e8e9d0e5a72d03b176275b0e3b35861b39721d638eb18eb35c1e1d9c6cd83836733b4606cd8e6c35a6b46cd8366c6c6cd8da0d9b1b61ad35a39b41b3636366c6d80d9b1b31ad35a36686cd8d98d9b1b306cd8d9b0d69ad1b39c0d9b1b86cd8e6c01ad35a36c3674c6b4d680
  decide +kernel

theorem part_lrrrrlrrrlrlrrrrlrlr : start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1b36366c369b1b5c1b36366cd81b3639b0d9b1b3606b3b4366766c0d9b1b61ad368db01acd9cc359ad398366c6cd1b36366c0dd9b06db3606cd8db0da6c735c00d69ad1ad35a1d33a63969cb40d9b1b361b3636730d66cc35a6b46ce706e363366c0d9b1d9b0763b06cd8e6b60d9a69cd6c0366c6cd873661acd8d9b0d996cc1acdb3839b60d9b1b36706b3673006ad4d8d6c6b4d680
  decide +kernel

theorem part_lrrrrlrrrlrlrrrrlrl : start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.r.r.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.r.r.l.r.l (by decide +kernel) part_lrrrrlrrrlrlrrrrlrll part_lrrrrlrrrlrlrrrrlrlr

theorem part_lrrrrlrrrlrlrrrrlrrl : start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1d9b0f0eb4d6878369b4761ad366c3c0eb471d66ce0e1d8e3b361c0db361da1b5a6b43b072d98d9b0db43666cc6cd86d81e66c3b0eccd8760dad8761b66c3b00e71cc6ce3661b36336686cd8d8d9b1cc366c66ce3606cd9399b2366c5ad90d9b1b31b363661b363399cc0399ce1cce706cd5ac3a674e80ecd8d9b071d9b1b360e1ad369b438da6b635a1c1d9b1b360e3b36366c1c3ad35a1c766c6cd8381b66c6cd83b0db3639b070d96cc6cd86d86cb6635a6d0dc0ecd8d9878766c6cc386d69ad0f0db36366c1c06d3a366369c68e672733435a6b47346b4d68d986cd8d8d69ad1b03669b346b535a1ad368d98d69b46b0d9c6cc6d38d9806b635b0d9b1ad80
  decide +kernel

theorem part_lrrrrlrrrlrlrrrrlrrr : start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1e3c3b361e1d99b0f03678ceb183c78763b43ac7606cf1e035a6b46cc6b4d68d986cd8d98d69b46cc1ad3636730d69b1b360d9b1cd86b4d68d9b01b363663671ac39c6cc74e3660d9b1b8d1b363661b3636635a6b46cc0366c6cd86cd8d9b039c7666c38eb361c1b3ac6758878e3ac71d8e0d9e3c06cd8b4d9968d69b46b1b38b43665b31b33346b4d68d9a366c5b03569aa74e34d9686b6635a35a6b46cc6cd8b406cd8d9b40
  decide +kernel

theorem part_lrrrrlrrrlrlrrrrlrr : start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.r.r.l.r.r (by decide +kernel) part_lrrrrlrrrlrlrrrrlrrl part_lrrrrlrrrlrlrrrrlrrr

theorem part_lrrrrlrrrlrlrrrrlr : start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.r.r.l.r (by decide +kernel) part_lrrrrlrrrlrlrrrrlrl part_lrrrrlrrrlrlrrrrlrr

theorem part_lrrrrlrrrlrlrrrrl : start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.r.r.l (by decide +kernel) part_lrrrrlrrrlrlrrrrll part_lrrrrlrrrlrlrrrrlr

theorem part_lrrrrlrrrlrlrrrrr : start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6cbb2d8765b04
  decide +kernel

theorem part_lrrrrlrrrlrlrrrr : start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.r.r (by decide +kernel) part_lrrrrlrrrlrlrrrrl part_lrrrrlrrrlrlrrrrr

theorem part_lrrrrlrrrlrlrrr : start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.r (by decide +kernel) part_lrrrrlrrrlrlrrrl part_lrrrrlrrrlrlrrrr

theorem part_lrrrrlrrrlrlrr : start.l.r.r.r.r.l.r.r.r.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.l.r.l.r.r (by decide +kernel) part_lrrrrlrrrlrlrrl part_lrrrrlrrrlrlrrr

theorem part_lrrrrlrrrlrlr : start.l.r.r.r.r.l.r.r.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.l.r.l.r (by decide +kernel) part_lrrrrlrrrlrlrl part_lrrrrlrrrlrlrr

theorem part_lrrrrlrrrlrl : start.l.r.r.r.r.l.r.r.r.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.l.r.l (by decide +kernel) part_lrrrrlrrrlrll part_lrrrrlrrrlrlr

theorem part_lrrrrlrrrlrrl : start.l.r.r.r.r.l.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6cebb36c383746c6ce1ce363b360da63669d9a1ad9c3a0d99d986c6b53a700d676cc746c3ad9c6c1db336681dac3d80359b3639e1b06dc71cc03fac334660
  decide +kernel

theorem part_lrrrrlrrrlrrrl : start.l.r.r.r.r.l.r.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1cebaecc37339c0dcd9b036cd366c1b6603676cd366c0dd6c0f66b0783b66c6cd81bacd607acd83700dd8d9b8c0d9db360f60f4639dc6c6d06ec86ecd35b037806e67300
  decide +kernel

theorem part_lrrrrlrrrlrrrrllll : start.l.r.r.r.r.l.r.r.r.l.r.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x76cce60f60f470e6cd8766c36cd81bb3475b01cecd1e70376603b38d8d730d99b361ad66c0d66d1b4db38079c7383d3b0ec7036719ad35a3983ad8799cc1b36335a6b46cd80f3361e71cc1ccce9c686cd8ecd8366c66b3636700359e33a61d9b31cd9b06ce6cd81b36cd8370366c71b363635a6b1b36076666b36366c06ae3666c6cd8d9b03b366c6cd800
  decide +kernel

theorem part_lrrrrlrrrlrrrrlllr : start.l.r.r.r.r.l.r.r.r.l.r.r.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x766c6cd8d9b03ad9b1b8dc03b366c6cd81db336680ec6d1b66c3b06bb361c1d68d9b0ecd86d9b036771b0ed00f668f83a70e9e846b4d6366c3b3616b4d68359b1b361d98cd726b40d9b1b3874b5a6d06cd8d9b0e96b4d68075a3ad83cce639c7380d9b19ad35a366c0e7686cd8cd726b91b3603cce6399ce079c738738e701b36335a6b46ce0768eb98366c66b4d68d9b003b669c1c7b0c6e63a37631c1d9b1b8d876398e5c9ad07336399cc3b361acd701b36366c39a6b4d60d9b31d98d66c0366cd8ce5a72d1b3606da5b36366c06b4cd9b19cb4d68d9b039b398b59ac6cd800
  decide +kernel

theorem part_lrrrrlrrrlrrrrlll : start.l.r.r.r.r.l.r.r.r.l.r.r.r.r.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.l.r.r.r.r.l.l.l (by decide +kernel) part_lrrrrlrrrlrrrrllll part_lrrrrlrrrlrrrrlllr

theorem part_lrrrrlrrrlrrrrllr : start.l.r.r.r.r.l.r.r.r.l.r.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrrlrrrlrrrrll : start.l.r.r.r.r.l.r.r.r.l.r.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.l.r.r.r.r.l.l (by decide +kernel) part_lrrrrlrrrlrrrrlll part_lrrrrlrrrlrrrrllr

theorem part_lrrrrlrrrlrrrrlr : start.l.r.r.r.r.l.r.r.r.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1ed8e8e61db1b1ae0ece398d7383671b361b66c0d66d1b4db3801d3ae38e63669b3636706cd9b1b3606e66c36cc01d3b36c3703e9c680
  decide +kernel

theorem part_lrrrrlrrrlrrrrl : start.l.r.r.r.r.l.r.r.r.l.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.l.r.r.r.r.l (by decide +kernel) part_lrrrrlrrrlrrrrll part_lrrrrlrrrlrrrrlr

theorem part_lrrrrlrrrlrrrrr : start.l.r.r.r.r.l.r.r.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1eb46730
  decide +kernel

theorem part_lrrrrlrrrlrrrr : start.l.r.r.r.r.l.r.r.r.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.l.r.r.r.r (by decide +kernel) part_lrrrrlrrrlrrrrl part_lrrrrlrrrlrrrrr

theorem part_lrrrrlrrrlrrr : start.l.r.r.r.r.l.r.r.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.l.r.r.r (by decide +kernel) part_lrrrrlrrrlrrrl part_lrrrrlrrrlrrrr

theorem part_lrrrrlrrrlrr : start.l.r.r.r.r.l.r.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.l.r.r (by decide +kernel) part_lrrrrlrrrlrrl part_lrrrrlrrrlrrr

theorem part_lrrrrlrrrlr : start.l.r.r.r.r.l.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.l.r (by decide +kernel) part_lrrrrlrrrlrl part_lrrrrlrrrlrr

theorem part_lrrrrlrrrl : start.l.r.r.r.r.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.l (by decide +kernel) part_lrrrrlrrrll part_lrrrrlrrrlr

theorem part_lrrrrlrrrrlllll : start.l.r.r.r.r.l.r.r.r.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x6d38d8da71b0e671cce0b5a6d1ad3686b4da35a6d06cda39c18d6a6ad46b4d5ac1b368d9b416b4d68da369ad1ad8369c6c6d38d830d9c6c6ce36c1cce399c19ad368da6c35a6d1b4d836c6d8738346b4d9ac369ad8369b46d360cda6d1b361b368d9b06ce363671b6060d99b31ab51733a70d9b0d9c26cd8d9b0d9b0b671cce1acd9846ccd9356a2e9c74e1b361b36139b1cd86cd85cce399c3666cc20d66b46b35a1acd68d9ad02
  decide +kernel

theorem part_lrrrrlrrrrllllr : start.l.r.r.r.r.l.r.r.r.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x6ce3670d99b30b671b1b38d86ccd984d69ad1ad35a1b36366b05b4da36369b1b43671b382366b43671b31acd616ce36399b0d9c6ce09ad35a366d0d9b1b360b66c6c738d86cd8d9b046cd9b035a6b45b2d935a26cdc39c2d99ac6cd846cd686b4d68b65b26b44dc6e1ce16b358d688d9ad02
  decide +kernel

theorem part_lrrrrlrrrrllll : start.l.r.r.r.r.l.r.r.r.r.l.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.l.l.l.l (by decide +kernel) part_lrrrrlrrrrlllll part_lrrrrlrrrrllllr

theorem part_lrrrrlrrrrlllr : start.l.r.r.r.r.l.r.r.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1b3364d5a8b69d1d386cd86cd84d9b1b3617333998d99b308d96c9ab45ce39c366c36689b363662e667331b2d910d69ad16cd8d8d89b362d5a9ad11ad35a2d9b1b1b1366c5ab535a20d9ad1b361b36366c0b5a9b46c6b64da8d86d38ce9c619ab4d68d96c9ab6435a6b46cb4d6a0d9b1b360d1b4e36369c70e667330cd69b46c6b64d68d86b4e38d69d1b061ad9368d8da9c63a719d38c336716c9b2e711acb5935ad886ad4d6c8d5a6b641b36366c1a369c71ce31ccce6619ad9368d8d6c9b46c35b2746c6d93a360d07333663666cc2d69d1ad3a1d38e9c1b3613666cc6b3585d333a663666cc23666cc6ccd985ad3a35a743a71ce0d9b0c6ccd98d66a2e999d331b3366106cd96a366b4366c6cd818
  decide +kernel

theorem part_lrrrrlrrrrlll : start.l.r.r.r.r.l.r.r.r.r.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.l.l.l (by decide +kernel) part_lrrrrlrrrrllll part_lrrrrlrrrrlllr

theorem part_lrrrrlrrrrllrl : start.l.r.r.r.r.l.r.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1b3366359b30b666ce386ccd984d9ac6cd61b8e6c16ce3a71c3666cc2366b43671b386ccd985b38e3671c3666cc26d35a35a6b4366c6cd82da71b1b4e8d86ccd9c11b35a0d69ad16b535a26cd8d8b66c6b446cd61ad35a2d66c9ad1366c6e16b358d6c2366b40b666cc6ccd985b36366c36709ad8d9b0d9b360b666cc6b36611b336369c6c36673382d66b4d86cd986d8dc13569ad1ab5356a1b36366c16ce366c6c3666cd821ab6635a2db1b46c4d9b1b616b58d688d99b31ab516cd8d9b0d989b39c366c2d99b31acd6106b35a359ad0d6b1b35a04
  decide +kernel

theorem part_lrrrrlrrrrllrr : start.l.r.r.r.r.l.r.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1b3366356a2d9b386cd86cd84dc6d86cd85b3399c3666cc23666cc6cb516d3a369d0d9b0d9b09b8d8d9b0b99c73386ccd98435a6b45b3636349b362d5a9ad11ad35a2d9b1b1b1366c5ab535a20d9ad1b35a1b6366c0b666cc6ccd985b3639b0e709b3366359b30b666cc6ad9846b4e335a6d1b0d999b4e30cd666b4d686b35a6d06cd86399c6d3361b3399866ccd69c70d99ccc306cb663b22f15359ac6b45ad98ea23666cc6cb6616cd69c3674c36709b336635a8b666cc6ccd9841ad68d9b2d0e6b604
  decide +kernel

theorem part_lrrrrlrrrrllr : start.l.r.r.r.r.l.r.r.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.l.l.r (by decide +kernel) part_lrrrrlrrrrllrl part_lrrrrlrrrrllrr

theorem part_lrrrrlrrrrll : start.l.r.r.r.r.l.r.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.l.l (by decide +kernel) part_lrrrrlrrrrlll part_lrrrrlrrrrllr

theorem part_lrrrrlrrrrlrllll : start.l.r.r.r.r.l.r.r.r.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x72
  decide +kernel

theorem part_lrrrrlrrrrlrlllrl : start.l.r.r.r.r.l.r.r.r.r.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1cd8e35a6b47360d9a6c6b4d68d9b035a6cb46cd8d69ac6cd80
  decide +kernel

theorem part_lrrrrlrrrrlrlllrrl : start.l.r.r.r.r.l.r.r.r.r.l.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6b4d6a366b0da6b51b360da6d1ad86cd8d9b034d69ad46b4d6a1ad368d69b41ad8d9b0da6b60730d66cb1acd61ab3658d66b06b358d66b0d66ac6b3581c9ab64d68d9ac365b326b51b35835b26b46b586b64d68d9ac0e60da6d46cd86d36a366c1b38d9b0d9c6cd81b31ad35a8d69ad4369b1b4d8366c6cd86cd6366c0d9c1ab3658d66cb0d5b2c6ad58359ab1acd61ad6356b0366365b3626b646cd61b2d9b135b2366b06ad4d68d9ad0d6a6b646cd81b380
  decide +kernel

theorem part_lrrrrlrrrrlrlllrrr : start.l.r.r.r.r.l.r.r.r.r.l.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1b2d9b135b2366c3665b3626ad991b360d96cc9ad91b361ab664d6c8d9b0366c366c5c9b2d9b11b362e4d96cd886ad365b388d5a6cb66c41b36366c366c6cd81b360d96732c6cb36586cb366c58d9b2c1ab3658d66ac3659b2c6acd9606d8d86cb66c4d6c8d9b0d9c5b3626ae646cd8365b389ad46cd61b2d9b135b2366b0366c0d9b16cd89cb66c46cd874b66c4dd2366c1ab664d6c8d9b0d5b326b6646cd81b363686cd8b936716cd88d9b1726b62d9b10d5a6cb66c46ad3996cd88359ad1acd686cd8d66b40d9b1b606cec58d9b0e5b1b90d966ccb1cb365872b5b1635ac0d9b1b60d9b16cd89b5b11b361d2d6c4da366c1ccb66c4d73236730d9c5b3626b6711b3606cd8db00
  decide +kernel

theorem part_lrrrrlrrrrlrlllrr : start.l.r.r.r.r.l.r.r.r.r.l.r.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.l.r.l.l.l.r.r (by decide +kernel) part_lrrrrlrrrrlrlllrrl part_lrrrrlrrrrlrlllrrr

theorem part_lrrrrlrrrrlrlllr : start.l.r.r.r.r.l.r.r.r.r.l.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.l.r.l.l.l.r (by decide +kernel) part_lrrrrlrrrrlrlllrl part_lrrrrlrrrrlrlllrr

theorem part_lrrrrlrrrrlrlll : start.l.r.r.r.r.l.r.r.r.r.l.r.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.l.r.l.l.l (by decide +kernel) part_lrrrrlrrrrlrllll part_lrrrrlrrrrlrlllr

theorem part_lrrrrlrrrrlrllrl : start.l.r.r.r.r.l.r.r.r.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1a
  decide +kernel

theorem part_lrrrrlrrrrlrllrrl : start.l.r.r.r.r.l.r.r.r.r.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b4da36c369b46c39b1b1ce360cd5b326b646b61ad535a8db06cda36c366c6d81a356a6b51ad4d6a1ad4d68d69ad069ab658d66ac356ca6ad58356a6ad61ab5356a0d0d99b36360d69ad46b4d686cd68d9b41a6d4da36c366d1b0e71b1ce360e46b5368da6c35a6b46b4da0e4d5aa6ad46b54d6a1ab535a8d6a6b50721b3366c6c0
  decide +kernel

theorem part_lrrrrlrrrrlrllrrr : start.l.r.r.r.r.l.r.r.r.r.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1aad94d6ca35ca6b4356a9ab51ab535a83670d96cd89ad91b361b2d9b136c8d9b06cb67135b2366c356cd89ad91b3606cd835a7346d34db41ad4e68d69b41b4d872cd963672c35cb1ad0d59b2c6b3561aad9635b2c0db1b035a6c6b8d68d9b035a6d1b3706b535a35a6d06d361cb5b1368d9b0d6a6b435b326d46d86d5368d835b1b0733369b61b38366c6c35a6d34736c3706b94d68d69b41b363606b3639c6b46cd80
  decide +kernel

theorem part_lrrrrlrrrrlrllrr : start.l.r.r.r.r.l.r.r.r.r.l.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.l.r.l.l.r.r (by decide +kernel) part_lrrrrlrrrrlrllrrl part_lrrrrlrrrrlrllrrr

theorem part_lrrrrlrrrrlrllr : start.l.r.r.r.r.l.r.r.r.r.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.l.r.l.l.r (by decide +kernel) part_lrrrrlrrrrlrllrl part_lrrrrlrrrrlrllrr

theorem part_lrrrrlrrrrlrll : start.l.r.r.r.r.l.r.r.r.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.l.r.l.l (by decide +kernel) part_lrrrrlrrrrlrlll part_lrrrrlrrrrlrllr

theorem part_lrrrrlrrrrlrlrll : start.l.r.r.r.r.l.r.r.r.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6cc
  decide +kernel

theorem part_lrrrrlrrrrlrlrlrl : start.l.r.r.r.r.l.r.r.r.r.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6cad4d95ca366c5b26b8d62d9b10d69b2d91ad3656ca0
  decide +kernel

theorem part_lrrrrlrrrrlrlrlrrl : start.l.r.r.r.r.l.r.r.r.r.l.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6cb64d7236396c9b46c365b26b51b1b2dc4db2360d98e65a9b2d91ad8b64e5ad886cb4d6c8e716c9b2e641b36366c1cc369b1b586d3636c1ad3636369b1b06cc6b64da368d6c9b46d835a9ad1b1cb64da360e60d6c9b46c6d36361ad9368d8dc9b1b06cc6cb664d6c8d9729ad90d6c5b26cb5b11b2d9935b20da6c6d360d9b06ce36c3671b60da71b1b38e0d98d6c9b46d86d3636c1ad9368da35b26d1b06cd80
  decide +kernel

theorem part_lrrrrlrrrrlrlrlrrr : start.l.r.r.r.r.l.r.r.r.r.l.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6b64da35b0d726d1ad8396c9b46d1ad9368db0366c365aa6b646cb94d6c86b62d4e5b88d96a9ad906d8d6c366d06cd8366c6cd986cd8d9b306d36366b43671b35a06d361ad9368d9ac369b1b366835b26d1ad61ad9368d9ad0366c0da6c6d86d3636c1ae4da36c369b1b06cd8d872d4d7235a9b4365ca6b6472d4dc836c6d86d36836c6d06cd8d9b30d9b1b360d9c6ce61b38db0366c6d0da6c6cd9a1b4da366ce06d36366b0da6c6ce606b63680
  decide +kernel

theorem part_lrrrrlrrrrlrlrlrr : start.l.r.r.r.r.l.r.r.r.r.l.r.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.l.r.l.r.l.r.r (by decide +kernel) part_lrrrrlrrrrlrlrlrrl part_lrrrrlrrrrlrlrlrrr

theorem part_lrrrrlrrrrlrlrlr : start.l.r.r.r.r.l.r.r.r.r.l.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.l.r.l.r.l.r (by decide +kernel) part_lrrrrlrrrrlrlrlrl part_lrrrrlrrrrlrlrlrr

theorem part_lrrrrlrrrrlrlrl : start.l.r.r.r.r.l.r.r.r.r.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.l.r.l.r.l (by decide +kernel) part_lrrrrlrrrrlrlrll part_lrrrrlrrrrlrlrlr

theorem part_lrrrrlrrrrlrlrr : start.l.r.r.r.r.l.r.r.r.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6ce366c3671b60d9c6d86ce360d98d69b1b4d86b4da369b06cd8d9b0db1b606ce0d6b1ab6586b4d6a86d8d6c369ad06ce1ad35a8d9b0da6b51b360d9b1b361b36366c0d9b0399b1cce1cce39986cc6cd8d9c366c6ce0db1b86ce0dc6c1ad35a366d0d9b46cd8366c369b51b361b3636c1b38d9b0e71b606b63603671c6ce38738ce71866b5368da6c35a6d1b4da0d9b1b0d1b4da369b0da6c74d83369c6cd86ce366c1b4e363671b0687333998e667323366c6ce1b36367073361a366c6cd86d8dc19b38db0e66c3671b1cce0d0366c6cd8d9b06cd8d9b1b341b35a366c6cb6034
  decide +kernel

theorem part_lrrrrlrrrrlrlr : start.l.r.r.r.r.l.r.r.r.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.l.r.l.r (by decide +kernel) part_lrrrrlrrrrlrlrl part_lrrrrlrrrrlrlrr

theorem part_lrrrrlrrrrlrl : start.l.r.r.r.r.l.r.r.r.r.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.l.r.l (by decide +kernel) part_lrrrrlrrrrlrll part_lrrrrlrrrrlrlr

theorem part_lrrrrlrrrrlrrlll : start.l.r.r.r.r.l.r.r.r.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6
  decide +kernel

theorem part_lrrrrlrrrrlrrllrl : start.l.r.r.r.r.l.r.r.r.r.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1b358d99b36360d66b46b35a0
  decide +kernel

theorem part_lrrrrlrrrrlrrllrrl : start.l.r.r.r.r.l.r.r.r.r.l.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6cce35a6b46c3666ccd83366cda1b361b8d84d5a9ab46ad4d5a86cd8d5a9ad066ce35a6d1b0d99b38235a9ad1b46b535a8d6c1ad3636369b46d066b4d6a35a6b50d69b1ad368366d1cd831acd4d66b0d66ac6b358356a6ad46ad4d66b0335a9ad1b46b64d68d6c1ad368d8d6a6b46d060
  decide +kernel

theorem part_lrrrrlrrrrlrrllrrr : start.l.r.r.r.r.l.r.r.r.r.l.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6cb9935a368d96cd89ad46b60d6a6b46c6cb9935a36833569ad46ce2d35b21ad35a3569ad41b368e6c18d66a6b3586b3658d66b06ad4d5a8d66a6b35819ad4d68da35b26b46b60d69b46c6b535a36830d96cd89ad91b361b2d9b135b2366c1b2d9b135a8d6c365b3626b646cd81cc6cd8b9365cc8d9b1726cb66c43665a6b646ccb4d97320d6c6b61b4d6c0e61b2cd96359ab0d966cb1ab3658359ab1acd61ab3658d66b0398d97326b46b61b2d9b135b2366c1ad935a35b0d97326b46cd81cc0
  decide +kernel

theorem part_lrrrrlrrrrlrrllrr : start.l.r.r.r.r.l.r.r.r.r.l.r.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.l.r.r.l.l.r.r (by decide +kernel) part_lrrrrlrrrrlrrllrrl part_lrrrrlrrrrlrrllrrr

theorem part_lrrrrlrrrrlrrllr : start.l.r.r.r.r.l.r.r.r.r.l.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.l.r.r.l.l.r (by decide +kernel) part_lrrrrlrrrrlrrllrl part_lrrrrlrrrrlrrllrr

theorem part_lrrrrlrrrrlrrll : start.l.r.r.r.r.l.r.r.r.r.l.r.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.l.r.r.l.l (by decide +kernel) part_lrrrrlrrrrlrrlll part_lrrrrlrrrrlrrllr

theorem part_lrrrrlrrrrlrrlrl : start.l.r.r.r.r.l.r.r.r.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6
  decide +kernel

theorem part_lrrrrlrrrrlrrlrrl : start.l.r.r.r.r.l.r.r.r.r.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6b535a368d6c9ad1b60da746c6d4da360b5a9ad1b1b2d935a8da1ad3a38d69ad1b04d5a9ab586b358d5ac1ad4d6a35a9ad416ad4d5a8d5aa6b358356a6ad46ad4d5a82366b435b26b46d86b64da36c1b5368d8d9b46c19b2d935b236c365b326b646b60d6a6b46c6d35a8d831ab58d6b0d5a9b2d60d6a6b51ad4d6a0cd66cb1acd61ab3658d66b06ad4d66a356a9acd6061b3366c6c0
  decide +kernel

theorem part_lrrrrlrrrrlrrlrrr : start.l.r.r.r.r.l.r.r.r.r.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1ab365359ac3659b2c6b3560d66ca6b3586b3658d66b034d96c9ad1ad86cb67135a8d6c1ab64d68da365b26b46b6068d66b1ad8cd61acd63666b06b358d5ac359ac6cd8cd606cc6b354d66b0d59b2c6b358359a9acd61acd6359ac0d0d9c6cd8e6c0d966cb1acd961b2b658d56cb06b3658d66b0d5b2c6ad581b31b2d9b135b2366c365b3626b646cd8365cc9ad1b361b2d9c4d6a366c0d986b358e66b0d5aa7360d66b1b4cd61ab5366a0d9c3659b2c6b3561b2cd963966cb06b356359ac3566cb1acd606ce06b4d8d69b46cd80
  decide +kernel

theorem part_lrrrrlrrrrlrrlrr : start.l.r.r.r.r.l.r.r.r.r.l.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.l.r.r.l.r.r (by decide +kernel) part_lrrrrlrrrrlrrlrrl part_lrrrrlrrrrlrrlrrr

theorem part_lrrrrlrrrrlrrlr : start.l.r.r.r.r.l.r.r.r.r.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.l.r.r.l.r (by decide +kernel) part_lrrrrlrrrrlrrlrl part_lrrrrlrrrrlrrlrr

theorem part_lrrrrlrrrrlrrl : start.l.r.r.r.r.l.r.r.r.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.l.r.r.l (by decide +kernel) part_lrrrrlrrrrlrrll part_lrrrrlrrrrlrrlr
