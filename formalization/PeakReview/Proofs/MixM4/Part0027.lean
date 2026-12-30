module

public import PeakReview.Proofs.MixM4.Part0026

/-! Mixed root 4, leaves 529226 through 548879 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrrlrlrlrrrll : start.l.l.r.l.r.r.l.r.l.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6ccbb8761cc4db46e1b72c8dc1b6361b31af0d96ce39360db91b1ad368e4d69ab47380e9d46ab668d56cd8e4e580d9b1b60d9836a72e4d36639c6d372a1b39d0726cc0
  decide +kernel

theorem part_llrlrrlrlrlrrrlr : start.l.l.r.l.r.r.l.r.l.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6e4d73960e6d0d936738761c8d9b1ac6cd8d9ac19b3636635b1b360d86ae5c8cd99c6ce359d061b9539c696b63939d1b039cb9c5b40db1c0db1ce686d8d6c741b36366e0736361ae35b38c399d6c1b34d9b1b36039d46f235ad036c6c1d2d9b136b6236cd89b5ac0d9b1b1ad8d9b06c6cd9b0e6b60d835b1b1cb9876c70d6b1b381cd8d66b1b38356cd86b63581cb358d6c66b4e8d83669ae2d87670d6b1b301b3698e6c0371c67629b2dc4d723751c61b36c39b0ce71b3686cdc1a3672d919acd9b360c6cb711ad95c39b46b62e5a0d9b560e40
  decide +kernel

theorem part_llrlrrlrlrlrrrl : start.l.l.r.l.r.r.l.r.l.r.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.l.r.l.r.l.r.r.r.l (by decide +kernel) part_llrlrrlrlrlrrrll part_llrlrrlrlrlrrrlr

theorem part_llrlrrlrlrlrrrr : start.l.l.r.l.r.r.l.r.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1cb934d98d9ce1d869b30e71b1ccd86cc738e70e706cda399b60d9c6b836636c6e1b68dc1b380d95d2b6472d2b66c6b46738e6340e71c6b935d9b0c8d7286cce9d1c0
  decide +kernel

theorem part_llrlrrlrlrlrrr : start.l.l.r.l.r.r.l.r.l.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.l.r.l.r.l.r.r.r (by decide +kernel) part_llrlrrlrlrlrrrl part_llrlrrlrlrlrrrr

theorem part_llrlrrlrlrlrr : start.l.l.r.l.r.r.l.r.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.l.r.l.r.l.r.r (by decide +kernel) part_llrlrrlrlrlrrl part_llrlrrlrlrlrrr

theorem part_llrlrrlrlrlr : start.l.l.r.l.r.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.l.r.l.r.l.r (by decide +kernel) part_llrlrrlrlrlrl part_llrlrrlrlrlrr

theorem part_llrlrrlrlrl : start.l.l.r.l.r.r.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.l.r.l.r.l (by decide +kernel) part_llrlrrlrlrll part_llrlrrlrlrlr

theorem part_llrlrrlrlrr : start.l.l.r.l.r.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1e8bd686366e3619ae9a730e70733687b0f835b1ec0dc73a0ece1b8e1e4e4736a6b9c1cd6b40f86e381b5ccc35a6b43666dc361e399b53700365e269b9935a6c798d9b83601de44ef48de821d7266b30e8dbc8e70f1b8e1dc83b3473476c7387360dcdb0e700dcb936c1e8b66cd86cdce00d66e38e46ce71ce1ce3701b6a6d0d738d8e7006e732f87387306f388735ce30dd00d96c9b5ce2371ad365b380e3ac75b341b5a36cd073606acd9ae61b359b41b98db07387c8e3a6371cc00
  decide +kernel

theorem part_llrlrrlrlr : start.l.l.r.l.r.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.l.r.l.r (by decide +kernel) part_llrlrrlrlrl part_llrlrrlrlrr

theorem part_llrlrrlrl : start.l.l.r.l.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.l.r.l (by decide +kernel) part_llrlrrlrll part_llrlrrlrlr

theorem part_llrlrrlrr : start.l.l.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x7598b935af26361f11d63e43c3635be478381b1ad4bb25b5a4c6b91b29e4bc50d6ca6b51b59ad0cdb31b5a618e5a39b1c4e5e9331ad1cd8dc20e6d503f24be5a72910
  decide +kernel

theorem part_llrlrrlr : start.l.l.r.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.l.r (by decide +kernel) part_llrlrrlrl part_llrlrrlrr

theorem part_llrlrrl : start.l.l.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.l (by decide +kernel) part_llrlrrll part_llrlrrlr

theorem part_llrlrrrllllllll : start.l.l.r.l.r.r.r.l.l.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1d63ad0d2e7454d669ccd3661a69b58ad0f8cbc46e71a5e328715d63e2d0ca6b568d398da71b0d6996ad568d1ad634e6d036c4e71359a6cd34d9865a0c
  decide +kernel

theorem part_llrlrrrlllllllrl : start.l.l.r.l.r.r.r.l.l.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1ad6355a9ab50
  decide +kernel

theorem part_llrlrrrlllllllrrll : start.l.l.r.l.r.r.r.l.l.l.l.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6b4d68d698d69ad1ad35a0cd69a6cc6cd8b59b04d9a6b4cd616b365a22d9a6b4cd856ccd9a29ab662b6b14365a74b474d386d365a367341ad362d69b0da56c86d334e969d1cc3599b1ad358d981b358cd9ac616cd8d8d9b46cc2d99b1b2d84d9a6b4cd85b3366888d9a6ccd86ad35686d4daa1ad4d6a361ad36366356cd83666cc68d9a6ccd86ad355a83666cd1b33586b4da06b3635a6c136b15b4a6d2d46b62d4d686cd35a66b0b59b2d136b1748b56cc56d4a6b62d41cccb59a36b1b49b1738c88
  decide +kernel

theorem part_llrlrrrlllllllrrlrl : start.l.l.r.l.r.r.r.l.l.l.l.l.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1acd3665b30b669acb6135ac5b52359acd16b5a272e43969b1ad31cb9398b696a6b41b34b664d995acd886b4d99b0d59acb606d8b91ad3358d6a6b46b4d0cd669ad34d661359acd16b5a20b6ad1b26c738c6b34d5b30b74535ab1b88d66cd1acd5a87381cd66b04
  decide +kernel

theorem part_llrlrrrlllllllrrlrrl : start.l.l.r.l.r.r.r.l.l.l.l.l.l.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6b362d69b0d9c71972b535a0d9b5193669ad33661ce235a66c6b4d8d986ab58d56cc86ad9a36cd039b61e1d1b36b60e1ad364d69b21ce1ab635a6b0e6d09ad362d69a39b1996ad4d68366d1c46ad4d68d69b0d6a5b4d6836666ce31b13666c6b4d8d986ab6355ac80d5a6ad46ab54d966b02
  decide +kernel

theorem part_llrlrrrlllllllrrlrrrl : start.l.l.r.l.r.r.r.l.l.l.l.l.l.l.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x72
  decide +kernel

theorem part_llrlrrrlllllllrrlrrrrl : start.l.l.r.l.r.r.r.l.l.l.l.l.l.l.r.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6d8b4d96366b6169b62c35b1ad169b4d68b46cda366c2e4d69acd685a0
  decide +kernel

theorem part_llrlrrrlllllllrrlrrrrrl : start.l.l.r.l.r.r.r.l.l.l.l.l.l.l.r.r.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1cccd9c70d8d99b1ad98635cc66b36688b5a65ab6629b4d8b6a50d99c9b346d8dc386d335b1c363666c6b66185b2d69936996ad98a0d99b31ad3586d35ac1b5a3c1b4cd8cd9b31ad35836b4da06b4d68d69b4c1cc369ac5b629b62da46b3568d6c4e721ad632d66cd14d9b616d28da6d85b529ab5a35b106d2da4d68b969b135ac6b35a1ce1b16d2da4d68835a5ca6ad68d9b11ad364db41ad35a5ca366c66d3641ad4ada5395ca35a9b2d0dad361a5ad35a81cda38d356ac6b626da1da30d69b1acc72b53968e5a6b00
  decide +kernel

theorem part_llrlrrrlllllllrrlrrrrrr : start.l.l.r.l.r.r.r.l.l.l.l.l.l.l.r.r.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6cd62d6b14db1728d59ad46a6ce435733196ccd9b0a6cd62dac51b6362da94d66ad1ad88369b46c65cae535a1b358d66b439b0d8b6c5b49cb4439a66c6d62d4e68e7261ad336635a6c5ad340e9b51c731aad968d9b139b436d1c1ad35a35a6395ca6b46b4d681ab963669accd80
  decide +kernel

theorem part_llrlrrrlllllllrrlrrrrr : start.l.l.r.l.r.r.r.l.l.l.l.l.l.l.r.r.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.l.l.r.r.l.r.r.r.r.r (by decide +kernel) part_llrlrrrlllllllrrlrrrrrl part_llrlrrrlllllllrrlrrrrrr

theorem part_llrlrrrlllllllrrlrrrr : start.l.l.r.l.r.r.r.l.l.l.l.l.l.l.r.r.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.l.l.r.r.l.r.r.r.r (by decide +kernel) part_llrlrrrlllllllrrlrrrrl part_llrlrrrlllllllrrlrrrrr

theorem part_llrlrrrlllllllrrlrrr : start.l.l.r.l.r.r.r.l.l.l.l.l.l.l.r.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.l.l.r.r.l.r.r.r (by decide +kernel) part_llrlrrrlllllllrrlrrrl part_llrlrrrlllllllrrlrrrr

theorem part_llrlrrrlllllllrrlrr : start.l.l.r.l.r.r.r.l.l.l.l.l.l.l.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.l.l.r.r.l.r.r (by decide +kernel) part_llrlrrrlllllllrrlrrl part_llrlrrrlllllllrrlrrr

theorem part_llrlrrrlllllllrrlr : start.l.l.r.l.r.r.r.l.l.l.l.l.l.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.l.l.r.r.l.r (by decide +kernel) part_llrlrrrlllllllrrlrl part_llrlrrrlllllllrrlrr

theorem part_llrlrrrlllllllrrl : start.l.l.r.l.r.r.r.l.l.l.l.l.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.l.l.r.r.l (by decide +kernel) part_llrlrrrlllllllrrll part_llrlrrrlllllllrrlr

theorem part_llrlrrrlllllllrrr : start.l.l.r.l.r.r.r.l.l.l.l.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6b34d69a6cc35a6ad60dac6d0d8d69acd85ad9a26d2e435a9ad1ad31d2b6535a8db16a6b41acad698e6656b4d886cd35a66c35a6b2d81cb46b4cd8d969ac6b4c3599b1acd8d660d6b46b5a0d682dac69b1ce346ab6355b3237136b46c8d69acd86b61ce06e84e5a6c5ab4d61ad68b6b13968b69726b11acb539a696cc88d6b15b529ab51cae539686cd35a66b0ad69b33614dac56d28d5b315b58a72b507332b5a6c4d5b346d87315b4da34a1ad336356a6b472d30d65a6cd2d640
  decide +kernel

theorem part_llrlrrrlllllllrr : start.l.l.r.l.r.r.r.l.l.l.l.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.l.l.r.r (by decide +kernel) part_llrlrrrlllllllrrl part_llrlrrrlllllllrrr

theorem part_llrlrrrlllllllr : start.l.l.r.l.r.r.r.l.l.l.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.l.l.r (by decide +kernel) part_llrlrrrlllllllrl part_llrlrrrlllllllrr

theorem part_llrlrrrlllllll : start.l.l.r.l.r.r.r.l.l.l.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.l.l (by decide +kernel) part_llrlrrrllllllll part_llrlrrrlllllllr

theorem part_llrlrrrllllllrl : start.l.l.r.l.r.r.r.l.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6d65ce32357590d2f2b46e71a5e2869396ca6cd8cd6c6872e4d6cd8c1c96d8d398e71a35996b68d1ad8d369c0e4e710e6656d65ce348dd690e29e4e63c9a364b6c5ad326cd8cd5ac6872d935b36306d890c
  decide +kernel

theorem part_llrlrrrllllllrrl : start.l.l.r.l.r.r.r.l.l.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1ad35a356a6b50
  decide +kernel

theorem part_llrlrrrllllllrrrll : start.l.l.r.l.r.r.r.l.l.l.l.l.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x794b3596d3689b45b3595a86b2cb0d76619e26b64cd4d5a2366c6d86cd8d86d8d9b0e6cd81ad34ec3c6366d346ce0d6a6b46cd86b4d68d9b01b358cd66b4616cd8d8db18ad9b1b1b36385366c6c6cd8d9856ccd8d9b1b0a1cb39b1b0d9b31c6cc6cda366c36cd80d66c69cb4d68d682d66cce4d666cc1acd9b0c46cd8da366c6c36cd83671b1b36361ab635b30366ccd86ad359b3039c69c6cd8da366c6c36cd81acd9a6ccd980d5a9ad1ab536610
  decide +kernel

theorem part_llrlrrrllllllrrrlrll : start.l.l.r.l.r.r.r.l.l.l.l.l.l.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6d695ac9aad4359a6d236d1c65cae5356a1b5a6c364bc691ab4d698dc4366c6cd875a366c1b66c1ad4e68d99b0da6b51b398365a6d33603e46ce46d5a8da70d669b34d621db1b0e366d1b361b66c1b640d59ab1b362cdb161ab95a359ab04
  decide +kernel

theorem part_llrlrrrllllllrrrlrlr : start.l.l.r.l.r.r.r.l.l.l.l.l.l.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1b35c8d9b63630d9b1b360d6b64d8b66ad0d65a83666c972d326b4e36696d0d6c6ac47334d9c730d69ac3726b365a06b64d99b25cb4c8db1b19b4cd6c70d69ad01b33662d69acc4d6c5b588b656b4a6cd62d9436ccd1b59b306cb9c45ad53656b4a0366d9b071b31b368d9b34c366c6d81cd66cd0f438db361b56cc1c365a9b5351b4d3706d365a8d699b4d00ec6c76387b381b35b2366e3630d9b1b360ecd1b26c6d926d3606aecd86c738366d9b071b31b368d9ad30d9b1b3600d5a9ad46ad6a16e26ad4d5a8d696b3582e711ad4d68d69b30b669356a6ad61acd58d5ab05b3621ad68d8b66c4d696b3561b32d45b36235a69b345ac9acd635ac366b1ad82d9b1036c6d0
  decide +kernel

theorem part_llrlrrrllllllrrrlrl : start.l.l.r.l.r.r.r.l.l.l.l.l.l.r.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.l.r.r.r.l.r.l (by decide +kernel) part_llrlrrrllllllrrrlrll part_llrlrrrllllllrrrlrlr

theorem part_llrlrrrllllllrrrlrr : start.l.l.r.l.r.r.r.l.l.l.l.l.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1bb343969e6c73603cb0decc18d9b16cd26b2cd8b66c46cd8d366c6d82d66b4d846b4d68db1a5ad21b383d1c78d61d9a3b36360eb369b01d2f91e43ad1c1ad4d4d6a6a1c8
  decide +kernel

theorem part_llrlrrrllllllrrrlr : start.l.l.r.l.r.r.r.l.l.l.l.l.l.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.l.r.r.r.l.r (by decide +kernel) part_llrlrrrllllllrrrlrl part_llrlrrrllllllrrrlrr

theorem part_llrlrrrllllllrrrl : start.l.l.r.l.r.r.r.l.l.l.l.l.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.l.r.r.r.l (by decide +kernel) part_llrlrrrllllllrrrll part_llrlrrrllllllrrrlr

theorem part_llrlrrrllllllrrrrll : start.l.l.r.l.r.r.r.l.l.l.l.l.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1ad35a35a635a6b46b4d682b5a6c6b4c6b535a35a6c14d9a6b4cd615b34d99b0a3669b4cd856cd359a29ab662b5ac50d69b4d1ccf06cd68d666c1ab4d68d9b0e66cda06e334da69e1e30d699b1ad35a36606cd8b6c45b3636366c6cc2b666c6cd8d853669b33615b33668a0d66c6cd361b4d5a1b58da86b58d6b0e706cd6366366b1b360d99cc70d669b3361b4d5a83666cc6ccda1ad635ac06ab5a35a5b20
  decide +kernel

theorem part_llrlrrrllllllrrrrlr : start.l.l.r.l.r.r.r.l.l.l.l.l.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1b366c63636c70db1b361d8d9b035b1a736876386cd8cd69a36b1e06d358d9cc366b46cd80d9b166cd8b4366c71b319b3636366c709b3636366c6cc2b666c6cd8d84395d8d8e61ad3638d98d9b1b361e36c06cd8cd69ad1b09acd99c9accd98356b4b0366c6d1cd86d86cd8d8d9b1cc35b1ac1ab666c365a6b36681b34ecd8366c6d1b36361b70359b34d99b301ad2d6935a5ad20
  decide +kernel

theorem part_llrlrrrllllllrrrrl : start.l.l.r.l.r.r.r.l.l.l.l.l.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.l.r.r.r.r.l (by decide +kernel) part_llrlrrrllllllrrrrll part_llrlrrrllllllrrrrlr

theorem part_llrlrrrllllllrrrrrll : start.l.l.r.l.r.r.r.l.l.l.l.l.l.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6cd3663665acd60d6d18d69acd8738359b1b363661ad35686d68dac0f196d98c6b56a35a5ab506ad35a6391ad358d69a36656ad4d6835b4706b4d6366c369ad1b3698356cc6e0d99b1ad3636986b6356cc035a6ad1ab5395a84
  decide +kernel

theorem part_llrlrrrllllllrrrrrlrl : start.l.l.r.l.r.r.r.l.l.l.l.l.l.r.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x738
  decide +kernel

theorem part_llrlrrrllllllrrrrrlrrl : start.l.l.r.l.r.r.r.l.l.l.l.l.l.r.r.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6e2ce58d9ad169b8b0dc6b169b35a2d1ce39c2d369b3585a0
  decide +kernel

theorem part_llrlrrrllllllrrrrrlrrrl : start.l.l.r.l.r.r.r.l.l.l.l.l.l.r.r.r.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x73336c632d99b1b3636864d74c65b34d66c28e65b2e629b4d8b5a943565b339326d336c638b666c6cd8da191ad4e65ab98a0d66c6cdb06d3686d8f06b3366c6b4db036cd81ad2d56ac35a5ab520db1ac5b58a6b5a36c46b365a366c4e6c1ab998cb666cd14d9ac5ad628db1b616d4a6cd635b106d2e4d68b95a9ab4366cd1ad687386c5ad62b6c5395ca035b1ac6a6b66366c46b5366c36d06d35c6b1a8e5a66d366c06b2b69395ca35a6cb50d6c9b2b5a946d35a81cda8e34d5b31ad35a1b68768c35a9b46d31cae5365a365a6d00
  decide +kernel

theorem part_llrlrrrllllllrrrrrlrrrr : start.l.l.r.l.r.r.r.l.l.l.l.l.l.r.r.r.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6cd62da535ad1a8d5a6b61ca6d360d5ccc65acd66c29b358b6b146d8d8b5a94d66ac6cd8839996ad35a1b58da398d8db15b272b5039a69cc6cd6a394e68da6d1c1accd63569ad1ab4d0369b587878c6ad68d9b13a6d60dad8706b358e668e5726b51b4b4e681ab998d9a6b4cd80
  decide +kernel

theorem part_llrlrrrllllllrrrrrlrrr : start.l.l.r.l.r.r.r.l.l.l.l.l.l.r.r.r.r.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.l.r.r.r.r.r.l.r.r.r (by decide +kernel) part_llrlrrrllllllrrrrrlrrrl part_llrlrrrllllllrrrrrlrrrr

theorem part_llrlrrrllllllrrrrrlrr : start.l.l.r.l.r.r.r.l.l.l.l.l.l.r.r.r.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.l.r.r.r.r.r.l.r.r (by decide +kernel) part_llrlrrrllllllrrrrrlrrl part_llrlrrrllllllrrrrrlrrr

theorem part_llrlrrrllllllrrrrrlr : start.l.l.r.l.r.r.r.l.l.l.l.l.l.r.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.l.r.r.r.r.r.l.r (by decide +kernel) part_llrlrrrllllllrrrrrlrl part_llrlrrrllllllrrrrrlrr

theorem part_llrlrrrllllllrrrrrl : start.l.l.r.l.r.r.r.l.l.l.l.l.l.r.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.l.r.r.r.r.r.l (by decide +kernel) part_llrlrrrllllllrrrrrll part_llrlrrrllllllrrrrrlr

theorem part_llrlrrrllllllrrrrrrl : start.l.l.r.l.r.r.r.l.l.l.l.l.l.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b56b51ab0d669a3a5c9b35a35ad41acd98d0e6cd8768d9b06d9b06cd8e668d9b1b3983569b80f1b46d5aa6ad4359a6c875a6c6c38eb46cd875a366c1b66c0356a6ae51ab5355b284
  decide +kernel

theorem part_llrlrrrllllllrrrrrrr : start.l.l.r.l.r.r.r.l.l.l.l.l.l.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1ce374359c6d8e363c0e71b8758e7036cd58d9b0d56cd80d6cd86b1b29ad3635a6b1ad0d69aad06ccd366c70d6b1b0d731acd6c06d35b361ac6cc8d9b1c6c66d335b1c35b31ac06d2da4d95c8d6c9cad0db361ab51cd356c80db3619d27336366b4c36731b06d99b330ed438db3361b666cc1c366c69b6346b536c39c1b359b1a35a66b4d6c00ecd86e1d8f0766c1b3723599b638d8c366c6cd660e6cd961b66b06d6993b3601bb1c7630db33619d27336366b4c366c6c035a5b29b2b516c9ad2d6935a5ad22e45aad6b0d5ad0b66c4d696acd586b52d66ac1737089acd8b64d696cc9b32d45ce22dad1b16cc9b32d6b0d5a8b71b110
  decide +kernel

theorem part_llrlrrrllllllrrrrrr : start.l.l.r.l.r.r.r.l.l.l.l.l.l.r.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.l.r.r.r.r.r.r (by decide +kernel) part_llrlrrrllllllrrrrrrl part_llrlrrrllllllrrrrrrr

theorem part_llrlrrrllllllrrrrr : start.l.l.r.l.r.r.r.l.l.l.l.l.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.l.r.r.r.r.r (by decide +kernel) part_llrlrrrllllllrrrrrl part_llrlrrrllllllrrrrrr

theorem part_llrlrrrllllllrrrr : start.l.l.r.l.r.r.r.l.l.l.l.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.l.r.r.r.r (by decide +kernel) part_llrlrrrllllllrrrrl part_llrlrrrllllllrrrrr

theorem part_llrlrrrllllllrrr : start.l.l.r.l.r.r.r.l.l.l.l.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.l.r.r.r (by decide +kernel) part_llrlrrrllllllrrrl part_llrlrrrllllllrrrr

theorem part_llrlrrrllllllrr : start.l.l.r.l.r.r.r.l.l.l.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.l.r.r (by decide +kernel) part_llrlrrrllllllrrl part_llrlrrrllllllrrr

theorem part_llrlrrrllllllr : start.l.l.r.l.r.r.r.l.l.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.l.r (by decide +kernel) part_llrlrrrllllllrl part_llrlrrrllllllrr

theorem part_llrlrrrllllll : start.l.l.r.l.r.r.r.l.l.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.l (by decide +kernel) part_llrlrrrlllllll part_llrlrrrllllllr

theorem part_llrlrrrlllllrll : start.l.l.r.l.r.r.r.l.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1d3b2d922
  decide +kernel

theorem part_llrlrrrlllllrlrl : start.l.l.r.l.r.r.r.l.l.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1cda5ab50
  decide +kernel

theorem part_llrlrrrlllllrlrrlll : start.l.l.r.l.r.r.r.l.l.l.l.l.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1cb4d3698e56a72d1b4b53683596b26aad6690d5acd1b35683669cd33586b34d699ac1d36b0365b626ce472e4e686ada6c4db2365acd689b39074e86cb2e664d66cb51726c6d6370d8d831ad336636a746b938359ac6ad366846d62d4da39c9a35a6b45b58a6e2da46b5a2d6c4e720d69b16b4d1b4b6935a2e5a6c4359b4cd1b34d699ac03966a72cd61b62cd9639b45a6d8b034d5a6b668b4732d4d65ac6ad2d69a1c9ad9a341ad35a35a6ad04
  decide +kernel

theorem part_llrlrrrlllllrlrrllrl : start.l.l.r.l.r.r.r.l.l.l.l.l.r.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x732e535678ad91cdad06746b2d635696b4d0e0d997326cae4d726d835a6ad46ad4d69839c368d572d361e2b5a3a671b06720d69ab46ad5355aa0c
  decide +kernel

theorem part_llrlrrrlllllrlrrllrrl : start.l.l.r.l.r.r.r.l.l.l.l.l.r.l.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1d368
  decide +kernel

theorem part_llrlrrrlllllrlrrllrrrl : start.l.l.r.l.r.r.r.l.l.l.l.l.r.l.r.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1acb56a35a5ab50b4d5ab46b4b56a168d5a9ab46ad4d66b05b26ad4d68d5a9ab50b90d69ad1b35a15b29ad35a366b42b946b358d59ab4356b16ad35682d9ac4d66a6acd61acd62d5a6ad05b620
  decide +kernel

theorem part_llrlrrrlllllrlrrllrrrrll : start.l.l.r.l.r.r.r.l.l.l.l.l.r.l.r.r.l.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6cf0e366c70d9a6cd0b66c6cc6cd8d9b073613696cd86d6336985acd369a6b0d88da6c72d85b3336718d89acd6368d9b16ad60d5ac6cb510d9b4d86d8e366359b074ce6369b0d9b1b31b36366c1b3606c74b5b13669b1b4d85cccd9c63620d99c6cd8e1b58db341ad98d69acd81b363366c61b336633666cc4d9b316cd98872cce5c9b33636cc0d9b1c6d368e0e6ccd9366cc1ad366c3606d8da0d996b1b38b6646ad365a89b36359ab506b359a3569b2d436d0738d9c365ce0b59a6d33586c4e71ae1ab6365a88d69a6c6ce2d6986ad8d96a26b98d5a6cb501b3662dab139722da56d29b2d43669b33619b2d359689ad8b5ac45acd9a3366cc4e96d220
  decide +kernel

theorem part_llrlrrrlllllrlrrllrrrrlr : start.l.l.r.l.r.r.r.l.l.l.l.l.r.l.r.r.l.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1cce63670da6b46cd686d8d9b0369b4e8dc9c3a71b4e80d6c9b46cd86b4da366d036c71d8e1b361b636363666c35a1b4e8e74366c399b1b31b4d8d99b06c0d9b1b66c361ad399cc6b981b38da70da71b4e06b671b31b63cc369d80da6c6b4da1b3635a6d00d99ad936a36713671ca1b3a5ca6c0dad1b5a16b35a26b4eb1d6839ce81d9b0b5a6d13671ad3b1d601ce2b9b4536c6cd85a6b4d722d0d5734a9b34da2d35b26b645a06d8db035a6b469733636730e26cd8b59b34646cb66365b22d9a6d33619359ad1acd5a21b363366c6cb61c8e5ad35b0c34d69ad1c974ce63674c3709b362d9a6cd8641b39a2ba6e136b1ad85ad89acd99a3b1d60db80d5a9cb3961cae53659b2c0e9c0
  decide +kernel

theorem part_llrlrrrlllllrlrrllrrrrl : start.l.l.r.l.r.r.r.l.l.l.l.l.r.l.r.r.l.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.r.l.r.r.l.l.r.r.r.r.l (by decide +kernel) part_llrlrrrlllllrlrrllrrrrll part_llrlrrrlllllrlrrllrrrrlr

theorem part_llrlrrrlllllrlrrllrrrrrl : start.l.l.r.l.r.r.r.l.l.l.l.l.r.l.r.r.l.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6ccb66366c5b348d66cd19366cc6b35a23669b3361b2d4d56c86d36b03665b361cd38ce645b334da6c6cc389ad2da366c5ad23569b2d446b4d8d98d9b16b4d8365a6cb51366b4e1ab4d65b2035ad15b629cad46d8ad94da5a86cd3666c35a6b60e9b60d96c8b59b3456cd9a29b62b6940d9c6726b3668d66ad439c39b47072d34da6395ca72d1b4b53680
  decide +kernel

theorem part_llrlrrrlllllrlrrllrrrrrr : start.l.l.r.l.r.r.r.l.l.l.l.l.r.l.r.r.l.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1cd34d98d5a9b46ce4d8370b59b1ad34d66864d69b2d916b668a3665b26ce4d8b6645b34d666b0c9acd69ac2dad1435a746d93c1b4e8da741b36366c1ad35a3969b0d726d16b53968370753a39b50e70d666b1ad3635a6861a6cda4d8dc635a9b646cd370371b60b969b1b4c6b53968d69b41b135a5b361b58b6916b34d699ac320d6d169cdc26d6356b42d6b44d66ccd1d3b06dc06b4d5a8d5a9cb3960738366cd85ca6ce46d636c4e61ab98d96a2d66cd864d9b16cd88d9a733585b356a26d8db106ad2d5a9ac36c59b16d8b935a20
  decide +kernel

theorem part_llrlrrrlllllrlrrllrrrrr : start.l.l.r.l.r.r.r.l.l.l.l.l.r.l.r.r.l.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.r.l.r.r.l.l.r.r.r.r.r (by decide +kernel) part_llrlrrrlllllrlrrllrrrrrl part_llrlrrrlllllrlrrllrrrrrr

theorem part_llrlrrrlllllrlrrllrrrr : start.l.l.r.l.r.r.r.l.l.l.l.l.r.l.r.r.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.r.l.r.r.l.l.r.r.r.r (by decide +kernel) part_llrlrrrlllllrlrrllrrrrl part_llrlrrrlllllrlrrllrrrrr

theorem part_llrlrrrlllllrlrrllrrr : start.l.l.r.l.r.r.r.l.l.l.l.l.r.l.r.r.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.r.l.r.r.l.l.r.r.r (by decide +kernel) part_llrlrrrlllllrlrrllrrrl part_llrlrrrlllllrlrrllrrrr

theorem part_llrlrrrlllllrlrrllrr : start.l.l.r.l.r.r.r.l.l.l.l.l.r.l.r.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.r.l.r.r.l.l.r.r (by decide +kernel) part_llrlrrrlllllrlrrllrrl part_llrlrrrlllllrlrrllrrr

theorem part_llrlrrrlllllrlrrllr : start.l.l.r.l.r.r.r.l.l.l.l.l.r.l.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.r.l.r.r.l.l.r (by decide +kernel) part_llrlrrrlllllrlrrllrl part_llrlrrrlllllrlrrllrr

theorem part_llrlrrrlllllrlrrll : start.l.l.r.l.r.r.r.l.l.l.l.l.r.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.r.l.r.r.l.l (by decide +kernel) part_llrlrrrlllllrlrrlll part_llrlrrrlllllrlrrllr

theorem part_llrlrrrlllllrlrrlrl : start.l.l.r.l.r.r.r.l.l.l.l.l.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1ac
  decide +kernel

theorem part_llrlrrrlllllrlrrlrrl : start.l.l.r.l.r.r.r.l.l.l.l.l.r.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6b3635a6b43a743935a6cd868d69a6d31ad4da366c9b07593ad21d4e740ec6b47635b06d8e1cc6cd366c3a4d86b54da35729b64369b16b653683c7ad063672733987563ad203959cac6d35b22d39ad45a1b2b53656a366c6d856a6cd8db0ad40d8
  decide +kernel

theorem part_llrlrrrlllllrlrrlrrrl : start.l.l.r.l.r.r.r.l.l.l.l.l.r.l.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6c
  decide +kernel

theorem part_llrlrrrlllllrlrrlrrrrl : start.l.l.r.l.r.r.r.l.l.l.l.l.r.l.r.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x736c2adb6153596b49b2d69169b2d69365ad22d0db1c55d8e2a6cd8d9b0cb65366c6cd865ca0
  decide +kernel

theorem part_llrlrrrlllllrlrrlrrrrr : start.l.l.r.l.r.r.r.l.l.l.l.l.r.l.r.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1da8dccae651b55aa0dab1b60b5a6ad1d8e5686b635b04d9b1b361b86c6b63347334e66ce0dc359b1ad36618ec66d9a21b34d9b0cd8da719b38c399cc6cd86d8f06b4d99b0d69b360dc1b36398d9ac6cd98701acea751a6c3674b4d81bab51d5a839c1b4d8bc5365a366cd85ca6ce4399ce31b3c466b635a8b56cd19366d1b3620ead1eb4183b51b55cca36ad505ba6ad474d6826d8e2e51ab5338ece361ea0d66c71cc6d9b0ead980d5a6ad1b3336718d9c66cd8db0c1b358d5a9ab940d9cae54dca1b3983e51d5a8ead41d8ec0d96c6d91cb66c6cd86366b8c1ccf0d8d96cd8d68c6e7106cdca70d9b06ead4756a0e9d00
  decide +kernel

theorem part_llrlrrrlllllrlrrlrrrr : start.l.l.r.l.r.r.r.l.l.l.l.l.r.l.r.r.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.r.l.r.r.l.r.r.r.r (by decide +kernel) part_llrlrrrlllllrlrrlrrrrl part_llrlrrrlllllrlrrlrrrrr

theorem part_llrlrrrlllllrlrrlrrr : start.l.l.r.l.r.r.r.l.l.l.l.l.r.l.r.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.r.l.r.r.l.r.r.r (by decide +kernel) part_llrlrrrlllllrlrrlrrrl part_llrlrrrlllllrlrrlrrrr

theorem part_llrlrrrlllllrlrrlrr : start.l.l.r.l.r.r.r.l.l.l.l.l.r.l.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.r.l.r.r.l.r.r (by decide +kernel) part_llrlrrrlllllrlrrlrrl part_llrlrrrlllllrlrrlrrr

theorem part_llrlrrrlllllrlrrlr : start.l.l.r.l.r.r.r.l.l.l.l.l.r.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.r.l.r.r.l.r (by decide +kernel) part_llrlrrrlllllrlrrlrl part_llrlrrrlllllrlrrlrr

theorem part_llrlrrrlllllrlrrl : start.l.l.r.l.r.r.r.l.l.l.l.l.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.l.r.l.r.r.l (by decide +kernel) part_llrlrrrlllllrlrrll part_llrlrrrlllllrlrrlr
