module

public import PeakReview.Proofs.MixM4.Part0104

/-! Mixed root 4, leaves 2062477 through 2081974 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrllrlrrrrrrrr : start.l.r.r.r.l.l.r.l.r.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6ad4d5a8d5a9ab50d6c9ae45ae4d688e5b49ae45ae4d689b4b5b1365b622e5b49ad910d5a9b46cd872b94d5ca356a6b506ae535a8d6a6c3656d8a72ba51cae5356a035a9b1b361ab5356a35a9b06ad4d68da6c35b26b45ad3621b363635a6c6cd8366c6cc6ad4d8d9b00
  decide +kernel

theorem part_lrrrllrlrrrrrrr : start.l.r.r.r.l.l.r.l.r.r.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.l.r.r.r.r.r.r.r (by decide +kernel) part_lrrrllrlrrrrrrrl part_lrrrllrlrrrrrrrr

theorem part_lrrrllrlrrrrrr : start.l.r.r.r.l.l.r.l.r.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.l.r.r.r.r.r.r (by decide +kernel) part_lrrrllrlrrrrrrl part_lrrrllrlrrrrrrr

theorem part_lrrrllrlrrrrr : start.l.r.r.r.l.l.r.l.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.l.r.r.r.r.r (by decide +kernel) part_lrrrllrlrrrrrl part_lrrrllrlrrrrrr

theorem part_lrrrllrlrrrr : start.l.r.r.r.l.l.r.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.l.r.r.r.r (by decide +kernel) part_lrrrllrlrrrrl part_lrrrllrlrrrrr

theorem part_lrrrllrlrrr : start.l.r.r.r.l.l.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.l.r.r.r (by decide +kernel) part_lrrrllrlrrrl part_lrrrllrlrrrr

theorem part_lrrrllrlrr : start.l.r.r.r.l.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.l.r.r (by decide +kernel) part_lrrrllrlrrl part_lrrrllrlrrr

theorem part_lrrrllrlr : start.l.r.r.r.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.l.r (by decide +kernel) part_lrrrllrlrl part_lrrrllrlrr

theorem part_lrrrllrl : start.l.r.r.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.l (by decide +kernel) part_lrrrllrll part_lrrrllrlr

theorem part_lrrrllrrllllll : start.l.r.r.r.l.l.r.r.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1b36366c39c65ad360d9b1b361b32d990d99ac6ccd986b358d99b30366c6cd1acd8d9b06cd366366c6cd81acd99ac359b33580d99b31ce3371b8686cc6ccd98d9a6d8db0d0c6cd3668d5a8d6cd1ad0763b0d2e5a6c35a6c6d361b16cdac366c3623a7465b326cd8d9b0d8b5b1ad86c43669b346cd8d9b06cd3668d6cd802
  decide +kernel

theorem part_lrrrllrrlllllr : start.l.r.r.r.l.l.r.r.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1ad36366c3716e26c762ec4d835a6c6cd872e4d8e9749b03666cc6cd36686ccd98d99b30366c6cd86b4d8d5a9b06cd8d9a35a6c6cd81b334d9a6cd0d669b3366039b173626b46cd9ac2d9b3584e5a1b36c366c362d9b1acd986cd8d878f046e370d2d9b46cda1b139b1cd86c5b4d8da6c39c21b36366c359b1ad360d9b1b361b36366c06cd99ac2d6ccd84e5a3b31766272d0d99b31b36366c1b336636cd81d8ec16ccd8d9b1b360b666c6cd8d9b04dad16d620d6b45b589ad1d2e935a1acd636cc359ac6c39c2d99b33661b336cc1ce10d9b1b361ad3635a6c1b36366c366c6cd802
  decide +kernel

theorem part_lrrrllrrlllll : start.l.r.r.r.l.l.r.r.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.l.l.l.l (by decide +kernel) part_lrrrllrrllllll part_lrrrllrrlllllr

theorem part_lrrrllrrllllrll : start.l.r.r.r.l.l.r.r.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6
  decide +kernel

theorem part_lrrrllrrllllrlrl : start.l.r.r.r.l.l.r.r.l.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1b36366c366e0d6c7361ce839b1b370d9b0738d8dc6c366cd86ce700e5b26b90d9b361b636c3670734d8e69cc1ad3683719ce31b6366c3639b1b3686c1b36366c35a6cd81b38d366e1a366c6cdc366c370369ad86d0367386ce707636c1b636730e706cd8d68db1ad0e66b361ce366c0d9b1b34d686cd8d6b41b366c366cd8072d935c86cd8d9b0db1b60d9b1b361d8ec0e67273473398e66cd86cdc035a6b41d8ec38d939c6b358738d66b06cdc1b366c366cd839d0366c6cd86b6366c0db1b61b1ce31b38dac371b0db1b60e66b361ccdb074ec06d368d9b00
  decide +kernel

theorem part_lrrrllrrllllrlrr : start.l.r.r.r.l.l.r.r.l.l.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1ce36366366c6cd86d8db06d8d9b0e7035b1b361b4d6c0e66c73361b36c6c39b1b61b63607368d835c9b1ad361b62db135a36c5b626b41ad3635a6c36c6d86c6763b0d8c0db16d8a6b51d2ba5356a1b366c366d836c6d838d9b3616cd9b09d2e911b63b0d8ae5c9b1366e1b361b636c19b39c366c39d0a1b36366c3a5d26b1ad4d8366c6cd872e93635a9b00
  decide +kernel

theorem part_lrrrllrrllllrlr : start.l.r.r.r.l.l.r.r.l.l.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.l.l.l.r.l.r (by decide +kernel) part_lrrrllrrllllrlrl part_lrrrllrrllllrlrr

theorem part_lrrrllrrllllrl : start.l.r.r.r.l.l.r.r.l.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.l.l.l.r.l (by decide +kernel) part_lrrrllrrllllrll part_lrrrllrrllllrlr

theorem part_lrrrllrrllllrrl : start.l.r.r.r.l.l.r.r.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6
  decide +kernel

theorem part_lrrrllrrllllrrrlll : start.l.r.r.r.l.l.r.r.l.l.l.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1b33669ad0b666cd35a135acd85ad66c235acd85ad99b09d2e90d9b1b346cd8d9b05b363668d9b1b3609b358d99b343366b1b3366846cd8d98d9b1b360b66c6cc6cd8d9b04d99b3636685b3366c6cd08399acd85ccd66c27662db311ad668b5acd84e97486b358d9b1b360d9a6b1b66c0d9b361b366c0da359ac6cd8d9b05b34d6366c6cd826ccd9a6b0b666cd35840
  decide +kernel

theorem part_lrrrllrrllllrrrllr : start.l.r.r.r.l.l.r.r.l.l.l.l.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1b36366c6cd82d66c6cd8d9b04d9c6cd35a16cd8d9b1b342366c6cd8d9a16cd8d9b1b3609b33669ac2d9a6cd35a10d9b1b361cb66c1b36366c39686b36366c6cd83669ac6cd8d9b01b46cd8d9a366c6cd8366c6cd872d9b0366c6cd8d9b06b36366c6cd80db0366c6cd8d9a1acd8d686cd9b0e66b3606c6cd8d9a6cc366c6cd8d9a0d9b361b366c0da1b36366c3968d69cb4359b1b36366c1acd635b360368d9b1b346b66c1b36366c39686cd8d9b1b360d66c6cd8d9b01b40
  decide +kernel

theorem part_lrrrllrrllllrrrll : start.l.r.r.r.l.l.r.r.l.l.l.l.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.l.l.l.r.r.r.l.l (by decide +kernel) part_lrrrllrrllllrrrlll part_lrrrllrrllllrrrllr

theorem part_lrrrllrrllllrrrlr : start.l.r.r.r.l.l.r.r.l.l.l.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1b366c399acd8371b60d9cc6cd9c1d3b0366c6cd86b46cd8d9b0d686b4d66cc366c6ccd981b336366c6cd83669b31ad9b039c6ccd61b38d99b300d9b1b3561ad8d9b03671acd61ce36c1b36366ce06cd9b0e66cd836c6b60763670db1a359ac6d9a1acd6360d9b1b346b46b4d686cd8d9a6cd0d9b1b36366c01ad8d9b0d68366cd616d8d66b09b8b711b38d99ac2d9c6ccd684e6d85cdb086cd8d99b30d9b1b660d9b8363666cc6cd366c16ccd98d9b1b3609b366c2d9b36106cd9b0b66cd84e5b239c6b361738d66b09b62e6c435b1b661b36361ce19acd63666cd0d66b1b0db1b60d80
  decide +kernel

theorem part_lrrrllrrllllrrrl : start.l.r.r.r.l.l.r.r.l.l.l.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.l.l.l.r.r.r.l (by decide +kernel) part_lrrrllrrllllrrrll part_lrrrllrrllllrrrlr

theorem part_lrrrllrrllllrrrr : start.l.r.r.r.l.l.r.r.l.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6b62d9cc4db16d88db16b6274bb10e66b361738d66c26cd9c2d9b3611b366c2e66b361366ce16cd9b0836c5b3626d8b6c46d8b5b13a5d886cd9b0e66c35b1b39838d9b361b366c1b635b0703a5d26b46b4d6c6b606cdc2d9ce1397235ce16b9c274ba41cb935a35a6c36c5b3626b91b62d6c4e5c80ec5b629ad472ba535a1b366c2e66cd84d7385ad9c2366cd856cd9b0a762ecc506d8b6c535a8e95d29ab50d9b3616cd9b09ae70b5ce11b366c2b66cd853a5d8a06cd8d9b0ec760db1b61b0e97626b46ad4d9b1b36036763a1b361d2e935a35a9b00
  decide +kernel

theorem part_lrrrllrrllllrrr : start.l.r.r.r.l.l.r.r.l.l.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.l.l.l.r.r.r (by decide +kernel) part_lrrrllrrllllrrrl part_lrrrllrrllllrrrr

theorem part_lrrrllrrllllrr : start.l.r.r.r.l.l.r.r.l.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.l.l.l.r.r (by decide +kernel) part_lrrrllrrllllrrl part_lrrrllrrllllrrr

theorem part_lrrrllrrllllr : start.l.r.r.r.l.l.r.r.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.l.l.l.r (by decide +kernel) part_lrrrllrrllllrl part_lrrrllrrllllrr

theorem part_lrrrllrrllll : start.l.r.r.r.l.l.r.r.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.l.l.l (by decide +kernel) part_lrrrllrrlllll part_lrrrllrrllllr

theorem part_lrrrllrrlllrl : start.l.r.r.r.l.l.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1b36366c366c6cd8366c6cd86cd8d9b035a9acd986b4d66cc0d9b1b361b3635a6c1b36366c366c6cd81ab53666cc35a6ccd980d5b361b2d646b64d96c86ccd9a3669b360d99b31b34d9a06cd8d69b0d996cc8d65ad361acb6643669b346cd8d9b06cd366366c6cd802d9b1b361ad1ad9b0d686b4d66b0da6cd606cd8d9b0d9b1b360d9b1b361ab6435a6ccd986b4d99b301cda2d9ad1359b31b1b66360d9b358726b4d66b09b3366366c6cd83666cc6c04
  decide +kernel

theorem part_lrrrllrrlllrrl : start.l.r.r.r.l.l.r.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6b4d9a6cc35b1b361b4d6c0d66b1b34d9a1ce8dc0d9b1b361b36366c1b36366c365b20d99a6ce3639c6c1ad8d9b0db1ad81acd6366c73360e9b473a06cd8d69b635b035a6c6b4d8366c6d361acd8d69b00d66a6cd366c1cb66c35c86ccd98d9b1b360d69b41b668d69b361cd68366cd86da381b33998d9b1b636c360d9ac6cd5686b90d9a73361b36366c1ad36835b33661b36366c369b3606cd4d99b30da6b61b600d98
  decide +kernel

theorem part_lrrrllrrlllrrrl : start.l.r.r.r.l.l.r.r.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b8d8
  decide +kernel

theorem part_lrrrllrrlllrrrrl : start.l.r.r.r.l.l.r.r.l.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1cccdc639b1cd86c736366c360d9b1acda1ad8d9ac0e71b1b38d86cd8d9ce06b6366c39b40db361ad366c36d06b4d99b30e6b470366d86736c31b366b0e6c6c39c366b3586cd8d66b07381b358d672ad0d9b1b3581cd8e6c3636c6cd86c399b636c1b3636b0db1b0db1b60366c6cd86b4d9b01ad3639726c39726c6cb6c4d6835a6c72e4d8738ccd9b61a700
  decide +kernel

theorem part_lrrrllrrlllrrrrr : start.l.r.r.r.l.l.r.r.l.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1cb64da365b626b436c6d86c6c6d8b66d135c839726b46e2dc4d686e370d8e36c6d86c6c0d9b1b39c1b36366c1b36366c366c6cd80db16d89ad1cb6c4d721b39c2d9b384e5b2367316cd9c26e2db106d2db135a396d89ad0d9ce16cd89cb646ce62d9ce13716d881b38d8d9b0d9b839c6b361ce361b636c0d69b36366c1ad36c6c6d8d80d9b8dc1b8d8d9b0db1b606b4d8d69b00
  decide +kernel

theorem part_lrrrllrrlllrrrr : start.l.r.r.r.l.l.r.r.l.l.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.l.l.r.r.r.r (by decide +kernel) part_lrrrllrrlllrrrrl part_lrrrllrrlllrrrrr

theorem part_lrrrllrrlllrrr : start.l.r.r.r.l.l.r.r.l.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.l.l.r.r.r (by decide +kernel) part_lrrrllrrlllrrrl part_lrrrllrrlllrrrr

theorem part_lrrrllrrlllrr : start.l.r.r.r.l.l.r.r.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.l.l.r.r (by decide +kernel) part_lrrrllrrlllrrl part_lrrrllrrlllrrr

theorem part_lrrrllrrlllr : start.l.r.r.r.l.l.r.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.l.l.r (by decide +kernel) part_lrrrllrrlllrl part_lrrrllrrlllrr

theorem part_lrrrllrrlll : start.l.r.r.r.l.l.r.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.l.l (by decide +kernel) part_lrrrllrrllll part_lrrrllrrlllr

theorem part_lrrrllrrllrll : start.l.r.r.r.l.l.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1ccd66c366b360e98bb176268d9b1b346ccb66c1b34d63596c86ccd99ac359acd816b36366c6cd0d9b1b2d0d6cc7582366cd86cd86c5d3a349b34d6365a8d66cb4366b346b660b66c6b46cd68763a10
  decide +kernel

theorem part_lrrrllrrllrlr : start.l.r.r.r.l.l.r.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x6cd8d9b0d5a9b1acd8366c6cd86ad4d8d66c0d66c6cd8d9a1acd8d9a6cc0d99ac6cd8d9b06cd358d9b1b3606cd66c366b36036c56d8a6b51d2ba5356a1b3670d9b0db1b60b66ce16cd89d2e911d8db0d8ae5c9b1366c6cd86d8db05adc366c39d0a1acd8d9b0e9749ad1ab5360d9b1b361cb936356a6c06ad4d8d66c36cc5b626b45cba4d88d6996cc9b636c362b9749b10d9b1b346b4d8d9b06cd366359b1b3600b65b361b32b591b2d936656b286b363669b30d66c6cd36606cd358d96c8d69b2d90d9acd86cd66c06cd358db1b361ce1d8db0d83399a6cc6ce9c35b19b06366c6cd86cd2d6991b2b64d996cca0d6996cc9b636c362b9d1a51b32d64db19b1733489b34d98d65b235a6b2b6404
  decide +kernel

theorem part_lrrrllrrllrl : start.l.r.r.r.l.l.r.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.l.r.l (by decide +kernel) part_lrrrllrrllrll part_lrrrllrrllrlr

theorem part_lrrrllrrllrrl : start.l.r.r.r.l.l.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b34d6366c6cd83666b1b363668366b46b5a0d9c6cd3586ccd99ac1d8ec0d9b1b361b36366c1b36366c365b21acd63666cc359ac6ccd981b36366c35a6c6b4d8366c6cd86b4d8d9b0359ac6ccd986ad3666cc02d66c6cd8d9a1acd8d6cc1b636c1b3359ac3666b360e9d06b66c356c8d6a6ad90d69b33661ad36b0366c6cd1acb66c1ad9a3596c86b3666b0d66b35804
  decide +kernel

theorem part_lrrrllrrllrrrl : start.l.r.r.r.l.l.r.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b36366c36696cd23596b26b4b5a4366c6cd1b36366c1b363668d9b1b360366c6cd86b4d8d6a6c1acb66c36696cca1b3358d9b1b343666b1b3636680d9a6b1b38d8e66c1b8d86b4d68d9b1b360e46d366b0dc70d9b1acd6186cd36636c6c6c738d8371b0d9a6cd1b363666c1b38359b1b361ccd2d69b06cd8d9b0d9a5b3202
  decide +kernel

theorem part_lrrrllrrllrrrr : start.l.r.r.r.l.l.r.r.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b36366c35a6b46b4d68366c6cd86b4d8d69b0366c73346cd8d9b06cd8d9a366c6cd80d9b1b361ad3635a9b06cd8d9b0d69b1ad4d81b336366c6cd0d99ac6cd8d9a0369b61b172db135a1b36366c39c2d9b1b361b3846d36c362e746c4d9b1b361ce16cd8d9b0e7086cd8d69b0d69b1ae4d8366c6b4d86ccb5a6c072e4d68e5c9ad0d9b1b361b3a16d8b66c4db16d8839726b472e4d686b6366c39c2db1ad8738435a6c6cd872e4d68e5c9ad06b4d8d9b0e5c9b472e4d802
  decide +kernel

theorem part_lrrrllrrllrrr : start.l.r.r.r.l.l.r.r.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.l.r.r.r (by decide +kernel) part_lrrrllrrllrrrl part_lrrrllrrllrrrr

theorem part_lrrrllrrllrr : start.l.r.r.r.l.l.r.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.l.r.r (by decide +kernel) part_lrrrllrrllrrl part_lrrrllrrllrrr

theorem part_lrrrllrrllr : start.l.r.r.r.l.l.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.l.r (by decide +kernel) part_lrrrllrrllrl part_lrrrllrrllrr

theorem part_lrrrllrrll : start.l.r.r.r.l.l.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.l (by decide +kernel) part_lrrrllrrlll part_lrrrllrrllr

theorem part_lrrrllrrlrlllll : start.l.r.r.r.l.l.r.r.l.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrllrrlrllllrll : start.l.r.r.r.l.l.r.r.l.r.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1b36366c366c6cd82d9b1b346cd8d9b04d5a6ccd985ad3666cc23669ac6cd8d9b05b336366c6cd826ccd9a6cc2d66ccd984366c6cd86cb59b06cd8d9b0e5b21b3366366c6cd83666cc6cd8d9b016cd8d9b0d69b1ad360d9b1b361acb66c0d99b31b36366c1b3366366c6cd808d9a6cc6cd8d9b06cd358db3606cd68dad05acd8d9b1b342d99b3636684d6ccd616b59b086cd8d9b0d6a36cd86b4359a6ccd986b4d99b302d9b1b361ab66c1b36366c356a1acd63666cc35a6ccd9810ec5c9b1d8bb1361b3666b0b66b35135a366ccd985b359ac26b41ad363969b0dac5b626c6d68b6c4d80
  decide +kernel

theorem part_lrrrllrrlrllllrlr : start.l.r.r.r.l.l.r.r.l.r.l.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x6cd366c366c6cd83669b361b0d9b3586cd9ac0b66c6cd86cd8d9b06cd8d9b0db3606cd99b30d9acd604d9b1b361b1b361b358d66cc36c6d9816cd8d9b0da366c6cd86d0d99b31b36366c1b3366366c6cd02359b31b1acd98d86da36c16cd366366c6cd83666cc6c36b46d609b36366c366b61b360b66c6cd86c6cd86b4d99b30d69b66043b1726c762e4d86cd9ac366d0d2d9acd616cd5a26b06b4d8d69b0db1e196d8ec320
  decide +kernel

theorem part_lrrrllrrlrllllrl : start.l.r.r.r.l.l.r.r.l.r.l.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.r.l.l.l.l.r.l (by decide +kernel) part_lrrrllrrlrllllrll part_lrrrllrrlrllllrlr

theorem part_lrrrllrrlrllllrr : start.l.r.r.r.l.l.r.r.l.r.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1ad99b0b5acd84e5a3b317626b43666cc6cd8d9b05b33663669b3426d68b6c46b36366c6cd82d66c6cd8d9a136b45b620eb17589ad1d2e935a1b34d99b30b5a6ccd984ec5d23666ccd985b33666b09d8ba40d9b1b361ad3635a6c1b36366c366c6cd80e5a6b46b361ccd9a6b0b66cd3584eb17588ece1766274ba41ad36366c35acd85b6709d2e91d8ba4d681b363668d69b1ad360d9a6cc6cd8d9b00
  decide +kernel

theorem part_lrrrllrrlrllllr : start.l.r.r.r.l.l.r.r.l.r.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.r.l.l.l.l.r (by decide +kernel) part_lrrrllrrlrllllrl part_lrrrllrrlrllllrr

theorem part_lrrrllrrlrllll : start.l.r.r.r.l.l.r.r.l.r.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.r.l.l.l.l (by decide +kernel) part_lrrrllrrlrlllll part_lrrrllrrlrllllr

theorem part_lrrrllrrlrlllrl : start.l.r.r.r.l.l.r.r.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrllrrlrlllrrlll : start.l.r.r.r.l.l.r.r.l.r.l.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6b4d99b30b66ccd984e5a35a6ccd985acd99b309cb90d99b31b36366c16ccd98d9b1b3609ad5a8b6b446ccd98d9b1b360b666cc6cd8d9b04d9ab516d68836b45b5a26c6cd5a8b6b44d61acd63669b30b5a6ccd984ec5c8d66b1b34d9a16ad3666cc2762e40
  decide +kernel

theorem part_lrrrllrrlrlllrrllrl : start.l.r.r.r.l.l.r.r.l.r.l.l.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360b66c6cd86cd8d9b04d99b31b36366c16ccd98d9b1b3608d9b1b361b36366c16cd8d9a366c6cd826ccd6366c6cd82d99b1b36366c10d66c6b4d86b4d8e5c9b06cd8d9b0d65ad3606cd8d9b0d9b1b360d9a6cd1b36366c05ad36366c3b1749ac762e93582d9b1b361cb93639726c1366c6cd86cd8d9b05b36366c366c6cd820
  decide +kernel

theorem part_lrrrllrrlrlllrrllrr : start.l.r.r.r.l.l.r.r.l.r.l.l.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1b36366c35a6c6b4d82d9b1b361ad3635a6c1366c6cd86cd8d9b05b34d9a366c6cd82366c6cd86b4d8d9b05b36366c359b1b3609b36366c366c6cd82d9a6cd1b36366c10e5c9b1cb9361b8b64e5a366cd85b9a272d05ad3635a6c39726b46d8b7135a09b36366c366c6cd82d9b1b361b36366c11d8ba4d63969ad0d9b336616cd99ac272e46cd99b30b66ccd6139720b9726c6b4d86d68b6b44d68dad16d689ad04d9b1b361acd8d69b05b36366c366c6cd820
  decide +kernel

theorem part_lrrrllrrlrlllrrllr : start.l.r.r.r.l.l.r.r.l.r.l.l.l.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.r.l.l.l.r.r.l.l.r (by decide +kernel) part_lrrrllrrlrlllrrllrl part_lrrrllrrlrlllrrllrr

theorem part_lrrrllrrlrlllrrll : start.l.r.r.r.l.l.r.r.l.r.l.l.l.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.r.l.l.l.r.r.l.l (by decide +kernel) part_lrrrllrrlrlllrrlll part_lrrrllrrlrlllrrllr

theorem part_lrrrllrrlrlllrrlrl : start.l.r.r.r.l.l.r.r.l.r.l.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd99b30b66b3584e5a359b336616cd66b09cb43666cc6cd8d9b05b3366366c6cd826d5a2dac46ccd98d9b1b360b666cc6cd8d9b04dab45b5a20dad16d89b1b5a2db1361ab4d99b30b5a6ccd984ec5c8d66a6ccd985ad3666cc2762e40
  decide +kernel

theorem part_lrrrllrrlrlllrrlrr : start.l.r.r.r.l.l.r.r.l.r.l.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1b36366c366c6cd82d9b1b361b36366c13669b346cd8d9b05b3366366c6cd82366c6cd86cd8d69b05b36366c366c6b3609b34d9a366c6cd82d9a6cc6cd8d9b04366c6cd86b66c1b36366c3686cd8d9b0d9b1b360d9a6cd86cd8d9b016cd8d69b0d9b1ad360d9b1b361b2d66c0d9b1b361b36366c1b36366c366c6cd80c366c6cd86cd8d9b05b36366c366c6cd826ccd98d9b1b360b666b1b34d9a11b36366c366c6cd82d9b1b361b36366c13666cc6cd8d9b05b33663669b3421b36366c36366c6cd86c3666cd1b34d9b06b3663669b3602d9b1b361ad9b06cd8d9b0d6c86cd3668d9b1b360d9a6cc6cd8d9b010
  decide +kernel

theorem part_lrrrllrrlrlllrrlr : start.l.r.r.r.l.l.r.r.l.r.l.l.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.r.l.l.l.r.r.l.r (by decide +kernel) part_lrrrllrrlrlllrrlrl part_lrrrllrrlrlllrrlrr

theorem part_lrrrllrrlrlllrrl : start.l.r.r.r.l.l.r.r.l.r.l.l.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.r.l.l.l.r.r.l (by decide +kernel) part_lrrrllrrlrlllrrll part_lrrrllrrlrlllrrlr

theorem part_lrrrllrrlrlllrrrl : start.l.r.r.r.l.l.r.r.l.r.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6d66c2ecc4e9748e96a6b4366c6b1b36366c16cd358d9b1b3609acd8d9a6cd0b666ccd9846ce366c6cd82d99b3636684d6cd3585ad99b083cc5d26b46b53586b36366c6cd82d9c6cd8d9a1366ccd616b59b08d6cd3585ad99b09d98bb31035a6cd8d9b06cd8d9b0d6c7606d8bb1363ac5d89b06cd8d9d30e5c9b1cb4d80
  decide +kernel

theorem part_lrrrllrrlrlllrrrr : start.l.r.r.r.l.l.r.r.l.r.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b3358d9b1b360b59b1b36366c136b45b588d99b3636685ccd9a6b09b5a2eb10d9b1b361b36366c16cd8d9b0d9b1b3609acd4d99b30b5a6ccd9846cd8d9b0d9b1b360b66c6cd86cd8d9b04d66b1b34d985ad3666cc20d99b336616b3666cc2762ec46b59b0b6b3613b17486cd3668d9b1b360b666cc6cd8d9b04d9acd616cd66b08d9a6cd1b36366c16cd358d9b1b3609b3666cc2d9acd61035a6c6b4d9b1b360762ec4d8ec5d89b06cd8d66c3969b1cb4d80
  decide +kernel

theorem part_lrrrllrrlrlllrrr : start.l.r.r.r.l.l.r.r.l.r.l.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.r.l.l.l.r.r.r (by decide +kernel) part_lrrrllrrlrlllrrrl part_lrrrllrrlrlllrrrr

theorem part_lrrrllrrlrlllrr : start.l.r.r.r.l.l.r.r.l.r.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.r.l.l.l.r.r (by decide +kernel) part_lrrrllrrlrlllrrl part_lrrrllrrlrlllrrr

theorem part_lrrrllrrlrlllr : start.l.r.r.r.l.l.r.r.l.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.r.l.l.l.r (by decide +kernel) part_lrrrllrrlrlllrl part_lrrrllrrlrlllrr

theorem part_lrrrllrrlrlll : start.l.r.r.r.l.l.r.r.l.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.r.l.l.l (by decide +kernel) part_lrrrllrrlrllll part_lrrrllrrlrlllr

theorem part_lrrrllrrlrllrll : start.l.r.r.r.l.l.r.r.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrllrrlrllrlrlll : start.l.r.r.r.l.l.r.r.l.r.l.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1b36366c366c6cd82d9b1b361b36366c1366c6cd1b36366c16cd8d9a366c6cd82366c6cd1b36366c16cd8d9a366c6cd826ccd8d9b1b360b59b1b36366c10d9b1b361ad3635a6b41b36366c3665b321b36366c366c6cd8366c6cd86cd8d9b01d1b36366c35a72d1ad3968366c6cd86b4d68d69ad0366c6ce986b4d8d69b06cd8d9b0d69b1ad36038366c6cd86cd8d9b05b36366c366c6cd826cd358d9b1b360b669ac6cd8d9b046cd358d9b1b360b669ac6cd8d9b04d99b3636685b3366c6cc21b36366c365ac8d9b1b361b2d64366c6cd86cd8d9b06cd8d9b0d9b1b36038d9b1b361ad35a359ad06cd8d9b0d696b21b36366c366c6cd8366c6cd1b36366c060
  decide +kernel
