module

public import PeakReview.Proofs.MixM4.Part0034

/-! Mixed root 4, leaves 686928 through 706715 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrrrllrrlrlrlrrrlrrrl : start.l.l.r.l.r.r.r.l.l.r.r.l.r.l.r.l.r.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1d33cc70b5a9acd8d5a6b04dad1b16da23731b176a272cda5a366c435ac6cd8d98d69ad1b3605cccda71a35b1b361acd6366c09cced1c2da9acd8d5a9ac11cce98ba6b34d5a6c135b1b46d6c16ce620d5d3346cdb06d334d9c5d30e1d38d5d33185d362d72c64e5ca1b4e34d69b474c35a6b46b4d68366c5d31b362d69d06cd835b531b4d686d334d9c5d30e0b57331b8e6c174ccda71a36274dc2d6a640
  decide +kernel

theorem part_llrlrrrllrrlrlrlrrrlrrrrl : start.l.l.r.l.r.r.r.l.l.r.r.l.r.l.r.l.r.r.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6d3a398d9b46cc366c5ad36872d90d6d4c6b4e8e635a6b46d380d65a9ad2d91b361ad365a366c0b999b38d1ad35a35a6b41b4e8e6396ce0d9b06ba635a6b43a666d3a346c1366c6ce1b36361acd86d4cd6c7435a6b46d3a1b2d9b406b52d6935ad88da6d0d596c9b32b5a46b4d6816ce3a366c70d69ad1ad367036ce1b6c1b3636683699ad8e1b2d98da66cc1b4e8e6365b38366c08
  decide +kernel

theorem part_llrlrrrllrrlrlrlrrrlrrrrr : start.l.l.r.l.r.r.r.l.l.r.r.l.r.l.r.l.r.r.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1d333671a366c6cd86cd8d9b02da74731b368d9c1b36366c366c6cd8135d31b3635a35a6b46cd81733369c68d69ad1ab5366c08da9b38d8d9b46b416ae6635a6cd86b58d9b02733c62da6b34d5a6c10d9c746cd8e1b36366c366c6c16cd8d9c366c6cd8359b1b361acd6366c09b4cd6c70d9b1b361ad35a366c0b69d1c9b4da3661b36366c35a6b46cd811ad366c6c6cd82e666d8c6cd8d8d9b1b04da6b636366d1ad05ab998d9b1b361b358d9b020
  decide +kernel

theorem part_llrlrrrllrrlrlrlrrrlrrrr : start.l.l.r.l.r.r.r.l.l.r.r.l.r.l.r.l.r.r.r.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.l.r.l.r.l.r.r.r.l.r.r.r.r (by decide +kernel) part_llrlrrrllrrlrlrlrrrlrrrrl part_llrlrrrllrrlrlrlrrrlrrrrr

theorem part_llrlrrrllrrlrlrlrrrlrrr : start.l.l.r.l.r.r.r.l.l.r.r.l.r.l.r.l.r.r.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.l.r.l.r.l.r.r.r.l.r.r.r (by decide +kernel) part_llrlrrrllrrlrlrlrrrlrrrl part_llrlrrrllrrlrlrlrrrlrrrr

theorem part_llrlrrrllrrlrlrlrrrlrr : start.l.l.r.l.r.r.r.l.l.r.r.l.r.l.r.l.r.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.l.r.l.r.l.r.r.r.l.r.r (by decide +kernel) part_llrlrrrllrrlrlrlrrrlrrl part_llrlrrrllrrlrlrlrrrlrrr

theorem part_llrlrrrllrrlrlrlrrrlr : start.l.l.r.l.r.r.r.l.l.r.r.l.r.l.r.l.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.l.r.l.r.l.r.r.r.l.r (by decide +kernel) part_llrlrrrllrrlrlrlrrrlrl part_llrlrrrllrrlrlrlrrrlrr

theorem part_llrlrrrllrrlrlrlrrrl : start.l.l.r.l.r.r.r.l.l.r.r.l.r.l.r.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.l.r.l.r.l.r.r.r.l (by decide +kernel) part_llrlrrrllrrlrlrlrrrll part_llrlrrrllrrlrlrlrrrlr

theorem part_llrlrrrllrrlrlrlrrrrl : start.l.l.r.l.r.r.r.l.l.r.r.l.r.l.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6ba535a35a6cd8b43a716b58c9cb946b535a0e3a56b529ae51ad35a1ad4e3999ccb44e66b522d5d29ad0635a6cd8b46b62d39686b535a35a6b62d05ad35a35a6b43574a6b46b4d6822
  decide +kernel

theorem part_llrlrrrllrrlrlrlrrrrr : start.l.l.r.l.r.r.r.l.l.r.r.l.r.l.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1b5359b1ad3582d5d3346b6366b4136d1753623673174d9b09b362f10d66d3346cd8d9b0d9b1b3605b4e34d69b474c35a6b46b4d6826d359c6b4cd682d5d3346cd8d9ad0474d9a6acd82d6b1b4d8d69b41367317366c20da669ad3a3a61b86b4da3a6366c5ad3a0c6ba98ce999ad3a39116b538b999b4cd193996d4a1b4cd35a6d1d30d9b16b4e874b66c435c9b4e34d69b474c0d69ad1b1b358d82e59b4cd1b361b4e34d9b174c386e4d8d5d334610d9b1726b62d9b11aae65a366c4dad886ce98ba6e13746c5c8dc9b1789aba58d9b1072b6a535a8d69b362d0d7299d333665a26b6a45b2da94d680d69b2d47361b35a3702
  decide +kernel

theorem part_llrlrrrllrrlrlrlrrrr : start.l.l.r.l.r.r.r.l.l.r.r.l.r.l.r.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.l.r.l.r.l.r.r.r.r (by decide +kernel) part_llrlrrrllrrlrlrlrrrrl part_llrlrrrllrrlrlrlrrrrr

theorem part_llrlrrrllrrlrlrlrrr : start.l.l.r.l.r.r.r.l.l.r.r.l.r.l.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.l.r.l.r.l.r.r.r (by decide +kernel) part_llrlrrrllrrlrlrlrrrl part_llrlrrrllrrlrlrlrrrr

theorem part_llrlrrrllrrlrlrlrr : start.l.l.r.l.r.r.r.l.l.r.r.l.r.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.l.r.l.r.l.r.r (by decide +kernel) part_llrlrrrllrrlrlrlrrl part_llrlrrrllrrlrlrlrrr

theorem part_llrlrrrllrrlrlrlr : start.l.l.r.l.r.r.r.l.l.r.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.l.r.l.r.l.r (by decide +kernel) part_llrlrrrllrrlrlrlrl part_llrlrrrllrrlrlrlrr

theorem part_llrlrrrllrrlrlrl : start.l.l.r.l.r.r.r.l.l.r.r.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.l.r.l.r.l (by decide +kernel) part_llrlrrrllrrlrlrll part_llrlrrrllrrlrlrlr

theorem part_llrlrrrllrrlrlrrl : start.l.l.r.l.r.r.r.l.l.r.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b4cd35a6d1d30ad69c731ad35a35a614d5b3456b36668a356a56ae668a6b62e50d69ad1ad386b4d6c5a35a5a6d056b4d68d69d0d69ad1ad35a0a6d334da5a7474c2b5a71b1ad35a35a61474cd3969c68ad699a6b4da398535a95ab668a0d69a6cc6b4d68d69b056b34d69a6b30a6b4d66c2b6b451b33699a2b5a6ccd8536a56d286b4d68e5a7435a6b46b4d6835a6b46b4d61ccad69ad0399a72d3391acd8d69a6cc0cb5a71b1ad35a369856b4cd8d69ad1acc29ab99a2b59acd140d6c5d29cb472d386ad98ad5ccd14d6c5d28d6c5ca72e906d2b94d5a35a9ad0d66b3456d68a6d2b9474ada535a80
  decide +kernel

theorem part_llrlrrrllrrlrlrrrl : start.l.l.r.l.r.r.r.l.l.r.r.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1ad334d69b46d30ad669ad34d6614d5b3456d68a35733456b359a29b362e9435a72d1cb4e86b4d6c5a35b169ad056b4d68d69b0d69ad1ad35a0a6d334da5a6d1b4c2b59b1ad34d9851b4cd36969b474c2b5a66c6b4d68d6985356cc56b359a28356ad16d272d16d68b935a26acd635a6b1ad34356a6ab590dad1b60ad66c6b4d36616b3596c26d68b910
  decide +kernel

theorem part_llrlrrrllrrlrlrrrrl : start.l.l.r.l.r.r.r.l.l.r.r.l.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6b4d68d69a8d6a6b46b4d68356a6b2d90d9a6b4d35986b4d65b02b5a69ad31ad35a35a6b41b58d5acd06b4d59b0d6cd05395b529ad46b535a1aba668b59b32e44e5b522e56d4a6b50738cad994d5acd1b5a1ce15d4db0e286b4d68e5a6b0d6a6b46b4e5a0d9a5acc6ccad9b106b45ad35a35a6d2d0d5d29ad1ad35a0e65acd687368e2f190d69a6d31ad3968da5a741accd6366c5ad340d688
  decide +kernel

theorem part_llrlrrrllrrlrlrrrrr : start.l.l.r.l.r.r.r.l.l.r.r.l.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6b4d68d69ad2d0d729ad1ad35a0ad69ad1ad35a1aba94d68d69ad0535a74b474b4e86b4d68d69cb415ad358d69a35a6b46b4d6828d69d2d1cb4e86b4d68d69ad056b4d68d69ad0d69ad1ad35a0a6b4cd35a6d1b4c2b5a69b31ad35a35a6143996d4a6b51ad366c5a1ae5362e59b4cd19365b528d97529ad071b52b574cd14d5ca35ca6b43966d33466d334d9b16d309b4b5732d11752b574cc535ca0c6b4d9b168d9b169d2d0d729ad1ad366c5a0b5a9ad1ad35a1cb6a9368b5a6b4116b4d68d9b169d2d0d6a6b46b4d9b1682b5a6b46b4d686ada94d68d69ad0535a72d1ad3a1ad35b168d6c5a6b415ad35a35a6d0d69ad1ad35a0a0
  decide +kernel

theorem part_llrlrrrllrrlrlrrrr : start.l.l.r.l.r.r.r.l.l.r.r.l.r.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.l.r.l.r.r.r.r (by decide +kernel) part_llrlrrrllrrlrlrrrrl part_llrlrrrllrrlrlrrrrr

theorem part_llrlrrrllrrlrlrrr : start.l.l.r.l.r.r.r.l.l.r.r.l.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.l.r.l.r.r.r (by decide +kernel) part_llrlrrrllrrlrlrrrl part_llrlrrrllrrlrlrrrr

theorem part_llrlrrrllrrlrlrr : start.l.l.r.l.r.r.r.l.l.r.r.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.l.r.l.r.r (by decide +kernel) part_llrlrrrllrrlrlrrl part_llrlrrrllrrlrlrrr

theorem part_llrlrrrllrrlrlr : start.l.l.r.l.r.r.r.l.l.r.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.l.r.l.r (by decide +kernel) part_llrlrrrllrrlrlrl part_llrlrrrllrrlrlrr

theorem part_llrlrrrllrrlrl : start.l.l.r.l.r.r.r.l.l.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.l.r.l (by decide +kernel) part_llrlrrrllrrlrll part_llrlrrrllrrlrlr

theorem part_llrlrrrllrrlrrlll : start.l.l.r.l.r.r.r.l.l.r.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_llrlrrrllrrlrrllrl : start.l.l.r.l.r.r.r.l.l.r.r.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6ad35a35a63a746ad35a0b5a6b46d31b362d69ad04d9a74e36616cd3665b08b669ad33615b34d699b0a6cd5a2da943674ea1ad85b362d69d2d0d9c5b36226ce98ec2d69ad1ad31ce2d69ad045ab4d68d698e9d1b2d0b5a6b46d31b362d69ad04d99a74e3517334d69b1cc22366c5b4c6cd8b66c45b362d99366c5b36226ad3665b0b569b32d445b33665b0b569b32d84da96d489b362d69ad0d9b16cd88b66c5b3626d362d9b11366c5ad31b362d9b116cd8b664d9b16cd888b66c5b31b362d69b416cd8b66366c5b3889b34d996c2d5a6ccb5110
  decide +kernel

theorem part_llrlrrrllrrlrrllrrl : start.l.l.r.l.r.r.r.l.l.r.r.l.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b4d8b5a6b435d49b45b3622d726c5b36274b5a935d22da6c44d9b16b4d686cd8b66c45b362d9b1369b16cd888b5a6b46b4d686cd8b5a6b416cd8b5a6b4366c5b36226b4d8e6366c5ad360b6716cc6cd8b5a6c1135d26c5ad35a1cb5a4d748b5a6b41b4b56c4d6d48b726c4d69b361b5a1b16b5a4dc886b4d68d9b169ad8b435a6b46b4d9b168369b16b4d686ba9368b66c41ae45b362d69ad0d9a5b22d9b16cd89b352d91366c5ad35a1b362d69ad05b362d69ad0d9b16cd8888
  decide +kernel

theorem part_llrlrrrllrrlrrllrrr : start.l.l.r.l.r.r.r.l.l.r.r.l.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6b4d68d69b362d0da9d1ad35a0b66c5ad35a1ae9362d69ad04d69ab46b62d3974874e8d69ab416b4d68d69cb4366c5ad35a08b5a6b62d1b4b4d686b4d68d69b4b415ad35a35a6b435a6b46b4d6829d2d35a36635a6d2d1cb4d82b5a6d1b31ad35a35a6c143a71d3a1b2d8672da4da2d69ad0dae26d916d3622733a74365b0cda6c5ad35a1b9368b66c445ad35a35a6b4b43a746d642d69ad1ad35a1b32d9ad04d69cad1ad2d35c874e8d96b216b4d68d69cb4366c5ad35a088
  decide +kernel

theorem part_llrlrrrllrrlrrllrr : start.l.l.r.l.r.r.r.l.l.r.r.l.r.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.l.r.r.l.l.r.r (by decide +kernel) part_llrlrrrllrrlrrllrrl part_llrlrrrllrrlrrllrrr

theorem part_llrlrrrllrrlrrllr : start.l.l.r.l.r.r.r.l.l.r.r.l.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.l.r.r.l.l.r (by decide +kernel) part_llrlrrrllrrlrrllrl part_llrlrrrllrrlrrllrr

theorem part_llrlrrrllrrlrrll : start.l.l.r.l.r.r.r.l.l.r.r.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.l.r.r.l.l (by decide +kernel) part_llrlrrrllrrlrrlll part_llrlrrrllrrlrrllr

theorem part_llrlrrrllrrlrrlrl : start.l.l.r.l.r.r.r.l.l.r.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6
  decide +kernel

theorem part_llrlrrrllrrlrrlrrll : start.l.l.r.l.r.r.r.l.l.r.r.l.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6cd8b5a6b436c9b16cd88b726c5ad35a1d4b5ab13722da6c44d9b16b4d686cd8b66c45b362d69ad0d9b16cd888d69ad1ad35a1ad35a35a6b416b4d68d69ad0d69ad1ad35a09ad3636635a6b46b4d82d69b1b31ad35a35a6c10da9b16e4d89b38b69b11c6b562d59ccb51396d48d7526c3999ce39399cc2c6ad59b2d446b53355ccb5135d482c6ce2d9ac4e717388cdc9b16cd89ad6ac4da2da6c446cd8b5a6b43726c5ad35a0b69b16b4d6874b5aa4da2da6c44d69ad1ad39686cd8b5a6b8b416cd8b5a6b4366c5ad35a082
  decide +kernel

theorem part_llrlrrrllrrlrrlrrlr : start.l.l.r.l.r.r.r.l.l.r.r.l.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1ad8e2e716b4d68732e9d04ec65d3a369e4365d3a08b99d93a1b3615ad35c5a35b169ae435a6b46b4d716829b398d6c2b969b1b31b4e8e5a6c1435b2e6365b231ad96c6d445d8ae9d1ad3a1b2e9d06395d38e9e4365d3088
  decide +kernel

theorem part_llrlrrrllrrlrrlrrl : start.l.l.r.l.r.r.r.l.l.r.r.l.r.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.l.r.r.l.r.r.l (by decide +kernel) part_llrlrrrllrrlrrlrrll part_llrlrrrllrrlrrlrrlr

theorem part_llrlrrrllrrlrrlrrrll : start.l.l.r.l.r.r.r.l.l.r.r.l.r.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_llrlrrrllrrlrrlrrrlrll : start.l.l.r.l.r.r.r.l.l.r.r.l.r.r.l.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6b35c2d5ccd1b139b16d4c8e5d29ad0d67334db0e6706b56b46b817362d7264d974c83a6672e46c6cb98d96ce0c6b9633999b32d116b52b573314e56d4a1ccd370db386c35c9d2d3968366c6d1b3635b02d5b19cccd89b92d5ac44396c9b362d1b362d366e16cd886b66c4d6c8e5a6cd8b41d2d6a93722d6a6b4356ac71ab3665a8c74cd6a916b6a4da20d9b1c6cd8e0
  decide +kernel

theorem part_llrlrrrllrrlrrlrrrlrlrl : start.l.l.r.l.r.r.r.l.l.r.r.l.r.r.l.r.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1ab4d6a366b0d69ad46cd60
  decide +kernel

theorem part_llrlrrrllrrlrrlrrrlrlrrl : start.l.l.r.l.r.r.r.l.l.r.r.l.r.r.l.r.r.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6b66935b23973709b38b90d9b16b5a4d5b20e99a6cb986cd8d9b06ce2e98d9b16ce2366cd06b6363566ccb51c16b58da395ccb470d9b5226ad8d68ec4d9c5b389ce2e711b35a365b0399c9ce2e53997323669ad80b666cb46cd8db06ccb4d9c5cc8d9cc1ad370d5ccb46c10
  decide +kernel

theorem part_llrlrrrllrrlrrlrrrlrlrrr : start.l.l.r.l.r.r.r.l.l.r.r.l.r.r.l.r.r.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1b56c6b476236d33b10b5a5ccd366c366c6d826cb56b1b38ec10db26d45b699e236ce423a7474e1ce2e9d06cd8b66c4dcc5b21d3370d9b16d386cd8b67106cb64d95b235a6b43969ab91ad35681ad3a398d69b46ce0da6c6cd835a6b46ce1ad35a366d0733660da66d6386b3686b4e34d69b46d30d6c06b98d639b1c9366c6ce2d9c4e716d8836a71ab535686d4e365729b2b940e71cc6e61b2d9b0d86b63671731b2d9c06cb64e5b2366b0d69ad1acd6804
  decide +kernel

theorem part_llrlrrrllrrlrrlrrrlrlrr : start.l.l.r.l.r.r.r.l.l.r.r.l.r.r.l.r.r.r.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.l.r.r.l.r.r.r.l.r.l.r.r (by decide +kernel) part_llrlrrrllrrlrrlrrrlrlrrl part_llrlrrrllrrlrrlrrrlrlrrr

theorem part_llrlrrrllrrlrrlrrrlrlr : start.l.l.r.l.r.r.r.l.l.r.r.l.r.r.l.r.r.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.l.r.r.l.r.r.r.l.r.l.r (by decide +kernel) part_llrlrrrllrrlrrlrrrlrlrl part_llrlrrrllrrlrrlrrrlrlrr

theorem part_llrlrrrllrrlrrlrrrlrl : start.l.l.r.l.r.r.r.l.l.r.r.l.r.r.l.r.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.l.r.r.l.r.r.r.l.r.l (by decide +kernel) part_llrlrrrllrrlrrlrrrlrll part_llrlrrrllrrlrrlrrrlrlr

theorem part_llrlrrrllrrlrrlrrrlrrl : start.l.l.r.l.r.r.r.l.l.r.r.l.r.r.l.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x74ad6a535ca35a9ad0d5ccc5733369c68a74ad6a51cada535a8335a95aba668a72ba946ba535a1cb3699a2da71a6ce2e984dc96ae99a22e95ad4a6b94135a6b46b4d686aea535a35a6b416b535a35a6b43a56b529ad46b535a08
  decide +kernel

theorem part_llrlrrrllrrlrrlrrrlrrr : start.l.l.r.l.r.r.r.l.l.r.r.l.r.r.l.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6ad68d9b1d83699a6ce2e986cd9839b1ab998e0ba6c5ad6389cb94399c9ce2e98e65d30d9b1b3606b4e669b2d86b3b016ad8e670b999d38d1b36139b16b53883a669ad3a3986cd8b5a70d6cd886d3a666ccb906cd8d8d9b1c16ae99a33699a6ce2e9863a5ab95889ad368e98d9b16b4e8396cd89d2d9b10e5d4c6ce2e98d9b16ce20e5a6ad1b361acd5a366c0b69c69b38ba61ad86cd8ba6366c5b388d872da58e39969b38b98610e5ca6cd8b46cd8b4d9b16cd886ad6b1b135cc8e5b26cd8b41b52d5ccb44dc8b726c4d5ccb471ccb5367173231d33572b11752d5ab137220d9b19b3630
  decide +kernel

theorem part_llrlrrrllrrlrrlrrrlrr : start.l.l.r.l.r.r.r.l.l.r.r.l.r.r.l.r.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.l.r.r.l.r.r.r.l.r.r (by decide +kernel) part_llrlrrrllrrlrrlrrrlrrl part_llrlrrrllrrlrrlrrrlrrr

theorem part_llrlrrrllrrlrrlrrrlr : start.l.l.r.l.r.r.r.l.l.r.r.l.r.r.l.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.l.r.r.l.r.r.r.l.r (by decide +kernel) part_llrlrrrllrrlrrlrrrlrl part_llrlrrrllrrlrrlrrrlrr

theorem part_llrlrrrllrrlrrlrrrl : start.l.l.r.l.r.r.r.l.l.r.r.l.r.r.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.l.r.r.l.r.r.r.l (by decide +kernel) part_llrlrrrllrrlrrlrrrll part_llrlrrrllrrlrrlrrrlr

theorem part_llrlrrrllrrlrrlrrrr : start.l.l.r.l.r.r.r.l.l.r.r.l.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1cce98d96c336c9b45ad5b1935ca1b4d8b6a6d11b8366c6b616d362d6a6b439c5b4e2382e9d1ad368733a741c72b6a535a8d69ad0dab689b645aba535a0c74e8e9d9c43674e0cd69ad1ad366c5a1b9362d69b38b4113665ce2e71365cc8d1ab997389b2d9185b3638b69c5ad94d6a1ce2e711b3c0d6c65ce2d69ab43997388e08
  decide +kernel

theorem part_llrlrrrllrrlrrlrrr : start.l.l.r.l.r.r.r.l.l.r.r.l.r.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.l.r.r.l.r.r.r (by decide +kernel) part_llrlrrrllrrlrrlrrrl part_llrlrrrllrrlrrlrrrr

theorem part_llrlrrrllrrlrrlrr : start.l.l.r.l.r.r.r.l.l.r.r.l.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.l.r.r.l.r.r (by decide +kernel) part_llrlrrrllrrlrrlrrl part_llrlrrrllrrlrrlrrr

theorem part_llrlrrrllrrlrrlr : start.l.l.r.l.r.r.r.l.l.r.r.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.l.r.r.l.r (by decide +kernel) part_llrlrrrllrrlrrlrl part_llrlrrrllrrlrrlrr

theorem part_llrlrrrllrrlrrl : start.l.l.r.l.r.r.r.l.l.r.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.l.r.r.l (by decide +kernel) part_llrlrrrllrrlrrll part_llrlrrrllrrlrrlr

theorem part_llrlrrrllrrlrrrll : start.l.l.r.l.r.r.r.l.l.r.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1ad58b5ab139722e5c9b13665a9b362d9916ccb5366c5b3226ad5a2d5ab445ab562d6ac4e5c88b5ab16b56272e45ad3626cb53665b22d96a6ccb644d6ac5ad588b5ab16b56272e444
  decide +kernel

theorem part_llrlrrrllrrlrrrlr : start.l.l.r.l.r.r.r.l.l.r.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1b362d698d9b16b4d682d9b16cc9b362d9b11365a6ccb6616cb4d996c88b669ad38d85ab4d996c26b52d6a91366c5ad35a1b4d8b66c45b362d9b13726c5b36226cd8b5a70d9b16cd88b66c5b326cd8b66c445ad35a3698d9b16b4d682d9b16cc6cd8b66c44d99a6ccb6616cb4d996c888b66c5b4c6cd8b5a6d05b362d99366c5b36226ad3665b0b65a6ccb6445b34d996c2d5a6ccb6136a5b5489b362d69ad0da6c5b3622d9b16cd89b9362d9b11366c5b4c6cd8b66c45b362d99366c5b36222d69b46cc6cd8b5a6c16cd8b66366c5b3226cd3665b0b569b32d4444
  decide +kernel

theorem part_llrlrrrllrrlrrrl : start.l.l.r.l.r.r.r.l.l.r.r.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.l.r.r.r.l (by decide +kernel) part_llrlrrrllrrlrrrll part_llrlrrrllrrlrrrlr

theorem part_llrlrrrllrrlrrrrl : start.l.l.r.l.r.r.r.l.l.r.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_llrlrrrllrrlrrrrrl : start.l.l.r.l.r.r.r.l.l.r.r.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1ad36366369d1ad360b5a6d1b4c6cd8b5a6d04d99d33616cd3665b08b666b4cd856cd35a66c29b3562da943a71d3c86cba705b362d69cb4366c5b36226ce98d9b0b66c5b4c6ce2d69b4116b4da3663a746b4da0b5a6d1b4c6cd8b5a6d04d9a74cd85b34d699b088d9b16d31b362d9b116cd8b664d9b16cd889ab4d996c2d969b32d445b34d996c2d969b32d44da96d5226cd8b66c4d9b16cd88b66c5b3626d362d9b11366c5b4c6cd8b66c45b362d99366c5b36222d9b16d31b362d69b416cd8b664d9b16cd889b34d996c2d5a6ccb5110
  decide +kernel

theorem part_llrlrrrllrrlrrrrrrl : start.l.l.r.l.r.r.r.l.l.r.r.l.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1ad35a35a6b435d49b16b4d68396d526d16d362753566b50f42b5b526c435a6d2d1b4b4da1ad35a35a6d2d06cd8b5a6b4366c5b3620cb5a6b46b4d686cd8b5a6b416cd8b5a6b4369b16cd889ad368da6366c5ad3682d9b16b4c6cd8b66c444e96ad589b916b535a1aba668ce65a6ce2e518e96b5622e96d49b446b563665a9ae6436d50d8ba96ae5626e44e99a6ce2e61ad9935b3621d3566ccb5072d16ab9968b9969b38b944e96b56221ad366c5a366c5a6b62d0d6a6b46b4d9b1683726c5b362752d5ab13722dc9b106b45b9362d69ad0e96b549b45b4d88b5d49b16cd89b54b55ccb44d748b5d26c44d9b16b4d686cd8b66c45b362d9b1369b16cd8888
  decide +kernel

theorem part_llrlrrrllrrlrrrrrrr : start.l.l.r.l.r.r.r.l.l.r.r.l.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6b4d68d69b362d0dc9b16b4d682da6c5ad35a1cb6a9368b69b1135a6cb46b62d35c86b4d68d69b2d05ad35a35a72d0d9b16b4d6822d69ad8b46d2d35c86b4d68d69ad8b416b4d68d69ad0d69ad1ad35a09cb4d8d98d69cb472d360b5a6c6cc6b4d68d69b044d9c5ad4d68738b69d066cb55ccb44d748b5c9b1356cb5365b226d5b445b2d5cac4dc889d3a35a6d0e65d3a0b69b16b4d686d9368b69b1116b4d68d69b362d0d6a6b46b4d9c5a0b5a6b46b4d6872ea4d8b5a6b4135a6cb46b62d39721ad368d9c5a6cb416b4d68d69cb4366c5ad35a088
  decide +kernel

theorem part_llrlrrrllrrlrrrrrr : start.l.l.r.l.r.r.r.l.l.r.r.l.r.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.l.r.r.r.r.r.r (by decide +kernel) part_llrlrrrllrrlrrrrrrl part_llrlrrrllrrlrrrrrrr

theorem part_llrlrrrllrrlrrrrr : start.l.l.r.l.r.r.r.l.l.r.r.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.l.r.r.r.r.r (by decide +kernel) part_llrlrrrllrrlrrrrrl part_llrlrrrllrrlrrrrrr

theorem part_llrlrrrllrrlrrrr : start.l.l.r.l.r.r.r.l.l.r.r.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.l.r.r.r.r (by decide +kernel) part_llrlrrrllrrlrrrrl part_llrlrrrllrrlrrrrr

theorem part_llrlrrrllrrlrrr : start.l.l.r.l.r.r.r.l.l.r.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.l.r.r.r (by decide +kernel) part_llrlrrrllrrlrrrl part_llrlrrrllrrlrrrr

theorem part_llrlrrrllrrlrr : start.l.l.r.l.r.r.r.l.l.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.l.r.r (by decide +kernel) part_llrlrrrllrrlrrl part_llrlrrrllrrlrrr

theorem part_llrlrrrllrrlr : start.l.l.r.l.r.r.r.l.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.l.r (by decide +kernel) part_llrlrrrllrrlrl part_llrlrrrllrrlrr

theorem part_llrlrrrllrrl : start.l.l.r.l.r.r.r.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.l (by decide +kernel) part_llrlrrrllrrll part_llrlrrrllrrlr

theorem part_llrlrrrllrrrlll : start.l.l.r.l.r.r.r.l.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6d69b0
  decide +kernel

theorem part_llrlrrrllrrrllrlll : start.l.l.r.l.r.r.r.l.l.r.r.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6ad9a2dac4d9b1a2d9ab1729b58b90e669b3a616cb4d996b226ad365a8dab116ad4d996a359acd1369ac7223969ac6b4d86b365a8b694e5a36ac5c9ad04
  decide +kernel

theorem part_llrlrrrllrrrllrllr : start.l.l.r.l.r.r.r.l.l.r.r.r.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x6cd8b4e5a36969b435a732d1b362d3a5b20cd9a5ad346d362d9b113599b1ab4d635a616cd3596b08b969c74c6cd8b4e5c8e5a7416b4cd6366c5ad3426b36668b59acd1135a9ad1b362d365b3621b4d8b5a9ab41b1cb9362da6c4d96acd96a26ba45adaa4d88c6b4e8d6c9d0d9c5ad3a0cd9a5ad346d362d9b1116cd8b4e96d88da5a6e435a6ce2d1b362d3a5ad883366c5ad35a1b9362d69b4b4135c9c749b2d35a35c9c16b4cd6366c5ad3422359a6ccb5986b4d5b21b58da16b4d666b0d6ad0d9c26cd8b5a6b0e9726d16b4d88d5a9b32d644d669ad34d661ab4d65b20d68d69a6b4c6d362d69ad06b2d63595b3486b4d66c35ab506b04
  decide +kernel

theorem part_llrlrrrllrrrllrll : start.l.l.r.l.r.r.r.l.l.r.r.r.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.l.l.r.l.l (by decide +kernel) part_llrlrrrllrrrllrlll part_llrlrrrllrrrllrllr

theorem part_llrlrrrllrrrllrlrl : start.l.l.r.l.r.r.r.l.l.r.r.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b0b59b2d84dc5b48d69b3616d689b3568e4356c6ad45b2d9365b22732d5a6ad446cd8d9b0b59ac74cda61369b45b366882db1c9b16d2e4d61acd9b0b66c4db1c8b59acb51b6273844
  decide +kernel

theorem part_llrlrrrllrrrllrlrr : start.l.l.r.l.r.r.r.l.l.r.r.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1b4e35a6d0d996b4e835a6c5ab4d686b4da2d726c4366c6cd86b2d63665b320d96c8d69ad1b38b4d686b535a35a9ad066b358d66a395a9ad1ab4d6826d33598da71ad3a0b59b1ad34d66843665b4e1b32d991ad3635b26d0da666b64da0c6cd8d9b0d996cc9b32d9c41cccd986b4da35a6b436716b4da0d8d96d89ad172b6535a86ae744db22d96b4d6c26dc4463a66d38733a619ad4d68d69ac369b16b94d6820cd65ac6b362d9a46cd5a89b3668dac46b34d69a6b30d5a6b2d90dac6d06b4d635a6c36c9b16cb64d682d669ad34da6193665ac6ce2d9a46b6365a88d69b172d3586d8b935a2e5729b2d06cb663665ac89acd8d69a6b30d5a6b2d6406b4d68d69ab504
  decide +kernel

theorem part_llrlrrrllrrrllrlr : start.l.l.r.l.r.r.r.l.l.r.r.r.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.l.l.r.l.r (by decide +kernel) part_llrlrrrllrrrllrlrl part_llrlrrrllrrrllrlrr

theorem part_llrlrrrllrrrllrl : start.l.l.r.l.r.r.r.l.l.r.r.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.l.l.r.l (by decide +kernel) part_llrlrrrllrrrllrll part_llrlrrrllrrrllrlr
