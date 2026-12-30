module

public import PeakReview.Proofs.MixM4.Part0028

/-! Mixed root 4, leaves 568432 through 588228 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrrrllllrrrrrr : start.l.l.r.l.r.r.r.l.l.l.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x78b66d84d9b1b34d619b58dc0dd63ad216d636a29ab66b0e6719cb4d60dc359b1ad34d661c0eb474d684d4db169ce31ad35ac8b6c4d9b346e1ce06e16a3669b33586cd61b4d86b668dad0dc1acd63668e665cb4d60d5acd18d9a6b33586d3560d99ac6b4d8e6686ad8d5b341b3668db3406b2d6935a5ab521ad36968d69d4adb10d1ce34b664d6cd1b61ce16d6363622d66c6b4d61a0
  decide +kernel

theorem part_llrlrrrllllrrrrr : start.l.l.r.l.r.r.r.l.l.l.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.r.r.r.r.r (by decide +kernel) part_llrlrrrllllrrrrrl part_llrlrrrllllrrrrrr

theorem part_llrlrrrllllrrrr : start.l.l.r.l.r.r.r.l.l.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.r.r.r.r (by decide +kernel) part_llrlrrrllllrrrrl part_llrlrrrllllrrrrr

theorem part_llrlrrrllllrrr : start.l.l.r.l.r.r.r.l.l.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.r.r.r (by decide +kernel) part_llrlrrrllllrrrl part_llrlrrrllllrrrr

theorem part_llrlrrrllllrr : start.l.l.r.l.r.r.r.l.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.r.r (by decide +kernel) part_llrlrrrllllrrl part_llrlrrrllllrrr

theorem part_llrlrrrllllr : start.l.l.r.l.r.r.r.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l.r (by decide +kernel) part_llrlrrrllllrl part_llrlrrrllllrr

theorem part_llrlrrrllll : start.l.l.r.l.r.r.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l.l (by decide +kernel) part_llrlrrrlllll part_llrlrrrllllr

theorem part_llrlrrrlllr : start.l.l.r.l.r.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1ee2e1f05bb08
  decide +kernel

theorem part_llrlrrrlll : start.l.l.r.l.r.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.l (by decide +kernel) part_llrlrrrllll part_llrlrrrlllr

theorem part_llrlrrrllrlllll : start.l.l.r.l.r.r.r.l.l.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x6b34d56a9ab50
  decide +kernel

theorem part_llrlrrrllrllllrlll : start.l.l.r.l.r.r.r.l.l.r.l.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1d334d69d1d30b5a669b362d6984d672b51ab99a22d59cad45ab99a29b362d9b10e9d1ba4c6cba741c6ce98ba5a74366c5b3988c74cd3674c335a669b362d69845e4cd35a7474c2d699a6cd8b6984d59cad46ae99a223596c6cd2d9916ad3665b226ad5a2dac46ad99a2d6b44e9721b362d9c4d9b16cd88cd9a6cc6cd8d9b0535969b362d9916b4d99b0a35a71a6cd8b5a705acb636696b309ab65a2d6ad104
  decide +kernel

theorem part_llrlrrrllrllllrllrl : start.l.l.r.l.r.r.r.l.l.r.l.l.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6b4d68d69ad0d9b16b4d6c5a0dc9b16cd89da8ccb66c43969c726b62d35a35a61b34b5a6366c5b34836b19b48d69ad1ad386b4d68d69ad05ad35a359a35a6b46b4d6826b4cd35a6b46b4c2d666c6b4d6358439c9b16b4d6c5a1b4d6939c8b66c46d6c38e369b0d99da1b4793426cd8b4e968e5a743969b362d1ad8b4e5ad88366c5b3626e9362d9b106b35a36359ad1c1ad35a5a35a74365b35a0d9b16b4d6872b6435a71a6b4b4d68e986cd8b598d9b16cd20da5b482
  decide +kernel

theorem part_llrlrrrllrllllrllrr : start.l.l.r.l.r.r.r.l.l.r.l.l.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6b4d6c5a35b169cb5b10d9b16cd8b4d6c5a0db0d9b16b4da5a1b4d8b66c470d6c5a6e91ae931ad3568d6c5a6e9066ce98ba5a74366c5ad396830b5a5a6e91e4c6b4d6968e5a7905ad3a5a35a70d9b16b4d68279334e969d1d30b5a669ad35a369844ec785cad35686cbc9d06cb6365b21b8e98e62d9b135a6b63686d3a705ccd62359ad074e8d5a6b5b10d974e8366b4366c5ad36968739398b66c46d816b4d6c5a35a6e90da65b35a0da366c5ad39686ccb66b41c35b169ae91e931cad35a3969e9071ad3a5a35a70d9b16b4d68308
  decide +kernel

theorem part_llrlrrrllrllllrllr : start.l.l.r.l.r.r.r.l.l.r.l.l.l.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.l.l.r.l.l.r (by decide +kernel) part_llrlrrrllrllllrllrl part_llrlrrrllrllllrllrr

theorem part_llrlrrrllrllllrll : start.l.l.r.l.r.r.r.l.l.r.l.l.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.l.l.r.l.l (by decide +kernel) part_llrlrrrllrllllrlll part_llrlrrrllrllllrllr

theorem part_llrlrrrllrllllrlrl : start.l.l.r.l.r.r.r.l.l.r.l.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6ce6365b0d366c5ad35a1ce2d9b11c35b1d19d38d698e65d3a0c3a746e931cce9d066b4e5a3969d0d69ad1ad3968274cd3674c2d99a6b4d8da610da65cce70d9b0bb186ad9b1b361686cd8e8d35a6d1ad3568738b69d06d835b199d3a35a70e65d3a0c0b67316d2d3586e4d8b66d311b3636636996d3609acd35a69b30d69b33611cb46cd2d698d9b16b4d682d996b1b362d9913669b32d616b365a21b64d8d9ce30da71b9360b6a6d27172e4d86ada2d9b136c8d8ea6d89e184da746b931ccb5a741b34d98d6a6c6cd82366c5a6d8b4366b6316b62d35a1b9362d9ad8c46d36366c36d265b4d826b4cd365a6d1b930d65b26cd2d9906d68cdb104
  decide +kernel

theorem part_llrlrrrllrllllrlrrll : start.l.l.r.l.r.r.r.l.l.r.l.l.l.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_llrlrrrllrllllrlrrlrl : start.l.l.r.l.r.r.r.l.l.r.l.l.l.l.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6d35a2d39ad168d69ad685a6cd6c2d0d9b1b3615a9ad366c2b51b2d935a5b48b64d96c9ad2d691720
  decide +kernel

theorem part_llrlrrrllrllllrlrrlrrll : start.l.l.r.l.r.r.r.l.l.r.l.l.l.l.r.l.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6d4d9b360d5ac6c36b61d30bb45cc9b362e4359cce1b36366c1b3670d5ac6e05d62d9a4d9cc5ce20d7331cb4d61b5ab06cb6474b5ccc4dd21cccd8cda6b35a0d9b19acd630e6cd87686cb6c41369b169b4b66c46d4b66c4dd21b362e99366c5c8d9b1726d2d9b1072da9362d69ad8b435aa66ab99689ada916e93620
  decide +kernel

theorem part_llrlrrrllrllllrlrrlrrlr : start.l.l.r.l.r.r.r.l.l.r.l.l.l.l.r.l.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x73339c5d3a1cb986ce0d673398d96c360d66c6d8e1b38d39d1cc36c1b398d5d3347036c9d661d3a1ace6746c6d8e0d9b34d6c39c0369b0d9b174c6cb6741ab639989cceb1c366c5d31b362d9c41ab998d9731b2d0daba6606ab6b13a5d46ba1acd8e66236719b869ae98da5a6cb406cb3658dc59b62c3569b2b46cd8b4d9b16818d6b3568c6d985b4b6a64d9b1686e64da2dab6361b98472ce65a3665b26b66439ab56835a3573316ccd99a272da90d9726cb646b6635626b8d65a9ccb641b3a337186ae658d996c6b66436ad58365b208
  decide +kernel

theorem part_llrlrrrllrllllrlrrlrrl : start.l.l.r.l.r.r.r.l.l.r.l.l.l.l.r.l.r.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.l.l.r.l.r.r.l.r.r.l (by decide +kernel) part_llrlrrrllrllllrlrrlrrll part_llrlrrrllrllllrlrrlrrlr

theorem part_llrlrrrllrllllrlrrlrrr : start.l.l.r.l.r.r.r.l.l.r.l.l.l.l.r.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1ab998d8e999b38b986399b522e716d4c9b362d43669ab46d8e1b38ba636716ce2361b363a66732e4616b5366c359ccb470e6c6d4c23a666ccb46b64d6cc874d5b2d41ad1aba662d9a6ccd84e5b521b38b98d9b16cc8d6cd1ab135b531acb536696b20db16c8d5d3346ccb635b321cd5b2c1cb904d9b16a6b62d6c46ada2d9b135b486cb6a5366c5a366c5a6b62d9b1074b69368b69b1356cb45ab365a89cb69172daa4da20d9b169ad8b66c46b62d9b136d21b62e99366c5a366c5a6b92d9b1072daa4da2d69ad0d6a96ace65a89cb6a916ba4d886da4cd35cb16cd89ba46e930d69ad1cb4c6d362d69ad00
  decide +kernel

theorem part_llrlrrrllrllllrlrrlrr : start.l.l.r.l.r.r.r.l.l.r.l.l.l.l.r.l.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.l.l.r.l.r.r.l.r.r (by decide +kernel) part_llrlrrrllrllllrlrrlrrl part_llrlrrrllrllllrlrrlrrr

theorem part_llrlrrrllrllllrlrrlr : start.l.l.r.l.r.r.r.l.l.r.l.l.l.l.r.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.l.l.r.l.r.r.l.r (by decide +kernel) part_llrlrrrllrllllrlrrlrl part_llrlrrrllrllllrlrrlrr

theorem part_llrlrrrllrllllrlrrl : start.l.l.r.l.r.r.r.l.l.r.l.l.l.l.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.l.l.r.l.r.r.l (by decide +kernel) part_llrlrrrllrllllrlrrll part_llrlrrrllrllllrlrrlr

theorem part_llrlrrrllrllllrlrrr : start.l.l.r.l.r.r.r.l.l.r.l.l.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1ce2da743997388db18d6cb6356c8d1b5c616ce4d5ccd1c3675309b5a6c4db22d6cd35a3986d9846cd68d96c0e65d3a1b2d91d89b64da2d6a6b4369b16d98da2366cd80d6d26b91cb4e56874e8db49e41b36366c1d38b6a64e5a8d69ad0d9c972ce668d89b4b6a64738ba64e5a0d9b3606d3a3569ad6c43a7474e836c35a6b46b4da5a1b2e94d68d69ad070365b1ab51b4d8da9b4366c6ce0e91ad339c5b389ccb9c41ad6ca7435ad94e81b2e9d0d96c8ec4dad38e61b6685b92d6a6d84e973621b5368b6b391b67211ce35b0d9ce0365d31ab61d89b6636c2e5b26b439c5b5a36c2366c6cd802
  decide +kernel

theorem part_llrlrrrllrllllrlrr : start.l.l.r.l.r.r.r.l.l.r.l.l.l.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.l.l.r.l.r.r (by decide +kernel) part_llrlrrrllrllllrlrrl part_llrlrrrllrllllrlrrr

theorem part_llrlrrrllrllllrlr : start.l.l.r.l.r.r.r.l.l.r.l.l.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.l.l.r.l.r (by decide +kernel) part_llrlrrrllrllllrlrl part_llrlrrrllrllllrlrr

theorem part_llrlrrrllrllllrl : start.l.l.r.l.r.r.r.l.l.r.l.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.l.l.r.l (by decide +kernel) part_llrlrrrllrllllrll part_llrlrrrllrllllrlr

theorem part_llrlrrrllrllllrrl : start.l.l.r.l.r.r.r.l.l.r.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b4cd3a5a7474c2b5a669ad35a35a614d59ab516ae668a3566ad16ad9a29ad8b9435b169ae91ba4c6b4d6c5a35a5a6e9066b4e968e969d0d9b16b4e5a09d334e969d1d30b5a669b362d69845d334e969d1d30ad699a6b4d68e98535672b45ab99a283599b1b34b5a616cb4d996c89ab568b6ac45ab99a2d5ab44e5c89b362d69b0d9b16cd88b6696cc9b362d9b113596c6cd2d6985ab53665b222d699b1b362da616b2d8d9a5ac26ae668b56ad110d6c5ca72e91cba4d86ace56a2d5ccd14d9b16cd88d6c5ca74ba41cb4d8b5a6c356ad16d6272d174b93620
  decide +kernel

theorem part_llrlrrrllrllllrrrl : start.l.l.r.l.r.r.r.l.l.r.l.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1ccd35a71d30b65a6ccb584d66ad1b5622d59ab516ad9a29ad8b943a746e931ccba7419b34b5a6366c5b362274b4d9d22d969b32d6445d334d69d1d30b599a6cd2d6984d66ad1ab56888d59b2d45ad5a26d2e46d62e935a1b32d9366c5b322d9a6ccd614d59b2d45b58a3569b32d916acd96a26d62e904
  decide +kernel

theorem part_llrlrrrllrllllrrrrl : start.l.l.r.l.r.r.r.l.l.r.l.l.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6cd8b5a6b43749b16cd88d96cd1cd32e644d66c6b4d35986cb53665ac835a35a69acc6b4d68d69b06b4d358d9b16b4d06ad668d66cb41b0e5b549b45ad4d686ae5633959b32d44e5b548b96d526c46d535ac38b7193566ccb51b362736b066d4d66b43c226b4d68e5a6366d8c5ad8b4e5a0d9b1b31cb536369b046d8b646b4d68d69ad0dc9b16b4d6c5a0da6c5b362736b0e2b726c435a669b62d35a35a61acb636696cc839682
  decide +kernel

theorem part_llrlrrrllrllllrrrrr : start.l.l.r.l.r.r.r.l.l.r.l.l.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1ad366c5a366c5a72d6c4369b16b4d6c5a0cd69ad1ad369686ba4d8b5a6b418d6c5a6e46da4c6b4d5a35b169b905ad358d698d9b16b4d68235b169ad1ad31ad35b168d6c5a6e905ad35a35a7435a6b46b4e968274cd3a5a7474c2d6669ad358d698436c6c5cb4e65a1b362db1b846ccd96c1d335ab1368b69b1366732d399728c6cd6ac45d336a93688db06ce2d969ad6c439c5b388e366c5b36989ae9362d9b1186b4d6c5a35b169cb5b10e5a9ad1ad35b16838d69ad1ad369686ae94d68d69ad0635b169ba46e931ad3568d6c5a6e9066b4e5a3a5a7435a6b46b4e5a082
  decide +kernel

theorem part_llrlrrrllrllllrrrr : start.l.l.r.l.r.r.r.l.l.r.l.l.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.l.l.r.r.r.r (by decide +kernel) part_llrlrrrllrllllrrrrl part_llrlrrrllrllllrrrrr

theorem part_llrlrrrllrllllrrr : start.l.l.r.l.r.r.r.l.l.r.l.l.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.l.l.r.r.r (by decide +kernel) part_llrlrrrllrllllrrrl part_llrlrrrllrllllrrrr

theorem part_llrlrrrllrllllrr : start.l.l.r.l.r.r.r.l.l.r.l.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.l.l.r.r (by decide +kernel) part_llrlrrrllrllllrrl part_llrlrrrllrllllrrr

theorem part_llrlrrrllrllllr : start.l.l.r.l.r.r.r.l.l.r.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.l.l.r (by decide +kernel) part_llrlrrrllrllllrl part_llrlrrrllrllllrr

theorem part_llrlrrrllrllll : start.l.l.r.l.r.r.r.l.l.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.l.l (by decide +kernel) part_llrlrrrllrlllll part_llrlrrrllrllllr

theorem part_llrlrrrllrlllrl : start.l.l.r.l.r.r.r.l.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1b36352db363627646c6b65b26ad918db2d93a8c1d4e8d8ea746c136596d53a8dad8c9ec50e9c74e08e70d69d68cba646762b5a6b1b35a133a96cd8db098d96b647646cb5a3596c85b8b65a3b2365ad1b2d908e9746c733638b366c761416b4d96c8cd6cd8ec25b569d909ab4e8d5a6cb50b66d5847336365b27645b2ce2098
  decide +kernel

theorem part_llrlrrrllrlllrrl : start.l.l.r.l.r.r.r.l.l.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b65ce26ad9136cb64ec88d9665b32d4e716c89aacb56cb44399c6cb64cb65990ad9b16cc9b38b66c45b36366366c6cd829b32d4e716cc8b665a9b362d9911b32d366c5b322d969b32d91356ad16b5621ce39c36730ad9b1b361b94d8d9b05399ce1b3615b363668d9b1b360a366c5b362738b66c45b362d99366c5b36226ccb539c5b322d996a6cd8b664414dace8a7946cba4d687335656a15ab668ad6cc5395ca3a5c9ac366c6b615b334d9c6cc29aba2b56cd146ae668ad5b3453a572828
  decide +kernel

theorem part_llrlrrrllrlllrrr : start.l.l.r.l.r.r.r.l.l.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1d38f629e50e71cc2d9b1ad856d36366c39c6d360a6b638ae71b361ce39c14738b5a74365ce22d9b16cd89b4d8b66c44e65d386cb9916cd8b5a6366c5b36221ab99ce1ad84db398d9b08e70d6c656d38d9b0e71d3829d8ab9c6cd86ce70504e674e86cd85d32b9c731b39c14d5b3366c28d969ab645b2d3665b226b8b5ab10d6cd8da29b6c651d4ae717326cb9c44d5b2d4d96c88234
  decide +kernel

theorem part_llrlrrrllrlllrr : start.l.l.r.l.r.r.r.l.l.r.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.l.r.r (by decide +kernel) part_llrlrrrllrlllrrl part_llrlrrrllrlllrrr

theorem part_llrlrrrllrlllr : start.l.l.r.l.r.r.r.l.l.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.l.r (by decide +kernel) part_llrlrrrllrlllrl part_llrlrrrllrlllrr

theorem part_llrlrrrllrlll : start.l.l.r.l.r.r.r.l.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.l (by decide +kernel) part_llrlrrrllrllll part_llrlrrrllrlllr

theorem part_llrlrrrllrllrll : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6d2b4e568d59cac367315a6ccd9b0ad46d2b4d7315a0
  decide +kernel

theorem part_llrlrrrllrllrlrllll : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1b35a366c366c6cd8369b46d3683696cd86b66c1b360d69b362d1cb4e5ad886b4e5a369cb41b3369b06b94d68d69ad2d0d672d16d35a0da0b66c6d86cd8d86d16cd8d9b0d9b1b0c9ad368e6366b46ce0cb5a6b46ce1b4d68d9b050d99c9b6361b35a636e0d9b1c366b46cd86d9b01b4b536a366c35a96b49ab5a46b36816cb4d5a366c6d86cd86b583671c9b3636c366c1ada08
  decide +kernel

theorem part_llrlrrrllrllrlrlllr : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1b368d9cc366c6c35ac6b46cd8d982d9b46cd86cd8db06b4da35a6cc135a5b3626d4d5b44734f41ae4d5b362367341ad368d69ad05b362e4d6c5b36235ad26da435c9b362e46cd6b4835a6c6d3608db19b26b45b3638d9c35a26d38b94d9b466d22da7469b368d98710e669d8d8dc1b38d98d9b1b1b36073a8d9b0e670e746cd61b39c0d9ad1b361b36366c1b358d6c366b1b3601752da936c66cc6ad16cd8e3670d6a20
  decide +kernel

theorem part_llrlrrrllrllrlrlll : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.l.l.l (by decide +kernel) part_llrlrrrllrllrlrllll part_llrlrrrllrllrlrlllr

theorem part_llrlrrrllrllrlrllr : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x6e4d9726cd3645b38d93671a6cd08d9d2da43ca6d516cd8356cd8d8d86acd4d5a9ad4359b3605e5359a689b59a9b342d0
  decide +kernel

theorem part_llrlrrrllrllrlrll : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.l.l (by decide +kernel) part_llrlrrrllrllrlrlll part_llrlrrrllrllrlrllr

theorem part_llrlrrrllrllrlrlrlll : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1b4d8
  decide +kernel

theorem part_llrlrrrllrllrlrlrllrl : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6ad36568d5a6cad0d6a6c5b355a0cd9b1ab684d95a6cad1b2b4dc5686cb3658b9b15a6cd8ad066cd8d96b42359b2b46cd5a1b3568d9b066cd8d9b09b62b4da568e569ad0d695a6cd62b51ab4e95a8335a6d1ad35a10d96c9ac66b3626cda2d96732d13716cda238d96d26d2d446cd8d9b0db0cd9a6d1355a6d362b51b365686acb66ad071ad4d68d6b420
  decide +kernel

theorem part_llrlrrrllrllrlrlrllrrl : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1d366c3b1c39b3636c0d7526cd2d9a6ce11b35ad21b68d366c1ad99a6ccd9c0d5a6a6ad35a1ad366c0e6c6b4c3cb1ad368d9b07360d6c6d0366726db0e61b34ce5cc636b368366ccc758366ab646cda1b2d9b00
  decide +kernel

theorem part_llrlrrrllrllrlrlrllrrr : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1baa4d9c6c972e4d99a6b42366b6a4366ea91b360d72d3666cc1ab4d58d5a9ab50d69b36066b59ac3969b09cd969ac6cd833ab460d9b1ac6e3616ae6635a6b1ad36426d8b6a36c5b6239b361b8e11b4e34d9730e6c736135cc732d36717320738d2e5c9b334e684ec71b85ab998d9ac6cd608d6b49b538e5d0d9b1c736107334d9c730d9b0b69d1cc6cda36706c4d7531b174ccd69d1a3235a9b16b3998c9b362da9436719b31ad364d69a1b3636c36c366c1b4cd6c70d69ad0da74731b2d9c1b066cd8b66731b13726d16ae6632036699d33631b5a6d06cd9a63ac1b35a8d9b0d9b1b3606d359ad0f43c63999b19d359ad06d5a38366c5cc9cb36972366c46ad635a4e6ab581cb5366c5cc8da6b58d6900
  decide +kernel

theorem part_llrlrrrllrllrlrlrllrr : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.l.r.l.l.r.r (by decide +kernel) part_llrlrrrllrllrlrlrllrrl part_llrlrrrllrllrlrlrllrrr

theorem part_llrlrrrllrllrlrlrllr : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.l.r.l.l.r (by decide +kernel) part_llrlrrrllrllrlrlrllrl part_llrlrrrllrllrlrlrllrr

theorem part_llrlrrrllrllrlrlrll : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.l.r.l.l (by decide +kernel) part_llrlrrrllrllrlrlrlll part_llrlrrrllrllrlrlrllr

theorem part_llrlrrrllrllrlrlrlrl : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd98d9b0
  decide +kernel

theorem part_llrlrrrllrllrlrlrlrrl : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6ce36365b361b0d9a6b46b4d68dc9b90e5b3a03666cb64db21b3365b26b640ec71b1b31b398d8d9b0e6d1ac6e07339c366c36c6366b5b311b35721b368d9b0738d66b0d9ce00
  decide +kernel

theorem part_llrlrrrllrllrlrlrlrrr : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6b4da369b90e9d1ce8367387360da5ad3589ae4b671b31b38d846b4d6cc5ad371b1b086d9a363672da906d368d5a6ab439c6d3680da7474f321d3a3a741b3636c1b4b66c6cd86cd8ec1396b3636c782366b63a16ad98d9ad1b3609b362da9b34d9b0435b3349ad9a474b666c6cce1396b39b1d820d9b1ab3561b366c0371ae91b33ad0e66cd81b38d6c1ce8d66ac36741cd8e96b4d5a43ad1d9b06cd8ecd80dc6d86cec0d66b1b361acd63581adc936cd88e99acd686b9969ad40e9d1e4ecc839c6cd86ce7039b33616b5369cc46ce62db611ad35a3ad83a5a6b91b3606d8b57331b348dcc5b5366c6cc235b46cd8bb106cd8d68d9b1b3600
  decide +kernel

theorem part_llrlrrrllrllrlrlrlrr : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.l.r.l.r.r (by decide +kernel) part_llrlrrrllrllrlrlrlrrl part_llrlrrrllrllrlrlrlrrr

theorem part_llrlrrrllrllrlrlrlr : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.l.r.l.r (by decide +kernel) part_llrlrrrllrllrlrlrlrl part_llrlrrrllrllrlrlrlrr

theorem part_llrlrrrllrllrlrlrl : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.l.r.l (by decide +kernel) part_llrlrrrllrllrlrlrll part_llrlrrrllrllrlrlrlr

theorem part_llrlrrrllrllrlrlrr : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x72cd9d1cc3751b1c9b366c39b035a6b1aec635a1b2d9358d9b45b36272d90395b38d91cb5a935365aa6a835d986ccda6359a6b4da074d56a836672b4e5ca1b3660e57666c1b638d98ec6cd876381b66721d3ac7671b0386d8db0b69b1355a66cd86d9b066ad68dad08d9b1b1b3619ad3636688d7931ad1b2d2d5a41ad8da0
  decide +kernel

theorem part_llrlrrrllrllrlrlr : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.l.r (by decide +kernel) part_llrlrrrllrllrlrlrl part_llrlrrrllrllrlrlrr

theorem part_llrlrrrllrllrlrl : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.l (by decide +kernel) part_llrlrrrllrllrlrll part_llrlrrrllrllrlrlr

theorem part_llrlrrrllrllrlrrlll : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1ad36968e5a790d69ad1ad2d396832d69ad1ad35a1ad35a35a6b4193969d1c9ad35a35a615ad34d98d69ad1ad30a369c69b2d368e9856b4e3635a6b46cc29aba662b666b4cd1435a6cd8b472d39686b4d68d9cb41b361ae535a35a6b4359cb45b4d68361b362d3a5a35a7435a6b62d1ad2d35a0e35a6b46b4d686b4d68d69ad0616b4d68e6366b46ce0ad69ad1b386cd68d9b053699a74b4da3a615ad38d8d69ad1b30a0
  decide +kernel

theorem part_llrlrrrllrllrlrrllr : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x74b5b13c8b6d464d5b16cd89d35b1174d693a22d6969b691ba4c6cd8b4d6968e5ad89e90713a56cd86da4cb945e9334e969e474c28d5b361d32d45e4cb536b49c5ca26cd8d98d9b1b360b59ab10d696cd89b535b11cd3d06d35a5b362367341b4cd9b05b362d35b168d6b49b690d69b362d1b35ad20d99b309d2d6c4f22db519356c5b36274d6c4672d693a22d6969b691ba4c6cd8b4da5b3623a5ad89e41b44734e2d4d9d16d22da7469b368e619366c6cd874cb66c17932d4db49c5ca20
  decide +kernel

theorem part_llrlrrrllrllrlrrll : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.l.l (by decide +kernel) part_llrlrrrllrllrlrrlll part_llrlrrrllrllrlrrllr

theorem part_llrlrrrllrllrlrrlr : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6cd8d9b5b0366c6c3669b4c2d9b1b35a61b3636c1ccd984d96cd89b535b11cd3d06d365b36235a66d06ce616cd2d35b168d69cda4369b34b46cd6c835b08dba19c996cd98e366326ce2d4d99c5d22da7469b368e6143659b33516ce393666b09b36366c366c6c35a69ad342d9b46cd6986cd8db06ce35a68472d936c66c9b16cd8e3670d88366c6cd86cd8d86cd68d9b0eb46cd81ad8d6939ab583b470d9ad8d691cced035a9ad1ad365a1ad35a366b406b4d68d8d69cb46d05b3636c36c70cb66c6cd86cd8d8535a6b4731b35a367056b4d68d9c366b46cd8286cb36c6e0d9ad31b5a1b6386cda366c366c6cd80d69ab1b1b4b64d96d2366c0b9596cb929b3636c36c6c38b66c6cd86cd8d8640
  decide +kernel

theorem part_llrlrrrllrllrlrrl : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.l (by decide +kernel) part_llrlrrrllrllrlrrll part_llrlrrrllrllrlrrlr

theorem part_llrlrrrllrllrlrrrlll : start.l.l.r.l.r.r.r.l.l.r.l.l.r.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6
  decide +kernel
