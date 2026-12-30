module

public import PeakReview.Proofs.MixM4.Part0115

/-! Mixed root 4, leaves 2277888 through 2297295 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrlrrrllllrlrrrrr : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360b66c6cd86cd8d9b04d9b1b361b36366c16cd8d9b0d9b1b3608d9b1b361b36366c16cd8d9b0d9b1b3609b36367630d9ac6cd682d9b1b361b36366c10d9b1b361ad35a366b416cd8d9b0d9ad1b35826b35a366b435a72e46b4e5c82d9ac6cd61ad35a35a6b411b36366c359ad1b35a0b66c6cd86cd68d9ac135a6b46b35a1ad397235a72e416cd68d9ad0d69cb46b4d6820
  decide +kernel

theorem part_lrrrlrrrllllrlrrrr : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.r.r.r (by decide +kernel) part_lrrrlrrrllllrlrrrrl part_lrrrlrrrllllrlrrrrr

theorem part_lrrrlrrrllllrlrrr : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.r.r (by decide +kernel) part_lrrrlrrrllllrlrrrl part_lrrrlrrrllllrlrrrr

theorem part_lrrrlrrrllllrlrr : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.r (by decide +kernel) part_lrrrlrrrllllrlrrl part_lrrrlrrrllllrlrrr

theorem part_lrrrlrrrllllrlr : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r (by decide +kernel) part_lrrrlrrrllllrlrl part_lrrrlrrrllllrlrr

theorem part_lrrrlrrrllllrl : start.l.r.r.r.l.r.r.r.l.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.r.l (by decide +kernel) part_lrrrlrrrllllrll part_lrrrlrrrllllrlr

theorem part_lrrrlrrrllllrrl : start.l.r.r.r.l.r.r.r.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlrrrllllrrrll : start.l.r.r.r.l.r.r.r.l.l.l.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6b4d68d68d6c9ad0b97272dcc46b91ad2d73135a13655ab4a8d695ab5294e66ce1738d9b1ad826ad9b0b666cd8d9b0472d9c2ec91b3636366c2d9b1b1b3618e55ca85b668b5b3636613a9766688ec968d9b1b1b3619ab668c6cab426ad2ad5951b2ad562ad55a548
  decide +kernel

theorem part_lrrrlrrrllllrrrlrlll : start.l.r.r.r.l.r.r.r.l.l.l.l.r.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1b38b64d9b616e2366c6c5b2d0e716c9b636c2e711b36362e6c736c1ce18365a6e2d1b2d4d686cb4d968d969ce2d9038d9c6ce16cd63666cd826cd2d9b35846cd8d8d9b0b56cc61acd8db0d68cd956a1b2db6139788d5b317235a5b26ad070
  decide +kernel

theorem part_lrrrlrrrllllrrrlrllr : start.l.r.r.r.l.r.r.r.l.l.l.l.r.r.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x6cd8b64e7361cdb05ce2371b85cc9b8d9b0dc6cd82dc6e10e716c9b70db82e711b8d8b64e7361ce6c16cd882d9672e4d686cb5371b85b21b2ce7168d969b38b6418e66cd873366c16d68db358346b9399b360b6a6d99a1a1b36364d9b1b360b5a6d366c18d9c6c96b364c1ccd9b0e66cd82ed1b686366cd873366c16d99a36b35830d9b1b361b36366c16cd9b0d9b360c6cd8d9b0d9b1b360b65a6cd86b366366c1816d6a2dcd44e5c8da99b666c31ccec43669b4d9b05cec31b3364ba60ed1b685b26d99b30b6ccd984ec5d886cd9b0d9cd82f1e1356c9b361acd98d9b06758eb4340d0
  decide +kernel

theorem part_lrrrlrrrllllrrrlrll : start.l.r.r.r.l.r.r.r.l.l.l.l.r.r.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.r.r.r.l.r.l.l (by decide +kernel) part_lrrrlrrrllllrrrlrlll part_lrrrlrrrllllrrrlrllr

theorem part_lrrrlrrrllllrrrlrlr : start.l.r.r.r.l.r.r.r.l.l.l.l.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1b39b0b71366972365a936c6d85ce26cd9b0d9b360ba7861ce639b60b671366c6ce16b20b7169cb1ad2732d39789ae436716c9b2e41b0d6c71b385ad98c6ab51b2ad496b662e63568d5a48d969ab46ca6b4d635914
  decide +kernel

theorem part_lrrrlrrrllllrrrlrl : start.l.r.r.r.l.r.r.r.l.l.l.l.r.r.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.r.r.r.l.r.l (by decide +kernel) part_lrrrlrrrllllrrrlrll part_lrrrlrrrllllrrrlrlr

theorem part_lrrrlrrrllllrrrlrrl : start.l.r.r.r.l.r.r.r.l.l.l.l.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6cb64d96c8e9d1b636c1738ba744365b26cb64738e9d0b9c738439c5b2738b9c46d8db0b9c4d7386b9c178dc21ce2d939c5ce2371b85b26e70dcc2d9b102d96c9b2d91b8b9d135a1b2d9365b239c7385ce2e710738ba744dc5b88d69ae616b4d73826cb690e717389ce2e711b9c37382d7386b9c13726e616e637382063731b61b3619b368b66d847334dc6c366d838d69b186d8db0d9b0cda746d8db06366c6cd86d8db066cd8d9b0e6cc73670306cd8b64d9cd85b8c366d86c66cb439c5b26d8db0b9c46e370d8b9cc739b06cd86066cdb0da6e60cd96c8d6c7339866d23973173369b09ad2d9b35846b92d7311ace366c2d698d56a08
  decide +kernel

theorem part_lrrrlrrrllllrrrlrrr : start.l.r.r.r.l.r.r.r.l.l.l.l.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6cb7135a365b24d97326cb646d36c3726e60b65b48366d85b89ae46cb526d8db0b9c4da76173b08e731ce6c16cd89cb98b5a40cd69b46b496cba4d68d5a9235a6c66b46ad29b2d3568d6514
  decide +kernel

theorem part_lrrrlrrrllllrrrlrr : start.l.r.r.r.l.r.r.r.l.l.l.l.r.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.r.r.r.l.r.r (by decide +kernel) part_lrrrlrrrllllrrrlrrl part_lrrrlrrrllllrrrlrrr

theorem part_lrrrlrrrllllrrrlr : start.l.r.r.r.l.r.r.r.l.l.l.l.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.r.r.r.l.r (by decide +kernel) part_lrrrlrrrllllrrrlrl part_lrrrlrrrllllrrrlrr

theorem part_lrrrlrrrllllrrrl : start.l.r.r.r.l.r.r.r.l.l.l.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.r.r.r.l (by decide +kernel) part_lrrrlrrrllllrrrll part_lrrrlrrrllllrrrlr

theorem part_lrrrlrrrllllrrrrll : start.l.r.r.r.l.r.r.r.l.l.l.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1b4db0e74363564b674e873361ad4d8d853746c6c6d68974e8d8d9a366cd8c6da08d96c95ad923a569b1aad25b36366c35635a49366c6cd86cd8d9b05b363668d6c6cd825b36358d9ad8d6c1b3a740b669b1b363674c11ace366c6c2b599b36366c14d99b363615cb66c6cc2874ae535a8d5a9b0e5c9ccd9c1793b3309cad0d696b51ab4d86b9c35ce0bb31d984f2798574e20b66c6cd86cd8d9b06b4d9b0d69b6074bacc4d748d586cd8cd9b1b360d6c6b61b63b03b31766274b91ab535a81366c6c6ad3616b4ce9d8363566c20
  decide +kernel

theorem part_lrrrlrrrllllrrrrlr : start.l.r.r.r.l.r.r.r.l.l.l.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6cd8d8d936c6cd86b4d82b5a6b61d3a1b1ab26d8ce9d0e71b0d696ad46c13671b256cb648d69b1b25ab4d8d6924db1b361b4da1b636c366c15d8ce9c366c365b1b360d9cc6cd86ad8db026d8d9a366c36c6c6cd82b6671b36361ace36c6d811ab4d5a365b26d0d69ad1ab64d56c82d5a9ad46ad4d9a6cd81b8b7135686b4b5a8d5a6b0d97389b2b9c41366ad1b1ab4d85acd8d8d5a6c20
  decide +kernel

theorem part_lrrrlrrrllllrrrrl : start.l.r.r.r.l.r.r.r.l.l.l.l.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.r.r.r.r.l (by decide +kernel) part_lrrrlrrrllllrrrrll part_lrrrlrrrllllrrrrlr

theorem part_lrrrlrrrllllrrrrrllll : start.l.r.r.r.l.r.r.r.l.l.l.l.r.r.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1e62dce13b317988f317989d2e90e66cd8d85ce35b1ad826cd366c6cd82d99b36366c11b392e66d3684d6c96cd9b1b36082ec5b627662ec4762ec4e974873369b0b66cd84d99b36366c17335a6b42399b4d85b36709b2d9b1b360b66b635a104eccc5d6689b358d9ac1d2e9366c6cd81b334d9b1b360cd99b31b36366c135b3636616b669b308d5b25ab66c6cd82764bb335105d62ecc4d723a5a6cd8d9b0359a6cd366c16cd3669b3609b71ad0b5b36611ab66c6cd0b56cd8d9a13ad3617666c208
  decide +kernel

theorem part_lrrrlrrrllllrrrrrlllr : start.l.r.r.r.l.r.r.r.l.l.l.l.r.r.r.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1d8b6c4e5e23b17989d8bb10d9b3616ce6c26d8b711b35a6d0b99b4da136cd6c16cd9ac20bc5c9cb91d8ba4e97621cdc2db84d96c8d9b385b39c26d6c2e736104e5c9ad1d8bb44d9b1b3606e2dc4e5c8db36616cd9ac2762ed105cb935a3b17626b4365c9ad1b9b0b9b613c5e208
  decide +kernel

theorem part_lrrrlrrrllllrrrrrlll : start.l.r.r.r.l.r.r.r.l.l.l.l.r.r.r.r.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.r.r.r.r.r.l.l.l (by decide +kernel) part_lrrrlrrrllllrrrrrllll part_lrrrlrrrllllrrrrrlllr

theorem part_lrrrlrrrllllrrrrrllr : start.l.r.r.r.l.r.r.r.l.l.l.l.r.r.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6b4d9b1b360d9b1b361b36366c0ec5c9d8bb11d8b93a5d882d69b46b4d9b1b36072e4e5c8e5c9d2e41366c6cd86d9b0d8d9b06cd8d9b0d99b1b3360762ec4e5c8ea5d89b36366c05b366c6cd8366c6cd86b635b03c5c9ad1d2e935a08d9b1a6cd8d9b06cd8d6c36c760762ec4e9748e5a9ad416cd9b1ad836763b039726b46b535a826cd8d9b0d6c6d83b1d874e83969b36366c1ad4d9b1b3602d6c6b61d8ec1d8e8e61ad36366cd8c10
  decide +kernel

theorem part_lrrrlrrrllllrrrrrll : start.l.r.r.r.l.r.r.r.l.l.l.l.r.r.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.r.r.r.r.r.l.l (by decide +kernel) part_lrrrlrrrllllrrrrrlll part_lrrrlrrrllllrrrrrllr

theorem part_lrrrlrrrllllrrrrrlrl : start.l.r.r.r.l.r.r.r.l.l.l.l.r.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1ae4b5b384e975a23725c8d9c6c96c92dce16b9c2762ec46e62dce13ac5d9a21cd8d66c2e71acd9a1366cd85ce6c23666c9ce366c16d36b360c13a5b689b34d9b06d4b46b4b926768bb139723b33516d66cc26cd68d9ad039cd85cdb09d8b711acd92d69b33613696d9b0823725ae709d2eb3611d2d1ccd92d6c925b354d9b2b43669b360d9a6d8d0d66c974c48
  decide +kernel

theorem part_lrrrlrrrllllrrrrrlrr : start.l.r.r.r.l.r.r.r.l.l.l.l.r.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1b35a366b4366c6cd8366c6cd86cd8d8d8d9b035cc5ae709b662db3611b4b7313a5e620b9726cd8d9b06cd8d9b0d9b1b3606e70b7384ecd85b9c237385b9c2766c2f3104d9b1b361b36366c36366c6cd86c1b636366c366c6c6cd86cd8d9a3606d99a2db33661366ad1b356a0ea5d9989b34d9ac05b36366c36cd86c6cd8366c6cd86cd8d9c363669b1b036cd616d9ac2762ec476668bacd1366cb46cd5808d9a6cd86cd366c1ad35a1ad2e925b3634d9b1b360d9b1b361ad8d6c0dcc5b9c27662f311aba535a826cd366c36669b38d835a6d0e9692d9b1b361b36366c1ad8d6c3b1d81d2e9366c6cd835a9b34d9b010
  decide +kernel

theorem part_lrrrlrrrllllrrrrrlr : start.l.r.r.r.l.r.r.r.l.l.l.l.r.r.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.r.r.r.r.r.l.r (by decide +kernel) part_lrrrlrrrllllrrrrrlrl part_lrrrlrrrllllrrrrrlrr

theorem part_lrrrlrrrllllrrrrrl : start.l.r.r.r.l.r.r.r.l.l.l.l.r.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.r.r.r.r.r.l (by decide +kernel) part_lrrrlrrrllllrrrrrll part_lrrrlrrrllllrrrrrlr

theorem part_lrrrlrrrllllrrrrrrl : start.l.r.r.r.l.r.r.r.l.l.l.l.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360b66c6cd86cd8d9b04d9b1b366c6cd81ad35a35a6b416cd8d9b0d69ad1acd682366c6cd86cd8d9b05b36366c366c6cd826cd9b1b360d9b3635b035a6b46b535a82d9b1b35b186b4d68d6a6b504366b46cd61ad3968d69ad05b36366c35a6b46b4d6826b4e5c8d69cb90db16d89b5a2dce11b62ec4db345b9c20b5a6b46b4d6872e4db16d88e5c9b62db1046cd68d9ad0d69ad1ad35a0b66c6cd86b4d68d69ad04d69cb91ad39721b4b6c4d6cc5b9c235c9b2dcc416b4d68d69ad0e5c9b58b6c472e4db16d8820
  decide +kernel

theorem part_lrrrlrrrllllrrrrrrr : start.l.r.r.r.l.r.r.r.l.l.l.l.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1b36366c359ad1ad42d9b1b361b35a366b4135a6cd8d9b06cd8d9b0d9b1b36072e4e9762365b216b35a359b36366c0d69cb91ad397208d9b1b1b496cd8d9b0d9ad1b36826b53669b360d9a6b435a4b5a6cd8d9b06b366c6cd81ad3972356a6b9410d69ad1b46b49acd68d9ad0d97389b2d905ae4d748d68d9724d69cb91ad39721b62db135ce16e708d9d173b0826ad93635a4b5a6b91ad1ae490
  decide +kernel

theorem part_lrrrlrrrllllrrrrrr : start.l.r.r.r.l.r.r.r.l.l.l.l.r.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.r.r.r.r.r.r (by decide +kernel) part_lrrrlrrrllllrrrrrrl part_lrrrlrrrllllrrrrrrr

theorem part_lrrrlrrrllllrrrrr : start.l.r.r.r.l.r.r.r.l.l.l.l.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.r.r.r.r.r (by decide +kernel) part_lrrrlrrrllllrrrrrl part_lrrrlrrrllllrrrrrr

theorem part_lrrrlrrrllllrrrr : start.l.r.r.r.l.r.r.r.l.l.l.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.r.r.r.r (by decide +kernel) part_lrrrlrrrllllrrrrl part_lrrrlrrrllllrrrrr

theorem part_lrrrlrrrllllrrr : start.l.r.r.r.l.r.r.r.l.l.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.r.r.r (by decide +kernel) part_lrrrlrrrllllrrrl part_lrrrlrrrllllrrrr

theorem part_lrrrlrrrllllrr : start.l.r.r.r.l.r.r.r.l.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.r.r (by decide +kernel) part_lrrrlrrrllllrrl part_lrrrlrrrllllrrr

theorem part_lrrrlrrrllllr : start.l.r.r.r.l.r.r.r.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l.r (by decide +kernel) part_lrrrlrrrllllrl part_lrrrlrrrllllrr

theorem part_lrrrlrrrllll : start.l.r.r.r.l.r.r.r.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.l (by decide +kernel) part_lrrrlrrrlllll part_lrrrlrrrllllr

theorem part_lrrrlrrrlllrlllll : start.l.r.r.r.l.r.r.r.l.l.l.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlrrrlllrllllrl : start.l.r.r.r.l.r.r.r.l.l.l.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6cd366c366c6cd82d99b346cd8d9b04d69b336616cd66cc2366c6cd86cd8d9b05b363668d9b1b3609ad3666cc2d9b336610d9b1b361b36366c1b34d9b0db3606cd63666cd0e6a6b36605b36366c366c6cd82d9b1b361b36366c13666cc6cd8d9b05b3366366c6cd820d9ac6ccd9a16cd6359b309b68b6d11b3366366c6cd82d99b31b36366c135ab516d6886b3668db360d9b31b0e6d873702d9b1b361b36366c1b36366c36cd81ad3666cc359acd9810
  decide +kernel

theorem part_lrrrlrrrlllrllllrr : start.l.r.r.r.l.r.r.r.l.l.l.r.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1b36366c366c6cd8366c6cd86d9b0366c6cd86cd8d9b06cd366c366c6cd80b66c6cd86cd8d9b05b36366c366c6cd826cd8d9b0d9b1b360b66c6cd86cd8d9b04366c6cd86d1b66c361b36366c366c6cd8366c6cd86cd8d9b016cd8d9b0e5ac8d9b1b361ad90d9b1b361b36366c1b36366c366c6cd808d9b1b361b66c1b36366c361acd98d9a6cd8366cc6ccd9a05b36366c366c6cd8366c6cd86d9b0366c6cd86cd8d9b06cd8d9b0d9b1b36026d9b0d8d9b0d99b346cd8d9b06b3668d82d9b1b361b46d9b0da1b36366c366c6cd8366c6cd86d9b010
  decide +kernel

theorem part_lrrrlrrrlllrllllr : start.l.r.r.r.l.r.r.r.l.l.l.r.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.r.l.l.l.l.r (by decide +kernel) part_lrrrlrrrlllrllllrl part_lrrrlrrrlllrllllrr

theorem part_lrrrlrrrlllrllll : start.l.r.r.r.l.r.r.r.l.l.l.r.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.r.l.l.l.l (by decide +kernel) part_lrrrlrrrlllrlllll part_lrrrlrrrlllrllllr

theorem part_lrrrlrrrlllrlllr : start.l.r.r.r.l.r.r.r.l.l.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1b36636cd8366b1b0e6e1b60b669b361b36366c1b34d9b0db3606cd8d66cc36c6cd98136cd1b1b361b366c39b605b36366c3636cd86c366b1b336686cd63666cd0236c6c6d8d86e385acd98db360d66cc6c39b61cdb026cd8d9b0db1b82db346c6cd86e366b0d9b6043716e272d1b6366cc2dc6cd6139b85b88736c36c362d9ac6b36686d8d66cc1b6370472d358e6e16e272d0dc71a5cdb0e6c39882
  decide +kernel

theorem part_lrrrlrrrlllrlll : start.l.r.r.r.l.r.r.r.l.l.l.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.r.l.l.l (by decide +kernel) part_lrrrlrrrlllrllll part_lrrrlrrrlllrlllr

theorem part_lrrrlrrrlllrllrll : start.l.r.r.r.l.r.r.r.l.l.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlrrrlllrllrlrl : start.l.r.r.r.l.r.r.r.l.l.l.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6b4d99b30b5a6ccd984ec5c8d66b1b336616b4d99b309d8b90d9a6cd1b36366c16ccd98d9b1b3609b365b22d6ad446cd3668d9b1b360b666cc6cd8d9b04d9b33645b356a20d9acd616d689ac6cd66b0b66b44d61b3358d9a6cd0b59ac6ccd984ec5d88d99b31b3636685acd63669b309b62ec40
  decide +kernel

theorem part_lrrrlrrrlllrllrlrr : start.l.r.r.r.l.r.r.r.l.l.l.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360b66c6cd86cd8d9b04d9b1b361b36366c16cd8d9b0d9b1b3608d9b1b361b3635a6c16cd8d9b0d9b1acd826cd8d9b0d9b1b360b66c6cd86cd8d9b04366c6cd86cd8d9b06cd8d9b0da1b36366c366c6cd8366c6cd86cd8d9b016cd8d69b0d9b1ad360d9b1b361b36359b0366c6cd86cd8d9b06cd8d9b0d9b1b3602366c6cd86cd8d9b05b36366c366c6cd826ccd98d9b1b360b666cc6cd8d9b046cd8d9b0d9b1b360b66c6cd86cd8d9b04d99b31b36366c16ccd98d9b1b36086cd8d9b0d8d9b1b361b0d9a6cd86cd8d9b06ccd9a366c6cd80b66c6cd86cd8d9b06cd8d9b0d721b36366c366c6cd8366c6cd86cd8d9b010
  decide +kernel

theorem part_lrrrlrrrlllrllrlr : start.l.r.r.r.l.r.r.r.l.l.l.r.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.r.l.l.r.l.r (by decide +kernel) part_lrrrlrrrlllrllrlrl part_lrrrlrrrlllrllrlrr

theorem part_lrrrlrrrlllrllrl : start.l.r.r.r.l.r.r.r.l.l.l.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.r.l.l.r.l (by decide +kernel) part_lrrrlrrrlllrllrll part_lrrrlrrrlllrllrlr

theorem part_lrrrlrrrlllrllrr : start.l.r.r.r.l.r.r.r.l.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6b3668d9a6cd82d66cc6ccd9a136c6cd616e366b08d9b1b361b36366c16cd8d9b0d9b1b3609b33668d9b1b360b59b346cd366c10d99b346d9b06ccd9a361b6366b0d9cd816cd8d9b0d9b1b360d9b1b361b0d66cd1b34d9b06cd98d99b3408d9b1acd986d8dac1b8dc16ccd9a366c6cd82d99b346cd366c1366b1acd985b6366b086cd63636b1b0db1b82d9a6cd86c6cd366c361b6366cc36c6cd60439b85b89cb46b4d66cc2d9b3584e5a1cdb0b9b84dc5c8d9b31b3366c16cd6359b3426cd6a2db441cb93636d16d89b0dc5c9ad1b8d9ac2e6d84f17202
  decide +kernel

theorem part_lrrrlrrrlllrllr : start.l.r.r.r.l.r.r.r.l.l.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.r.l.l.r (by decide +kernel) part_lrrrlrrrlllrllrl part_lrrrlrrrlllrllrr

theorem part_lrrrlrrrlllrll : start.l.r.r.r.l.r.r.r.l.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.r.l.l (by decide +kernel) part_lrrrlrrrlllrlll part_lrrrlrrrlllrllr

theorem part_lrrrlrrrlllrlrlll : start.l.r.r.r.l.r.r.r.l.l.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlrrrlllrlrllrl : start.l.r.r.r.l.r.r.r.l.l.l.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1b36366c366c6c2d9b1b361b36366c1366c6cd86cd8d85b34d9a366c6cd82366c6c6b26cd8d9b0d59b2c16cd36364d99b31b36366c08d9b1b26cd8d9b05b3636364d9b1b361b3609acd8d92d9b1b24366c6cd86cd8d9b05b36366c366c6cd826ccd98d9b1b360b666cc6cd366846cd8d9b0d9b1acd82d9b1b361b36366c13666cc6cd8d9b05b3366366c6cd086cd8d9b0d9b1b360d9b1b361b66c0d9b1b361b36366c1b34d9a366c6cd80b66c6cd86cd8d585b36366c366c6cd826cd8d9b0d9b1b0b66c6cd86cd8d9b040
  decide +kernel

theorem part_lrrrlrrrlllrlrllrr : start.l.r.r.r.l.r.r.r.l.l.l.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6cd8d69b0d9b1b2d0b66c6cd86cd8d66c1366c6cd86cd8d616cd8d9b0d9b1b3608d96c9b2d1ad26cb536716c8d96a6cd8b6416b4d8d68d64d9b1ad3586ad365a82366c6a6cd6396b21b36364d9b1b3605b2d35a365359ac6c88d9b1b361b36366c1b36366c35c86cd8d9b0d9b1b360d9b1b361b36366c05acd8d69ad0d69b1cb935a0d9b1ad361b3635a6b40d9b1acd86cd8d69b06cd8d9b0d9b1b36026cd8d9b0d6c8db361ae4366c6cd86cd8d9b06cd8d9b0db3602d66c6b4d686ccb66c46cd8d69b0d65b3486cd8d9b0d9b1ab4366c6cd86cd8d9b010
  decide +kernel

theorem part_lrrrlrrrlllrlrllr : start.l.r.r.r.l.r.r.r.l.l.l.r.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.r.l.r.l.l.r (by decide +kernel) part_lrrrlrrrlllrlrllrl part_lrrrlrrrlllrlrllrr

theorem part_lrrrlrrrlllrlrll : start.l.r.r.r.l.r.r.r.l.l.l.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.r.l.r.l.l (by decide +kernel) part_lrrrlrrrlllrlrlll part_lrrrlrrrlllrlrllr

theorem part_lrrrlrrrlllrlrlrl : start.l.r.r.r.l.r.r.r.l.l.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlrrrlllrlrlrrl : start.l.r.r.r.l.r.r.r.l.l.l.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1acd9a3669b360b59b31b34d9b04e6b1acd9a16d8d9ac2366c6cd86cd8d9b05b36366c366c6cd826cd3668d9b1b360b666cc6cd8d9b043669b361b36366c1b33668db360736359b34371b35816cd8d9b0d9b1b0b66c6cd86cd8d9b04d9b1b361b363616cd366c366c6cd820e6c6b36616d8d9ac2736c2dc46cd366c366c6cd82d66cd1b34d9b04d9b31b336685cd4d66cc21b358db3439b1b0e6e1b82d9a6cd86cd8d9b06ccd9b0db3606cd6359b3436c6cd9810
  decide +kernel

theorem part_lrrrlrrrlllrlrlrrr : start.l.r.r.r.l.r.r.r.l.l.l.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360d9b1b361b66c0d99b361b36366c1acd9a3669b3602d9b1b361b36366c16cd8d9b0d9b1b3609b36366c366c6cd82d9b1b361b36366c10d9b1b361b1b66c361b34d9b0d9b1b360d99b361b66c05b36366c36366c6cd86d0d9b1b361b36361b36366c366c6cd808d9b1b361b66c1b34d9b0d86cd6359b3439b1acd9816cd8d9b0d9b1b360d9b1b361b66c0d9a6cd86cd8d9b06ccd9a366c6cd809b66c36366c359b31b34d9b06cd6360b66c6cd86c6d9b0d86cd8d9b0d9b1b360d9a6cd86d9b010
  decide +kernel

theorem part_lrrrlrrrlllrlrlrr : start.l.r.r.r.l.r.r.r.l.l.l.r.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.r.l.r.l.r.r (by decide +kernel) part_lrrrlrrrlllrlrlrrl part_lrrrlrrrlllrlrlrrr

theorem part_lrrrlrrrlllrlrlr : start.l.r.r.r.l.r.r.r.l.l.l.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.r.l.r.l.r (by decide +kernel) part_lrrrlrrrlllrlrlrl part_lrrrlrrrlllrlrlrr

theorem part_lrrrlrrrlllrlrl : start.l.r.r.r.l.r.r.r.l.l.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.l.r.l.r.l (by decide +kernel) part_lrrrlrrrlllrlrll part_lrrrlrrrlllrlrlr

theorem part_lrrrlrrrlllrlrrll : start.l.r.r.r.l.r.r.r.l.l.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlrrrlllrlrrlrl : start.l.r.r.r.l.r.r.r.l.l.l.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360b66c6cd86cd8d9b04d5a9b336616b4d99b308d9b1b361b36366c16cd8d9b0d9b1b3609b2d93666cc2d5a9b336610d9b1b361b36359b05b36366c366c6cd826cd3668d9b1b360b666cc6cd8d9b046cd8d9b0d69b1ab0b66c6cd86cd8d9b04d9a6cd1b363616ccd98d9b1b36083669b346cd8d9b05b3366366c6cd826cd5a8b6b446cd3668d9b1b360b666cc6cd8d9b04d9b2d916cd5a886cd8d9b0d9b1b360b66c6cd86cd8d9b04d99b31b34d9a16ad4d99b308d9b1b361b36366c16cd8d9b0d9b1b3609b33663669b342d96a6ccd9840
  decide +kernel

theorem part_lrrrlrrrlllrlrrlrrl : start.l.r.r.r.l.r.r.r.l.l.l.r.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1ad360b66c6cd86cd8d9b04d9b1b361b36366c16cd8d9b0d9b1b3608e5a6c72e4d872e4d68db45b626b416b4d8d69b0d69ad1b8b935a09b36366c366c6cd82d9b1b361b36366c10d9b1b361b2d66c1b36366c396c86cd8d9b0d9b1b360d9b1b361b36366c05ad35a3716e272e439726b47370b6c4dc5b20d69b1cb935a1b34b716c9cb40d9b1b361acd8e5a6c1b36366c366c6b4d808
  decide +kernel
