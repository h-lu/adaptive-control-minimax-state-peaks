module

public import PeakReview.Proofs.MixM4.Part0078

/-! Mixed root 4, leaves 1551508 through 1571440 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrlllllllllrrrrrlrrrl : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d8db361b0da66cd8d9b06ccd36cd80d99b66c1b3361d9b1b0ecd3603ccd1ec1b5b0bb074d9d383a9b3981b8ea5d0dad1b03668d9b1b46cd6366c0e6a6cd8d8d8db1b06cd8cd6cd8d86b606b62ec35b170ec9b361d98e0ea59d8b1b5b0d6066d38d9b1b36036cd8d986b66c6cc1d3a8753a8c6da6c730e9b360d9b1b361d8d9b06cd8d9b0e60d9b1b1b1b36366c361b4b66c36669b36366c01b36398e66cd8d9b01ab66c6cd0d99b0ecc766683b31d986c36cd874e1b36366c398db361cc1e358d9b1b1b1b34d8d80d99b66c6b600
  decide +kernel

theorem part_lrrrlllllllllrrrrrlrrrrl : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.r.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6cd8d98ec6cd8366c6cd8763835b36366c1acd9b1b360359b36366c1b33366c6cd81d698eccd039b8dc1d8f06d9a6cd86c36b36636074e6cd8763b03ac6ce70366c6cd875a3ac1b36366c39d80356a6b51b4d86b6368d9b1b360366c6cd87386d9b0e61ad3366c6cd836669b66c06ccd36cd8366c6b1b0ecd8da1b66c6cc07638db45c36cd86d9b03a78758f0766c6c36cd806ce363666cd8d9b00
  decide +kernel

theorem part_lrrrlllllllllrrrrrlrrrrr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.r.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x738e9c3738e6361cdc6c0db8d87366c1b36366c398d9b1b361cc0da6c5b61b38b706b5a6b60dc6e0d9b3366c1d81b36c2db8366c5b60ecd874e3b1e607666c3b7003670d9b1b361b358d9ad03b1678b1cd9b0e70738e9c3ad86e072b8d58d9b1ad8d9b0746b366c6cd83836716c6ce2e1ad9b1ad0f835b363661c069b635b0d6c6cd80
  decide +kernel

theorem part_lrrrlllllllllrrrrrlrrrr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.r.r.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.r.r.l.r.r.r.r (by decide +kernel) part_lrrrlllllllllrrrrrlrrrrl part_lrrrlllllllllrrrrrlrrrrr

theorem part_lrrrlllllllllrrrrrlrrr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.r.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.r.r.l.r.r.r (by decide +kernel) part_lrrrlllllllllrrrrrlrrrl part_lrrrlllllllllrrrrrlrrrr

theorem part_lrrrlllllllllrrrrrlrr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.r.r.l.r.r (by decide +kernel) part_lrrrlllllllllrrrrrlrrl part_lrrrlllllllllrrrrrlrrr

theorem part_lrrrlllllllllrrrrrlr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.r.r.l.r (by decide +kernel) part_lrrrlllllllllrrrrrlrl part_lrrrlllllllllrrrrrlrr

theorem part_lrrrlllllllllrrrrrl : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.r.r.l (by decide +kernel) part_lrrrlllllllllrrrrrll part_lrrrlllllllllrrrrrlr

theorem part_lrrrlllllllllrrrrrrl : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b36366c366d82e786e1366cb51b36c5b21b35a36738b416cd8d9b0d6c6cd82399d3b0d68dc6c0d9b1b361b36366c16e1b36366c36c6cd82e1aad4d66a356a6ad4367386ccd66b02e5d3b0366ad1ab53561b36367305e700e71b16e3626b63674e0e6d82db1ad873846b37385c878ed0e70b9e1b84e674e8738e9d06b98d9d3a05b39c399ce0db1ae608db19adb0e9748dd1ae4034
  decide +kernel

theorem part_lrrrlllllllllrrrrrrr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1b36366ad0d9b1b3982db8366c6cd86b6366c170d59aa78b365878b36539c74b0738d71b0d66b1cae395c0674e8db1b606acd59a8d56a9e2ce58399ce1ce359c0b9c74e80d9ab51ab5395a86ce6366ce05b8e741b36366ad4366c6cd82db81cb39636cd872c359cb1cd0e566ac6cce71b0e3665c1aacd9963a71b62e0336c6d1ad8d9ac0e56a72ce5872ce539a86ce3566b0e566ac6b8b8d65819d38db1b600d731b39c1cdb05e3d0e709d38f2743a74793a0d9d4e874e3aa7502e674e8738e9d06b98d9d3a0473638e5ad61b62db11aec397481cce70e70e70bb61b5b078f413a746e362db606b4d5ac1d3b23a741738e9d0e71ab6c35b03a6764e874e8f279023969b61b35a368e5c8db1ad8762db100d98
  decide +kernel

theorem part_lrrrlllllllllrrrrrr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r (by decide +kernel) part_lrrrlllllllllrrrrrrl part_lrrrlllllllllrrrrrrr

theorem part_lrrrlllllllllrrrrr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.r.r (by decide +kernel) part_lrrrlllllllllrrrrrl part_lrrrlllllllllrrrrrr

theorem part_lrrrlllllllllrrrr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.r (by decide +kernel) part_lrrrlllllllllrrrrl part_lrrrlllllllllrrrrr

theorem part_lrrrlllllllllrrr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r (by decide +kernel) part_lrrrlllllllllrrrl part_lrrrlllllllllrrrr

theorem part_lrrrlllllllllrr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r (by decide +kernel) part_lrrrlllllllllrrl part_lrrrlllllllllrrr

theorem part_lrrrlllllllllr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l.r (by decide +kernel) part_lrrrlllllllllrl part_lrrrlllllllllrr

theorem part_lrrrlllllllll : start.l.r.r.r.l.l.l.l.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l (by decide +kernel) part_lrrrllllllllll part_lrrrlllllllllr

theorem part_lrrrllllllllrlll : start.l.r.r.r.l.l.l.l.l.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrllllllllrllrl : start.l.r.r.r.l.l.l.l.l.l.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6cd8d69ad0d6a2d6c9b44d9b1ad361b4d9b05ad366c36b42355a6ab46d68e2bb194d6cd8715b63286cd2d66b1b416cd8b95a6ac74365b362272ad358d69d15b38a6b0d69ad1cab4d68335a6b1aad4d686cd8d69ac10
  decide +kernel

theorem part_lrrrllllllllrllrr : start.l.r.r.r.l.l.l.l.l.l.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6ad358db1c572a6d38b990d69ad1ab4d5a0b5a6b46ab4d5686cd8d69ad04d66c72d361b363569b069b36359b0d9b1ad3608d9b1b361b366c15acd9b0db0a6b4d9b30cd69b5861b36366c366c6cd8338d9b1b361b36366c16366ccd986cd86cd99b30c1b58e2b9536b4715d328d9b1b361b366c166b4d9b0dad0a6cd8d9b0d66cd82cd99b31b58506ce1b5a38ada65369b467328d9b1b361acd9b059b33668d6cc29b35a8cd9b1439569cab46cd9b0e8adb1c535a9d15b38a0c733936c6d8399a6d8ec0d9b467389b1b35a3366c6360d9c35a6c6b4ec7606ad363716a6c10
  decide +kernel

theorem part_lrrrllllllllrllr : start.l.r.r.r.l.l.l.l.l.l.l.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.r.l.l.r (by decide +kernel) part_lrrrllllllllrllrl part_lrrrllllllllrllrr

theorem part_lrrrllllllllrll : start.l.r.r.r.l.l.l.l.l.l.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.r.l.l (by decide +kernel) part_lrrrllllllllrlll part_lrrrllllllllrllr

theorem part_lrrrllllllllrlrl : start.l.r.r.r.l.l.l.l.l.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrllllllllrlrrlll : start.l.r.r.r.l.l.l.l.l.l.l.l.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1b36366c366c6cd8335a6cd86cd9b06365a9b33661ce1ab4d6c8c366c6cd86cd8d69b072c6cd8d9b0d9b1acd8361ab4d99b30d9b0d66cb646e036d1c59ca9b36636b4336a711b3636362d35a6cd86d6858d9a69b3466cb64d99b30c0da9c36b4715d2a6d368b711b36366c366c6cd833666cc6d9858d9ad466cd886ab4e55a36cd871676329ad3a2b9941c8
  decide +kernel

theorem part_lrrrllllllllrlrrllr : start.l.r.r.r.l.l.l.l.l.l.l.l.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1ad366c36c2cd9b361c5366c6cd86d9b059b366c3b0a359b1b3636686cd8e71ce069e3d06cd8d69ac35a6cd82e1acd8d69ad0d9b1ccd60e4f1e8366c6b4d61b36366c1703959aa7632ce546b4d8cb366cd8716366c6c7169b366c36c2c0f136c715ca9b638ae546cd8d9b0d9b360b366cd86d858d9b1b361b366c166b4d9b0dad0b06b4d5a36c659ca9b5a38b395068
  decide +kernel

theorem part_lrrrllllllllrlrrll : start.l.r.r.r.l.l.l.l.l.l.l.l.r.l.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.r.l.r.r.l.l (by decide +kernel) part_lrrrllllllllrlrrlll part_lrrrllllllllrlrrllr

theorem part_lrrrllllllllrlrrlr : start.l.r.r.r.l.l.l.l.l.l.l.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1ad35a3956a9d8cae54359ac6b4d682d66b46b4d5a1ad8d66b04d69ac6d68e2e7136a719cc86b3635a72b416b4d8d5a6ad0d9b1ad35a08
  decide +kernel

theorem part_lrrrllllllllrlrrl : start.l.r.r.r.l.l.l.l.l.l.l.l.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.r.l.r.r.l (by decide +kernel) part_lrrrllllllllrlrrll part_lrrrllllllllrlrrlr

theorem part_lrrrllllllllrlrrrll : start.l.r.r.r.l.l.l.l.l.l.l.l.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d5a8db361ab50d69b33661b3666c8366c6cd86ad9b06cd8d9b0d686cd99b2366cb640d5a9b3636686cd86ad3669b30d9b07633a46b4d9a763b0c366c35a6ccd986cd836cd1ad1b3603669b361ab660ec674c6cdb236c1b363668d68db346b436ad46d681ad359b30d9c35a6d4635a366ccd986cd86cd99b30c6b41ab58da0
  decide +kernel

theorem part_lrrrllllllllrlrrrlrl : start.l.r.r.r.l.l.l.l.l.l.l.l.r.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd8d9ce0d9b1b360e58d9b1b361b36366c18d69b33661b361ad3666cc366c0d66c6cd87386b6b0d6c361b3639c6c1acd8f06ce70d9b1b361b0d9b1b360d5c1acd99ce30da6c359b33661b360366c6cd86b66c166cd9b0db0a6cd8d9b0d69b360cd9b361b6146cd8d69b0d9b1b35839370d9b1ad361b36366c198d9b1b361b36359b072c6cd8d9b0d9b1b360d0369b46e0
  decide +kernel

theorem part_lrrrllllllllrlrrrlrr : start.l.r.r.r.l.l.l.l.l.l.l.l.r.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6d8db0d8db586b61b8366c6cda6c6cd80d6b49b4366c6cd8d9b0e706cd8d9b076330d69b8f0d8db1b61b06cd8d9b0da1b2d366c6cd0db346c0db33646b666cc1b1d63b2d0c74e366c6c6b4d8366c6cd86c6d9b0d86b66c6b435b6601b363359b1a35a71b3635a06cdb30d66c370db33646d99b306c399b1d8e359b1b3603666cc6cd9a06b36c6d86c758ec30d9b1b361ad0d69b636c363b1d8686ccd9a360366c6d361b36366c19c6cd8d9b0d69b360b1b3636763c0d9b1b360e58d9b1b361b36366c186cd398d9b1d8e0d66b4738cd8e69c836b61c36b474d6c0d69b1b34e706cd8d69ad07631e3b40d9d3a1acd8d66c39c1b3639c6c1ad63a36d06ce70d9cc366c6cd8369c780366c6cd86cd6c0
  decide +kernel

theorem part_lrrrllllllllrlrrrlr : start.l.r.r.r.l.l.l.l.l.l.l.l.r.l.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.r.l.r.r.r.l.r (by decide +kernel) part_lrrrllllllllrlrrrlrl part_lrrrllllllllrlrrrlrr

theorem part_lrrrllllllllrlrrrl : start.l.r.r.r.l.l.l.l.l.l.l.l.r.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.r.l.r.r.r.l (by decide +kernel) part_lrrrllllllllrlrrrll part_lrrrllllllllrlrrrlr

theorem part_lrrrllllllllrlrrrr : start.l.r.r.r.l.l.l.l.l.l.l.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6cd98dad0cdac6d8639b61c9cda30d9b1b361b36366c1b361b34d9b0d9b1b360c6cd66cc366cd86c369acd986ce03956a9b638b991ad366c36c2b5b34714d9a6cd86cd9b066cd9b0db0c0db4636c7172a738b946cd366c366cd83366cd86d85369b3661cc6d36c341ad35a36c6572a6d8e2e541c8e6726ad4d8d5a6c1da39c3b18d5a6d986b4d81ce2e535a36c6cd98731b636c347633c41b58e1ad363c678c6cd8d9b0359ac6d38ce64e5a0e90
  decide +kernel

theorem part_lrrrllllllllrlrrr : start.l.r.r.r.l.l.l.l.l.l.l.l.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.r.l.r.r.r (by decide +kernel) part_lrrrllllllllrlrrrl part_lrrrllllllllrlrrrr

theorem part_lrrrllllllllrlrr : start.l.r.r.r.l.l.l.l.l.l.l.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.r.l.r.r (by decide +kernel) part_lrrrllllllllrlrrl part_lrrrllllllllrlrrr

theorem part_lrrrllllllllrlr : start.l.r.r.r.l.l.l.l.l.l.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.r.l.r (by decide +kernel) part_lrrrllllllllrlrl part_lrrrllllllllrlrr

theorem part_lrrrllllllllrl : start.l.r.r.r.l.l.l.l.l.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.r.l (by decide +kernel) part_lrrrllllllllrll part_lrrrllllllllrlr

theorem part_lrrrllllllllrrl : start.l.r.r.r.l.l.l.l.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6d2d72b474396d22e6d46e163569ab46d8e2b9536c715ca86b4b66c616b4b566c4d96b622395a6ce2e51b61b38b94e6d1b16e36235b6306d5a3a359b32e51ad816ae568d66e362d0d9b5682e46cd8d9b0d9ad82b66b61b85366c6cd86cd9b056cd9b0db0a366c6cd86cd8d9b05c6cd8d9b0da6b60b1b3635a6c366c6cd60b6366c6cd86cd8d9b05836c71729d32e51b46d8d9b0e6d0b71b13669b361b5a16cd9b0db08d738c0cdc71729b638b94746d35b0db0b71b1366c6cd86cd9b05b366c36c235ce306acd638d9c5ca6d8e2e991b418371c572a6ad6935a2db1c51b4d6ad0dc3c4b71b16366c71b38b94db19728d6c1ad2d9b185ad8e569cad0e6d83482
  decide +kernel

theorem part_lrrrllllllllrrrl : start.l.r.r.r.l.l.l.l.l.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrllllllllrrrrl : start.l.r.r.r.l.l.l.l.l.l.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1ad8d5a6ac39b434b9b61b85366c5ab4d58e86cb66c45acb66c70d6c88d95a6ce2d991b8e2e4e76c1b85bc3621ad8d69ab941b4d9b0ed816b395a8d69b38b664366d6836d8709ad9b0e2d9c4dad1c5b6388d6c366c738d9c1b366c1736d0d89b363671ae0d69b360b66c733986cd9b046b39683566ac6d1b2b664db15b632366b03395ca72b51b46e362d9c4d9b361b616b66c388d9ac1b362e5729cad46d810
  decide +kernel

theorem part_lrrrllllllllrrrrrlll : start.l.r.r.r.l.l.l.l.l.l.l.l.r.r.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1b36366b0d9b1b360b366c6cd86b4d9b058d9b1ad361b36366c199b36366c35a6cd82c359ccd1aad4f19aa1ccd58e71b638b816e39d81b36366ac366c6ce60b9e0734e639b1d8e0d69ad1b8cd369a0d3c736c0d69b1b34e706cd8d69ad0673c0359b361b6166cd9b0e8a6cd366c36b42cd9b361b6146cd8e71b38366c6ce60b6366c733986d366c16359b1ad35a1b36399b066e1b3635a6b0d9b1b360b0364
  decide +kernel

theorem part_lrrrllllllllrrrrrllrl : start.l.r.r.r.l.l.l.l.l.l.l.l.r.r.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x73a38
  decide +kernel

theorem part_lrrrllllllllrrrrrllrrl : start.l.r.r.r.l.l.l.l.l.l.l.l.r.r.r.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6cd8d99ac35a6cd82e366c6cd86cd9b058d9b1ad3586cd8d9b05c6cd8d9b0d9b360b0d9b1b361ccb9c395b8395b872b60738e70d9c6cd819cdb0dad81ce3668d671ae360d9b1ce39c0bc706b4e5a369c59d32c6d8cd58366c6b1b3636c716c0dc70e6b61d35b035a6b472b358d9a1b36366c6cd81c9e3d00
  decide +kernel

theorem part_lrrrllllllllrrrrrllrrr : start.l.r.r.r.l.l.l.l.l.l.l.l.r.r.r.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1ad35a355aa6cd8366c6ccd5a0cf1e8366c6b4d686cd8d9ac16c366c74e3986b4d8d69b06e38c6cd8d9b0d9b1acd839360dc59b8b1cce61d8e3b1636cd87366c06acd6366d19b388d9c5b86cad86cd66b438d69b366181c9b635b0d6c6cd81ab395399cc37166cb1ce39839c732e646b8d636c6b5866b4db0c0ce9d86d35b01f1c3cc366c6b61b1b36366360d9b1b361cec1b66c3706b4da366c6cd83666cc6d9b00e66a798e1ce3c70ed9c361b6700db1acd6873686da369b3603cc71ce1db46c36ce0d9b1ad1b1b363663606ad3668e59aa6cd81cd8d8f1da00
  decide +kernel

theorem part_lrrrllllllllrrrrrllrr : start.l.r.r.r.l.l.l.l.l.l.l.l.r.r.r.r.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.r.r.r.r.r.l.l.r.r (by decide +kernel) part_lrrrllllllllrrrrrllrrl part_lrrrllllllllrrrrrllrrr

theorem part_lrrrllllllllrrrrrllr : start.l.r.r.r.l.l.l.l.l.l.l.l.r.r.r.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.r.r.r.r.r.l.l.r (by decide +kernel) part_lrrrllllllllrrrrrllrl part_lrrrllllllllrrrrrllrr

theorem part_lrrrllllllllrrrrrll : start.l.r.r.r.l.l.l.l.l.l.l.l.r.r.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.r.r.r.r.r.l.l (by decide +kernel) part_lrrrllllllllrrrrrlll part_lrrrllllllllrrrrrllr

theorem part_lrrrllllllllrrrrrlr : start.l.r.r.r.l.l.l.l.l.l.l.l.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6d8d9b0e6d0b8d9b61b858d9b1b3986cd8e6738173c1b36366c35b1b3982d8366c6cd86d8d9b05c6b6366c39b60b1b359ac355a9ab3560e71ce1ce39c0b9c74e8366c6cd586ce70d9ce05ce700dc716cc9b635b0e70b9b61b846cd61b36c370b71b136738738e9d06d8d7305ad8d9ce0e6d8236c66e4dc8d9b00cdc716ce26d35ac370b9b46c46b66c706cdb0dc2dc6c4d9ad1b35a1b535ad05ad8d9b0e6d08d9ce8da36c072b4dc716cc8d6c3665b29cdb0dc2e6c6c46cd6818
  decide +kernel

theorem part_lrrrllllllllrrrrrl : start.l.r.r.r.l.l.l.l.l.l.l.l.r.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.r.r.r.r.r.l (by decide +kernel) part_lrrrllllllllrrrrrll part_lrrrllllllllrrrrrlr

theorem part_lrrrllllllllrrrrrr : start.l.r.r.r.l.l.l.l.l.l.l.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1b8e2b654d9ad1c56d8e28e6d1b859b8d8b1b36366c366cd82cd6c6cd8736858359ac746cae536c71728d6c0b59cad471b2b94e71c5b388d6c1b62d5cad4741366cd87456d8e29b366c36c2b6b1c51b36359b0d69b360b366c6cd86cd9b058d9b1b361b36366c19b36366c366cd82c1cab53956a8d9b361c56d8e29b366c36c2b6b47141c9cab953a6572a359b361b615b3668e29ad366c36b0ad9b361d1435a6b472ae54e995ca830
  decide +kernel

theorem part_lrrrllllllllrrrrr : start.l.r.r.r.l.l.l.l.l.l.l.l.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.r.r.r.r.r (by decide +kernel) part_lrrrllllllllrrrrrl part_lrrrllllllllrrrrrr

theorem part_lrrrllllllllrrrr : start.l.r.r.r.l.l.l.l.l.l.l.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.r.r.r.r (by decide +kernel) part_lrrrllllllllrrrrl part_lrrrllllllllrrrrr

theorem part_lrrrllllllllrrr : start.l.r.r.r.l.l.l.l.l.l.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.r.r.r (by decide +kernel) part_lrrrllllllllrrrl part_lrrrllllllllrrrr

theorem part_lrrrllllllllrr : start.l.r.r.r.l.l.l.l.l.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.r.r (by decide +kernel) part_lrrrllllllllrrl part_lrrrllllllllrrr

theorem part_lrrrllllllllr : start.l.r.r.r.l.l.l.l.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.r (by decide +kernel) part_lrrrllllllllrl part_lrrrllllllllrr

theorem part_lrrrllllllll : start.l.r.r.r.l.l.l.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l (by decide +kernel) part_lrrrlllllllll part_lrrrllllllllr

theorem part_lrrrlllllllrlll : start.l.r.r.r.l.l.l.l.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6ad4d8d9b0d6c6b61d3a1763b0d88d656c9b63362e99a43669b31ad36359b06ccd6359b1b340d9b1b346b5358d9b06ad3595b21acd3669b30d66ccd603666cd8d9a1b3361d663b306d66c36b343a61ae9d19b30d9b0d5b33661d0d9b1b346b51b34d9a35a835b361acad946acd656a86ccd8d9b1b360d66c6b01b361b336366c3b31d9836c6d86c35b33619ad99b0c73391d98aecc5359a6c6cd80c763a3366359a9b46d361cc6acd8d66c3982e719b31b36366c36366c6cd86c11d98ec3636636ad17589b336366c1b3634ed876033b1d86c6cc74ae94d9b1a35a763b018e969b1ad361b36366c3b1d82d6c761d311b32d9a35b19c97633202
  decide +kernel

theorem part_lrrrlllllllrllrl : start.l.r.r.r.l.l.l.l.l.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlllllllrllrrll : start.l.r.r.r.l.l.l.l.l.l.l.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1b336358d9b0d6cd8d61ad82d6c5ad89d8bb10d969d38d8ad9946ccd9a5ac89b36366c3596a366c6cd86cad05b35636cb44d9a66c6ccd8d608d9b1b361db0ec16d8db0e9d09b3665b22d5acb644d9b1ac6b1b3560bac5d49b336366c10d6cd3585b62758ba91d8ba4d86cd8d9b0d968db346ac3569b33661acd99b302d9a66c5b63626ad8b5b10762ec4d63969b0dac6c6cd86b65b23b05b3635b0ead1d820
  decide +kernel

theorem part_lrrrlllllllrllrrlrl : start.l.r.r.r.l.l.l.l.l.l.l.r.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6ccd98d9b1b360b666b1ad9b04dab516d688d666cd8d9b05b3362765a8bab44359b1b361ab546cd8d9b0d6a1ad3666cc366cb6416cd8d9b0d56b2366c6cd86ad50d5a6ccd986b4d99b302359a6d9a1acd87316b62d6c4ec5d21b34d9a368d66d0dab46d682d9b1b346ad46cd61b356a36b410
  decide +kernel

theorem part_lrrrlllllllrllrrlrr : start.l.r.r.r.l.l.l.l.l.l.l.r.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1b363668d59b1b360d9b1b31b36366c0d99b36366c1b3366c6cd03666cd8d9b06ccd9b1b341d99b0eb340ecc5d89ad174ae5356a1b336363666c6c36cd86d6838d66c6b361d98eb05874e8d8ad6993599b1b361d8ec19ad8d6c3a74286b4d8d9b0e5c9b1cae5368366c6cd86cccd69a41ab536366c3b4761d38574ba4d688d65b361d8ec362b6694366c6cd86ad4d63566c1b36366c356a6c6cd80366c6ce0d9b1ac6cd8d9b06cd358d5686ccd9b1b30d66cd8d981b3366c6cc3666cd8d983b31d981b2cd6c6b61ce1d8ec360d9b0d99a6ce70e9d1b06cd8366c6cd86cccd9946ad9b0d56aa0d969d3a362b6651b2d399a5b3226cd8d9b0d65a8d9b1b346ab406cd0
  decide +kernel

theorem part_lrrrlllllllrllrrlr : start.l.r.r.r.l.l.l.l.l.l.l.r.l.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.r.l.l.r.r.l.r (by decide +kernel) part_lrrrlllllllrllrrlrl part_lrrrlllllllrllrrlrr

theorem part_lrrrlllllllrllrrl : start.l.r.r.r.l.l.l.l.l.l.l.r.l.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.r.l.l.r.r.l (by decide +kernel) part_lrrrlllllllrllrrll part_lrrrlllllllrllrrlr

theorem part_lrrrlllllllrllrrr : start.l.r.r.r.l.l.l.l.l.l.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x74ad4d6a356a6c359b1b66c16b33626b66c6b0b5b34d611adb0b5b13b3176620d5a9ac6b361b336366c3b31d982ec5d89d2e90359b1b34759a2ecc4e58e9749b06cd8d98e9749b1ad360366c6cd8762d4e968d5a6c1b363668e96a6b46cd81b3358d69b1b3436669b34d980
  decide +kernel

theorem part_lrrrlllllllrllrr : start.l.r.r.r.l.l.l.l.l.l.l.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.r.l.l.r.r (by decide +kernel) part_lrrrlllllllrllrrl part_lrrrlllllllrllrrr

theorem part_lrrrlllllllrllr : start.l.r.r.r.l.l.l.l.l.l.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.r.l.l.r (by decide +kernel) part_lrrrlllllllrllrl part_lrrrlllllllrllrr

theorem part_lrrrlllllllrll : start.l.r.r.r.l.l.l.l.l.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.r.l.l (by decide +kernel) part_lrrrlllllllrlll part_lrrrlllllllrllr

theorem part_lrrrlllllllrlrll : start.l.r.r.r.l.l.l.l.l.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlllllllrlrlrll : start.l.r.r.r.l.l.l.l.l.l.l.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6b666c2b5b33614dab45ad9688dac5b589b3634366c6cd1b36366c166cd8d9b0d9b1b360b1accd9b1b360b3666c6cd8d9b0586ccd9b1b30b359a6cd8d9b0535b33615ad99b0a0d98d6ccd866b366c29d2ecc474ba535a1b36366c362d9b163666c6cd8d9b05b34d636cd823666c6d9b05b362c6b666c2d5b34d84163666c6cd86d98db07636c361ad9a6c2cd6cd3614d6cb45ad9688d6cb45ad9689b358e41b3472e4db1b60db1a73835b34d856b666b0a7662bb3147662bb314e5c830
  decide +kernel

theorem part_lrrrlllllllrlrlrlrl : start.l.r.r.r.l.l.l.l.l.l.l.r.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1ad99b0d9b0d6cd3614d9b1b31b2b46cd95a8366cad46b65a26ccd6cd0d99b03673a1ccd86cd8d9b05c6cd8d9b0d9b1b360b1b333674e874e8d838d99a6cd8d9b061b334d9b1b360b3666c6cd8d9b058d6cd3586cd86b669ac28366c35b33615ad99b0a74ceb147662bb314d9b1a1b36366c366c6cd82cd9b1b361b34d9b053666c6cd8d9b056ccd8d9b1b360a3666c6cd8d9b056ccd63669b3429ad9a6c2b5b3361418
  decide +kernel

theorem part_lrrrlllllllrlrlrlrr : start.l.r.r.r.l.l.l.l.l.l.l.r.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360b366c6cd86cd8d9b058d669b36366c166ccd8d9b1b360b0d666cd8d9a166ccd8d9b1b360a6b666c2b5b33614366c6cd86d35b059b6366c39b42c6cd8d9b0d9b1b360b8d9b1b361b36366c161b36366c366c6cd82cd9b1b361b6366c16366c6cd86cd8d9b059b36366c366c6cd82c0d98d9b1b361ad16d8d8b1b336366c6cd82d9a6b1b36366c11b34d8d9b1b360cd9b1b4535b33616ccd9a6b0872e2d5a35b361ad16cd88d69b45b38b46cd8d9b0d68b6cd86c4170
  decide +kernel

theorem part_lrrrlllllllrlrlrlr : start.l.r.r.r.l.l.l.l.l.l.l.r.l.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.r.l.r.l.r.l.r (by decide +kernel) part_lrrrlllllllrlrlrlrl part_lrrrlllllllrlrlrlrr

theorem part_lrrrlllllllrlrlrl : start.l.r.r.r.l.l.l.l.l.l.l.r.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.r.l.r.l.r.l (by decide +kernel) part_lrrrlllllllrlrlrll part_lrrrlllllllrlrlrlr
