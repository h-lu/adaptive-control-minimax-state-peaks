module

public import PeakReview.Proofs.MixM1.Part0043

/-! Mixed root 1, leaves 863446 through 883428 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M1

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrlrrrllrrlrll : start.l.r.r.r.l.r.r.r.l.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1b4d366c6cd82d66cd8d6c1359b1b34d9b05acd99b34235b3635a175a6c26b366c6b60b5ad8da10d9b1b361b36366c16cd8d9b0d9b1b3609b33668d9a6cd82d5b31b3366c11b36366c366c6cd82d9b1b361b36366c1366c6cd86cd8d9b05b36366c366c6cd820bb4d85d626b5b0bad11d62e93b317486cd8d6c366c6cd82d69b46cd8d9b04d6a6ad985ad35a88d69b1b36366c16cd366c6cd826b4da366c6cd82d9a6cd366c104da6b45cda26b46b359b342d6b584dc5e21b4d68b66d135a35b31b336685ad4d5b309cda2dc416e2e4d63ad176272d0db16e26b46b4d6a2da6b44e5a08
  decide +kernel

theorem part_lrrrlrrrllrrlrlr : start.l.r.r.r.l.r.r.r.l.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6b4d6b0b69ad1371788d66d1b36366c16b4d99b3609b4d68b69b44369b45b4da27362dc46cd366c366c6cd82d66cd1b34d9b04d69ad45b4d6882e6d17389ad1ad5ac2eb6139b16e21ce2e713968d6b1b36685ad35ac27368b7104d69b1cb4d86b4d8e5c9b05b3635a6c359b1ad3608
  decide +kernel

theorem part_lrrrlrrrllrrlrl : start.l.r.r.r.l.r.r.r.l.l.r.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.r.r.l.r.l (by decide +kernel) part_lrrrlrrrllrrlrll part_lrrrlrrrllrrlrlr

theorem part_lrrrlrrrllrrlrr : start.l.r.r.r.l.r.r.r.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1ad3968d66b0d66ccd685ad5b09cda2db11d69b0bb3135ab6175a20b66c6cd8758ba4f1723a5a762d04d69b1acd86b4d8dc5e26b416cd8d9a35a6c6b4d82366c6b47668ba4ed345d623a5a74b416b4d8d69ad1acd609b34d63ad17589cb4758ba4ec5c82d669cb4d8d66c10
  decide +kernel

theorem part_lrrrlrrrllrrlr : start.l.r.r.r.l.r.r.r.l.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.r.r.l.r (by decide +kernel) part_lrrrlrrrllrrlrl part_lrrrlrrrllrrlrr

theorem part_lrrrlrrrllrrl : start.l.r.r.r.l.r.r.r.l.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.r.r.l (by decide +kernel) part_lrrrlrrrllrrll part_lrrrlrrrllrrlr

theorem part_lrrrlrrrllrrrl : start.l.r.r.r.l.r.r.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6d368d6c6cd82d9a6d36c1366c6b46b35a366c16cd366c6cd823669b3635a16b5a6c26cd366c6b42d9ad3610d9b1b3586cd68d66b416b635b0d9b1b35826b4d68d69ad0d69ad1cb4e6d85b882d9ad1acd61ad35a35a6b411b35a359ac35a6b46b4d682d6c6cd86cd68d66b4135a6b46b358762e4d6d8d685da6c23cc5d2769a2eb105b36366c35a74b46b4d6820
  decide +kernel

theorem part_lrrrlrrrllrrrrll : start.l.r.r.r.l.r.r.r.l.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6b4db1788e5a769b0bb10ec5c9ce36c6b60b66d36847370bc4da6d86b6399b05b8db1b6082d69ad1ad35a1ad3b17235a739b42ec41366b635b05da6d09b3366c6cd82d6cd8d68475a6d0bb344d6b635a1769a21ad8e66cd8db0366c6cd82db1b61b36366c1366c6cd86cd8d9b05b36366c366c6cd823b1c6c7638ec7606cd8d9b05ad8d68d9b1b3609b363b1d86c366c6cd82d9b1ad86cd8d9b041762e93b345d88e969d2d0e746d8d6c16cda6d09b3635a366c6cd82da6c6cd8d9b046cd366c6cd82d6d8d684da6c6cd8d9b05acd9b1ad8208
  decide +kernel

theorem part_lrrrlrrrllrrrrlr : start.l.r.r.r.l.r.r.r.l.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1ad35a35a72d0d69b70bb11cb4d9b4da16d882d66b46b35a1ad35a35a72d04e7385d89b368d9b360b71ad6846cda6d82db84da6c6cd8d9b05acd6c6cd821ada366b60b66b684d6b46b6685b636c236c6e61b36366c17368d6c6b609b3639b1d86c366c6cd82d9b1b361b36366c105cb4e6d1788f169da6c2f310dc5c9cda2dc46cda6d0b6e1369b61ad366c16b68d9ad8208
  decide +kernel

theorem part_lrrrlrrrllrrrrl : start.l.r.r.r.l.r.r.r.l.l.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.r.r.r.r.l (by decide +kernel) part_lrrrlrrrllrrrrll part_lrrrlrrrllrrrrlr

theorem part_lrrrlrrrllrrrrr : start.l.r.r.r.l.r.r.r.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1b35a359ac35a6b46b4d682d9b1b361b35a359ad04d69ad1acd61d8b935b635a1769b08f31749da68bac416cd8d9b0d69d8b46b4d682366c6cd86b4e968d69ad05ad3635a6b46b35826cd8d68ec5a758ba46b4e9682d69b1ad35a359ac10
  decide +kernel

theorem part_lrrrlrrrllrrrr : start.l.r.r.r.l.r.r.r.l.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.r.r.r.r (by decide +kernel) part_lrrrlrrrllrrrrl part_lrrrlrrrllrrrrr

theorem part_lrrrlrrrllrrr : start.l.r.r.r.l.r.r.r.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.r.r.r (by decide +kernel) part_lrrrlrrrllrrrl part_lrrrlrrrllrrrr

theorem part_lrrrlrrrllrr : start.l.r.r.r.l.r.r.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.r.r (by decide +kernel) part_lrrrlrrrllrrl part_lrrrlrrrllrrr

theorem part_lrrrlrrrllr : start.l.r.r.r.l.r.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.r (by decide +kernel) part_lrrrlrrrllrl part_lrrrlrrrllrr

theorem part_lrrrlrrrll : start.l.r.r.r.l.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l (by decide +kernel) part_lrrrlrrrlll part_lrrrlrrrllr

theorem part_lrrrlrrrlrll : start.l.r.r.r.l.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6ce364b5b1b3361ad46c92ad99b1b3361ab51b496cd8d69254ad9b1b25b36364956cd8d92d9a4a94
  decide +kernel

theorem part_lrrrlrrrlrlrl : start.l.r.r.r.l.r.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1b34d8b669b1366b1b35a16b635b08d9b1b361b363616b4d98d9a236716cc9aad50b65a72d1ad2d1ab4d684db1b616d36c274ec2e711b34d9b0d9a6cd82d66b46b4d684d66cd86b4d9b05b358d9ad0874e8b9c4e716c8d9b346b45b34da26cd68d9ad0b66c6cd6105acd636c5a78b4359ac6cb4dc5a08d9b1b361b363616cd8d9b0d9b09b36366c366c6cd82d69b361b36366c11b3636364d9b1b361b36360b66c6c6c9b36366c366c11b3636364d9b1b361b360b669b1b26cd9b0d9b04d9b1b25b3636485b34d62d936c6cd617235a6a6b535a16cd88d69b3685b26b352d4235a6b46cd8b5b11ab4d686b4d6365a365ac16d34b6692ad6950
  decide +kernel

theorem part_lrrrlrrrlrlrrl : start.l.r.r.r.l.r.r.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1ad362d9c4e9b6174db08d9b1a9adb0d9b05ad8d4d6cd1ad82366c5ae26d34b664365a9b8b91b34da6d0b6673611b2d9365a82dc6c6c96cd5a8d9255b36364b66c6a4a8
  decide +kernel

theorem part_lrrrlrrrlrlrrrll : start.l.r.r.r.l.r.r.r.l.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6ccd8d99b0d9b1b361b36366c0d9a6cd86cd366c0d9b1b0b66c6cd366c361b36361366c6cd86cd8d9b06d366c366c6cd81b36366c366c6cd835a6cd86cd8d9b01b36366c16cd8d9b0d9b1b3608d9a6cd86cd366c1b34d9a1b496cd8d9b0d8d9b1b361b36366c0d9ac6d09b34d9b0d68d8d692d9b1b36366c361ad35a35a10d9b1b1b26cd8d9b0d9b1b05b3636364d9b1b361b3609b36364b66d1b242
  decide +kernel

theorem part_lrrrlrrrlrlrrrlr : start.l.r.r.r.l.r.r.r.l.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1b38da35b4ec1b82d6c6ccd86d68d9b1b3606d3b0d9a6cd81b3636135b1bc38dd86e05cda6cd836d683c6b4d9b06db360366c6cd8236c71b625d368db1b609b3b0d9a6cd839b34364b99b3639b074e366c6cd81b363610d73a1b86c9b98dcc366c6c16cd366c3636364d9b1b36366c361b363609b68d8d92d9b1b242
  decide +kernel

theorem part_lrrrlrrrlrlrrrl : start.l.r.r.r.l.r.r.r.l.r.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.l.r.r.r.l (by decide +kernel) part_lrrrlrrrlrlrrrll part_lrrrlrrrlrlrrrlr

theorem part_lrrrlrrrlrlrrrrl : start.l.r.r.r.l.r.r.r.l.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6d399cc2d9b1b70dc1b36366c13ad16ce635a6cd8235b1bc38dd1b816d9b0db60e6d361b6c0d9b1b3609b66c2dc71bc361b36366c10d66e386cd366c16b366c35a6cd826b6359b360b66b46cd9a11bb0dc35ce0e71b1b0b66c6cd8d9b0d86cd8d84e6731b36366c16cd8d9b0d9b1b36082d9b361acd9b05b35a366b426cd68d9ad0b5b1b35847638e70e71ce0d9b1b1b361ad36366c0d9b1b360b66c6cd86cd8d9b04e66c6d8d9b0ec7381b36366c16cd8d9b0d9b1b36086cd6366b42d6c6b6136c6b616d8db08d9b1b339c361b363616cd8d9b0d9a6c26cd366c366c6cd82d69b361ad366c104
  decide +kernel

theorem part_lrrrlrrrlrlrrrrr : start.l.r.r.r.l.r.r.r.l.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1b363636b386d0b666c738e706b363666c1b36136731b70de0db61bb0178e3636c6cd878d9b0366c6cd823671b61b369b60db416ad8d99b0dad86cd8d9b0369d86cd366c0d9b1b08d9b1ad9c1b363616cd8d71b0d9a6c26da2ad950b66c73361b3616b4d8d6c26b4d99b0d9a6cd82d66cd86b4d9b046ccd8d99b0d9b1b361ad8d6c0d9a6cd86cd366c0d9b1b0b66c6cd366c361b363611acd635a2d9a6c4d956ca84
  decide +kernel

theorem part_lrrrlrrrlrlrrrr : start.l.r.r.r.l.r.r.r.l.r.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.l.r.r.r.r (by decide +kernel) part_lrrrlrrrlrlrrrrl part_lrrrlrrrlrlrrrrr

theorem part_lrrrlrrrlrlrrr : start.l.r.r.r.l.r.r.r.l.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.l.r.r.r (by decide +kernel) part_lrrrlrrrlrlrrrl part_lrrrlrrrlrlrrrr

theorem part_lrrrlrrrlrlrr : start.l.r.r.r.l.r.r.r.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.l.r.r (by decide +kernel) part_lrrrlrrrlrlrrl part_lrrrlrrrlrlrrr

theorem part_lrrrlrrrlrlr : start.l.r.r.r.l.r.r.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.l.r (by decide +kernel) part_lrrrlrrrlrlrl part_lrrrlrrrlrlrr

theorem part_lrrrlrrrlrl : start.l.r.r.r.l.r.r.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.l (by decide +kernel) part_lrrrlrrrlrll part_lrrrlrrrlrlr

theorem part_lrrrlrrrlrrll : start.l.r.r.r.l.r.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1ad35a35a356b4c5b2d9b189ad0b5a6b1a6ad9a2d65b344d684d669ac759a2ecd3613ac5d6235d26b416b4d3b34d85ad9a6b09d62eb311d2ea4e97482356b496b592366c69b363616cd8d8d9b1b09b34d9b1b360b59a6cd8d9b046b64bad344d6c975b1a21b3636364d9b1b361b36360b66c6c6c9b36366c366c13669b25b3636485b3636366c6c2d69a6cd84d669b36366c16b4d35a6cd08d6c976689ad92ecd10d9b1b1b26cd8d9b0d9b05ad3535a6b609b34d92d9a6c909ad2ad6950
  decide +kernel

theorem part_lrrrlrrrlrrlr : start.l.r.r.r.l.r.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6b4d68d68e96b526b42d69ad1ad1ad92d5b4935a135a6c6cd1aea4d68d69ad05ad3635a3ac5d9a26ba46b4d6823599acd6345acb59b188d96d8c5b34ce746c6c26b99b0b59b363746846ba4e97521b638d92e9b46d8d84d69b61b34d9b0735a1b25e38d8e9c763b0366c6c2365b25b336485b34cd699b1b0b66c69b36361359b36366c16cd366c6cd823a97589d4bb310d9a6cd86c74c6c9ad8cd8ec66c366c6c16cd8d8d9366c6cd86cd8d826ccd92d9a6c909ad2ad6950
  decide +kernel

theorem part_lrrrlrrrlrrl : start.l.r.r.r.l.r.r.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.l (by decide +kernel) part_lrrrlrrrlrrll part_lrrrlrrrlrrlr

theorem part_lrrrlrrrlrrrlllll : start.l.r.r.r.l.r.r.r.l.r.r.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1b33668d9a6c2d99b31b3366c1366c5cda2366c6c6c9b34d9b0d9b05ad34d69ad08d69a9ad35a16cdc26cd352d642d6a6ad985ad35b309b8b711b34d9b0d9b1b360b59b46cd366c135a6b516d35a21ad98d99b342d6a6ad984dc5b88d9a6cd86cd8d85b3366c366c6cd826b4d68b69ad104
  decide +kernel

theorem part_lrrrlrrrlrrrllllr : start.l.r.r.r.l.r.r.r.l.r.r.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1b36366c363669b361b0d66c6c2d9b1b36366c361b36366c1366c6cd86cd8d85b36366c366c6cd8235a761b1b1b2763b0d8e99b0d9b1b05b3636364d9b1b361b3608d9b1b1b26cd8d9b0d9b05b36364d9b1b3609b36364b66c6c90b66c763b0d86cd8d9b05b3635b0d9b1b3609b36366c366c6cd82d9b1b361b36366c11d8cd8d68d9b1b360b5a6c6cd8d9b04d9b1ad86cd8d9b05ad36366c6cd821b36366c366c6cd82d9b1b361b36366c1366c6cd86cd8d9b05b36366c366c6cd82366c6cd86b4d8da16cd8d9b0d9b1b3609b36366c366c6c2d9b1b361b36366c104
  decide +kernel

theorem part_lrrrlrrrlrrrllll : start.l.r.r.r.l.r.r.r.l.r.r.r.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r.l.l.l.l (by decide +kernel) part_lrrrlrrrlrrrlllll part_lrrrlrrrlrrrllllr

theorem part_lrrrlrrrlrrrlllrl : start.l.r.r.r.l.r.r.r.l.r.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x7362dc4d68d69ad45b4d689cb439b45b626b46b4d68b69ad44e5c82e5a6c7368b9b135a1cb936366d173689ad04
  decide +kernel

theorem part_lrrrlrrrlrrrlllrr : start.l.r.r.r.l.r.r.r.l.r.r.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1ce39c36366c6cd86c366c6cd82d9b1b3639b0d86cd8d9b04d6cc6ccd9a16b4d6cc2366c6cd86c6cd8d9b0d9b1b3606cd8d9b05b36366c6cd86c366c6cd826cd366c366c6cd82d99b361b36366c10d9b1b361b36366c16cd366c3669b3609ad98d66cd0b5a9ad9846cd8d9b0d9b1b0b66c6cd86cd8d9b04d9b1b361b363616cd366c366c6cd820b666e38d86cd8d9b05acd98d66cd826d35a2da6d11b36366c36366c6b61b0d9b1b360b66c763b0d86cd8d9b04d5b31b3366c16b58d5b3086cd9b0d9b360b5b346b6684d69ad45b4da2366c6cd86cd8d9b05b36366c366c6cd826b3663666cd82d6cc6ccd9a104
  decide +kernel

theorem part_lrrrlrrrlrrrlllr : start.l.r.r.r.l.r.r.r.l.r.r.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r.l.l.l.r (by decide +kernel) part_lrrrlrrrlrrrlllrl part_lrrrlrrrlrrrlllrr

theorem part_lrrrlrrrlrrrlll : start.l.r.r.r.l.r.r.r.l.r.r.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r.l.l.l (by decide +kernel) part_lrrrlrrrlrrrllll part_lrrrlrrrlrrrlllr

theorem part_lrrrlrrrlrrrllrl : start.l.r.r.r.l.r.r.r.l.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1d69b0bac4eb4d85d9a23ac5d2758ba4366c6cd86cd8d9b05ad8da366c6cd826cd8d9b0d9b1b360b66c6b46cd8d9b046b4d366c6c2d9a6cd8d9b04d6c6c6cd8d85b34d9b1b36082e969d2d1acd61b34d9b1b360b5b3635a13669b36366c16b366c6b608d6cd8d685da689ad9b1ad0bad36104d6b636176689b5a2eb44758ba4eb17486cd8d9b0d9b1b360b669ad1b36366c135a6b645ad35a88d6c6c6cd8d85b4d366c6cd826ccd3666c2d69b336684174b4e5a359b0d6c6cd366c16b3666cd09b368b6d11ab66c6b42eb4d84d5ab5175a208
  decide +kernel

theorem part_lrrrlrrrlrrrllrr : start.l.r.r.r.l.r.r.r.l.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6cd366c6cd82d66cd8d6c1366c6cd366c16b3666cd08d6cd8d685d69b09acd9b1ad82eb4d84366c6cd86cd8d9b05b36366c366c6cd826ccd9a3669b360b56cc6ccd9b046cd8ec761b0d9b1b360b66c6cd86cd8d9b04d9b1b361b36366c16cd8d9b0d9b1b36082ed3617589ad6c2eb44758ba4ecc5d21b3635b0d9b1b360b5a6d1b36366c135a9ad985ad35a88d69b1b36366c16ccd9b1b3609ad368d9b1b360b669b34d9b041369b45cda26b46b356cc2d6b44dc5c86d35a2d9b44d68d6cc6ccd9a16b5356cc2738b7105e2e4d63ad17626b43716e26b46d35a2da6b44e5a08
  decide +kernel

theorem part_lrrrlrrrlrrrllr : start.l.r.r.r.l.r.r.r.l.r.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r.l.l.r (by decide +kernel) part_lrrrlrrrlrrrllrl part_lrrrlrrrlrrrllrr

theorem part_lrrrlrrrlrrrll : start.l.r.r.r.l.r.r.r.l.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r.l.l (by decide +kernel) part_lrrrlrrrlrrrlll part_lrrrlrrrlrrrllr

theorem part_lrrrlrrrlrrrlrl : start.l.r.r.r.l.r.r.r.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd8d8d9b0b66c6c6cd84d9b1b361b36366c16b4d9b0d9b1b3608d9b1b34d9b0d86cd8d85b36366c366c6c2366c6cd86cd8d85b34d9b0d9b09b2ad950b59b169b4d6c2d1ad3535a2d91acd8b4d5684d956ca956aad4a8
  decide +kernel

theorem part_lrrrlrrrlrrrlrrl : start.l.r.r.r.l.r.r.r.l.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6cd3366c2d9a66cd84d66cd8d9b05b34d9b1b3608d6c96b5a48d9b1b361b363616cd8d9b0d9b1b09b2ad950b6699b3616b4d35a26ccd9b1b360b59a6b4d6846b692d6b246cd8d9b0d9b1b0b5a6c9ad13655aa84
  decide +kernel

theorem part_lrrrlrrrlrrrlrrrl : start.l.r.r.r.l.r.r.r.l.r.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b33635a2d5b31b3366c135973688d9b1b1b3616cd3588d69a6b45ac9aab50b5a9ab6616b4d6cc26e2e46cd35b0d9b1b360b59b1b34d9b04da6b45b4d6886b66356cc2d69ad984dc5b23669b361b3616ccd9b0d9a6cd826b4d8b69ad104
  decide +kernel

theorem part_lrrrlrrrlrrrlrrrr : start.l.r.r.r.l.r.r.r.l.r.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360d9b1b360d9b0b66c6cd86cd8d9b06cd8d9b0d9b1b3606cd8d9b04d9b1b361b1b36366c1b3616cd8d9b1b361b0d9b1b3608d69ad8763b06e86cd85b3636366c2366c6c6cd85b3636366c26cab6542d6c761b3635b0763b0ec7606cd8d9b05d8e8d8d74c366c6cd826cd8ec761b0d9b1b360b66c6cd86cd8d9b047633b1d0d68d9b1b360b69b1b36366c13b19b1ad1b36366c16b4d8d9b1b36086cd8d9b0d9b1b360b66c6cd86cd8d9b04d9b1b361b36366c16cd8d9b0d9b1b3608d9b1b34d9b0d86b3616cd8d9b0d9b1b3609b36366c366c2d9b1b361b36366c104
  decide +kernel

theorem part_lrrrlrrrlrrrlrrr : start.l.r.r.r.l.r.r.r.l.r.r.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r.l.r.r.r (by decide +kernel) part_lrrrlrrrlrrrlrrrl part_lrrrlrrrlrrrlrrrr

theorem part_lrrrlrrrlrrrlrr : start.l.r.r.r.l.r.r.r.l.r.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r.l.r.r (by decide +kernel) part_lrrrlrrrlrrrlrrl part_lrrrlrrrlrrrlrrr

theorem part_lrrrlrrrlrrrlr : start.l.r.r.r.l.r.r.r.l.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r.l.r (by decide +kernel) part_lrrrlrrrlrrrlrl part_lrrrlrrrlrrrlrr

theorem part_lrrrlrrrlrrrl : start.l.r.r.r.l.r.r.r.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r.l (by decide +kernel) part_lrrrlrrrlrrrll part_lrrrlrrrlrrrlr

theorem part_lrrrlrrrlrrrrlllll : start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x78cd6c760ec6763a0d9b1b36366c360b5d8c6d1b36366c135b1d86cd8ec1d8e8ec7606cd8d9b05d8cd8d68d9b1b3608d74c6d1b36366c36366c6b61b05b34d9b1b3609d2ec635a366c6cd82da69b36366c10d9b1b361b1b36366c361b36366b05b36366c7361b0d9b1b3609b36366c35a6b1ad35a0b66c6cd86cd8d66b046cd8d9b0d8d9b1b361b36366c0d9ad1b0b66c6cd86c6cd8d9b0d86cd8d9b04d9b1b361ad35a3616cd8d9b0d9b1b36082
  decide +kernel

theorem part_lrrrlrrrlrrrrllllr : start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1b36366c366c6cd83669b361b34d9b03669b361ac6c2d9b1b61b36366c1b363b0d9b1ad81b36366c6cd86c1366c6cd86cd8d9b06cd366c3669b3606b358d85b36366c36366c6b61b36366c0d9b1b3608e9d86b4ec1b1b34d9a2763a3b1d835d2366c6cd86c6cd8c16b4d6c35a6b60dd0d93b1d87631d33a61b363608d9a6cd86cd366c1b34d9a1b49b36366c36366c6cd86cd8d9b0366b46d05ad35a368d6935a6b46cd86cb535a09b36366c356a3692d9b1ad242
  decide +kernel

theorem part_lrrrlrrrlrrrrllll : start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.l.l.l (by decide +kernel) part_lrrrlrrrlrrrrlllll part_lrrrlrrrlrrrrllllr

theorem part_lrrrlrrrlrrrrlllr : start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x6d368db1b0b66d3684e66cd8db06cd9a73606b4e6c3669b360d69b3416bb1c35b63c0db1c6c7363b0d9b1b36023699b25b8db1b09b8d69d83635a6cd12d9d8ec1ae91cd8db0d9b1b360d69b360436c71b626d36c36c6d816b4db0d9a6cd8369b34364ec786cd8d9b06d8ec366c6cd81b363609b38d92d6c6cd86b51b242db85e26d368d6d8f06ce6c7602dc6d8dcc11b3a6d0b6c4dc9b1e3366c6cd836c71b3635b016b35b1aec74087368db1b60b673684e66cd8db073366c6d81b36366c16d8d7638366c6cd82369b61ad8d85b8da6d826d8f0d9b1b360da761b36366c0d9b1b0b67363b073366c6d81b36366c104
  decide +kernel

theorem part_lrrrlrrrlrrrrlll : start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.l.l (by decide +kernel) part_lrrrlrrrlrrrrllll part_lrrrlrrrlrrrrlllr

theorem part_lrrrlrrrlrrrrllrll : start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6d3730d9b1ccd82e71b635b04d99b1b63b0d9b1b3606cd8d9b05b36399b0d9b1b3608d76386b6c781b638d8db1d86c16d36c366c733609b3636c366c6cd835b1d86cd8d6c0d9b1b360bb1c6c7633b1d81b36366c10e66c7638d86cd8d9b05ad8d6c366c6cd826cd8d9b0d9b1b360b59b361ad366c11cd8ec36366c6d86cd8d9b0366c6cd82e66c7638d86cd8d9b04d9b1b361b36366c16cd8d9b0d9b1b36082
  decide +kernel

theorem part_lrrrlrrrlrrrrllrlr : start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x7638d9b1b360db1e1b36366c0d9b1b361b1b36366c360b5b63b06cd9b1b606cd8d9b1b61b04d9b1b361b36366c1b36366c366c6cd81b36366c16cd8e70d8d9b1b361b36366c0d9b1b3608d9b1b61b36366c1b3639b0d9b1b3606cd8d9b0d8d9b1b361b36366c05e3366c6cd83b1c6cd8d9b0366c6cd86c6cd8d9b0d826cd8d9b0d9b1b360d9b1b361b36366c0d66c6b4d682d9b1b361b36366c1b36366c366c6cd81b36366c10d9b1b361b1b36366c366c6cd81b36366c16cd8e70d8d9b1b361b0d9b1b3609b36366c366c6cd82d9b1b361b36366c11b36366c363669b361b34d9b0366c6d0b66c6cd86c6cd8d9b0d86cd8d9ad04d9b1b34d9b0d61b363616cd8d9b0d9b1b36082
  decide +kernel

theorem part_lrrrlrrrlrrrrllrl : start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r.r.l.l.r.l (by decide +kernel) part_lrrrlrrrlrrrrllrll part_lrrrlrrrlrrrrllrlr
