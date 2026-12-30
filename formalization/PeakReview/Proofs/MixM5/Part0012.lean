module

public import PeakReview.Proofs.MixM5.Part0011

/-! Mixed root 5, leaves 260689 through 282562 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M5

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrlrrrllrllrll : start.l.r.r.r.l.r.r.r.l.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x74b4e968d9a356c96b5b1b09b2d92d6cd8d846b42d66c6b1da68bac4eb4d85d988e969d4b413a5a74b1ac6cb64b56ccd84d96c96ad9b08e97485ad34d6b636176689ad9a6c2ecd11d4ba4ea5d208
  decide +kernel

theorem part_lrrrlrrrllrllrlr : start.l.r.r.r.l.r.r.r.l.l.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1d69b0bb3135ad8da176688eb1749d98ba4366c6cd86cd8d9b05ad8d68d9b1b3609b36366c366c6cd82d9b1ad1b36366c11ad8da366c6c2d9a6cd8d9b04d9b1b46cd8d85b4d366c6cd820ba5a74b46b4d61b34d9b1b360b5b3635b04da69b36366c16b366c6cd8235b3635a175a6c26b366c6b60bad36104d6cd8da1769a26b5a8bad11d9a2ea4eb45d486cd8d9b0d9b1b360b66c6b61b36366c1356a6cd8d9b05ad3669b342366c6b46cd8d85ad36366c6cd826ccd6366c6c2d5a6cd366c105d62e93c5c8d66c359b1b36366c16b3669b3426d356a2dad11acd9b1b360b5ad8da1359acd985ad6a208
  decide +kernel

theorem part_lrrrlrrrllrllrl : start.l.r.r.r.l.r.r.r.l.l.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.r.l.l.r.l (by decide +kernel) part_lrrrlrrrllrllrll part_lrrrlrrrllrllrlr

theorem part_lrrrlrrrllrllrr : start.l.r.r.r.l.r.r.r.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1b34d69ad1acd82d66cd3584d66b4d635a16ad69a235acd17589d68ba90
  decide +kernel

theorem part_lrrrlrrrllrllr : start.l.r.r.r.l.r.r.r.l.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.r.l.l.r (by decide +kernel) part_lrrrlrrrllrllrl part_lrrrlrrrllrllrr

theorem part_lrrrlrrrllrll : start.l.r.r.r.l.r.r.r.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.r.l.l (by decide +kernel) part_lrrrlrrrllrlll part_lrrrlrrrllrllr

theorem part_lrrrlrrrllrlrl : start.l.r.r.r.l.r.r.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6b5a68bac4d6b345d623a969d2d0d9b1b361ad3a5a35a6b416b4d8d69ad1acd609b36366c3b169d62e91ad3a5a0b5a6c6b4d68d66b046b4d8d69ad1acd60b59b3635a135a69ad35a359ac16b366c6b420
  decide +kernel

theorem part_lrrrlrrrllrlrr : start.l.r.r.r.l.r.r.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6b4d35a6b46b3582d66cd8d684d669ad35a359ac16b366c6b42356cd36176689ad69b0bb310e969d98ba46b4e9686e369b42e6c4d76386ba46cd8d9b05b4d35b1b3608d9b63685e6c26cd366c6b60b5ad8da105ad35a35a6b43c5a6b69b42f311d8b4ecd17482769a2eb13b4d85d623a5a758b43b1d1b1ad1b36366c16b4d8d9b1b3609b3635b0d9b1b360b5a6d1b36366c11ad36366c6cd82d66cd8d684d69b1b3636616ccd9b1b36082d69ad1ad35a1acd9b1ad82eb4d84d66cd8d9b05ad6c6b423b4d85d626b5b1b42ecd1046b4d68d66b0e9749d4bac46b42d9ac6b46b4e968d69ad04d69ad1acd61ad92ecc4d5b25ad69a235a16b358d68eb169d98ba46b4d6820
  decide +kernel

theorem part_lrrrlrrrllrlr : start.l.r.r.r.l.r.r.r.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.r.l.r (by decide +kernel) part_lrrrlrrrllrlrl part_lrrrlrrrllrlrr

theorem part_lrrrlrrrllrl : start.l.r.r.r.l.r.r.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.r.l (by decide +kernel) part_lrrrlrrrllrll part_lrrrlrrrllrlr

theorem part_lrrrlrrrllrrll : start.l.r.r.r.l.r.r.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1b3635a35a6b46cd82d69b1b36366c13669ac6cd8d9b05acd366c6cd08d9a6cd8d685acd69b09acd9a6b42d6b3443969ad1d2d396872d37172369ad85cda26d68bb105ad358d66b0d69ad1cb4e5a09b36359b0e5a6c72d360b66c6cd86b36359b046b4e5a359ac359b3635b05ad66d09b35a2dad11d69b0bb344d6b36175a20b66c6cd8758ba4ec5c8e969d8b904d69b1acd8762e4d636b45d89cb416cd8d9b0d69b1cb4d820
  decide +kernel

theorem part_lrrrlrrrllrrlrlll : start.l.r.r.r.l.r.r.r.l.l.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6b4d66b0b66b44eb45c8d66cd36685ad66b09b5a2ec43669b346cd8d9b05ab58d9b1b3609ad3666cc2d9ad11b34d9b0d9b1b360b59b31b36366c135a6cd36685ad356a20b6d1789ac75a2ec4e5a1ad359b30b66b44dad176235a6cd36685ad359ac26d68bad104
  decide +kernel

theorem part_lrrrlrrrllrrlrllr : start.l.r.r.r.l.r.r.r.l.l.r.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1b4d366c6cd82d66cd8d6c1359b1b36366c16b3669b3608d6cd8d685d69b09acd9b1ad82d6b63684366c6cd86cd8d9b05b36366c366c6cd826cd8d9b0d9b1b360b66c6cd86cd8d9b046cd8d9b0d9b1b360b66c6cd86cd8d9b04d9b1b361b36366c16cd8d9b0d9b1b36082ed3617589ad66c2eb44758ba4ecc5d21b3635b0d9b1b360b5a6d1b36366c1359b346cd8d9b05ad366c6cd8235a6c6cd8d9b05b34d9b1b3609ad368d9b1b360b669b36366c104
  decide +kernel

theorem part_lrrrlrrrllrrlrll : start.l.r.r.r.l.r.r.r.l.l.r.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.r.r.l.r.l.l (by decide +kernel) part_lrrrlrrrllrrlrlll part_lrrrlrrrllrrlrllr

theorem part_lrrrlrrrllrrlrlr : start.l.r.r.r.l.r.r.r.l.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6d3668d6c6cd82d69b4d6c135a6cd36685b35a88d69b46cd8d9b05b34d9b1b3609ad3669b360b5a6b358435a6cd86cd8d9b05b35a369b3609ad366c366c6cd82d9ac6b6366c11b36366c366c6cd82d9b1b361b36366c1366c6cd86cd8d9b05b34d9a366c6cd820ba6d85ce89b5a2ec46b5a6b42eb6139ad16da21b4d6d0b9b44d69b35a16d36c235a6cd86cd8d9b05b358d69b3609ad366c6cd82d69ad35a104dad176272d1b35a2dad139686b4d9b1b360b5a6b35a1366b45b5a2359ac6cd8d9b05ad3669b3426cd5a8b6b44172d363c5c9b0d9ad16d689cb91b35a2dad13b17208
  decide +kernel

theorem part_lrrrlrrrllrrlrl : start.l.r.r.r.l.r.r.r.l.l.r.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.l.r.r.l.r.l (by decide +kernel) part_lrrrlrrrllrrlrll part_lrrrlrrrllrrlrlr

theorem part_lrrrlrrrllrrlrr : start.l.r.r.r.l.r.r.r.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6b4e5a359ac359b34d6c16b59b09b35a2dad11d69b0bb3135acd85d6882d9b1b361d62e93c5c8e969d8b4135a6c6b361d8b9358dad17626b416cd8d9a35a6c6b4d82366c6b47668ba4ed345d623a5a74b416b4d8d69ad1acd609b34d63ad17589cb4758ba4ec5c82d669cb4d8d66c10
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
  apply Work.checked _ 0x1ad35a35a72d0d69b70bb11cb4d9b4da16d882d66b46b35a1ad35a35a72d04e7385d89b368da6cd82dc6cd6846cda6d82db84da6c6cd8d9b05acd6c6cd821ada369ad82d9ada1366b61ad8d9b05ada366b608db1b986cd8d9b05cda35b1ad826cd8e6c761b0d9b1b360b66c6cd86cd8d9b04172d39b45e23c5a769b0bcc437172736c2dc46cda6d0b6e1369b61ad8d9b05ada369ad8208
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
  apply Work.checked _ 0x1b38d92d6c6ccd86b51b24ab666c6ccd86ad46d25b3635a4952b66c6b496cd8d9255b36364b669b24a94
  decide +kernel

theorem part_lrrrlrrrlrlrll : start.l.r.r.r.l.r.r.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b0b66c6cd86cd84d9a6cd86cd8d9b05b36366c366c6cd82366c6c6c9b36366c366c16cd8d8d9366c6cd86cd8235b1b1b26cd9b0d9b05b36364d9b1b3609b36364b66c6c90d9b1b361b3616cd8d8d9b09b36366c366c6cd82d9b1b361b36366c11b3636364d9b361b360b66c6c9b36366c11b36364d9b1b360d9b1a6cd8db02d9b1b25b3636482d9b1b25b36364956cd8d92d9b1b24a8
  decide +kernel

theorem part_lrrrlrrrlrlrlrl : start.l.r.r.r.l.r.r.r.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6d368d69ad0d69ad1ad0b59b1b361ab4d61366c6d361b4d8d69ad05b36366c359b1acd8235a6b46d1ad26cd8d9b0e5a6b472d05b3636359366c6cd86b3582366c6d1b26cd8d9ad0da6b416b358d6369366b4d86b4d6826b4d68d692d69b1ad242d9b1b361b3616cd8d9b0d9b09b36366c366c6cd82d9b1b361b36366c11b3636364d9b1b361b360b66c6c6c9b3668d9b046cd8d9366c6cd82d9b1b26cd8d9b04d9b1b25b3636484
  decide +kernel

theorem part_lrrrlrrrlrlrlrrl : start.l.r.r.r.l.r.r.r.l.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b36366c366c6cd82d9b1b361b36366c1366c6cd86cd8d9b05b36366c366c6cd82366c6cd86cd8d9b05b36366c366c6cd826cd8d9b0d9b1b360b66c6cd86cd8d9b04366c6cd86cd8d9b05b36366c366c6cd826cd8d9b0d9b1b360b66c6cd86cd8d9b046cd8d9b0d9b1b0b66c6cd86cd8d84d9b1b361b36366c16cd8d9b0d9b1b36082d9b1b361b36366c16cd8d9a366c6cd826cd8d9b0d9b1b360b5a6b46cd8d9b046cd8d9b0d9b1b360b66c6cd86cd8d9b04d9b1b361b36366c16b4d68d9b1b36086cd8d9b0d9b1b360b66c6cd86cd8d9b04d9b1b361b36366c16cd8d9b0d9b1b3608d9b1b361b363616cd8d9b0d9b1b09b36366c366c6cd82d9b1b361b36366c104
  decide +kernel

theorem part_lrrrlrrrlrlrlrrr : start.l.r.r.r.l.r.r.r.l.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6cd8d8d9b0b66c6c6cd84d9b1b361b36366c16cd8d9b0d9b1b3608d9b1b361b363616cd8d66c369b08d9b1b361b3616cd8d8d9b09b2ad950b66c6c6cd85b3636366c26cd8d9b0d9b1b360b66c6cd86cd8d9b046cd8d9b0d9b0b66c6cd86cd846cd8d8d9b0b66c6c6cd84d956ca84
  decide +kernel

theorem part_lrrrlrrrlrlrlrr : start.l.r.r.r.l.r.r.r.l.r.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.l.r.l.r.r (by decide +kernel) part_lrrrlrrrlrlrlrrl part_lrrrlrrrlrlrlrrr

theorem part_lrrrlrrrlrlrlr : start.l.r.r.r.l.r.r.r.l.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.l.r.l.r (by decide +kernel) part_lrrrlrrrlrlrlrl part_lrrrlrrrlrlrlrr

theorem part_lrrrlrrrlrlrl : start.l.r.r.r.l.r.r.r.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.l.r.l (by decide +kernel) part_lrrrlrrrlrlrll part_lrrrlrrrlrlrlr

theorem part_lrrrlrrrlrlrrl : start.l.r.r.r.l.r.r.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1ad8d6c2d9a6b61ad8d84e9ad616b58d66cd82369b1b26cdb0d6c6d816cd8db0d935b1ccd9c1b363608e69cda16b4d4db1b3609b36364b66c6c90d9a6b61ad8d85b36366c366c6c26b668d9a6cd82d9a6cd86cd8d9b046cd8db0d935b1ccd9c1b36360b66c6c6c9b36366c366c6c11ad364db1b4d82d6c6c6c9b4d6c366c1366c6c96cd8d920b71b1b25b356a364956cd8d92d9b1b24a8
  decide +kernel

theorem part_lrrrlrrrlrlrrrll : start.l.r.r.r.l.r.r.r.l.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1b3363666c366c6cd86cd8d9b03669b361b34d9b0366c6c2da6d1b34d9b0d686b4d68d684d9b1b361b36366c1b4d9b0d9b1b3606cd8d9b0d9b1b360d69b361b36366c06cd8d9b05b36369b4369b1ad36823669b361b34d9b06cd36686d25b36366c36366c6cd86cd8d9b0366b1b426cd366c35a3635a4b66b1b36366c361ad3968d7484366c6c6c9b36366c366c6d05b36368d9366c6cd686d35a09b363692d69ad1ad242
  decide +kernel

theorem part_lrrrlrrrlrlrrrlr : start.l.r.r.r.l.r.r.r.l.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1b38da35b4ec1b82d6c6ccd86d68d9b1b3606d3b0d9a6cd81b3636135b1bc38dd86e05cda6cd836d683c6b4d9b06db360366c6cd8236c71b625d368db1b609b3b0d9a6cd839b34364b99b3639b074e366c6cd81b363610d73a1b86c9b98dcc366c6c16cd366c3636364d9b1b36366c361b363609b68d8d92d9b1b242
  decide +kernel

theorem part_lrrrlrrrlrlrrrl : start.l.r.r.r.l.r.r.r.l.r.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.l.r.r.r.l (by decide +kernel) part_lrrrlrrrlrlrrrll part_lrrrlrrrlrlrrrlr

theorem part_lrrrlrrrlrlrrrrl : start.l.r.r.r.l.r.r.r.l.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b4e6730b66c6dc3706cd8d9b04eb45b398d9a6cd8235b1bc38dd1b816d9b0db60e6d361b6c0d9b1b3609b66c2dc71bc361b36366c10d66e386cd8d9b05b36366c366c6cd826b6359b360b59b361b36366c11bb0dc35ce0e71b1b0b66c6cd8d9b0d86cd8d84e6731b36366c16cd8d9b0d9b1b36082d9b1cdc3706cd8d9b05b36366c366c6cd826b366c3669b360b669b361b36366c11ad8d8d9b0e9b1b360d9b1b1b361ad36366c0d9b1b360b66c6cd86cd8d9b04f1ce1bc1b6366c3b1b3606cd8d9b05b36366c366c6cd821b36366c366c6cd82d9b1b361b36366c1359b361b36366c16cd8d9b0d9b1b3608d9b1b36366c361b363616cd8d9b0d9b1b09b36366c366c6cd82d9b1b361b36366c104
  decide +kernel

theorem part_lrrrlrrrlrlrrrrr : start.l.r.r.r.l.r.r.r.l.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6cd8d8dacd86d0b59b1b361cd8d9b06b363666c1b36136731b70de0db61bb0178e70dc36c6cd878d9b0366c6cd823671b61b369b60db416ad8d99b0dad86cd8d9b0369d86cd366c0d9b1b08db1b1ad9e06cd8d85b363669cd86c366c6c26da2ad950b66c6cd8736366c1b3363666c1b3616cd8d8d9b09b8e70db836c6c6cd874d8d9b0366c6cd82d9b1b361b36366c11b3363666c366c6cd86cd8d9b03669b361b34d9b0366c6c2d9b1b34d9b0d86cd8d846cd8d9b0d9b1b0b66c6cd86cd84d956ca84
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
  apply Work.checked _ 0x6b4d68d68d5ad316cb66c626b42d69ac69ab668b596cd135a1359a6b1d668bb34d84eb17588d749ad05ad34ecd3616b669ac2758bacc474ba93a5d208d5ad25ad648d9b1a6cd8d85b3636366c6c26cd366c6cd82d669b36366c11ad92eb4d135b25d6c6886cd8d8d9366c6cd86cd8d82d9b1b1b26cd8d9b0d9b04d9a6c96cd8d9216cd8d8d9b1b0b5a69b361359a6cd8d9b05ad34d9a6cd08d6c976689ad92ecd10d9b1b1b26cd8d9b0d9b05b36364d9b1b3609b34d92d9a6c909ad2ad6950
  decide +kernel

theorem part_lrrrlrrrlrrlr : start.l.r.r.r.l.r.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6b4d68d68e96b526b42d69ad1ad1ad92d5b4935a135a6c6cd1aea4d68d69ad05ad3635a3ac5d9a26ba46b4d6823599acd6345acb59b188d96d8c5b34ce746c6c26b99b0b59b363746846ba4e97521b638d92e9b46d8d84d69b61b34d9b0735a1b25e38d8e9c763b0366c6c2365b25b336485b34cd699b1b0b66c69b36361359b36366c16cd366c6cd823a97589d4bb310d9a6cd86c74c6c9ad8cd8ec66c366c6c16cd8d8d9366c6cd86cd8d826ccd92d9a6c909ad2ad6950
  decide +kernel

theorem part_lrrrlrrrlrrl : start.l.r.r.r.l.r.r.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.l (by decide +kernel) part_lrrrlrrrlrrll part_lrrrlrrrlrrlr

theorem part_lrrrlrrrlrrrlllll : start.l.r.r.r.l.r.r.r.l.r.r.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1b36366c366c6c2d9b1b361b36366c13666cc6cd8d85ab53669b3608d9b1b1b26cd8d9b0d9b05ad364d69b3608d9b1b26cd8d9b05b36364d9b1b3609b36364b669b242d9a6cd1b36366c16b358d9b1b3609ad3666cc2d9ad446cd8d9b0d9b1b360b5a6d1b36366c135a6cd36685ad356b086cd8d9b0d9b1b360b66c6cd86cd8d9b04d9a6cd1b36366c16b358d9b1b3608d9b1b361b363616cd8d9b0d9b1b3609b34d9a366c6c2d99b31b36366c104
  decide +kernel

theorem part_lrrrlrrrlrrrllllr : start.l.r.r.r.l.r.r.r.l.r.r.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1b36366c363669b361b0d66b46c2d9b1b36366c361b36366c1366c6cd86cd8d85b36366c366c6cd8235a761b1b1b2763b0d8e99b0d9b1b05b3636364d9b1b361b3608d69ad1b46b49ad36366c3996c9cb416cd8d64d9b1acd609b3635a4b66c6c90b66c763b0d86cd8d9b05b3635b0d9b1b3609b36366c366c6cd82d9b1b361b36366c11d8cd8d68d9b1b360b5a6c6cd8d9b04d9b1ad86cd8d9b05ad36366c6cd821b36366c35a6b478b4d682d9b1b361ad36359ac1366c6cd86cd8d9b05b36366c366c6cd82366c6cd86b4d68da16cd8d9b0d9ac6cd826cd8d9b0d66c6c2d9b1b361b36366c104
  decide +kernel

theorem part_lrrrlrrrlrrrllll : start.l.r.r.r.l.r.r.r.l.r.r.r.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r.l.l.l.l (by decide +kernel) part_lrrrlrrrlrrrlllll part_lrrrlrrrlrrrllllr

theorem part_lrrrlrrrlrrrlllrl : start.l.r.r.r.l.r.r.r.l.r.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1b36366c366c6cd82d9a6cd1b36366c135a6cd36685ad3666cc2366c6cd86cd8d9b05b34d9b0d9b1b3609ab5366c6cd82d69b336684366c6cd86cd8d9b05b36366c366c6cd826cd8d9b0d9b1b360b669b346cd8d9b046cd8d9b0d9b1b0b66c6cd86cd8d9b04d9b1b361b363616cd3668d9b1b36082d69b36366c16b4d66cd09cd68b6b446b358d9b1b360b5a6cd36684d9ab516d6886cd8d9b0d9b1b360b669b346cd8d9b04d5a9b36366c16b4d9a6cd08d9b1b361b36366c16cd8d9b0d9b1b3609acd6366c6cd82d69b34d9a104
  decide +kernel

theorem part_lrrrlrrrlrrrlllrrl : start.l.r.r.r.l.r.r.r.l.r.r.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b1b361b0d9b1b360b66c6cd86cd8d9b04d9b1b361b36366c16b3668d9b1b3608d9b1b361b1b3635b0d86cd8d9b05b363b1d86c366c6cd826cd8d9b0d9b1b360b669b346cd8d9b04366c6cd86cd8d9b05b36366c366c6cd826cd8d9b0d9b1b360b66c6cd86cd8d9b046cd8d9b0d9b1acd60b66c6cd86cd8d9b04d9b1b361b36366c16cd8d9b0d9b1b36082
  decide +kernel

theorem part_lrrrlrrrlrrrlllrrr : start.l.r.r.r.l.r.r.r.l.r.r.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6cd8d9b0d8d9b1b361b0d9b1b360b66c6cd8d9b0d86cd8d9b04d9b1b361b36366c16cd8d9b0d9b1b3608d9b1b361b1b36366c366c6cd81ad358d69ac16cd8d9b1b361b0d66c6cd826cd8d9b0d9b1b360b66c6cd86cd8d9b04366c6cd86cd8d9b05b36366c366c6cd826cd8d9b0d9b1b360b66c6cd86cd8d9b046b4d68d69ad0d69ad1ad0b66c6b4d61acd635a6b41366c6cd86b4d8d616cd8d9b0d66c6b36082
  decide +kernel

theorem part_lrrrlrrrlrrrlllrr : start.l.r.r.r.l.r.r.r.l.r.r.r.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r.l.l.l.r.r (by decide +kernel) part_lrrrlrrrlrrrlllrrl part_lrrrlrrrlrrrlllrrr

theorem part_lrrrlrrrlrrrlllr : start.l.r.r.r.l.r.r.r.l.r.r.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r.l.l.l.r (by decide +kernel) part_lrrrlrrrlrrrlllrl part_lrrrlrrrlrrrlllrr

theorem part_lrrrlrrrlrrrlll : start.l.r.r.r.l.r.r.r.l.r.r.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r.l.l.l (by decide +kernel) part_lrrrlrrrlrrrllll part_lrrrlrrrlrrrlllr

theorem part_lrrrlrrrlrrrllrl : start.l.r.r.r.l.r.r.r.l.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1d69b0bac4eb4d85d9a23ac5d2758ba4366c6cd86cd8d9b05ad8da366c6cd826cd8d9b0d9b1b360b66c6b46cd8d9b046b4d366c6c2d9a6cd8d9b04d6c6c6cd8d85b34d9b1b36082e969d2d1acd61b34d9b1b360b5b3635a13669b36366c16b366c6b608d6cd8d685da689ad9b1ad0bad36104d6b636176689b5a2eb44758ba4eb17486cd8d9b0d9b1b360b669ad1b36366c1356a6cd36685ad3666cc235b1b1b363616d34d9b1b3609b334d9b1b0b5a6cd36684174b4e5a359b0d6c6cd8d9b05acd9a6cd09b35a2dad11ab66c6b42eb4d84d5ab5175a208
  decide +kernel

theorem part_lrrrlrrrlrrrllrr : start.l.r.r.r.l.r.r.r.l.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6cd366c6cd82d66cd8d6c1366c6cd8d9b05acd9a6cd08d6cd8d685d69b09acd9b1ad82eb4d84366c6cd86cd8d9b05b36366c366c6cd826cd8d9b0d9b1b360b66c6cd86cd8d9b046cd8ec761b0d9b1b360b66c6cd86cd8d9b04d9b1b361b36366c16cd8d9b0d9b1b36082ed3617589ad5b0bad11d62e93b317486cd8d6c366c6cd82d69b46cd8d9b04d66b1b36366c16b4d9a6cd08d69b1b36366c16ccd9b1b3609ad368d9b1b360b669b36366c104d69acd616cd689d8b91acd99b342d6b44dad1721b33668d9b1b360b5a9b36366c135a6ad45cd688d9a6cd1b36366c16b358d9b1b3609ad3666cc2da6ad441762e4d63ad17626b435a6b3585b35a275a2e46b4d9a6cd0b69ab584dad176208
  decide +kernel

theorem part_lrrrlrrrlrrrllr : start.l.r.r.r.l.r.r.r.l.r.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r.l.l.r (by decide +kernel) part_lrrrlrrrlrrrllrl part_lrrrlrrrlrrrllrr

theorem part_lrrrlrrrlrrrll : start.l.r.r.r.l.r.r.r.l.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r.l.l (by decide +kernel) part_lrrrlrrrlrrrlll part_lrrrlrrrlrrrllr
