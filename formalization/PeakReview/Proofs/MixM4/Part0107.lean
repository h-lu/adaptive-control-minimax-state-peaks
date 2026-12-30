module

public import PeakReview.Proofs.MixM4.Part0106

/-! Mixed root 4, leaves 2101566 through 2121002 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrllrrlrlrrrrrlr : start.l.r.r.r.l.l.r.r.l.r.l.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1ce3669ad0b671b34d684e71acd61738d66b08e71ad361738d69b09ce35a6c2e71ad3610d9b1b346cd8d9b05b36366c366c6cd826b358d9a6cd82d66cc6cd366c11b3635a366c6cd82d9b1ad1b36366c13669ad1b36366c16cd35a366c6cd820e71acd85ce3669ac273366c2e66cd8473366c2e71acd84e66cd85ccd9b086cd358d9b1b360b66c6cd1b36366c1366c6ccd985b358d99b34235a6c6cd8d9b05b34d6366c6cd826b36366c6cd82d66c6cd8d9b040
  decide +kernel

theorem part_lrrrllrrlrlrrrrrl : start.l.r.r.r.l.l.r.r.l.r.l.r.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.r.l.r.r.r.r.r.l (by decide +kernel) part_lrrrllrrlrlrrrrrll part_lrrrllrrlrlrrrrrlr

theorem part_lrrrllrrlrlrrrrrr : start.l.r.r.r.l.l.r.r.l.r.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6cd8d66cc2d9b1b3366136c5b623671b34d685b363669b3426cd9b0b66cd84366b1b336685acd98d9a6cd826cdb0b66cd846ccd98d9b1b360b669b346cd8d9b04db1acd616cd8d66cc20d9c6b3585b363666cc26d8b6c46ce3666b0b671b34d684d9b616cd9b086cd63666cc3666cc6c36c6d833666cc6cd8d9b06ccd98d9b1b360736366b607039726b1b8b7135a1b2dc4d68db1736272e41ad36365b26b439726b46d8b6c4d680
  decide +kernel

theorem part_lrrrllrrlrlrrrrr : start.l.r.r.r.l.l.r.r.l.r.l.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.r.l.r.r.r.r.r (by decide +kernel) part_lrrrllrrlrlrrrrrl part_lrrrllrrlrlrrrrrr

theorem part_lrrrllrrlrlrrrr : start.l.r.r.r.l.l.r.r.l.r.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.r.l.r.r.r.r (by decide +kernel) part_lrrrllrrlrlrrrrl part_lrrrllrrlrlrrrrr

theorem part_lrrrllrrlrlrrr : start.l.r.r.r.l.l.r.r.l.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.r.l.r.r.r (by decide +kernel) part_lrrrllrrlrlrrrl part_lrrrllrrlrlrrrr

theorem part_lrrrllrrlrlrr : start.l.r.r.r.l.l.r.r.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.r.l.r.r (by decide +kernel) part_lrrrllrrlrlrrl part_lrrrllrrlrlrrr

theorem part_lrrrllrrlrlr : start.l.r.r.r.l.l.r.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.r.l.r (by decide +kernel) part_lrrrllrrlrlrl part_lrrrllrrlrlrr

theorem part_lrrrllrrlrl : start.l.r.r.r.l.l.r.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.r.l (by decide +kernel) part_lrrrllrrlrll part_lrrrllrrlrlr

theorem part_lrrrllrrlrrll : start.l.r.r.r.l.l.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6b3635a6c6cd0b59b1b3636684d9acd85ad9a2399acd85ad66c2762e90f31749ad1ad3586b36366c6cd82d9c6cd8d9a1366ccd616b666c2366cd3585ad99b09d9c2ecc416b4d635a6c399b34d616b666b09d9c2eb11b670bb313a5c826b4d36636c5d89b1d8ba4d82d9a6cc72d3635a6c11ad363668dace176274ba474ba4d682d9b1b3474ba4d68d69ac1359b1ad3635985acd359a6cc20d9c6cd3585b3359b09d62ec46b662db313586b4d8d9b0ecc5d989d2d1d2e4d68366c6cd1d3a34b6643666b1b3636686b34d9a6cc0b669ac6b4d8d9b06b36359b1b341acd99ac366b3410
  decide +kernel

theorem part_lrrrllrrlrrlrl : start.l.r.r.r.l.l.r.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1ab536366c36c6b61b174ba4d6835a65ac9b636c362e9d1b10d9a6cc6b4d8d9b06cd358d9b1b3602d9b1b346b4d8d9b06cd8d9a3595b21b363669ac366c6cd3581399b361ccd86d98ecc16b66c2d6cd853a5d286b4d63636b1b0d9b1b3636686cd8d9b1b340b59b1b1b58d86cd99b0d9b336047336366c3b1d82d6cc6b61b14db1b1b361ccd66b0e66d605b3636366c35acd86b6c0874ba4d68d6a6c3666cd3585b33669ac26d98bb311ad9c2db313a5d20d69b1ad361b3666c366c3a742ecc5d89ad01762e94d6a356a6c366c6c6cd86d98db05ad8d6c3a7423a746c56b4d26cd8d9b0db31b60b5b1ad873a10d66c6cd8762ec4d68d69ac1b36366c3a5d26b46b4d808
  decide +kernel

theorem part_lrrrllrrlrrlrrll : start.l.r.r.r.l.l.r.r.l.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6b59b0b5b13cc5e623a5d26b4366c6b1ac6d98d61b3366c6cd0d99b3636605b3362d9b135b33616b620d6c5ad89d2e91d2e935a1b636366c399b34d61ccdac0b666c6cd86d98db0435a6b46b4d8733669ac2d6cd36136cc5d988ecc5d989d2e41ad36366c35acd85ad89d2e91d2e935a02
  decide +kernel

theorem part_lrrrllrrlrrlrrlr : start.l.r.r.r.l.l.r.r.l.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1ad36366c6cd82d69b1b36366c13666cd8d985b3366c6cc23666cd8d985b3366c6cc26b59b0b5acd84366c6cd86b66c1b36366c35a86cd8d9a366c6cd8366c6cd1b36366c05b36366c366c6cd8366c6cd86ad0d99b1b36366c1b336366c6cd808d9b1b36366c1b36361ad66c35acd816ccd9a6b0b666c4db316d9886cd8d9b0d68d9ad0d9b1ac6cd8d9b06cd358d9b1b3602d9b1b346ad1b668d686ce366c6cd0d9c6cd8d9a0435acd85ad66c2798ba4762e935a1b36366366c6cd82d9a6b1b36366c1359b1b36366c16ce366c6cd08d66c6cd8d9a16ce366c6cd09ad9a6b0b5b336106d98bb313a5a3a5d26b43666c6cd8d9b05acd8d9b1b3609b33669ac2d9b34d611b33669ac2d99b34d6136ce1766202
  decide +kernel

theorem part_lrrrllrrlrrlrrl : start.l.r.r.r.l.l.r.r.l.r.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.r.r.l.r.r.l (by decide +kernel) part_lrrrllrrlrrlrrll part_lrrrllrrlrrlrrlr

theorem part_lrrrllrrlrrlrrr : start.l.r.r.r.l.l.r.r.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x74ba4d68d69b0e66cd3585b33626d98b6cc46d98b6c4e9720d726b46b361ad8d9b0e9d0bb17626b40d9b1b3474ba4d68d69b06cd8d9a35a6c6b3602d9b1b3474ba4d68d69b05b363668e9749ad1ad3609acd8d69b1b342d66c6cd8d9a10
  decide +kernel

theorem part_lrrrllrrlrrlrr : start.l.r.r.r.l.l.r.r.l.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.r.r.l.r.r (by decide +kernel) part_lrrrllrrlrrlrrl part_lrrrllrrlrrlrrr

theorem part_lrrrllrrlrrlr : start.l.r.r.r.l.l.r.r.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.r.r.l.r (by decide +kernel) part_lrrrllrrlrrlrl part_lrrrllrrlrrlrr

theorem part_lrrrllrrlrrl : start.l.r.r.r.l.l.r.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.r.r.l (by decide +kernel) part_lrrrllrrlrrll part_lrrrllrrlrrlr

theorem part_lrrrllrrlrrrll : start.l.r.r.r.l.l.r.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6cd8d9b0e5c9b1ad360d9b1b346ccb59b0359b1b34d986b34d99b302d9a6b1acd8d9b05acd8d9b1b3426b3666b0b66b34435a6c78bc4d8738d2db1b86c46ccb9726c3665b363486cd3668d9b1b360d99b31b36366c05d2e9358d69b0d66b3661b36b06c5ad66c2d6b36139720d69b1acd86cda35b0d8bb31d86c43669b346cd8d9b06cd366366c6cd808
  decide +kernel

theorem part_lrrrllrrlrrrlrl : start.l.r.r.r.l.l.r.r.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1cdb0b9b84e5c8d69acd985acd66cc274b90d9b361b36c1cc5acd98d99b342d9ac6b36684d9cd16cda20dc5b89ad1b366c2d9b44d6873636c362db1b3586d8dac1ce10d9b1b361ad3635a6c1b36366c366c6b3602d99b33585b3666b09b62ec46d66c2ecc4e97486cd3668d9b1b360b669b31b36366c1366b3585b359ac23669ac6cd8d9b05b34d6366c6cd826b3666cc2d9acd6106b59b0b6ce13968ec5d26b43666cc6cd8d9a1b3358db341b63b05acd8d9b1b342d99b34d9a136b45b6206cd8d66c3969b1cb4d8366c6cd1ad3635a6c04
  decide +kernel

theorem part_lrrrllrrlrrrlrr : start.l.r.r.r.l.l.r.r.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x74b4d8d69b0d9b3585b39b09ad1b59c2ecc4e5a0b5a6c6cd86d8b6c4d68ec5d26b413669b31b36366c16ccd6366c6cd08d9b1b34762e935a35a6b05b363668d69ac6b4d826b363669b30b666ccd610
  decide +kernel

theorem part_lrrrllrrlrrrlr : start.l.r.r.r.l.l.r.r.l.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.r.r.r.l.r (by decide +kernel) part_lrrrllrrlrrrlrl part_lrrrllrrlrrrlrr

theorem part_lrrrllrrlrrrl : start.l.r.r.r.l.l.r.r.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.r.r.r.l (by decide +kernel) part_lrrrllrrlrrrll part_lrrrllrrlrrrlr

theorem part_lrrrllrrlrrrrll : start.l.r.r.r.l.l.r.r.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrllrrlrrrrlrl : start.l.r.r.r.l.l.r.r.l.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1b636c39c36c6d87383671b586cd8d86cd8d9b6073359b0e71b60d9ce1b39c03935b1b361ce1b636c39c1ad366d86cd839c6c6cd86ce70d9ce018db16d89ad1b39c2d9cc4d9721cd8d9b4362dc6cd616e366b09b8b7106e2dc4d68db16d89cb90db1cd86c5b366c366d83620d9b385b366c26ce70b673846cd9c2d9b36135ce16b9c21b3636cd0d9b1b0e66cd8738d9b02d9b1b34d686cd8db341ccd9b0e66cd811b39c366c36c6d82d9ce1b39c1d8ec13671b1b361b366c366cd816ce36b0d9c6c366ce1b367021ae70b5cc4e9748e9749ad0e71acd61738d66b09b366c2d9ad847335a6b0b99acd84d6b3616d9883b17626b474ba4d61b366c366d8371b82d9b3616cd9b09d98bb100
  decide +kernel

theorem part_lrrrllrrlrrrrlrr : start.l.r.r.r.l.l.r.r.l.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x72e4d68d726b436c5b626d8b6c46d8b6c4db16d8835a6b46b4d686d8db0e70b6c6d87310d69b1b361cb935a39726b41acd8d9b0d69ac6b4d80e56a6d1ab5361b62db13a5d23b15d8a6b506ad4d8d5a9b0db16d89cb91d8aec535a81b36366c35a6c6b360d9b1b346b4d8d9b00
  decide +kernel

theorem part_lrrrllrrlrrrrlr : start.l.r.r.r.l.l.r.r.l.r.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.r.r.r.r.l.r (by decide +kernel) part_lrrrllrrlrrrrlrl part_lrrrllrrlrrrrlrr

theorem part_lrrrllrrlrrrrl : start.l.r.r.r.l.l.r.r.l.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.r.r.r.r.l (by decide +kernel) part_lrrrllrrlrrrrll part_lrrrllrrlrrrrlr

theorem part_lrrrllrrlrrrrrl : start.l.r.r.r.l.l.r.r.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrllrrlrrrrrrlll : start.l.r.r.r.l.l.r.r.l.r.r.r.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x73366c2e66cd84d6b3616d988d6b3616d9c274ba435a6b46cd8d9b05ad358d9b1b3609acd63666cd0b66b1b3366846b4d6366c6cd82d69ac6cd8d9b04d9c6cd8d9a16ccd9b1b3420d6ce16b9c2798bb11d98bcc4d686cd8d9b1b360b66c6cd8d9a1366c6cd616d8d9ac2366c6cd8d9b05b36366c6cd09b3669ac2d6ccd840
  decide +kernel

theorem part_lrrrllrrlrrrrrrllr : start.l.r.r.r.l.l.r.r.l.r.r.r.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1ce366c2e71b36139c6cd85ce366c239c6cd85ce366c273366c2e66cd8435a6c6cd8d9b05ad358d9b1b3609ad36366c6cd82d66c6cd8d9b046b36366c6cd82d69b1b36366c135a6c6cd8d9b05acd8d9b1b3608366cd85ccd9b09b3670b66ce11b366c2d9b36135b385ad9c21b36366c6cd8359b1b66c0e71ad358738d69ac0b66c6cd8d9b05b36366c6cd826cd8d9b1b342d9b1b36366840
  decide +kernel

theorem part_lrrrllrrlrrrrrrll : start.l.r.r.r.l.l.r.r.l.r.r.r.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.r.r.r.r.r.r.l.l (by decide +kernel) part_lrrrllrrlrrrrrrlll part_lrrrllrrlrrrrrrllr

theorem part_lrrrllrrlrrrrrrlr : start.l.r.r.r.l.l.r.r.l.r.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x738d69b0b671ad3584e71b361738d9b08e71acd85ce359b09ce366c2e71b3610d9a6b46cd8d9b06cd8d68d86cd8d99b30d9b1b336605ad358d9b1b360d69ac6cd8d9b0366c6cd8d9b06cd8d9b1b3602399b361ce36c1b39c36738173366c2e66cd84d9b385b366c21ad358d8dac6c3671acd61b38d66b02d66c6d9b06b36361ce35a6b0d9c6b4d604366cd85b366c26cb64738d9b0b9c6cd84d9b61736c21b6366b0b6c6cd613716e2359ac6cd36685acd63666cd09b8d9b0b66cd841cd8b9b13972366ce16ce709b62dc4366cd85b366c26cb646cd8d66cc2d9b1acd984e6c5cd880
  decide +kernel

theorem part_lrrrllrrlrrrrrrl : start.l.r.r.r.l.l.r.r.l.r.r.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.r.r.r.r.r.r.l (by decide +kernel) part_lrrrllrrlrrrrrrll part_lrrrllrrlrrrrrrlr

theorem part_lrrrllrrlrrrrrrr : start.l.r.r.r.l.l.r.r.l.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1cb93972397272e4367385b39c26d8b6c46b98b673136c5b620e5c9ad1cb935a1ad8b5b136c5b6236c5b626d8b6c40e5a6b46b4d9b1b3606d8b6c4e5c8db176274b906b4d8d9b0db16d89ad1d8bb135a0395ca6b51ab5361b62d73136c5b6237315b629d2ba5072b94d6a356a6c36c5b62762ec46d8adb14d6a06cdb1d836c6730e9749ad1ab5360d9d31b361ad358d5a9b00
  decide +kernel

theorem part_lrrrllrrlrrrrrr : start.l.r.r.r.l.l.r.r.l.r.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.r.r.r.r.r.r (by decide +kernel) part_lrrrllrrlrrrrrrl part_lrrrllrrlrrrrrrr

theorem part_lrrrllrrlrrrrr : start.l.r.r.r.l.l.r.r.l.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.r.r.r.r.r (by decide +kernel) part_lrrrllrrlrrrrrl part_lrrrllrrlrrrrrr

theorem part_lrrrllrrlrrrr : start.l.r.r.r.l.l.r.r.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.r.r.r.r (by decide +kernel) part_lrrrllrrlrrrrl part_lrrrllrrlrrrrr

theorem part_lrrrllrrlrrr : start.l.r.r.r.l.l.r.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.r.r.r (by decide +kernel) part_lrrrllrrlrrrl part_lrrrllrrlrrrr

theorem part_lrrrllrrlrr : start.l.r.r.r.l.l.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.r.r (by decide +kernel) part_lrrrllrrlrrl part_lrrrllrrlrrr

theorem part_lrrrllrrlr : start.l.r.r.r.l.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l.r (by decide +kernel) part_lrrrllrrlrl part_lrrrllrrlrr

theorem part_lrrrllrrl : start.l.r.r.r.l.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.l (by decide +kernel) part_lrrrllrrll part_lrrrllrrlr

theorem part_lrrrllrrrlllllll : start.l.r.r.r.l.l.r.r.r.l.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x6
  decide +kernel

theorem part_lrrrllrrrllllllrl : start.l.r.r.r.l.l.r.r.r.l.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1acd968d96a73390d66b46b399682b5b1ad61d35ac14e672731ce4e706ce2d3b19b88db19b89cd3981b389acda35a730d9ad1ab39683436c66a9b398734e98f2730732d4d9b1732366c672a763936c607266ace5a355a9b390d6b46acdc5a0c9ce6367386ce70366ce1b361b398d9b03b1cc6d8c6e70e61d398ec63b387340e6c6e139a731ccd9b1b3606cb5399c8e99b274e606ce20
  decide +kernel

theorem part_lrrrllrrrllllllrr : start.l.r.r.r.l.l.r.r.r.l.l.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x6cd8d9b636c0d6a734734e60d9c4d9b1b4d86b58d66d064d9c6c738d86cdb1b60d9b1b361b636c072d935c86cd8d9c6c366c6cdb1b6036710db1cd86cd86d8db0e70734e639a6cd8d9b01b36a36c26d3636c69b360d6a6c7353983670c6cd8d8e718d9cc6cd86d8db06cd8d9b0db1b60365b49ad90d9b1cc6ce361b36c6d8366c6cd86d8db01ae4d680
  decide +kernel

theorem part_lrrrllrrrllllllr : start.l.r.r.r.l.l.r.r.r.l.l.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.l.l.l.l.l.l.r (by decide +kernel) part_lrrrllrrrllllllrl part_lrrrllrrrllllllrr

theorem part_lrrrllrrrllllll : start.l.r.r.r.l.l.r.r.r.l.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.l.l.l.l.l.l (by decide +kernel) part_lrrrllrrrlllllll part_lrrrllrrrllllllr

theorem part_lrrrllrrrlllllrl : start.l.r.r.r.l.l.r.r.r.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6
  decide +kernel

theorem part_lrrrllrrrlllllrrll : start.l.r.r.r.l.l.r.r.r.l.l.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1b36358d9ad0d9c6b4d86cd8d69b03671ad361b3635ac1b3670e66cd80ec6cd86b98c74dc6c3b1b381d366c36c730db361d36700d9ad61b613a731d8c798e61b98e98e71b361ce36c06cd8cd9c53b1b386b630db19b3631d366c3b1cc0736362366cd86ce359b06d8d9cc1ae6366ce0e9b606cd8d9b0e5a35b361cb4366c6cd8d9b06ccd8d9b1b360359b1b36366c1b36358d6cd81ccd66c3671b3635806d2d72b44e5b21b3635a6b4366c6b0d9b361b366c0e66cd8738d9b06b6366ce03b1b386b6347366c3b1cc1d3670db1cc366c6cd8d9b06b4d635b3600d96c9ae40
  decide +kernel

theorem part_lrrrllrrrlllllrrlr : start.l.r.r.r.l.l.r.r.r.l.l.l.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1d8d9c36c636ce1d343a6cc76347670e9a0d9b19b3631ae63670d9b8686ce70d98d9b18ec6cd86b98d980db1b135b19b2734ec61d8d36c63731cc1cab5366c67388d9c572a6cd8cd9b181b32366c6b4d686cd8d61b366c366cd81ccd66c39c6b360d6c6cd9c076366c35cc730db361d8d9c0e9b361b63986b36366c6cd835a6b1ad9b006cb6935b21b4e639c6cd873360e71b61b8d86cd9b0d9b380db1cc6cd8c74d9c3b1a1d8d9c36c68e6cd87639035b26b40
  decide +kernel

theorem part_lrrrllrrrlllllrrl : start.l.r.r.r.l.l.r.r.r.l.l.l.l.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.l.l.l.l.l.r.r.l (by decide +kernel) part_lrrrllrrrlllllrrll part_lrrrllrrrlllllrrlr

theorem part_lrrrllrrrlllllrrrl : start.l.r.r.r.l.l.r.r.r.l.l.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1ad8d9cc39b60da6d86e0d9b1ad686cd8d686cd9b0e66cd81ccd9b0d9c6cd835b1b36700d96d26b64367386cd86d8d9b06cd8d9b0da6d81cce639c6d86e360d9b1ad1b626cd9b0e71b601cb64d68366cd856cd9b0a6b98b673851b3670ad9b3614d7315ae70a1b36366c6b0d9b1ad9b0366ce1b366c0e3671b33616cd8d6cd09b366c2e71b36111b366c399b60db1ad82b66ce16cdb09b62d6c44d9b1ad686d8d6a1b366c399b36071b3635ac366c6ad0d9b361b366c0a0
  decide +kernel

theorem part_lrrrllrrrlllllrrrr : start.l.r.r.r.l.l.r.r.r.l.l.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b36366c36c6d836c6b61ce0e9cc73366c399b60738d9b0e71b0d9ce1b39c0365b6272d90d9b1b361b636c1b36366c36c6d81cce4e70e731b370d9b01ad935a0da6d86c738c73366c39c6cd835b1b398366ce1b366c1b636c06cd8d9ab0d6c6cd81ad8d9b0e6d0db1b61b839c9b39c367381ccd9b0e66c366c6ce700d6c6cd86b40
  decide +kernel

theorem part_lrrrllrrrlllllrrr : start.l.r.r.r.l.l.r.r.r.l.l.l.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.l.l.l.l.l.r.r.r (by decide +kernel) part_lrrrllrrrlllllrrrl part_lrrrllrrrlllllrrrr

theorem part_lrrrllrrrlllllrr : start.l.r.r.r.l.l.r.r.r.l.l.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.l.l.l.l.l.r.r (by decide +kernel) part_lrrrllrrrlllllrrl part_lrrrllrrrlllllrrr

theorem part_lrrrllrrrlllllr : start.l.r.r.r.l.l.r.r.r.l.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.l.l.l.l.l.r (by decide +kernel) part_lrrrllrrrlllllrl part_lrrrllrrrlllllrr

theorem part_lrrrllrrrlllll : start.l.r.r.r.l.l.r.r.r.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.l.l.l.l.l (by decide +kernel) part_lrrrllrrrllllll part_lrrrllrrrlllllr

theorem part_lrrrllrrrllllrl : start.l.r.r.r.l.l.r.r.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x73a8dd42d359ad1ad3686ad635a6ad05d36b0dd08d6cc355cb46ab539c875356cb419b3a63cc26d36366c365a72d1cb64dc839356d1ad4d86ad63572d061adc6d1839575356b439d42e51b51d4da8dd42ec535a732d1ccb4db16c86ad68d69ccb417535ad0dd4235b302
  decide +kernel

theorem part_lrrrllrrrllllrrl : start.l.r.r.r.l.l.r.r.r.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6
  decide +kernel

theorem part_lrrrllrrrllllrrrl : start.l.r.r.r.l.l.r.r.r.l.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6cd58d66ce2d435ac6cd60ae9b61ba14d9c5a9b363366c46cd8cd994ec731ad8c1ab366c5cc8d9c5a9b362d9b10666b365a3569b362d90d6b46ce65a0a355a9b3633951b38ae54db19b36286ce65a3569b362d41a66ad5a356a732b5436c6b58331b63366c53a6ce1d8d0e9cc6d8c7670e9c8366c5ca9b370d366c61b36336714db1b386b63903670cd9c56a9b634d6c61ad8ad9c53a731d8c1ab4d9b17323956a6cd8cd9b107260
  decide +kernel

theorem part_lrrrllrrrllllrrrr : start.l.r.r.r.l.l.r.r.r.l.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6cad4e672399b29d3983569b38b51cab536c66ce20e4cd5ab46ab5396a86d6356ad064e731ce1b36366c366c6cd81b633718da730e69d8c798e607363627335398e72730d5a6cb51b8cd5399c83930e729d387394d9cc6cd81ad8cd994e726d8c399b629e639a06e38672b54e728e5729d34356a6e2d46b8ae54e9a6e28364c6cd8d9b836c6cd835b1b361cdb03a731ce36c39c6c1ce36c371ac367386cd9b00db1ad395a86cd84e69b36366c1b36366c36c6cd81ccd94e9cc3a729d381b6361c0
  decide +kernel

theorem part_lrrrllrrrllllrrr : start.l.r.r.r.l.l.r.r.r.l.l.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.l.l.l.l.r.r.r (by decide +kernel) part_lrrrllrrrllllrrrl part_lrrrllrrrllllrrrr

theorem part_lrrrllrrrllllrr : start.l.r.r.r.l.l.r.r.r.l.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.l.l.l.l.r.r (by decide +kernel) part_lrrrllrrrllllrrl part_lrrrllrrrllllrrr

theorem part_lrrrllrrrllllr : start.l.r.r.r.l.l.r.r.r.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.l.l.l.l.r (by decide +kernel) part_lrrrllrrrllllrl part_lrrrllrrrllllrr

theorem part_lrrrllrrrllll : start.l.r.r.r.l.l.r.r.r.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.l.l.l.l (by decide +kernel) part_lrrrllrrrlllll part_lrrrllrrrllllr

theorem part_lrrrllrrrlllrll : start.l.r.r.r.l.l.r.r.r.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6b6366c3b1ad83374714d9b1b361b36359b06ce1b36366c35b1b360c359b1b4d86cd6359ad069b635b0e9ad829b39c366c730da6c6cd835a6d0d9b1b3986cd8d9b0683a746e15a9b36359ac35b1b360ce9ad873a146b58d66b43a6b582b74714d69ad1cb4e686b358d69b8cd41a6cd8d9ac35b1b358302
  decide +kernel

theorem part_lrrrllrrrlllrlrl : start.l.r.r.r.l.l.r.r.r.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrllrrrlllrlrrl : start.l.r.r.r.l.l.r.r.r.l.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6b39c5a8e65a6cd8cd9c4366b46acd9c5a834d9ac6cd686b5ac18e66a731ce63718f2706ad3968d9b19cc9ce4e606b4da1acd6365a734366c6b35a0d98366c67326d8d36c61ad8d366c63a6ce1d8c1cab5366c66ce2366c5ca9b39c34d9b181b29ab365a3996a6d8cd90d9ab1ab36716a0d1d398ec6366c6d686cd8d839cc7631b38d69ac39c6b4d80d9b86cc6cd8c73670f1c86e6366c36731cc39b8d87636700d726b4399b27361cce63a706ce3353666c8d9b19b389ce70db181ad3680
  decide +kernel

theorem part_lrrrllrrrlllrlrrr : start.l.r.r.r.l.l.r.r.r.l.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1cd398e69cc365a733646d8cd93673035a6d0d66d1ad361acd68d672d068d9b1b361b361b636c39c1cd366e1b360e71b1b361b39c3673806b6366c35a1b371b836c6d86cd8369b1cd39835a6d0399b36366c1b398d9b0db1b60733a63a730d9cc74e072d935a1b4e6366cd8d9b03569b347334e6836711b6366c39c369b61b0e71b1b8d86cd9c367381b366c399b60d6c6ce60366c6cd586b90d9b1b61b6361b636c39c1cd398e69b39c366c06b4d680
  decide +kernel

theorem part_lrrrllrrrlllrlrr : start.l.r.r.r.l.l.r.r.r.l.l.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.l.l.l.r.l.r.r (by decide +kernel) part_lrrrllrrrlllrlrrl part_lrrrllrrrlllrlrrr

theorem part_lrrrllrrrlllrlr : start.l.r.r.r.l.l.r.r.r.l.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.l.l.l.r.l.r (by decide +kernel) part_lrrrllrrrlllrlrl part_lrrrllrrrlllrlrr

theorem part_lrrrllrrrlllrl : start.l.r.r.r.l.l.r.r.r.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.l.l.l.r.l (by decide +kernel) part_lrrrllrrrlllrll part_lrrrllrrrlllrlr

theorem part_lrrrllrrrlllrr : start.l.r.r.r.l.l.r.r.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1d35ac39d42b95359ad1ab5399a1b358d59ab5069ad8d6b0e9b5828d66b46ad365a1ad68d9ab415d36b0dd429ccd39c8d9cc738355a9b8cd46ce2d53b19b8c0d9c4d66b46b53686ad6359ab4190dc7156b58d66b43a6d60add1c51d4d6b0dd0ae54d6732d1b2d366c5b21ab5a359ccb415b58d6b43a6d60a0bb8e29d1caba6b5873a1728e87538db8e29d04
  decide +kernel

theorem part_lrrrllrrrlllr : start.l.r.r.r.l.l.r.r.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.l.l.l.r (by decide +kernel) part_lrrrllrrrlllrl part_lrrrllrrrlllrr

theorem part_lrrrllrrrlll : start.l.r.r.r.l.l.r.r.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.r.r.r.l.l.l (by decide +kernel) part_lrrrllrrrllll part_lrrrllrrrlllr
