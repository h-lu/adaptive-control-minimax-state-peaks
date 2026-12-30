module

public import PeakReview.Proofs.MixM2.Part0047

/-! Mixed root 2, leaves 845631 through 863592 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M2

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrllllrrr : start.l.r.r.r.l.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1cb4e97235a6b90d9b616b4d9b09ad90d69cb46b4e5c86d8bb136c5b62369749b398b6c40db16e27362dc46cb6c4d65b621ad367360b669b366c135a5b34872d3968db1789d8bc439b616d89cdb0b6c46cd9b0b6736136c6cd85b366c20365b89ad1ad49b2e71365ce239c5b4db09ab59073a2dd1358d696b493b1e174c9ce2d91b398d9ce0b9a6ce1b366c1396c5ab480
  decide +kernel

theorem part_lrrrllllrr : start.l.r.r.r.l.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r (by decide +kernel) part_lrrrllllrrl part_lrrrllllrrr

theorem part_lrrrllllr : start.l.r.r.r.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r (by decide +kernel) part_lrrrllllrl part_lrrrllllrr

theorem part_lrrrllll : start.l.r.r.r.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l (by decide +kernel) part_lrrrlllll part_lrrrllllr

theorem part_lrrrlllrl : start.l.r.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6cd366c366c72d358359b31b36366c0da6ad9a1d68359ac78b4f1686d8bc4dc5c8d9b361736c26cd9b0b9b6106cd359a359ac78b4f1681ad359a7368bd1350ecb9640d69b1ba2e4d6878cd2ea6c7361cc46cd8d69b0d578cd21b3366c36a8d5b31b06b5a3669b0b69ab6684e9b45e88d9b1b26cd8d9b05b363535b1b3608d9b1a6b6361b39b05b3634d6c688e6d85e26b46d35a6cd82e6b6139ad9a173a21b58d8e6c3c62d9b1b361b46b366c361ad9a363a6c10d69b1b39d0b646ccb6646cd8f169b0d5738f0d2035a6ccd9a1ad3666cc1e31acd98d9b1acd835b26ccd9a0eb461b36366c36a8d9b1b361b0ea6c74e0d69b1d8b4e5a1e334b5b1b1cd86e3846cd8d66c355e38d21b33598daa35a9b00
  decide +kernel

theorem part_lrrrlllrrl : start.l.r.r.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1acd8366c6cd86cd8d9b0366c6cd86cd8d9b06cd366c366c6cd80d9b1b361ad358e5a6b41b36366c366c6b3606cd8d9b0d9b1ad358366c6cd86cd8d9b00ec5c9cb4768bb13b1721b358d8d9b0da6c7360b59ad1b1ad361ad8d8d9b046b363969ac39b1d8763c16cd8db0db1d821acd8e5a6b0f1c696cd8db0f1c2366c6cd86abc71a41b5b0bb13b1788d9b3616d709cd9b0bb10d9a6cd86c6cd8d86cd636369b05b36366c368d66b46c35a6cd86b46cd8d823c5a6b4762f13c5a1b3639b0e6c760b5b1b1b361b3639b043b17278b46db0bb13b17886b636366c369b1cd82d66b46b46d8d86cd636366c11acd8e5a6b0db1d878c5cd8ec36c76080
  decide +kernel

theorem part_lrrrlllrrrlll : start.l.r.r.r.l.l.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1b35a366c6b42db1b36366c1366b46cd8d616d8d9b1b3608d99b26cd8d9b05b36364d9b1b36823569ad1b29b35a3665b8d886cd8d366c6d505ab5368d94d59ad1aa2366b35a16d6c26cd9ad0bb11b6366c6cd82d9b35a136c6cd366c17366c21b36366c35b348d69b361b43669b361b1ab5a360b66c6cd61cce62e71cf046cd8d9b0da5ad21b36359b0d5738d88d9b1b361b66410
  decide +kernel

theorem part_lrrrlllrrrllr : start.l.r.r.r.l.l.l.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1ad35a366c6c2d9b1b36366c1366b46cd8d85b36366c6cd823666c9b38d9b05b3364d9b1b3608da6c6ca6cd8db16b621ad4d8d94d9b1cce62d9b8416cd8e5369b1b288d9b36366c16cd66b09b35a6cd82e6cd846ce366c6cd82d9ad35b04db1b36366c16cd66b421b36366c365b2366c6cd86b4366c6cd86d2d691b36366c35a0b66c6cd86d2da46cd8d9b0d686cd8d9b0d7316cd88d9b1b361cb6410
  decide +kernel

theorem part_lrrrlllrrrll : start.l.r.r.r.l.l.l.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.l.l (by decide +kernel) part_lrrrlllrrrlll part_lrrrlllrrrllr

theorem part_lrrrlllrrrlr : start.l.r.r.r.l.l.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1b36366c6cd82d9b36366c135b1b36366c16cd9a6cd82366c6cd8d9b05ad8d9b1b3609b36366c6cd82d9b36366c10d9b1b361aad9b11b36366c35a86cd8d9b0da8d9b1b361b05b36366c367316cd88d9b1b361b4b5b10d9b1acd61b34b66c46cd8d9b0d5b3482366b4d9a16d6c26d9b0bb11b3669b360b9b361366b35a16da21b36366c36366c6cd86c3669b361b1ab5a360b66c6cd86b91b36366c3686cd8d9b0da8d9a6cd1b04369b3366c1735ac26e8b91b36366c6cd82d9b34d9b04d6c6ccd9b05cd6b421b3366c36356cd1b0e9b1b60b66c6cd86b546cd8d9b0da1b3366c36356cd1b047a2e4d68db3617627a2e436a6c7361e385b34d9b0d8d6b1b0da9b1cd820
  decide +kernel

theorem part_lrrrlllrrrl : start.l.r.r.r.l.l.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r.l (by decide +kernel) part_lrrrlllrrrll part_lrrrlllrrrlr

theorem part_lrrrlllrrrr : start.l.r.r.r.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1acd8d69ac3b1789d8b91b62ec4ec5e20d9b1b361ad358e5a6b40d9b1acd878b4d68ec5c9d8b906cd8d9b0d9b1acd6035a6b472d39721cdb0b6c4db61762367316d89b3662e6c41acd8d69ad0ec5c9e2d1b62ec4db17881ad35a3c5a78b436d85d89b62ec46cd98b9b61366ce1736c20d9b1acd61cb4d68ec5c9d8b900
  decide +kernel

theorem part_lrrrlllrrr : start.l.r.r.r.l.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r.r (by decide +kernel) part_lrrrlllrrrl part_lrrrlllrrrr

theorem part_lrrrlllrr : start.l.r.r.r.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.r (by decide +kernel) part_lrrrlllrrl part_lrrrlllrrr

theorem part_lrrrlllr : start.l.r.r.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r (by decide +kernel) part_lrrrlllrl part_lrrrlllrr

theorem part_lrrrlll : start.l.r.r.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l (by decide +kernel) part_lrrrllll part_lrrrlllr

theorem part_lrrrllrl : start.l.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1b34d99cc366c6ce3660eb1d6835b346b4d9b074e8366b1ad35a1ad35a35a72d06cd8d9b0d66b1ad35a06ccd63969cb472e4d683666c6b3635a6c06b4e3635a6b46b4359b1b31ad3968d69ad0359ad331ad35a66cc0366731b3636706ccd98d9b1b3606b5a359ad06cd8d99cc3666cc6cd8d9c0dac6cd681b36366c366c6cd60d9b1b361b36366c0d99cc6cd8d9b06ccd98d9b1b360366c6ce1ad35a35a6b41b36366c359b1acd606cd3599acc399b1b38d98035a75a3ad0ce9d861ad3ad1d686763b0c0
  decide +kernel

theorem part_lrrrllrr : start.l.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6cd8d99b30e6731b33670366b46cd68366c6cd8d9b073398d9b1b3606b5a366b40d9b1b361b36366c1b36366c366c6cd81b358d9a6cd8366c6ccd9a06cd8d9b0d9b1acd60d9b1b361b36366c0d99b31b36359ac1b3366366c6cd803666cc6ce366c1b3663666cd81b4d68da6b41b3366366c6cd83671b386cd8d9b0359ad1ad35a06cd8d9b0d9b1b360d9a6cd86cd8d9b035b1b33661ad98d66cc0d9b1b361b36366c1b36366c366c6cd81b3366366c6cd83666cc6cd8d9b0035a6cd6c39b43366b351d6861ad3b1d85d68eb420
  decide +kernel

theorem part_lrrrllr : start.l.r.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.r (by decide +kernel) part_lrrrllrl part_lrrrllrr

theorem part_lrrrll : start.l.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l (by decide +kernel) part_lrrrlll part_lrrrllr

theorem part_lrrrlrll : start.l.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6b4ad5b252b969594
  decide +kernel

theorem part_lrrrlrlrl : start.l.r.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6cb4e5a365b2365a6ad0d9b1ac6cd60d66c78b4d6872d358e6b1726e8b41acd68d9a6b360365b49e2f11b3c2e7611ad39b0b67384d696b4872b94d5365a6cb40d969e2d1cce6d0b646cf0d8b66991b3635636a1acd4b64ad650
  decide +kernel

theorem part_lrrrlrlrr : start.l.r.r.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1b2d93b1762365b23666cc5b336626ad4365b278bc46cb646ccd98b66b1356a0e5c9ad1e2f139686cd9ac2d9b36136cd85b5b08d9b316cd989b366c2d9b36106b4d68f1789ad0d9b361736c275a2f11b3662d9b3139b3617366c20365b2762ec46cb711ad36c2d69cd84d96d21b2d93c5e235c5b388d69cd85ad39b09ad2d690366c6c6b53616cd8d8d9b09b36366c366c6cd82d9a6cd86cd8d9b046cd8d9366c6cd82d9b1b26cd8da6d046cb535a365359ad46cd8b64366c6a6cd8d6a0b5a6c6ca6b368d9446cd8d8d9b0b5a6b44d66cd1b36366c174d6b42366c6c9b36366b05b36364d6c6cd82366c69b36361ad34da6c16cd8d4d9b1a21b3364b666c92b666c96ccd9250
  decide +kernel

theorem part_lrrrlrlr : start.l.r.r.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.l.r (by decide +kernel) part_lrrrlrlrl part_lrrrlrlrr

theorem part_lrrrlrl : start.l.r.r.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.r.l (by decide +kernel) part_lrrrlrll part_lrrrlrlr

theorem part_lrrrlrr : start.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6ccd98d9b1b336683666c6d366c0d99b31ad50d9b1ad1ad3686b4d8d68d69ad06ad4366c6ccd986cd8d99b306d366c366b606cd8d9b1b360d9b1b36366c0d66cd86b6681b36366c359ac6b4d68366c6cd86cd8d9b03666cd86b358d69ad06cd98d9b1b360359ac6cd61b2d935a1b36366b0d69ad1ad35a06b358d69a365b26b43669acd1ad35a3969cb400e9d68669ad34d4d69ad0d6a3474cb5366b1acd635a6b41b4d66cd0756a31ab365a9a8d69acd39698340d6b49d1ccd9b1b0ec1ad31ad35a359ad0d69ad1ad0d66a69ae4d723583561aad6a660
  decide +kernel

theorem part_lrrrlr : start.l.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r (by decide +kernel) part_lrrrlrl part_lrrrlrr

theorem part_lrrrl : start.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l (by decide +kernel) part_lrrrll part_lrrrlr

theorem part_lrrrrlllll : start.l.r.r.r.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1b36366c366b1b360d9b1b361b36366c0d9b1b35a1ad35a35a6b41b36366c359ad1ad35a0366c6cd86cd8d9b06cd8d9b0d9ce1db01b35a35a6b435a6b46b4d68366b1b3586ba35a35c6b4035a6b46cd6874e8db1b60b674e846b4d68d9ad0e9c6d8db05b3a7421d2e4db16d88e5c9b62ec4366c6cd86d38d8e71b05ad8d6c399b1b3608e5c9d8b91cb4e9721b3635b0d9b1b360b6c6d86cd8d9b041b35a366c39b172366b479ad06cd8b6c435a6d2e91ad35c86cda35a6cd82dad11ad397235d1cb90da746cd8d6c1738db1b6080
  decide +kernel

theorem part_lrrrrllllr : start.l.r.r.r.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x6cd8e6c35b26c366c6cd86cd68d9b035a6b46cd686cb7135a1b35a366b435a72e46b4e5a0366726cd8da6c1ad938da4d6c9ad91b2d935a0365b26d1b8a6cb64d6c8d9b4db05b21ba2d69b6135a35a7334539c5b636c26cba7446cd8d9b0d9c6b1b38d82d69ccd841b4cd4d69b46ca0
  decide +kernel

theorem part_lrrrrllll : start.l.r.r.r.r.l.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l.l.l (by decide +kernel) part_lrrrrlllll part_lrrrrllllr

theorem part_lrrrrlllr : start.l.r.r.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1b33939b1b873637039b1b1b31b36366c366c6cd80d5ccd1ad3671b303969b38d86ce35369b1cb41ab968366c6cd86cd8d9b06cd8d9b0d9b1b3606cd8d9b0d9b1b360d9b1b361b36366c06cd8ce6c6366c71b3630d9b1b361b36386cd8f0d9b1e01b3639b0d8d9b1b361b0d9b1b361e2e46cd8d9b0e5c83719b1b363361b3638d6366c7872d00
  decide +kernel

theorem part_lrrrrlll : start.l.r.r.r.r.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l.l (by decide +kernel) part_lrrrrllll part_lrrrrlllr

theorem part_lrrrrllrllll : start.l.r.r.r.r.l.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1d2e4ec5d88d69d2e4366c6cd86ce36399b05b636c366c6cd82397274b91ad39721ad8db0d9b1b360b6c761ad8d6c1836ce16d89b366c2dae11b62ec4d6ce16d886cd8db0d8d6c6c6c366c6cd86c6cd3668d82d9c6c73361b3636c36369b1b04762ec4ec5e23a5c9d8bb10d9c6c73361b3636366c16cd8d9b0d9c6c6cd820
  decide +kernel

theorem part_lrrrrllrlllr : start.l.r.r.r.r.l.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1adb1c2db31366cd8db05ad69b08ec5d89b670b7310ec761b1ce3b186cd8d9b0d8d9b1b361b05d38d8e66c366c6b61b1ad8da3608ec5d89b670bb11d8ba4ec5d886ce9c36c35a6b46c738d82d9cc6d86d38d8e66c10d9b336616d9b09d6c2ec46cd69b42db384db36176886cd8d9b0d8d9b1b361b0d9a6cd86c6cd6360b66c6cd86c6cd8d9b0d86cd8d9b0d8d66b1b04768bb13968ec5d89d8b90d9ac6c6d361b4d8e6c16b358d8d6c6c35a6c6cd820
  decide +kernel

theorem part_lrrrrllrlll : start.l.r.r.r.r.l.l.r.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.l.l (by decide +kernel) part_lrrrrllrllll part_lrrrrllrlllr

theorem part_lrrrrllrllr : start.l.r.r.r.r.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1b36366c35a72d1ad35a0d9b1b361ad358d66b0366c6cd86b4d63969ad06cd8d9b0d9b1acd80d9b1b361acd68d9ad06cd8d9b0d9ac6cd81b36366c35a72d1ad35a0d9b1b361acd6359ad00
  decide +kernel

theorem part_lrrrrllrll : start.l.r.r.r.r.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.l (by decide +kernel) part_lrrrrllrlll part_lrrrrllrllr

theorem part_lrrrrllrlrll : start.l.r.r.r.r.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x74ba4d6cc5ae62365ce88e5a73361b334d9b1b05b4d688e9749b98b6c46b4e97487336366c36c6c6c6d8e360b5b1b61ccd8d9b04399b363616cd9b1b609b4d8d9b1b0b671b36366c11ad35cc2e5b26cd9b046cd8d4d9b1ad0d9b1a9b3635a0b6669b363511b36c6c2d9b4e1366cd8d9b05b3669b608d7316d89b36c6c2d9b4d84366c6cd86c6cd8d9b0d86cd8d9b0d68d9b1b361b416d8d8d8db1c6c366c6cd86b46cd8d9b0d6820
  decide +kernel

theorem part_lrrrrllrlrlrl : start.l.r.r.r.r.l.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360b66c6cd8d9b04d66b46cd8d9b05b36366c6cd8236c6c6cd8d9b05b38d9b1b3609ad35a366c6cd82d9b1b36366c10d9b1b361b46cd8d9b0d86cd8d9b0d68d9b1b361ad05b36366c35a366c6cd86d0d9b1b361ad1b36366c35a08d6c6cd8d9b05b366c6cd826cd9b1b360b66b358473366c6cd82d9b3635b04da6cd8d9b05b3669b3421b36366c36366c6cd86c366c6cd86b46cd8d9b0d82d9b1b361b1b36366c361b36366c35a366c6cd86c10
  decide +kernel

theorem part_lrrrrllrlrlrr : start.l.r.r.r.r.l.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1ccd9b1b360b66cd8db04d6c6c6cd8d9b05b4e366c6cd8235b385ad989ccd9b1b60b66cd8db04366c6cd86c6cd8d9b0d86cd8d9b0d8d9b1b361b05b636c3636c6d86c366c6cd86c6cd8d9b0d82366cd8db05b35b1b09ccd9b1b360b66cd8d9b046e62dcc4d9ad8d85b36c6c21b3635b0d8d6c6d86c366c6cd86c6cd8d9b0d82db1b46c6d8e361b36366c36366c6cd86c10
  decide +kernel

theorem part_lrrrrllrlrlr : start.l.r.r.r.r.l.l.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.r.l.r (by decide +kernel) part_lrrrrllrlrlrl part_lrrrrllrlrlrr

theorem part_lrrrrllrlrl : start.l.r.r.r.r.l.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.r.l (by decide +kernel) part_lrrrrllrlrll part_lrrrrllrlrlr

theorem part_lrrrrllrlrr : start.l.r.r.r.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1acd68d9ad0e9749b62ec46b4e9748366b1b361cb93b1748d69cb40d69ac6b4d686d9c2ec4db176236c5d89b62ec41b36359b0ec5c9cb4762e4ec5c80d9ac6cd86b4e5a35a6b41b36366c35a6b46cd681ad35a35a6b43b1749b62ec472e4da5d88359ac6cd6872e4ec5c8d69cb900
  decide +kernel

theorem part_lrrrrllrlr : start.l.r.r.r.r.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l.r (by decide +kernel) part_lrrrrllrlrl part_lrrrrllrlrr

theorem part_lrrrrllrl : start.l.r.r.r.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.l.r.l (by decide +kernel) part_lrrrrllrll part_lrrrrllrlr

theorem part_lrrrrllrrl : start.l.r.r.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b36366c366c6cd8366c6cd86cd8d9b0366c6cd86b35a366b06cd8d9b0d9ac6cd80d9b1b361b36366c1b36366c366c6cd81b36366c366c6cd8366c6cd86cd8d9b00d9b1b361b1b36366c39c1acdcc5d88d674ba436d8e16ec708d9cb46ce5a1d33a606cd8d9b0d8d9b1b361b0d66b46cd686e70b6c46cd68d9ad0e99d880
  decide +kernel

theorem part_lrrrrllrrr : start.l.r.r.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360d9b1b361b36366c0d9b1b361ad3968d9ad06cd8d9b0d69ad1b35a0366c6d86cd8e6c1b36366c366c6cd81b36366c366c6cd8366c6cd86cd8d9b00d9ac6cd872d1b36366c35a1d2e935b6385ada708d69d8bb10e67336399d8c16cd6c6b608e5a6b662dcc46b4e97486cd9d3a1ad82d6d8db041b3636358d9b1b361ad0d69ad1ad91b742e46b4d68d9ad0dd3a16d880
  decide +kernel

theorem part_lrrrrllrr : start.l.r.r.r.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r.r (by decide +kernel) part_lrrrrllrrl part_lrrrrllrrr

theorem part_lrrrrllr : start.l.r.r.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.l.r (by decide +kernel) part_lrrrrllrl part_lrrrrllrr

theorem part_lrrrrll : start.l.r.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.l (by decide +kernel) part_lrrrrlll part_lrrrrllr

theorem part_lrrrrlrll : start.l.r.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x738dc39c6e0d9b1b361b36366c0e71cc6cd8d9b06cd8d9b0d9b1b360366c6cd86cd8d9b0d9b1b3606cd39c6c366731b3636700d9b1ce1b3639b06cd8d9b0d9b1b3606cd8d9b0d9b1b35a0d9b1b361b36366c06e36366366c7361b3639b0366b47386cd68e86cd6369ad0d9ad1b4d680366c6cd86cd8d9b06cd8d9b0d9b1b3606ce636730d9b1b360d9b1b361b36366c06cd8d9b0d9b1b360d9b1b361b36366c0d9b1b386cd8d9b06cd8d9b0d9b1b3601b36366c366c6cd8366c6cd86cd8d9b0366c6cd86cd8d9b06cd8d9b0d9b1b360366c6cd86cd8d9b06cd8d9b0d9b1b3606cd8d66b4366b46b35a0d9b1b361b36366c00
  decide +kernel

theorem part_lrrrrlrlr : start.l.r.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1b36366c366c6cd86cd8e6c0e71b1ce361b36366c366c6cd80d9c731ce39c39c6c1b363670d9b1cd873639c0366c6ce1b3639c366c7381ce3639b1b0d9b1b361b36366c06b4dc6c6ce0d99c9ce370e71b00d9b1b361b36366c1b36366c366c6cd81b36366c366c6cd8366c6cd86cd8d9b01b36366c366c6cd8366c6cd86cd8e0d9b1b361b36366c1b36366c366c6cd806cd8d9b0d9b1b360d9b1b361b36366c0d9b1b361b36366c1b36366c366c6cd80d9b1b361b3639b06cd8e366c706cd8d9b0d9b1b360d9b1b361b363c00
  decide +kernel

theorem part_lrrrrlrl : start.l.r.r.r.r.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.r.l (by decide +kernel) part_lrrrrlrll part_lrrrrlrlr
