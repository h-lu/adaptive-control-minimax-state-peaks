module

public import PeakReview.Proofs.MixM4.Part0065

/-! Mixed root 4, leaves 1296634 through 1316354 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrrlrlrlrll : start.l.l.r.r.l.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6e8ab69cace561b685ba28e55a6d38b47368d8ad994d6cd61ad16b4da21d3955cab4172ea63c89b35a370b94dac6d1732366c6cd86b4d9b05b4d9b0db426ccd98d66cd0b59b31b5843572b1cd68e2e5366cd1b616ce20b5ac6d8e2e536c71728735ac10
  decide +kernel

theorem part_llrrlrlrlrlrl : start.l.l.r.r.l.r.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1b36359ac35a6cd82b9ad1b85366c6cd86cd8d9b069ad8d9b0d69b3608d66b46ccd36686b358e659b8b5065ad8d66b0d69ad60a6cd9b0d9b1b361b6370359b1b34d83671366c6cd86cd8d66c1a0d9ad1b856ce29ad8d9b0da6b60b9ad1b446cd8d66ad0da6b60ae6b46e14da6c6ad3686cd8d69ac1a6cd8d66c35b220b956e362e519ce8dc2b69ad873685b8d88e87958ce55b8e2e51d04d9b1acd986d386cd8d66b0e46e2db11b33663666d8db0d0d9b0d66cc6cd36686ce0db1a6d621b34d9a35a6cd82d9ad1b6139b173688d9b1b361b36366c1b4e1b34d9b0d6c6cd8391b4d9ac39369acd61816cd8db0b6713972366b1acd9866cd8dac2762ec43671729ce2d1b3668d9ad0b6c6c4d9ad16ce208
  decide +kernel

theorem part_llrrlrlrlrlrr : start.l.l.r.r.l.r.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6ce2b536c6c5ca366b46d856ce29ad366c366b60b9b46e10d5ca9b2ad36d1c5ca0b97952791366c5cc9ad1ad8d66b0b6c6d84d721cacd636b1b45ce26d8b505acd8d9c5a6b4369ab608
  decide +kernel

theorem part_llrrlrlrlrlr : start.l.l.r.r.l.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.r.l.r.l.r.l.r.l.r (by decide +kernel) part_llrrlrlrlrlrl part_llrrlrlrlrlrr

theorem part_llrrlrlrlrl : start.l.l.r.r.l.r.l.r.l.r.l.ok :=
  Work.join start.l.l.r.r.l.r.l.r.l.r.l (by decide +kernel) part_llrrlrlrlrll part_llrrlrlrlrlr

theorem part_llrrlrlrlrr : start.l.l.r.r.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1f38dd071cec1d5a73583b38370792ed361e43d3a3741c759b60ecd803f88fc903b1ba836b8d6866e5c8e1d8b6b361879c6ce1cb9c0eb666b603d2766c7336700d9b1e337187663ac7606d69b0796ce1ae60eb666b600761e786738c7ad8e8339d99b3581e80ed7626e403f24f6b1c3c825e666d8d6c31d8e99b03e58f4079d3a3a1c7669b346b4d9b03cd68dc0735b1b2e61d356c0ee8ec0ecd366366c6cd81cd69b361b35b007a9e1cd68f04e9d1c6b98e86d1ab59b30d9b1b361ad366c0e7874d6c3a00fc93e746e8383f4903b5a36b60cec5b66c23ce1d1ce1d9b31b60ed3839d807a666b59ac369b0c6b63cc71e37000
  decide +kernel

theorem part_llrrlrlrlr : start.l.l.r.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.r.l.r.l.r.l.r (by decide +kernel) part_llrrlrlrlrl part_llrrlrlrlrr

theorem part_llrrlrlrl : start.l.l.r.r.l.r.l.r.l.ok :=
  Work.join start.l.l.r.r.l.r.l.r.l (by decide +kernel) part_llrrlrlrll part_llrrlrlrlr

theorem part_llrrlrlrr : start.l.l.r.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1f7c91c23d9d82f2f4f23741c3b8e1759ac798e5d3c03b380f92732f93d383790701e7600fe71e4ee4879c083af2a63a29b38d9c2b56e362d1d1ba38ad6a6b35a1cd6a16e8e236a1e54e356e362d1d05ce39c21f2f2a70f2282
  decide +kernel

theorem part_llrrlrlr : start.l.l.r.r.l.r.l.r.ok :=
  Work.join start.l.l.r.r.l.r.l.r (by decide +kernel) part_llrrlrlrl part_llrrlrlrr

theorem part_llrrlrl : start.l.l.r.r.l.r.l.ok :=
  Work.join start.l.l.r.r.l.r.l (by decide +kernel) part_llrrlrll part_llrrlrlr

theorem part_llrrlrrlll : start.l.l.r.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x7a6ad1d2e915b34d66b0b46ad35a355a6ad0ad66b36168752ea4ea5d522b5a6cd1d2ad8d6a685a35696ad26ae52d5a915acd635669b30b40
  decide +kernel

theorem part_llrrlrrllrlll : start.l.l.r.r.l.r.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6cb4d65b23666cb613666ccd86ccd60db1ab46cd626b6635b0399a5ad31ad398b66c45acd8d9b1b3429b2d35a65ac8d9a6b2d911b33636696b4c2d66c6cd2d644d66cb46cd9a20b59b2d16b58a72d1ad8b6b44d6c686cd8d9a6b0ad9a6b358535b315b58a359acd856cd66c29ad62dac4136c6d869b31b3568d9ab50d6b1d8366c6cd86c16b34d98ea5a9d8c6b4d08
  decide +kernel

theorem part_llrrlrrllrllr : start.l.l.r.r.l.r.r.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x6b34e71b1b34366c359b1b34d985366c6cd1acad646b4d95b28359b1b34b6645b2d8d65ac89b3358d968d66cb40d6c6d8731d3a361cce4e6366a6b6636c06ce26cd8d9b0d66c6b5360a6ccd8d6c6d86c74e360d9b0d66c6cd8e66861d38d8d98e5a9b636c1ad8d39c0cb669ac6b536359b053667334d986cd86cd3669ac282d99b335857339c29d8cdb146cd66c2b66cd14dad174a1b363668d6c6cd82b9c6e14d9b1b34d619b3366c28d9a6b1b36366c15cd639ad0a6b59b0cd9b36141366c6cd3661b3635a1d8ec1b366c366c361b2b539c65b328d95aa6b2d650d66c6cd3661acd35835a6b2b646b4d95aa1acd66c366b3405b358d3b18d6c69a35b316d89b36366c1ab5a2e94d9b1d808
  decide +kernel

theorem part_llrrlrrllrll : start.l.l.r.r.l.r.r.l.l.r.l.l.ok :=
  Work.join start.l.l.r.r.l.r.r.l.l.r.l.l (by decide +kernel) part_llrrlrrllrlll part_llrrlrrllrllr

theorem part_llrrlrrllrlr : start.l.l.r.r.l.r.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1b3635a366b0db1b60d9b361b361b83669acb585acd96c89b3635ac366b41ad365a8d9ac4d9b361b3602e5c9b4c6b4d86b58adb14e5a35ad174a6b413666b1ad8d6c34e9d185acd6359a6cc2366c69b1b4d361ad98b66b135b1a3a5b627305ad3635a6c35ad174a6b46d2e4d609b34d996b0d65b1b32d640
  decide +kernel

theorem part_llrrlrrllrl : start.l.l.r.r.l.r.r.l.l.r.l.ok :=
  Work.join start.l.l.r.r.l.r.r.l.l.r.l (by decide +kernel) part_llrrlrrllrll part_llrrlrrllrlr

theorem part_llrrlrrllrr : start.l.l.r.r.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1d4
  decide +kernel

theorem part_llrrlrrllr : start.l.l.r.r.l.r.r.l.l.r.ok :=
  Work.join start.l.l.r.r.l.r.r.l.l.r (by decide +kernel) part_llrrlrrllrl part_llrrlrrllrr

theorem part_llrrlrrll : start.l.l.r.r.l.r.r.l.l.ok :=
  Work.join start.l.l.r.r.l.r.r.l.l (by decide +kernel) part_llrrlrrlll part_llrrlrrllr

theorem part_llrrlrrlrl : start.l.l.r.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x7d4757a8f52286ea356af5474640
  decide +kernel

theorem part_llrrlrrlrrllll : start.l.l.r.r.l.r.r.l.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1ccd8d98d69d31b634d83662d9a6cc6b4d8d66c193599ac73362d69a16b2d636696cc88d69b1ad31b62d4d68e5a6d05ad34d69a366c5b36226cd3599b0b66c6ccd610d9726d8db06d8db0d874b3b14f3874a35ac5ad626cdb0e41ad8d86b94d68d69cc36c5b389b46d1d2bb14e5a0d9c1cce39366cc6cd8731b4db0d839399b1b31b4e70d69b061cb99ad186d8d370e71c36b174a6b46b93a6d0369b0cd69b1ccd874ae94d68d726b41b384e5a6d1ad346b4e70b66c45b33635a6c6cd8320e4d66b1ab635b0669b668b673846d1ab669ac335e18ea5ad9a235a1accd663569c6ad8d8334d99ac6cd8d9a16e3d08d68d69b1b361ad35a35a6c1c9cec31b2d99ac3359b1d35846b41c8
  decide +kernel

theorem part_llrrlrrlrrlllrl : start.l.l.r.r.l.r.r.l.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6ccba6ad1d3a193b51d363a6b41b63616b63663569ab60d9c360d996e8f5429ba3d43747a839c2d5a6ada1aad4f156d069b036a6b51ad5356a0e4
  decide +kernel

theorem part_llrrlrrlrrlllrrl : start.l.l.r.r.l.r.r.l.r.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6d38
  decide +kernel

theorem part_llrrlrrlrrlllrrrl : start.l.l.r.r.l.r.r.l.r.r.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1cb66c63666cd8c359b35c2d1b2d367385a0
  decide +kernel

theorem part_llrrlrrlrrlllrrrrl : start.l.l.r.r.l.r.r.l.r.r.l.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1cab9732368d6c5ce26ec46b660dad1b46ccb4d717388d6cc0d9c39b7146ea1cda3741cc39c9d8a793986cd8ce94d9ac6d21b362e54ec66b6236c726b62c7393b1c81b386cada368e96e26c6b4356b46d1b38b4e5ce235b0390e96d89d3a46cdb1c1b358cd9ad18db19b36306cd8b67135ad88d6ce343a5adc26ec46ccd9b1b01b3636c1ae2ba5e23a678c6e90d5b38b46ce2d936c5b38835ac6b986d35ac0d9b1b606d8b6c4db31ad835b31ad87383a59b62c76635ac46b58cd9ac6366d86cd80d9b1b43a574a72e46cb69369a1b62d9c4dd236730e97989b1ae606d8d80
  decide +kernel

theorem part_llrrlrrlrrlllrrrrr : start.l.l.r.r.l.r.r.l.r.r.l.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6e2e5365b23666d89b6390e969b91ad872ce94e6c66cd88366c6d835b1b361d4d6c1b4d8e9b41b6360db1b61b1b8c6cb7135b1a366e1b274da06cd8db06b4e6369a6c3671b46cb4d68366c0d6c6c9ce86e8c6cd8cd9ac63699b623666b1ad89d8d6c06ad35a6b4366b341b4b6c4d68d727383966c6b986cd8ce94e5b20d9ac6cd81b3335b1c9ce1d368e0d9b1b439a6c6cc72d35a35a6c1b4d80
  decide +kernel

theorem part_llrrlrrlrrlllrrrr : start.l.l.r.r.l.r.r.l.r.r.l.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.r.l.r.r.l.r.r.l.l.l.r.r.r.r (by decide +kernel) part_llrrlrrlrrlllrrrrl part_llrrlrrlrrlllrrrrr

theorem part_llrrlrrlrrlllrrr : start.l.l.r.r.l.r.r.l.r.r.l.l.l.r.r.r.ok :=
  Work.join start.l.l.r.r.l.r.r.l.r.r.l.l.l.r.r.r (by decide +kernel) part_llrrlrrlrrlllrrrl part_llrrlrrlrrlllrrrr

theorem part_llrrlrrlrrlllrr : start.l.l.r.r.l.r.r.l.r.r.l.l.l.r.r.ok :=
  Work.join start.l.l.r.r.l.r.r.l.r.r.l.l.l.r.r (by decide +kernel) part_llrrlrrlrrlllrrl part_llrrlrrlrrlllrrr

theorem part_llrrlrrlrrlllr : start.l.l.r.r.l.r.r.l.r.r.l.l.l.r.ok :=
  Work.join start.l.l.r.r.l.r.r.l.r.r.l.l.l.r (by decide +kernel) part_llrrlrrlrrlllrl part_llrrlrrlrrlllrr

theorem part_llrrlrrlrrlll : start.l.l.r.r.l.r.r.l.r.r.l.l.l.ok :=
  Work.join start.l.l.r.r.l.r.r.l.r.r.l.l.l (by decide +kernel) part_llrrlrrlrrllll part_llrrlrrlrrlllr

theorem part_llrrlrrlrrllrl : start.l.l.r.r.l.r.r.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1ad366c36c69ce0d6a6d1ad39a0d9c3356c6b4d86d355b41936669b634e70da746c1b63626cd358da6c6b360c8db1a6c73386b535b1a35a74e81b3866b363668d6a6b46b4d83926ccd636c69b1ce360cb59b1b3636686435672d1cad4e686b5a3566e2d419ccda6367309b36366d8da0d969b472e4d83359b1b361ab58d69b4186b71b461cae53a68dc5ca6cd8d0d9c5a9ccdc47633714dc9d303670d5b471cb936361b538d5a72d1d0635b1ad8731d3a361ce4d9b1b360e66d86cd86d8db01b31b4e6359b0e5a6c735360c39738d68c0ce9d856b358d69ad0b46b5a366ac32d9a6b4d617286ae9ad1ba168e6731b39c15ad8d9a356c6ad82d0738e9b418
  decide +kernel

theorem part_llrrlrrlrrllrr : start.l.l.r.r.l.r.r.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6ce9c3b0cd9356c6d361d4d572d066ce9c3b08d5b1b46cd8da1d4e3956d46d06ce1ba38dc70e46b4d9b1a396c9b4db0396a9cd1ae53a683670d6c71ad35a1d38d5b46d068357536ad0dd42d1ce36a6d0d9ce0cd93995b8b646d8b54d9d886ad68d5a6cd8b9c41c9ce369d0d9ce0c0da9adb186d4d5ccb40cdd47a86e8f504
  decide +kernel

theorem part_llrrlrrlrrllr : start.l.l.r.r.l.r.r.l.r.r.l.l.r.ok :=
  Work.join start.l.l.r.r.l.r.r.l.r.r.l.l.r (by decide +kernel) part_llrrlrrlrrllrl part_llrrlrrlrrllrr

theorem part_llrrlrrlrrll : start.l.l.r.r.l.r.r.l.r.r.l.l.ok :=
  Work.join start.l.l.r.r.l.r.r.l.r.r.l.l (by decide +kernel) part_llrrlrrlrrlll part_llrrlrrlrrllr

theorem part_llrrlrrlrrlrll : start.l.l.r.r.l.r.r.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1ab58d96c8d66cd84d99acd86ccd60d9b1ab586b635686b58d9b303666b1ad3635a685acb58d9a5b3226cb4d65b2359b3611b363666b0b66c6ccd61359b1ab46b35680da70d9b2d85ce89b2d91b358b66c4d9b1a1ab59b0cd3a5b62368d9b1b2d85cb535c89b362d9ac41ce0
  decide +kernel

theorem part_llrrlrrlrrlrlr : start.l.l.r.r.l.r.r.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1ad3635a68d69b172d35a0cd9b16b4d86b4d8b66c44d66c6b4d3585acd8d69a6cc235a69b31ad3635a6c19ad34d98d69ad1ad3609b34d98d65b2366c6b3610e9b61c69b2d936c68db1c9ce06cd8db06b4e63666c35c6d1cb5368369b06d99a369b0d99a6cd8d9a18736339b1cb9186d8b535a396a6b4396c9b63466ad4e5b20cd69b16ad4d6872d935a335a6c618d69a6cc72d35a35a6c19ad34d98d9b16b4d820d9b1ad83b385cc759369c38d6b4721cf0e4bd351c93d3586d8da17539c381ad35b2356a6ae506d3a0
  decide +kernel

theorem part_llrrlrrlrrlrl : start.l.l.r.r.l.r.r.l.r.r.l.r.l.ok :=
  Work.join start.l.l.r.r.l.r.r.l.r.r.l.r.l (by decide +kernel) part_llrrlrrlrrlrll part_llrrlrrlrrlrlr

theorem part_llrrlrrlrrlrrl : start.l.l.r.r.l.r.r.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1acd8d996b0b65b26b2d644d69ac6cb646b4d968365b346b2d91b36359b09b3635a6b0d9b1ad03669ac6b4e70e66c199b34d6359b1b360c9acd8d9a5ac8b666ccd6146b4d3663666c5b348b59a6cd8d9a19365b26ccb591b34d96c20d9c3c95b1d1b668ad36c5b58874e3742b6cd168e8d5ad358669d2f11b418
  decide +kernel

theorem part_llrrlrrlrrlrrr : start.l.l.r.r.l.r.r.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6ccd8d98d5b1b4e703670e9ad1cf063b326cd86b34d6c6b430e5b8d68c36666d8d39c39c61b4d86b63663569ab60e46b4d668d96ccd6186e2e71ada18369ab5a1d356d072770ec31b33639c70d9b1b4d9b0398da6ad874d5b4186b66b461ad3668db1a73835a7346cb4d6836c6c35b1cada1b8d5b41ce0e56cdc3639c61b4d86cd8d98d5b1ad360c3716b4e5c8c0d9c3a9b2e475357a38a1cda3a6d418
  decide +kernel

theorem part_llrrlrrlrrlrr : start.l.l.r.r.l.r.r.l.r.r.l.r.r.ok :=
  Work.join start.l.l.r.r.l.r.r.l.r.r.l.r.r (by decide +kernel) part_llrrlrrlrrlrrl part_llrrlrrlrrlrrr

theorem part_llrrlrrlrrlr : start.l.l.r.r.l.r.r.l.r.r.l.r.ok :=
  Work.join start.l.l.r.r.l.r.r.l.r.r.l.r (by decide +kernel) part_llrrlrrlrrlrl part_llrrlrrlrrlrr

theorem part_llrrlrrlrrl : start.l.l.r.r.l.r.r.l.r.r.l.ok :=
  Work.join start.l.l.r.r.l.r.r.l.r.r.l (by decide +kernel) part_llrrlrrlrrll part_llrrlrrlrrlr

theorem part_llrrlrrlrrr : start.l.l.r.r.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1eb97b09e8bb10787d8b4d09e5c9ca2d0
  decide +kernel

theorem part_llrrlrrlrr : start.l.l.r.r.l.r.r.l.r.r.ok :=
  Work.join start.l.l.r.r.l.r.r.l.r.r (by decide +kernel) part_llrrlrrlrrl part_llrrlrrlrrr

theorem part_llrrlrrlr : start.l.l.r.r.l.r.r.l.r.ok :=
  Work.join start.l.l.r.r.l.r.r.l.r (by decide +kernel) part_llrrlrrlrl part_llrrlrrlrr

theorem part_llrrlrrl : start.l.l.r.r.l.r.r.l.ok :=
  Work.join start.l.l.r.r.l.r.r.l (by decide +kernel) part_llrrlrrll part_llrrlrrlr

theorem part_llrrlrrrll : start.l.l.r.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1d69d15ad358d5b1ad0b46ba3a9748ad66b1ad3585a1d2ad5b1cad86b4d5b05a3a97526ba915ab635a36715b1b62b60b40
  decide +kernel

theorem part_llrrlrrrlrllll : start.l.l.r.r.l.r.r.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6cd366366c6cd83669ac6ad4366b46cd683666c6cd8d9a1acd8d9a6cd0758ec0d69acd61b6386cd359ac391b33663666cc3666b1b06b4d8d9b0e719738c8d65b26ccb664356a6ccd986ad4d99b300bb19d89b363b06ccd68d9b0ec706cd8e4d9b135a35b3466b589ad36366c04
  decide +kernel

theorem part_llrrlrrrlrlllr : start.l.l.r.r.l.r.r.r.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x6b4d6366c6cd835a6d0d69ac6cd8d9b068d59b33661b3636c1b34d66b0d9c0d66a6ce36399b06b4da1acd8d9b1b34346ad66b0d9b0d9acd860d9b1b361b36359b069ad8d9b0da6b60a6ccd98d9a6cd8d835a6d0d66cd1b34d9b0686cd9c36c6d8730da6c734d9b1b3603671366c6cd86cd8d66c1a399a6cc6cd8db0e635b1b61cc1ad35a1b34d6366c6cd8366c02d66b1d35a15a9ad9b0cd9cd846b3635a6cc2b71c53b319ad8873a3c2ad66b1b4d6866e3628d6c6b61d35b0572a6b36366c6cd0cd66c7358504
  decide +kernel

theorem part_llrrlrrrlrlll : start.l.l.r.r.l.r.r.r.l.r.l.l.l.ok :=
  Work.join start.l.l.r.r.l.r.r.r.l.r.l.l.l (by decide +kernel) part_llrrlrrrlrllll part_llrrlrrrlrlllr

theorem part_llrrlrrrlrllr : start.l.l.r.r.l.r.r.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1b34d9a35a6cd8339b46e1366cd86e386cd9b0c3669ad1b36366c1b386b4d68d69ad831ad359ac39b46c366c6cd61c8366b473685b38a6b358d9ac2db1b11b36366c35b1b360ce6b46e14d66b1b34d9a1b386b358d9ad0c0b55b362e51b8f0ab71b3619b8d8879c5355b6370b9504e5b626cda366d06cd8d9b0d6a35a6b4366b46cd681b62e6c4d8d9b4726cdb09acd98d8db31b0172e4d8f19b89b368d6c0e7169b1b362d9c4d608
  decide +kernel

theorem part_llrrlrrrlrll : start.l.l.r.r.l.r.r.r.l.r.l.l.ok :=
  Work.join start.l.l.r.r.l.r.r.r.l.r.l.l (by decide +kernel) part_llrrlrrrlrlll part_llrrlrrrlrllr

theorem part_llrrlrrrlrlrl : start.l.l.r.r.l.r.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1ad358d9b1b3435a6ad0d9acd86cd9b0366c6b4d61b3635a1b636c0d5ad3586e361b3359ac31b34d6366c6cd835a6b1b2d06cb66c3595ac8d66b2d91359b1b363661b3635a6b00ce99b8a6cd8db06d2e536c706b66c33953a6748ec66b629ce4136c6d869ce31acd8d9a6cc36c6b50ec760d9acd86cd86c174cd36635a7631b3634d08
  decide +kernel

theorem part_llrrlrrrlrlrr : start.l.l.r.r.l.r.r.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6b9c3670d9ce18d69ac6cd8d9a1acd8d68366c6cd1b2d91ab5365b286cd8d9a6b0d99acd603669acd61b386cd8d9ac31b6371b0d9b186cd359ac366c366c6b35863b346cd86b66c302d9b16a6b91d334da1b8e2b6c66cd88e71ce16a76336c41359acd61ccd66c1b1ad98d6cc346cd3668d68da6b436c6d83666b1b3636686b3635a1b63b016cd8d6c3636c7468e5a6b63b072d3b1c08
  decide +kernel

theorem part_llrrlrrrlrlr : start.l.l.r.r.l.r.r.r.l.r.l.r.ok :=
  Work.join start.l.l.r.r.l.r.r.r.l.r.l.r (by decide +kernel) part_llrrlrrrlrlrl part_llrrlrrrlrlrr

theorem part_llrrlrrrlrl : start.l.l.r.r.l.r.r.r.l.r.l.ok :=
  Work.join start.l.l.r.r.l.r.r.r.l.r.l (by decide +kernel) part_llrrlrrrlrll part_llrrlrrrlrlr

theorem part_llrrlrrrlrr : start.l.l.r.r.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1dcad86738748
  decide +kernel

theorem part_llrrlrrrlr : start.l.l.r.r.l.r.r.r.l.r.ok :=
  Work.join start.l.l.r.r.l.r.r.r.l.r (by decide +kernel) part_llrrlrrrlrl part_llrrlrrrlrr

theorem part_llrrlrrrl : start.l.l.r.r.l.r.r.r.l.ok :=
  Work.join start.l.l.r.r.l.r.r.r.l (by decide +kernel) part_llrrlrrrll part_llrrlrrrlr

theorem part_llrrlrrrrl : start.l.l.r.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1e3c760
  decide +kernel

theorem part_llrrlrrrrrll : start.l.l.r.r.l.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x72e4adb8d8b471e2ada6b61cda16e388e87953356e362d1d05cb48ea6ae751ba85a1bca873a37416c9d35b0e742b95366c6cd86cd8d9b069d35b0e9d0a356c6d361ad63566c1974e8dd0a7336399b0d9b1b4d9c0d9c4d9b1b361ad8d9b064371c56d366c39b50b71c4751d35ac3a750ba5359b1b4d86b358d69ad05d8d6c39b608dce302f2a6ae9d1ba146f2a1b8dc10
  decide +kernel

theorem part_llrrlrrrrrlr : start.l.l.r.r.l.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x7538ee8e29d0d9d4e0b64e9b46e856a6cd366c39c39b1ce11acd636c6b42b74714d6cd86cd86cd366c3072ab5a6b474d6c19ba38a3a6b61ba15a9ad358d9b1b360d3a6b474e8505d4cece29c3675308e55b4d68e9ad833946d91d35cc39d0cd3666b63661cc74d68e74235b36306dd1c53a374715ad8d9b0e9ad83374711b990672e49b34d9a6b0d9c4d66b1d35a14ecd1b361b3359b0a359a6cd366196b34d69b30a6cb64d65b2359b2d910d6c6cd86b635b065ba3c29acd3669b343671359ac6b6366851b36366366c6b39834cd6c6cd1d35b064d5b34d61ad3686b363669b34283356b98a71b8ad63a1e71e14e356cd39b0a7410
  decide +kernel

theorem part_llrrlrrrrrl : start.l.l.r.r.l.r.r.r.r.r.l.ok :=
  Work.join start.l.l.r.r.l.r.r.r.r.r.l (by decide +kernel) part_llrrlrrrrrll part_llrrlrrrrrlr

theorem part_llrrlrrrrrr : start.l.l.r.r.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1e2af92ecf272f610707673c838ecf85d89ec2e907b00
  decide +kernel

theorem part_llrrlrrrrr : start.l.l.r.r.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.r.l.r.r.r.r.r (by decide +kernel) part_llrrlrrrrrl part_llrrlrrrrrr

theorem part_llrrlrrrr : start.l.l.r.r.l.r.r.r.r.ok :=
  Work.join start.l.l.r.r.l.r.r.r.r (by decide +kernel) part_llrrlrrrrl part_llrrlrrrrr

theorem part_llrrlrrr : start.l.l.r.r.l.r.r.r.ok :=
  Work.join start.l.l.r.r.l.r.r.r (by decide +kernel) part_llrrlrrrl part_llrrlrrrr

theorem part_llrrlrr : start.l.l.r.r.l.r.r.ok :=
  Work.join start.l.l.r.r.l.r.r (by decide +kernel) part_llrrlrrl part_llrrlrrr

theorem part_llrrlr : start.l.l.r.r.l.r.ok :=
  Work.join start.l.l.r.r.l.r (by decide +kernel) part_llrrlrl part_llrrlrr

theorem part_llrrl : start.l.l.r.r.l.ok :=
  Work.join start.l.l.r.r.l (by decide +kernel) part_llrrll part_llrrlr

theorem part_llrrrl : start.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6e38e5b499b1b64b66c4e716d92360eb4b5a4e5d236366c5b3626b62d6c46c0ee8dad0759cba4cd0397386b61d6c1f40e66cd8d69b0da366cc70d6c6b61c6cd8db0e0e9d15ce2e9c4366c72d9396c8e1ad86f0cd99b361c3686b3971a359e33435ad0d9b1b2d8e5a361ad81ad35a2d6935b1ad8746cb66c20766cc5b3626cd98b66c46e97486cb4d972369b0d719ad8d85b36235a5ad26b62d6c407b17626b4738e4d9b9686c2e71b636c172dad120eb68b5b13c8d8d69b2d16cd89d91ab5a2d6c4f201ce336730ece60de1ad8d6b06d9b300
  decide +kernel

theorem part_llrrrrll : start.l.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x7f223c70ef191ac7798cd235c0e9749ccd98e66cc0e578b91e8bac781b2e6ce70ec136e6476366c19bc93ce1cc766e0ee0374e872f3870d6e38c0f1d80f2e5c89bb12ec6db32370db46e06d806b71c4d5ae4e8a36d91b619ba539c66c74b5b3318d7239c720e9ab5c9d1a0f1c1b6a8db0cd374a973a2d3a6d586b91c9ce8c31d4cd5ae4e2d186793a20f29e951cadb46e18e55b36a635cc2d01ce39c0
  decide +kernel

theorem part_llrrrrlr : start.l.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x7b13c8eb58e70f076660ed91769278bc91ad68d6b435ad1366ce3361b399b06cd66c23ce390db361ad8d6c19b6335b18c0f87e21b2d9b0d9cc6cd83b0d6c5ad35a1d90ec9d91e1d2e93c8359e3c3361ace719b06b4d96c86ccd7270d99ce39c3835a6cb41b58dac36b1366b1b3586cd621ad35a35a6b4366c6b635b035a5ab51b2d6c40397d88c7a750c76360
  decide +kernel

theorem part_llrrrrl : start.l.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.r.r.r.l (by decide +kernel) part_llrrrrll part_llrrrrlr

theorem part_llrrrrrlll : start.l.l.r.r.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6d8
  decide +kernel

theorem part_llrrrrrllrllll : start.l.l.r.r.r.r.r.l.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6e553a745a6b935c8ba50e6ab9c56a0e9c34dc6e1a5a9b4d6b0e9ad60dc70b71c646d335ac70da5b58c2d726b91359ccb466cb4d9b168d86b365a33569b38b646c16d2d6a4da5ad6221caae6d46e1c972a39b1b8725cb26b5a359ab435ab1ad5a836c70b9b46e87241b4e1b574a8f5430
  decide +kernel
