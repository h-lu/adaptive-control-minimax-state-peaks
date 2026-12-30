module

public import PeakReview.Proofs.MixM4.Part0021

/-! Mixed root 4, leaves 430436 through 450242 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrllrlrll : start.l.l.r.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x7e2ae572ba6ad1e743572187b0e9a6ea0baad5a9ab606c071d5cb6366199d289ead475a6b05d649d4a28d9c5729b9a2b5a1d3a2b66b45a39b1ad456d8b41b9c19b26b534d663b15a9b1ab5342eb44758b4d8db19b0d5acd85b272d1ad9a2d37037360e70d98d99b31ad4d35a6175a21d3a2b69b168d6a6cd856cd35b0b43956cd8b46b6368ada6c5a0da9b46ad4d5cb02d93669b3615a9d62e91b3668adc53a586b4da2cd4d66a6b45a366c6b615b2a6b35a2d9b105ad366c2356b1ab645b26cd9a2d1b36356cc336636c5b621b358d9b0b64d6c6b45a3666c9ad3585ce3709b34d9b0b66c41b4da356b1ab50678f0c762ba53635a9a3669b3615b3629ada2ec46b668ad6c53a582d69b3440
  decide +kernel

theorem part_llrllrlrlrllll : start.l.l.r.l.l.r.l.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6acd995b28d66ccb644d669accd986cd5835a749d4e8367386cc72ec934d748d61a9b363668ec9749ad1b46ad4d6831b334d6a6c6c2d99a6ad4d8d9b046cb52d99b2c4d56ca6cd9680b59b2d45ad629b358c752e93a741b3636635a69c6b4cc33669ac6acb5918d5a6cd36616b3666cc2359a6cb519acd66c29ad99a8bb104
  decide +kernel

theorem part_llrllrlrlrlllrl : start.l.l.r.l.l.r.l.r.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1b3636635a9b1b360cd96cc6b336618d99acd85acd66c235cc3669b34d616ccd8d96cc31b58b5ac46b4356a74b474b535a1cba3968d9746ad05b36366c366d1b356826b4d8d98d65a6b472d35a0b5a69b31ad3535a6a11e70b4d6b4da1721b363663569ad1ad3682d999b31b36366c18d9a6b4d3585acd8d69a6cc236b466b65a302
  decide +kernel

theorem part_llrllrlrlrlllrr : start.l.l.r.l.l.r.l.r.l.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1b36366356a6c6cd833366c6cc6ad4d68da6c198d99b1b36366166ccd8d9b1b30a3659b32c66ccd366c730a6b652d5b2d443b266d4b1d2d61ad4d86accd99748d65b32359d219ab5b161b4b3658e9748d5a9ad0d5d26b91ab2d91ab4d68d96c8335b4b641cb935a366c3696b626bb246cd86b4e0d8e56a6b46b4d86ad8b5b13b317588d6c3a5d26b46b41a1ad8cd69359b1b2d364d83370d96a9b34d6999a1b02
  decide +kernel

theorem part_llrllrlrlrlllr : start.l.l.r.l.l.r.l.r.l.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.l.r.l.r.l.r.l.l.l.r (by decide +kernel) part_llrllrlrlrlllrl part_llrllrlrlrlllrr

theorem part_llrllrlrlrlll : start.l.l.r.l.l.r.l.r.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.l.r.l.r.l.r.l.l.l (by decide +kernel) part_llrllrlrlrllll part_llrllrlrlrlllr

theorem part_llrllrlrlrllrll : start.l.l.r.l.l.r.l.r.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6cd358d5a9b1acd83359b1b3636686359b336616b59a23666cd8d9a19acd66c29ad5a2eb10d6c5a72d1b4762b5356a1b362d4d9b168d730d9b16a6cd8b46b419ab53568d66ac3cc31ab4d3668f15a9b1d8ad4d82d99b31aad59b046ad4d58d59b0d9b16a762d1ad1d8b4d68da0cd59ac6acd587463666a74ad4d8d5a9b05acd35669b3082
  decide +kernel

theorem part_llrllrlrlrllrlrl : start.l.l.r.l.l.r.l.r.l.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_llrllrlrlrllrlrrll : start.l.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1b65a336cb44d99b1a35a763b036669b36366c19da706ccd366c6cd82f21ab66c6cc2f30d6cd8d985d06b66c6c2e8d6cd8d858d5b32d19d662c0d9b0e95d29ad1ad361acd366c6cd82d99b135acd16b6688e99d8c35b34d859b59a2c7662ceb141b360d6c6b61a74e8c7666c2ceccd163a5a3aa67526c1a9b34e998eb316758a6c74ae53608
  decide +kernel

theorem part_llrllrlrlrllrlrrlrl : start.l.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1b3358d68d99ac6b43a70d5b661ad873836cb51b1b568d1b1b666c8b8dab51636a6b47620d66a6b43a5a9ce1ad8d3986d68cdac53636b459d629d2d06cd0
  decide +kernel

theorem part_llrllrlrlrllrlrrlrr : start.l.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1accd9b1b360cf30d666cd8d9b05d0eccd1b1d99ac2c35b34d859ad9a6c2c6b65a336ad10d66a731b361b32ec35d0e66c35c6b1ccd6066d38d9b1b3606ace6366c359c6c6ce360cd6b635b01d8cce718e69b1ccd83536b3583666cc6cd8d9b067681b3a6366c359ac731ab5360cd6cd8d6c0d9b1b361b358d9b06769d036669b3636730675a6d06ccd366c6cd833ac0366c3666cd8d9a166cd69ac2c759a33ac51ad66c2cecc53a95d286cd8d9b0d9ac6cd60b5a7384d99b31b34d9b05b3366359b308db19b363b0366c6cd1b358d9b05ad63626b34d9b1b30b666b4d611d8cec7601b360
  decide +kernel

theorem part_llrllrlrlrllrlrrlr : start.l.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.r (by decide +kernel) part_llrllrlrlrllrlrrlrl part_llrllrlrlrllrlrrlrr

theorem part_llrllrlrlrllrlrrl : start.l.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.l (by decide +kernel) part_llrllrlrlrllrlrrll part_llrllrlrlrllrlrrlr

theorem part_llrllrlrlrllrlrrr : start.l.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x763b0d8d98d6cb45d98a6ccd58d1d2e4ec760366c3b19b1b31d8ae94d6a35a9b06cc365a6cd8d3a70ec76185ab4d9a6cc23666c6b4ec6366c19b336356a6c6cd831b34d98d996cc8d66ccb6640
  decide +kernel

theorem part_llrllrlrlrllrlrr : start.l.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.l.r.l.r.l.r.l.l.r.l.r.r (by decide +kernel) part_llrllrlrlrllrlrrl part_llrllrlrlrllrlrrr

theorem part_llrllrlrlrllrlr : start.l.l.r.l.l.r.l.r.l.r.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.l.r.l.r.l.r.l.l.r.l.r (by decide +kernel) part_llrllrlrlrllrlrl part_llrllrlrlrllrlrr

theorem part_llrllrlrlrllrl : start.l.l.r.l.l.r.l.r.l.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.l.r.l.r.l.r.l.l.r.l (by decide +kernel) part_llrllrlrlrllrll part_llrllrlrlrllrlr

theorem part_llrllrlrlrllrrl : start.l.l.r.l.l.r.l.r.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6ad3b168ec5a9ad0d966ad1ab35682d99b31ae366c135a6c6cd1ad8b4e968e969ad05acd3668d5a9acd42359e62d0d5a9b1ad361ab53a5a3a5a9ad066b33664d9b1b309b33635a6c6cd0b666c6b34d98472ec60e59cb472ce5a1acd68d672d05b35c366c26ce2d36568d9b169ae2d0d69ad1ab4d682d59ab51b35846e9d0b4da746b358d56ac179886cba365a365a6ad0e59cb472e39682d6c6cda1b8d6c135b169d2d1d2d35a1b32d3568d9969ab416b3535a6a3566ad08dd385a738d5ab1ad42e902
  decide +kernel

theorem part_llrllrlrlrllrrrl : start.l.l.r.l.l.r.l.r.l.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_llrllrlrlrllrrrrlll : start.l.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1b2d9b1b30b8d99b363661636ccd859b666c2c3b3167662c7533a90d6c6b1ad9b0d6c16b3536b46d826cd8d98d66d1b360b66c6cd1b358d9b046b563b0da71ab46b606cd8d8d668b5b31b344d96cd8d85b3366c6cc23a71ad8ec036359ad616b3627662ecc47662ec4e9721ad3c70b71366c6cc6b4d685b362359b16c9b335a6b0b666c41b4e359ad1b3a6068
  decide +kernel

theorem part_llrllrlrlrllrrrrllr : start.l.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1b36366c3b30e366c6cd85d23666c6b366c1a6cd363668c3666ac71b3366c2e86d99b0cd6b618366c6cd86b636366b1b36066cd8b666cd8d6c11b36366c3666cd8d9b03366c6c73366c6b4186cd8d635b3630cd69b16b5a6c2366c6cc75a466cd8d8ecc30339c6acd5a8d9ac1366c5d26ad1b38ccd91acd8b8d9968d6c66c86ad99b36135b2396b66c16db08d5b6626ba46ccec2dc419ad6a6d08
  decide +kernel

theorem part_llrllrlrlrllrrrrll : start.l.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.l (by decide +kernel) part_llrllrlrlrllrrrrlll part_llrllrlrlrllrrrrllr

theorem part_llrllrlrlrllrrrrlrll : start.l.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1ad366c2d93669ac6cd8d9b05ad363623669ac6b45ac9b3366c6cc2d66d610ec7878f05b49b358d9b0d6a6b582d9b11b363b1d82db1366c6cd86cd6366c16ce620d6c6b46b4ec5a359d2d034
  decide +kernel

theorem part_llrllrlrlrllrrrrlrlr : start.l.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1b36366c399d2c6cd60cd66cd86b635c1366c6cc6d36366c16cd8d98d66c6cd82399ac761b4cd635b0366c6b1b36366c16cd8d6359a89ab66c6cc2d99b3636611b70e8d6d687603599acd686b3366c1adc5a6b68ba435d2d3ac5a066b5b0d6b436b35a1b59ac09ce3b1762399ad0f6627a47a8bd11e4e8e5c83399cb1b35874e8e5d0e9c72e046acd6c5ad28d6b50e569d33a62d9b146cda5b281b3366c399b435ad39686b59ac0cd6d1ad86d66b0dad81366c6cd874e8db168e674b905b36366c399ac6cd608dc6d2b946d586d6c35a56ca371ab500d8
  decide +kernel

theorem part_llrllrlrlrllrrrrlrl : start.l.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.l (by decide +kernel) part_llrllrlrlrllrrrrlrll part_llrllrlrlrllrrrrlrlr

theorem part_llrllrlrlrllrrrrlrr : start.l.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1b5359a8e6c399b636c0ce6c6c5ae9d08d69ad1ad3686ad4d66a1ad9b1ad069b36366c36b4d830d69ad1b361ad6c6c19b36366c2db3846b366c359ad1b360d366c6cd87661836674d6c37419cadd1c46d35a370d9ad1b3586b58d672d03366c6b6366c3a6d6061cd8dc366c6cd86d8d9ac0cd9c5b635a3a6d82359ac6cd86cd8d9b0d69ad1acd6819b363635a6d1b36366c0c0cd69b46b3c5a35672b504d996dc26b91b38f30b711b38bb135c8d9b1d16c86b94e8dcd8d85b48d7363709ad46b671cd82dac419ccda9ad508
  decide +kernel

theorem part_llrllrlrlrllrrrrlr : start.l.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.r (by decide +kernel) part_llrllrlrlrllrrrrlrl part_llrllrlrlrllrrrrlrr

theorem part_llrllrlrlrllrrrrl : start.l.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.l (by decide +kernel) part_llrllrlrlrllrrrrll part_llrllrlrlrllrrrrlr

theorem part_llrllrlrlrllrrrrr : start.l.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6b669b0e35b336163b31b361d98b0ecc59d98b1d2e90d9b1b361b363661c6b4d98d9b0b6c1b34d8d9b1b360d9b0d9a6c6ad9b061b336359b360e359b1ad3585d0d6cd8d86cd86ad9a6b0c0d36b0d9b36166cd8a7633ac61d8aec5366a1ad8d8b4e568d9a6c6b466c8d9a6d166ce2c6b5b0cd9b106760eb16d626b6c35b06d8d6c3a741ab66c6cc2e3666cd8d9858eccd859b59b0b0eb3166d668b1d62eb106ccc74ad4d68d69d38366cd35859ad9b0a7662bac51d98b3ac53a57283439749b6346b4dd06b666c38d6cd858ec99d98c3a59d2c6b41a746ad4d68d69b0d6cc59ad8b1d33b11d2ce94d5a833874cd8d98dac5d29ad1ad3a60d366c6cd1d2d4d68d6a74c160
  decide +kernel

theorem part_llrllrlrlrllrrrr : start.l.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.l.r.l.r.l.r.l.l.r.r.r.r (by decide +kernel) part_llrllrlrlrllrrrrl part_llrllrlrlrllrrrrr

theorem part_llrllrlrlrllrrr : start.l.l.r.l.l.r.l.r.l.r.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.l.r.l.r.l.r.l.l.r.r.r (by decide +kernel) part_llrllrlrlrllrrrl part_llrllrlrlrllrrrr

theorem part_llrllrlrlrllrr : start.l.l.r.l.l.r.l.r.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.l.r.l.r.l.r.l.l.r.r (by decide +kernel) part_llrllrlrlrllrrl part_llrllrlrlrllrrr

theorem part_llrllrlrlrllr : start.l.l.r.l.l.r.l.r.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.l.r.l.r.l.r.l.l.r (by decide +kernel) part_llrllrlrlrllrl part_llrllrlrlrllrr

theorem part_llrllrlrlrll : start.l.l.r.l.l.r.l.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.l.r.l.r.l.r.l.l (by decide +kernel) part_llrllrlrlrlll part_llrllrlrlrllr

theorem part_llrllrlrlrlrl : start.l.l.r.l.l.r.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1ad98b59b344d7235b49b4365a6ccb645acd8d9b1b30a6b65a2d5b2d446b562d66cb44d7482d66cb45ab4d96a272e46b58b66b44d686b363669b30ad9b1b33585359b2d45ad628d5a6cb645ad366c29b52da9063719b31ad8d9b0e9d0e74616b3366396a74c6b4d08
  decide +kernel

theorem part_llrllrlrlrlrr : start.l.l.r.l.l.r.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6b4cd98d9b16b4d82d996cc6cd8b6691359b33616ccd66c23669b4cd85b3635a66b09b35635ac435a73a1ce8d8762bb14d68e5c9b634199ad36399a3a5729ad1ad4d60c9b33635a74e86cd82b666c6b4e6366c146cd8b5a635a74c5b3622d9a6b1ad4d8d9b064d9a6cd2d985acd8d9a5b3220cd9a6cd36615b34d9a6b0a6cd96a2d66ad11b34d65b0b65a6b2d9136c5b5886cd8d9a35a9b1ad360cd65b346cb5913669b33585b34d99ac235a359a6cd8d9a19b336365b226b668b66cd11b418d9ac6cd61d63b06b635b0d1b3366c6cc2d99b36366136669acb661b3560d66cad1ad9689ab59a35b01752d3b18d69a366b3616b6629d8ba46b568ba535b1d808
  decide +kernel

theorem part_llrllrlrlrlr : start.l.l.r.l.l.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.l.r.l.r.l.r.l.r (by decide +kernel) part_llrllrlrlrlrl part_llrllrlrlrlrr

theorem part_llrllrlrlrl : start.l.l.r.l.l.r.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.l.r.l.r.l.r.l (by decide +kernel) part_llrllrlrlrll part_llrllrlrlrlr

theorem part_llrllrlrlrrll : start.l.l.r.l.l.r.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1aba9d9452f59a3b2d0cd1eccc6ad987538753a88668
  decide +kernel

theorem part_llrllrlrlrrlrll : start.l.l.r.l.l.r.l.r.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1f66c6c38d6cd870e9748675b61c6d8e1d2e90c6e50
  decide +kernel

theorem part_llrllrlrlrrlrlr : start.l.l.r.l.l.r.l.r.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1b5b3361c6ad63a1ae90cd5b38f0ec66b81d0dd23b66c38f47643976621d9b0cec3b34db035ad8671d330d9ac746d99b074ce3ad80d9b1b466cda366c31b38b66c6d11b36c399a6b3560dc6b6c06ce368d9b3834d6cd0ecd8d6869d60d9ac6b619ad6c31b58db3401ecd8d866b5b0e86e91d9b1ad0d98f3343b3363666cc0d6cd619d1d359b0366c6c6b3646b66c6c1d338eb5801f46749c75338e61ada6c4e8da6c5ad689b2d06cce635cc747636c3603d2e8d70e97630d6cd8671d878b3a5874cceb60e9670075b0e35ac743748eb631c9b661d99b1ad0766c634eb0eccc1ad63a36b60e99c74c0dad99b0e8d6b1d0e974836c671b3874b58754ad68db1ad86e83a59b1d3a3606ba6746b874cd600
  decide +kernel

theorem part_llrllrlrlrrlrl : start.l.l.r.l.l.r.l.r.l.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.l.r.l.r.l.r.r.l.r.l (by decide +kernel) part_llrllrlrlrrlrll part_llrllrlrlrrlrlr

theorem part_llrllrlrlrrlrrl : start.l.l.r.l.l.r.l.r.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x7d4eccc3347b334766cc19ce886676e398d87666cd0789b398ecd360eb1c0f8a7994318
  decide +kernel

theorem part_llrllrlrlrrlrrrll : start.l.l.r.l.l.r.l.r.l.r.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6ba66c746b36395b0d9ac1b9d1b8733981b3635b0d5cc9b361b3983696e358d9b01d9b1a3a36ccd6c1d6903dc92f3398c623c9766319b4d8d6c668d6ce34366c66cd36683ad8c6cc6e661d99b1b36035b33661d9b186ccd99a3b3407b36361d1ad99ac3b21ba40
  decide +kernel

theorem part_llrllrlrlrrlrrrlrl : start.l.l.r.l.l.r.l.r.l.r.r.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1ad366c365a6cd0d6c678d366c0ecc6cc6d87666c6cd980d96b4d9b075b186ccd99b0ecd8d80db36368791ad3968dad0d9ad8365b26b51ad369721ace67301b2e71b343b63835ad1c6b4d68dad06d8d69b39c01ad9b1b60d9b1b4366738e703a6ad366c366ce1ace6035b34d6c1b4e1d9366c1acd9cc359acd9b003b36319d9b1b0e8676356366b0e71ce1b367072e98cd9b03a66c6b472e63a5b0d71ae03ce3635a1b363731b41b66c6cd86ccd60366c6c6ae356366a1b66c6cd81b33636969b30d6cd366c00
  decide +kernel

theorem part_llrllrlrlrrlrrrlrr : start.l.l.r.l.l.r.l.r.l.r.r.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6cd8e371b1b8dc0f638dd0d720d9b1ad86d36367306b71b8733603ccd8e866b66c6b60ed20d6cd8d6c1d335a6d0d6c35a738e701d9359e1ace1b3c36781b4e8dc6c3569b61ad4dc01ad9b1b360d9d386d86cd9cc0ed31ace39c359c6b38399b386b53a371c01b38d70dc6b839c73866e361ae70cdc6e036c746e872e61d2b9d83a65ba0d9e872cd80db363686cd636c1ccd3671b8e078b71b1b361acdc6c356c6b800e575a4972d8ecc36783b267630e978f6076638e781d2ec3ad83a5c780da5b363d1c36cd83ad87b03b61d1ad8ec80d9c6b86d8e8d876336c7436e1b703a5ce1d8cb6074ba6339c75b074e3b6073b0d9c03a5b3d0d9e83b19d8e81e979311ad8cd9e1ace1ba3703d8cec70da00
  decide +kernel

theorem part_llrllrlrlrrlrrrlr : start.l.l.r.l.l.r.l.r.l.r.r.l.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.l.r.l.r.l.r.r.l.r.r.r.l.r (by decide +kernel) part_llrllrlrlrrlrrrlrl part_llrllrlrlrrlrrrlrr

theorem part_llrllrlrlrrlrrrl : start.l.l.r.l.l.r.l.r.l.r.r.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.l.r.l.r.l.r.r.l.r.r.r.l (by decide +kernel) part_llrllrlrlrrlrrrll part_llrllrlrlrrlrrrlr

theorem part_llrllrlrlrrlrrrr : start.l.l.r.l.l.r.l.r.l.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x753d8aec718662
  decide +kernel

theorem part_llrllrlrlrrlrrr : start.l.l.r.l.l.r.l.r.l.r.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.l.r.l.r.l.r.r.l.r.r.r (by decide +kernel) part_llrllrlrlrrlrrrl part_llrllrlrlrrlrrrr

theorem part_llrllrlrlrrlrr : start.l.l.r.l.l.r.l.r.l.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.l.r.l.r.l.r.r.l.r.r (by decide +kernel) part_llrllrlrlrrlrrl part_llrllrlrlrrlrrr

theorem part_llrllrlrlrrlr : start.l.l.r.l.l.r.l.r.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.l.r.l.r.l.r.r.l.r (by decide +kernel) part_llrllrlrlrrlrl part_llrllrlrlrrlrr

theorem part_llrllrlrlrrl : start.l.l.r.l.l.r.l.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.l.r.l.r.l.r.r.l (by decide +kernel) part_llrllrlrlrrll part_llrllrlrlrrlr

theorem part_llrllrlrlrrr : start.l.l.r.l.l.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6
  decide +kernel

theorem part_llrllrlrlrr : start.l.l.r.l.l.r.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.l.r.l.r.l.r.r (by decide +kernel) part_llrllrlrlrrl part_llrllrlrlrrr

theorem part_llrllrlrlr : start.l.l.r.l.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.l.r.l.r.l.r (by decide +kernel) part_llrllrlrlrl part_llrllrlrlrr

theorem part_llrllrlrl : start.l.l.r.l.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.l.r.l.r.l (by decide +kernel) part_llrllrlrll part_llrllrlrlr

theorem part_llrllrlrrlll : start.l.l.r.l.l.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x738b6a6d463a7465d4b574a98ea66ad4e8334365b26cd5b2d90d9acd5a8369c2e969cb472d4da5b286d386c1ab5366cda8766c1a6cc735a8e6c33606738ad5a6ad46c4f1c5a6cd8d9b0d8e0c6cb64b5b49ada91d316ad4b5a4d5a96ad48e70d86356a66b64f22d3a96ad49cb64668d83a70d8f527a465cb564e5ac8c99ab52d64d5a96ad623670d8d65b26ad2d64726c38793a32e66cc6b66168da35696ad689b335a619a6b3359a63671b383361ad41d26c0
  decide +kernel

theorem part_llrllrlrrllr : start.l.l.r.l.l.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1ec8e2ed44f649d19752d973a324ea5b2e9d19232365f09f24e74e8b51ce95a0bab51c1b2e5c939d6e21ceb9c41b58db05e5a6e2d0d69ad0d819d5b88c6cb9d1c92ea5ab5274ad5a916b4b56a4d656ad48c4d974b925ad5a35ad23a70b65ad1ab52d691b4e1b08d6c9b6434d6b46b64725b36365a8c96b2d64d95ab23356c6ab5189e4f48e4b96c9cb59192d96b61ad2d646ce1b1b2d8d96c8cd846d3a1a0
  decide +kernel

theorem part_llrllrlrrll : start.l.l.r.l.l.r.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.l.l (by decide +kernel) part_llrllrlrrlll part_llrllrlrrllr

theorem part_llrllrlrrlr : start.l.l.r.l.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1b9579c7382ee53c9cb90e9a9ec4d681d8365c9b29cb935a3ba3d071dca753968386e8cea72e4764e8d5b286067e15ea3b0ba9aa793a3969ad061ce2d55cb935a36572d06759ac6b0820
  decide +kernel

theorem part_llrllrlrrl : start.l.l.r.l.l.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.l (by decide +kernel) part_llrllrlrrll part_llrllrlrrlr

theorem part_llrllrlrrrlllll : start.l.l.r.l.l.r.l.r.r.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1ad8b66c4d68d6c35d26c6b4356a6b46b4e5a1b2d9935a359ad034e65a6b46d2d4da1ad363569ad06d368d5a9ad41a35a9b1b361ab53a5a8e5a9b419ad3363666359b1ad3360c3666c6d361ad93635b0d99b06cc6d36366365a9ad1ad360d9b1ad360da706ccd8da6c6cc3366c6cc6d336366c1835a69ad365a1ad368d69cb41b356b0d99acd5a066ccd698d9b0da9ab51b36831b2da3968d96b1ab439672d1cba39682d9ad1b356a1b36366b411ad4d68d69ad0d6a6d1b360da66b4d5a1b4cd69ad0335a6d1ab4d686ccda61ab58d68d5a9acd6818d5a9ad1b4d872e8d68d71ad05b3363699b0d9ab51b3568303969b62d1cb4e5a1b5a2e4e71b4b645d88dad17273365c8ba40c
  decide +kernel

theorem part_llrllrlrrrllllrl : start.l.l.r.l.l.r.l.r.r.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6
  decide +kernel

theorem part_llrllrlrrrllllrrl : start.l.l.r.l.l.r.l.r.r.r.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6ccb693665b48d99d16ccba4356a6b46b535a0d9ab51ad3965cb21ad35a0cd5a9ad1d2d36c5c86ae64d68e5a72d06cd68d5a6ce2d435a6b46cb4d696c818d6716b389ad8b66472d4d7486d62dad84d9a5b688d96c85ab93568d65b23966ad1d2d435ad89ad46da2d91ae935c8d96c830da66b59385ada6d09ad63635a5ad26d0b671ad58d6c10d9726cd86c6b5a26cb64d9b0d966c3969b2d91acd681c6b34d35a4d9669ac6b64da4d66831cba4da5d20
  decide +kernel

theorem part_llrllrlrrrllllrrr : start.l.l.r.l.l.r.l.r.r.r.l.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1cb3a58d7235a6d0d6cd16c6ccd68b876336b161cb3a58d6b034e96b626e46cd86e4d8d686b362d9b1365ac8d69ad0da5ad89ae46ce606cc369a6e1b31d4b9635d2369b819ad36366c3966cb1cb51ad4da0c366ac6d86b3657235ac0d9b1b1b3363619b336366c35c9b1ad86ccd83661b2d992d99b1b4d8d9861ce369c0
  decide +kernel

theorem part_llrllrlrrrllllrr : start.l.l.r.l.l.r.l.r.r.r.l.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.r.l.l.l.l.r.r (by decide +kernel) part_llrllrlrrrllllrrl part_llrllrlrrrllllrrr

theorem part_llrllrlrrrllllr : start.l.l.r.l.l.r.l.r.r.r.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.r.l.l.l.l.r (by decide +kernel) part_llrllrlrrrllllrl part_llrllrlrrrllllrr

theorem part_llrllrlrrrllll : start.l.l.r.l.l.r.l.r.r.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.l.r.l.r.r.r.l.l.l.l (by decide +kernel) part_llrllrlrrrlllll part_llrllrlrrrllllr

theorem part_llrllrlrrrlllrll : start.l.l.r.l.l.r.l.r.r.r.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1b4c
  decide +kernel

theorem part_llrllrlrrrlllrlrl : start.l.l.r.l.l.r.l.r.r.r.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6cad4d73856a366b45c9ace5a2e4355a736370b3651b38ad94d9b1b4d856d8a0
  decide +kernel

theorem part_llrllrlrrrlllrlrrl : start.l.l.r.l.l.r.l.r.r.r.l.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b636371c2dc71b8c6366d5a1b8d59ccb41b8e6d066cd8db0da6b586e0c3673686e1b5a35ab50e7069b369ad0e6c369ad5a1ce0e46b4da365a6cb50d6a6d1ad35a0d9b5a1b35a6ad0335a6d1ab4d686cd86b4d68d5a6ad0da9ad681a0
  decide +kernel
