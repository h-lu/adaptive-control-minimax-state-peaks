module

public import PeakReview.Proofs.MixM0Base

/-! Mixed root zero, proposed leaf ranks 1 through 22422. Every instruction is checked by kernel reduction. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M0

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llllllllllll : start.l.l.l.l.l.l.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1ce2b4d4da6b455b4a35a95a4
  decide +kernel

theorem part_lllllllllllrl : start.l.l.l.l.l.l.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1ad35d30f0d5a9aad51b1ad366c35a6b50396b90d9d3a16ab563556aa366c6b41b62da0f14
  decide +kernel

theorem part_lllllllllllrrll : start.l.l.l.l.l.l.l.l.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1e4bc93c96d92356a5cab65988d8
  decide +kernel

theorem part_lllllllllllrrlrl : start.l.l.l.l.l.l.l.l.l.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x72b4b35a59b4a6ad46b48da369359b4ae53535a46d1b48d657594d56b4b642f1353d1690d59ab346acd586b4e1ae4da3a743966b1ab506b3561acd5a9c68e1ace4d6723569ab4356a9ab50e9d1d3a1ad35a356b0359ad0d66ad4d6a346d06ad94cda4da56ce31b1ad4836b523751d2b6c53d284
  decide +kernel

theorem part_lllllllllllrrlrrl : start.l.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6cce7274e46c366b0
  decide +kernel

theorem part_lllllllllllrrlrrrl : start.l.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6cd68e335b1c6395ca35b196d8a6b43669acd8d6986d86d26cd35ac6c368da46cd62cd9a961b3568d8cd9ad1b1c8d95b4a0
  decide +kernel

theorem part_lllllllllllrrlrrrrl : start.l.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6b8cd718d68db8761ce2dc435a6b46b4e1b4e369d0d96c9cb3580da6b435c66b8e1ad1e38dc5b21ad35a8d69b0e66ad1ccd66a074d68359a6b346ad359a1acd635a1b9c3cc3731e60e71ce1ce398733a4e67481ad3634d9c6c6ad4d681ad3633a574a74ae946cd6835ac1acd635a6c8d69a9ace4359ac6ad60f31d1cce6399c8793a399c9cce40d69ad1b1b35a366c0d69a99cad4e56a366b41ad80dab51ad69ad1ad05b56a35acd63609b32e9c674e31cae51ad0d6cb0d6b49c35a719d38ce998e9674b0d686ad9986b5a4e80
  decide +kernel

theorem part_lllllllllllrrlrrrrr : start.l.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1b36c33678635a3674673368c6b43569ad1ad31ab535a8d69b039c399726b46e36c339e18d686b4d5a6a6b4c1b835a719b4a6d2b946ad4d686b34d35a6c72359a69ad38e4359a9ab506b35a69a1b358e1cad3535635a71c9b4b1b6333a51ab94d5a0d9ab30d6c7039ad16cd689ab69935a39356ac9b4720
  decide +kernel

theorem part_lllllllllllrrlrrrr : start.l.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.r (by decide +kernel) part_lllllllllllrrlrrrrl part_lllllllllllrrlrrrrr

theorem part_lllllllllllrrlrrr : start.l.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r (by decide +kernel) part_lllllllllllrrlrrrl part_lllllllllllrrlrrrr

theorem part_lllllllllllrrlrr : start.l.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r (by decide +kernel) part_lllllllllllrrlrrl part_lllllllllllrrlrrr

theorem part_lllllllllllrrlr : start.l.l.l.l.l.l.l.l.l.l.l.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.l.r.r.l.r (by decide +kernel) part_lllllllllllrrlrl part_lllllllllllrrlrr

theorem part_lllllllllllrrl : start.l.l.l.l.l.l.l.l.l.l.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.l.r.r.l (by decide +kernel) part_lllllllllllrrll part_lllllllllllrrlr

theorem part_lllllllllllrrr : start.l.l.l.l.l.l.l.l.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6d4e392d69b91ad61c8f25ca8e5a72cb46ae5a1b356a36c1b386ce55a6a35b0da70e51b69b0b5a6d1ce183716b5a70d1d46d4b92e6c5b31a3c972cc0d5a9b4e2ae7151ae5335a9a8369ad1c3566ad4c6d6986d35a1ad368e1b62d6d135b6235a6b439726d91b0794b4d6cc6794c3a8ea4d966cb45ae526b33634d7169ce336446ad6872d3a5d2381ccd69c35b0e5ad386b5a60d5a9ad8c5acc734b46ccd99cc6a335a6366b496cc072b94cd95b29ab541cada7458f58a359b4c6b34da59a83c0e5d26b91ab54daa18
  decide +kernel

theorem part_lllllllllllrr : start.l.l.l.l.l.l.l.l.l.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.l.r.r (by decide +kernel) part_lllllllllllrrl part_lllllllllllrrr

theorem part_lllllllllllr : start.l.l.l.l.l.l.l.l.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.l.r (by decide +kernel) part_lllllllllllrl part_lllllllllllrr

theorem part_lllllllllll : start.l.l.l.l.l.l.l.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.l (by decide +kernel) part_llllllllllll part_lllllllllllr

theorem part_llllllllllrll : start.l.l.l.l.l.l.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6cda2d9b13716d88e5b272e4366cb5916d26cd8b91b2e4d9720e6d16cda26d362d9b11cb64d96c86d365a3369396d31ab466b48d96c9b2d9035cc3695ca72b1b1ad2cd7163656ca35a9c1c3656ca6cb648da9c669d4d5aa3750d8d3546b34ce95a6c61acd34d35a7469b1b26a356b3887a3986e48
  decide +kernel

theorem part_llllllllllrlrl : start.l.l.l.l.l.l.l.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1ab99a356ccd0e743761ba0e5d235a6b1b1ce2e4e9d17235a1d35a36366c99b2763663636c46b5074d720dc8d9cd61d1c9b6331b636c3639c46b59ac39b35839c36b46d686c36e86dd073873621b636368d998d99b1ac3996cc9ab50d9a6d1ac6ce635a35a1acd8cd9a359b2c66b606d38b69c4d5b281b66b0e8e6636c5a6cb1b66c3a6b4d6839b0dc6d61a0d56ad51ad4d46ce6368da36d686e0e6ac66b61ba68c35a65ace6635a31b4ad6a501ab9c568d56b2d63696d0b0d56b649b4ba352c1b3398b34d9c6d3686726a3656ca399b4d685c9ca6b4da35a9ad0e3693651b4ad69435a0
  decide +kernel

theorem part_llllllllllrlrr : start.l.l.l.l.l.l.l.l.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1ad4cd9cc5b362636c96cd8cd9b18d0d6c5ad899ce35c2e53a51ad4cd9c66ca6b40e9d0d6aa6ab6716986ccdaa870d69ab51b35a23a6d61d3b06c6e8e26e370cd1aad64d56b235ab1ad5a0da6d1c86b668d9acd0db31ad9a0d9b0da9b61d36b063a6d1cec1c7388e669a7334d1ad3399a686b2d365b0d569b33341ad4d6c8d9b01b5368da9ab5a0e70e536714d5aa6b591b4da1b4a3b1d1b5a1b31ce2c738e39346b2d53593569ab46a8d699c81aadc536566cda2c35ce29aad4d9941ce2b34db1b68669a9a8d56cacd3430
  decide +kernel

theorem part_llllllllllrlr : start.l.l.l.l.l.l.l.l.l.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.l.r (by decide +kernel) part_llllllllllrlrl part_llllllllllrlrr

theorem part_llllllllllrl : start.l.l.l.l.l.l.l.l.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.l (by decide +kernel) part_llllllllllrll part_llllllllllrlr

theorem part_llllllllllrrll : start.l.l.l.l.l.l.l.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6e62dcc58e5b31d1ad2738ce9b61b0e8e67310da6ce5a0e9c6b4e1e47a38d69ae961b0d730dcc61ba38e9ad86c39730e5b318d6c6b586c6ba58e966b92e90d872d9873a363a6d1b0e81d2e968e966b4b6902eba61da1ce966b98ce836b5813666d68c6b91cb6626cd36c69a3a359b31c1ab599a35b23666cc74356a5ad486cd68d986b4d68d8d674b1ace961b0d99b30dc66e31ae4366c6c9b1ad2cda364d86ccd986d34d35a6b1b0d683669a9a6b36364d86ccda9b06cd335a668e5b306ad4d5a8d5aa6d40da59b4b691d2cd81ab58cd66b461d2e673139733988e99ab526e4366da46cc35cc67336626b663a3666cd1c1ad98d68d5a9c36a71b486ce5ad2366c0e5e20da66cd3874cf2741b2d98b6673310
  decide +kernel

theorem part_llllllllllrrlrl : start.l.l.l.l.l.l.l.l.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x753a3b3a9d0e2774c710b99b6269b1ccdb18d36686cd6356b0d9c398dc35b1b1acd5a8d86ce1b3581d4d6cd21ce8da9b50d9b0367a64ea16b98cd6c356c369c6b538731b3586ccd360d5aa6ace3543a9d1b53686cd80
  decide +kernel

theorem part_llllllllllrrlrrl : start.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1e663a35b68ce1d4373331d46b5cc6e61ad1d30db2c0dcc6e60e9c6b4d686c6ad356a3369b46c1ccb686b4d68d5ad0e743a99ab5a30d66c1ccd69ad0d359a66ccd0d65ad0d69ad86b535a874e1accd99b06cccd81d2d9368d35d26c68d96c9b1b26cb671363641d98e8db8c6d0ecc746d98da0e66d1a73335a3586b68d3659ad1a80
  decide +kernel

theorem part_llllllllllrrlrrrll : start.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1db1b1b360ecd8d9b0365b3636c366c1ad6c6d1b03ad1e6686ae668db3340d6c6d86d3686d38e639c731b361acd6356b01ce38d66b4d68d06d368d9cc6cd9835c9b39835b31ad61ad636873398d9b0d66b1acd6039c6e1b61cccd69ad1b01b6368d5b3638d6a0e66b5a64369c6b586ce63a1cba366c6c6ad41ce38e6356b4d880
  decide +kernel

theorem part_llllllllllrrlrrrlrll : start.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6b4d398d5b0da66d386b1b4c6b34d60d5a9b34d9a0d9a6cc6b474cd36359a36668399d386cd86b35a683569ab519aad946d2da0d666cd346acd6686b51ad8da386b32d4359acd46c6b335a68d6b072e61ad9361d38d8d8d986ccd98e65b23569ad0d99b1a9ad8e3646ad4d96c835ad1c6ad698db0366b50d56a9ad1b474cd86b606b36359a3569b1ab4d81ab598d68d6c98d6359b0d9b1b0d999b29a9aad949ad64da36a61b361b36381b2d8d68d9c5cc6cb60d69ab4d583666a6b1acd8d98d99a072e4ccd95ca359ab471ab36581acd8d35a71a3599a9ad38e4356a399ad346cd6686b50d6d320
  decide +kernel

theorem part_llllllllllrrlrrrlrlrll : start.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1ad38cd99359b1a6b4cc369ad0e99acc6cce5a686b35a0d9acd68d0
  decide +kernel

theorem part_llllllllllrrlrrrlrlrlrl : start.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1ab3599b0d8da4d6c71c8e6c5b26e2e435b15b329b4ad94366731ac6cccd8d91b3353665b21b33634d99b1a3599accc0
  decide +kernel

theorem part_llllllllllrrlrrrlrlrlrrl : start.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.l.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b2d9a35b0dd1b85d3a370d1b2d60d96cc6b46e362d6c6365ac0d99b31b46d38d69b0db06b3635a36666b31b340
  decide +kernel

theorem part_llllllllllrrlrrrlrlrlrrrl : start.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.l.r.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6b5a4dd235a5aa6ab6435b0d696b4c6d646b4b63686b60d65b26b3366475a1d3a386ad339986b4d86b2d53665b28e9ad0d5a6ad51e0d9ac35a6c0
  decide +kernel

theorem part_llllllllllrrlrrrlrlrlrrrrl : start.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.l.r.l.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1ab635a3599b31ad0d69b1b334d6835a6c6ccd63586b4cd99ac6b03731b46b4e83569b2d1ad46b2d94d56a86d33a7035aa6b646ae1ac6ccd835a9d1ae1b1b361acd86b4cdc70db0d986ba638d8d99b0d9ad1b1ad381b36368d35a71a36666b1b26b638d074e365b1ac399ab4d6835a66cd346b335a681b2b34d68d59ab1b1ab5356a06ad355a8e369d1b0d6c0
  decide +kernel

theorem part_llllllllllrrlrrrlrlrlrrrrr : start.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.l.r.l.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6cb6635a3719b1ccd86b4365b31ad1b3634d998d5b035ac66d89acd636359ac60d74c6b986ba4d6cc0d99ac69ad38d1b33635359c686ccb53665b286b5a635b30d6a6b5035a6ad471b31b3360e6731ad1b1ad3631ab5a38d8d9b0d668d9cc6d1b21ad2d6935a6c66b34c1b4e35b18da71b2d6360e5c9ad3366981cab69534d65a9accd946ab56a06d4cda98d6c0
  decide +kernel

theorem part_llllllllllrrlrrrlrlrlrrrr : start.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.l.r.l.r.l.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.l.r.l.r.l.r.r.r.r (by decide +kernel) part_llllllllllrrlrrrlrlrlrrrrl part_llllllllllrrlrrrlrlrlrrrrr

theorem part_llllllllllrrlrrrlrlrlrrr : start.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.l.r.l.r.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.l.r.l.r.l.r.r.r (by decide +kernel) part_llllllllllrrlrrrlrlrlrrrl part_llllllllllrrlrrrlrlrlrrrr

theorem part_llllllllllrrlrrrlrlrlrr : start.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.l.r.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.l.r.l.r.l.r.r (by decide +kernel) part_llllllllllrrlrrrlrlrlrrl part_llllllllllrrlrrrlrlrlrrr

theorem part_llllllllllrrlrrrlrlrlr : start.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.l.r.l.r.l.r (by decide +kernel) part_llllllllllrrlrrrlrlrlrl part_llllllllllrrlrrrlrlrlrr

theorem part_llllllllllrrlrrrlrlrl : start.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.l.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.l.r.l.r.l (by decide +kernel) part_llllllllllrrlrrrlrlrll part_llllllllllrrlrrrlrlrlr

theorem part_llllllllllrrlrrrlrlrr : start.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6b98d68d69b43635b26b46b4e86c3599b30e99ad8e874cd69c1d2d698d666b4c1b361ad335a6b0d666b4d0d699ad31b2d698399cc1d3a38d8d99a0da6d1d386c72e4d1b33587335a635ac356b4c6b64366c35ab1c6b593686b0d9a69acc0da6c6d2e4d86b61ad693635a5ab49ac366c1acd3598d9a35b26d1e1b1ad3a3361acd80e9d1ad4e874e369d06b4cd6c9c3599ad340d69c6b4e86c731acd86acd536355a8e5a370d661b4ccd936a716b21acd8d8d366c71a35999aca1ad34d69ac3566ad0d666ad346b5980d699acd8c6b4d359b1a1ad35a1ae635b0e6d06ad35a3369c60
  decide +kernel

theorem part_llllllllllrrlrrrlrlr : start.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.l.r.l.r (by decide +kernel) part_llllllllllrrlrrrlrlrl part_llllllllllrrlrrrlrlrr

theorem part_llllllllllrrlrrrlrl : start.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.l.r.l (by decide +kernel) part_llllllllllrrlrrrlrll part_llllllllllrrlrrrlrlr

theorem part_llllllllllrrlrrrlrrl : start.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6cdc36c35a9b46ad98d5b306cd9b036c70e746735a31cb90db1c74e35ac74367381ce1acd63635a63666c83731d19ad931b638b56ccd06ce35a8d9c398d9b0d99b3568d8731b360732d8e65ad0e6666c6b4cd81b3a7436c1b2d936669b35a3074e369d0d9b0e9c5b361ab61cd4dc34d68d96c1ab6358da5b1cb035d386b60d99b26cd3635a700
  decide +kernel

theorem part_llllllllllrrlrrrlrrrll : start.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x764e35c9c3b2746b4e836c5b361ac6d3370d474e8b59a35b0dc71b1ad86b03674c6ce9c0d96a729b2d31b2b3657286cd8d9b0d59a9ab3540
  decide +kernel

theorem part_llllllllllrrlrrrlrrrlr : start.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x79c4ea365ccd5b431b643cc9d1ab5d318db20d8e71ad1b361ae98ce63666c36c6d1b1acd8399b1b347338e660738d9ad386b60399d31cce9866cd8d9b0d359a6cc6cd36686b98d7300db16b4e8dc1ad61b370d706d368b6ad1ce0e5ad835a9b1b61cb606ba635d381b2d37172729b2d930d99ac6b34d5a356a6ad01acd68d66cb50dc365c9d51b36356b403a746b93686ce9d06c6ccd356a6cb646b35a0d721ae9c35d383366c5ad35a35a6b0db1c074e2d9a365ad83969a6c6d3360d5a6b86ccd5c0d7386d83572b26b359a9a0d9b1ad86b4cd663599ab41d386ad568d9acd00ec9d1da713b21d3a3cc9d903696d26d1cb64c6ce98b66c4d6c5b48d96c9cb906cd68d9b0d969b2c7334b6691ab5365a80
  decide +kernel

theorem part_llllllllllrrlrrrlrrrl : start.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.l.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.l.r.r.r.l (by decide +kernel) part_llllllllllrrlrrrlrrrll part_llllllllllrrlrrrlrrrlr

theorem part_llllllllllrrlrrrlrrrr : start.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1d4e8f389e64371d4ea0e65b635ab0e6d0e61ad9a61ae98d74c3367386b34d99a9ad06d8d66ad06b636839c5ad8da369d0e701b2da68d6cc36c6c672da6398738b5c9b00d731ad83659b2c6cd8b66c46ad4d96c878cd8d8d9a68db1c731c6ccd8e0d96c9b2e641b3636c356a6acd61b35a039764e1ae9c1d93a365acd86d83a9d1ad98da06d3a1ab3536696c8d5a9b2d4366669b2c6ad3658366c7361ad635a80
  decide +kernel

theorem part_llllllllllrrlrrrlrrr : start.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.l.r.r.r (by decide +kernel) part_llllllllllrrlrrrlrrrl part_llllllllllrrlrrrlrrrr

theorem part_llllllllllrrlrrrlrr : start.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.l.r.r (by decide +kernel) part_llllllllllrrlrrrlrrl part_llllllllllrrlrrrlrrr

theorem part_llllllllllrrlrrrlr : start.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.l.r (by decide +kernel) part_llllllllllrrlrrrlrl part_llllllllllrrlrrrlrr

theorem part_llllllllllrrlrrrl : start.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.l (by decide +kernel) part_llllllllllrrlrrrll part_llllllllllrrlrrrlr

theorem part_llllllllllrrlrrrrl : start.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1bc9d0de4e0
  decide +kernel

theorem part_llllllllllrrlrrrrrlll : start.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1ba62ea71ae66c63b21d336a9d41ab568db0f45c72d46b606ba70dcc0
  decide +kernel

theorem part_llllllllllrrlrrrrrllrll : start.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1d93a35ccd8c6d90d9d3a0
  decide +kernel

theorem part_llllllllllrrlrrrrrllrlrl : start.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.r.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1ba6374c35a72d698370d6c746cb6635b06b4e356c6b41ad3366c635a66cd35074e8d69d039c666b5a635a8e3660db49e478b74c6e986e5b21ce0db8cc1b64e8e9d1793a35ad31b6439872d9981ad8cd9b18d66b1ad1cb4f45a366c06d3a3cc6b9074e8e98d8e99b1b0d99ac35a66b6346b335a686b4d5a874ce61ab5356a38e661b33635a0d666cc6b361ad698da35a9d0d636969b0d666b0359ac66b4d631acd8d4d69ac6cc0e9c6cb58d6874e35a6d06b4cd9b18d666b4d01cba98e66d4e83ad0d7235a66ccc6b4d366c6871ae635a380
  decide +kernel

theorem part_llllllllllrrlrrrrrllrlrr : start.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.r.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1d75386d863d388f5387a616cea750d7331b646e9c3730ce9ad46e1b0e716b36037386b53a3a716cd1ccb6603a741ce2dd31d335b186d8e66b4c1b03ca79474bb1ad61c68dce8cc0
  decide +kernel

theorem part_llllllllllrrlrrrrrllrlr : start.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.r.r.l.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.r.r.l.l.r.l.r (by decide +kernel) part_llllllllllrrlrrrrrllrlrl part_llllllllllrrlrrrrrllrlrr

theorem part_llllllllllrrlrrrrrllrl : start.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.r.r.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.r.r.l.l.r.l (by decide +kernel) part_llllllllllrrlrrrrrllrll part_llllllllllrrlrrrrrllrlr

theorem part_llllllllllrrlrrrrrllrr : start.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1d336e98d753831dd10c
  decide +kernel

theorem part_llllllllllrrlrrrrrllr : start.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.r.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.r.r.l.l.r (by decide +kernel) part_llllllllllrrlrrrrrllrl part_llllllllllrrlrrrrrllrr

theorem part_llllllllllrrlrrrrrll : start.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.r.r.l.l (by decide +kernel) part_llllllllllrrlrrrrrlll part_llllllllllrrlrrrrrllr

theorem part_llllllllllrrlrrrrrlr : start.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1cba71e9d13b21ae986d663b239d16b4e3a63586b66c06d8e0dba6368e99b630e60
  decide +kernel

theorem part_llllllllllrrlrrrrrl : start.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.r.r.l (by decide +kernel) part_llllllllllrrlrrrrrll part_llllllllllrrlrrrrrlr

theorem part_llllllllllrrlrrrrrrll : start.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x7a2e99e4c764e36b631d06b4db19ad8c1b4d74c0
  decide +kernel

theorem part_llllllllllrrlrrrrrrlr : start.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1ba635e744e833ae98e5dc4e831dd11e2e99e4c79337311d938ed89d0dae931d1cb6a9b43a073720dada6a381e679c4e86bb27418f4e88e9e985d4e3b4da2790e5d3a3a7431b646cd72335a672d4d46cd835ce03a71da713b21b2e9d1cc636c8d74c6ba619ccd93568d6b1ab50d9b06e2da6c03731d078b5c9cb91ba63a66b6306c072b5a76335b18673a235ad0dba4669d2d6935b16b58c3d0d5d2e461ad6839b4666d63a3572c6d835ac746cb598d6c0dcb90da6d1e81cad5ad91721cba98ea71b7458ea0e9ae90dc639675a2d1b46b4e5c8e86d372334d69d466c359ac35a6b4cd64674e8c6ad68cdc61ad3606b5a4e96b4874e36b1c3a746b6636836b40ed169b968cdad101d33ca743c9c6dc663a80
  decide +kernel

theorem part_llllllllllrrlrrrrrrl : start.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.r.r.r.l (by decide +kernel) part_llllllllllrrlrrrrrrll part_llllllllllrrlrrrrrrlr

theorem part_llllllllllrrlrrrrrrr : start.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1ae99e9b44f21d38ee63689d907538dcb470de331d1cba6b919c8dac0736836d374c35ad0e0
  decide +kernel

theorem part_llllllllllrrlrrrrrr : start.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.r.r.r (by decide +kernel) part_llllllllllrrlrrrrrrl part_llllllllllrrlrrrrrrr

theorem part_llllllllllrrlrrrrr : start.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.r.r (by decide +kernel) part_llllllllllrrlrrrrrl part_llllllllllrrlrrrrrr

theorem part_llllllllllrrlrrrr : start.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.r (by decide +kernel) part_llllllllllrrlrrrrl part_llllllllllrrlrrrrr

theorem part_llllllllllrrlrrr : start.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r (by decide +kernel) part_llllllllllrrlrrrl part_llllllllllrrlrrrr

theorem part_llllllllllrrlrr : start.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r (by decide +kernel) part_llllllllllrrlrrl part_llllllllllrrlrrr

theorem part_llllllllllrrlr : start.l.l.l.l.l.l.l.l.l.l.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.l.r (by decide +kernel) part_llllllllllrrlrl part_llllllllllrrlrr

theorem part_llllllllllrrl : start.l.l.l.l.l.l.l.l.l.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.l (by decide +kernel) part_llllllllllrrll part_llllllllllrrlr

theorem part_llllllllllrrrllll : start.l.l.l.l.l.l.l.l.l.l.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1acd98d68d9ac6d0d699ad30d69b46b4e1ad0e66c6c6d23666cd1b3586ccd98d6c1b3663a35b186b36635a366cc6b4399d306b4cda6368d690d9ad19b35a30d6c71b58d9ac3666cc1b2d9b1ad06b4cda6b46ad60d6cc1ad5a9b4368d691b36635a35a72d1cce639686d34e5c9a0d699ad3668d6835ac6d1b34d69a359b307335a60e66b358d686b46b66381b8d6a3371ad460
  decide +kernel

theorem part_llllllllllrrrlllr : start.l.l.l.l.l.l.l.l.l.l.r.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x6b4d9ab0b5a6b613a71b4e1cce9c1b34d66c3666cd04d69ad368da708e5d26cd3366c705ad359ad309ad38d9a74369c6b4e0d69b1ad3586b3635a6c09d2d6935a6b46b4d684366d16cd8db1cdc09cce636d91cdb20d9ac6b5a366ad026b9724e72e91b56a11ad35b0b99ce1b8e70e71d3a0639c74e1b70e6c8e738e1ce7106ccd9b0d69ab4733358e59a04e5cce626b4e9748e9ab5820
  decide +kernel

theorem part_llllllllllrrrlll : start.l.l.l.l.l.l.l.l.l.l.r.r.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.r.l.l.l (by decide +kernel) part_llllllllllrrrllll part_llllllllllrrrlllr

theorem part_llllllllllrrrllrl : start.l.l.l.l.l.l.l.l.l.l.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1b8d9b0dc3718dc6ce61b61b30e9ad86b3661ce8e6b074d6c368dd1b41ae39c366cd836c780da6b986d4e66e3606e366d6074d6cc3a6b5839ba06cd399cd0dc6ce60dc6c1b335a36c71b38366c6cd836c6b35a1b3366c0d9b1ad34d61acd986d8d6c35ac0e9ad86b4d9b073a366cd81ba36b0f46d803c717326d333a661b2d93996c86cd8d68b9b1b44d9b1b866b63c30d65b26b4cb5a640dcdb0f60dc70e6d87986e306cb4db168e9d86b3661d68d9a738e6073b0d6c39b581ba366b0eb1ad399c839b46da01ab4d5e389b2e660e71b16dc3706d8f0cd9b5a1b81b2e66e31b3584da65b339c635a300
  decide +kernel

theorem part_llllllllllrrrllrrl : start.l.l.l.l.l.l.l.l.l.l.r.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6e5e387370e39b1c0dc5e2f11ad8d8e6d86b61cdb80ec6d86ce61e39b701cdb0d6c3b1b5a00dc78e3b40
  decide +kernel

theorem part_llllllllllrrrllrrr : start.l.l.l.l.l.l.l.l.l.l.r.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1cdba0ce9b5a6c1b8d9b0783747370786e8e6d8383a674e1b3986cd8d69b1b0d6c36c6cd86d06ccd8d69b1b0e6730ec6d86b98366c6ccd86b61d36c35a035d1acdca1d38d789c35a6d9c41ce6e81ad3359cb1acd60f1c66ec3a31ccce7186d334d6c6723a669b4cd0366c6d360e9b5a6b41b8d9b01ad698da71b358d6c0e66b478da36703761e399ad035ad31ad35a359ac6cd06b363666a6d06ec3b1ad806e4e8d9d89d83a674e0d9b1b346b4d86b358d66b0d9b1b341ccf186ccd8d69ad1b30d9cc0d9b1b347361b639b0ec6c1cce706ccd8d69ad1cd0e67306cd358d6359b1b361ad3583666cd8359b1ad358d86cd98039c5d8f08
  decide +kernel

theorem part_llllllllllrrrllrr : start.l.l.l.l.l.l.l.l.l.l.r.r.r.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.r.l.l.r.r (by decide +kernel) part_llllllllllrrrllrrl part_llllllllllrrrllrrr

theorem part_llllllllllrrrllr : start.l.l.l.l.l.l.l.l.l.l.r.r.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.r.l.l.r (by decide +kernel) part_llllllllllrrrllrl part_llllllllllrrrllrr

theorem part_llllllllllrrrll : start.l.l.l.l.l.l.l.l.l.l.r.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.r.l.l (by decide +kernel) part_llllllllllrrrlll part_llllllllllrrrllr

theorem part_llllllllllrrrlrlll : start.l.l.l.l.l.l.l.l.l.l.r.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1b2e4d9723aa36a6b51b0
  decide +kernel

theorem part_llllllllllrrrlrllrl : start.l.l.l.l.l.l.l.l.l.l.r.r.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1ba9b5873a1d3a361b334365a9b58d6ad0ea6b543a7473a0d99a0eccc6b9d19a0
  decide +kernel

theorem part_llllllllllrrrlrllrr : start.l.l.l.l.l.l.l.l.l.l.r.r.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1e65a3ce32d0e9d0d59b8cd398d61b8f0cd4da6b46c6d31b346cd06b64d56d883a751ba0dc5b4d68c730e666b526ce1b1b358e1b2d539c6c3635b11ab651acd8d8da4d9ac6c72357286ad99a359accd0d6c9ad90d666c9b334d661ab4d5a06ad365c836b1ab561d3686c6ccc6b4d8d3663599a9a9cda368359ad06acd98d99b235a68e6d46e0d69a356a9cd34d5a9a1ce072ccd9b18d9c69a6b63506d968d66e363350da9ab5981cce3566a98e6d1c1ab998e36c4e5c8d966ad4366b1c726d8b1cad50d59acd8d1ab36986b64d5c86b363635a6359ad1b46d30d9726d2e40d9b2d40e5c69a75638b96346b568e5a6b358370d4d5ac9b2d99a1ad4d6ccc1ad6586e370c6b40
  decide +kernel

theorem part_llllllllllrrrlrllr : start.l.l.l.l.l.l.l.l.l.l.r.r.r.l.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.r.l.r.l.l.r (by decide +kernel) part_llllllllllrrrlrllrl part_llllllllllrrrlrllrr

theorem part_llllllllllrrrlrll : start.l.l.l.l.l.l.l.l.l.l.r.r.r.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.r.l.r.l.l (by decide +kernel) part_llllllllllrrrlrlll part_llllllllllrrrlrllr

theorem part_llllllllllrrrlrlr : start.l.l.l.l.l.l.l.l.l.l.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1f1e16a3f1726a3d8f2cc2dc4dc582dd13a75142e9d44
  decide +kernel

theorem part_llllllllllrrrlrl : start.l.l.l.l.l.l.l.l.l.l.r.r.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.r.l.r.l (by decide +kernel) part_llllllllllrrrlrll part_llllllllllrrrlrlr

theorem part_llllllllllrrrlrrlll : start.l.l.l.l.l.l.l.l.l.l.r.r.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x79c6c738d86ccd98359ce36366c3666cc0f3364c6b3666a60e71b873a39c1b8e371b06b4cd8da6d1b361acd635a0d69ad335a60738e6c6d83b1d873a0db8d8738d835a6c731b4d8d9b0e59cb1ad06cd35a66b4c06e3636356cb1c366d1b8c6cd1acd99b0d80
  decide +kernel

theorem part_llllllllllrrrlrrllr : start.l.l.l.l.l.l.l.l.l.l.r.r.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1e3c3a751d3a836364d5a6ac6acd51acd635a8738e70d69ad06b53683a9b474e86b58d66cc35b26ad906e3c1ad361b2cd4d5355a9ad0e6c731acd635a8369b50399ba3469a6ad365a31b335a6a6398d8d9ab51836a6b586cd686acd998d9ac1ce8dc39ac6d06cdc6c35b381ad368e635a6c6c35a6b41ab663666cc3569b336436666ce346b3366983a6d474d686acd998d66cc0d99b358d86ce71b035a6a6b4c6b4d68da61ad39681b8cd68d99b435a356a4d69ab19acd961ce38d6b06b61ab58c0
  decide +kernel

theorem part_llllllllllrrrlrrll : start.l.l.l.l.l.l.l.l.l.l.r.r.r.l.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.r.l.r.r.l.l (by decide +kernel) part_llllllllllrrrlrrlll part_llllllllllrrrlrrllr
