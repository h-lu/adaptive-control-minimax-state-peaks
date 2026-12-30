module

public import PeakReview.Proofs.MixM4.Part0084

/-! Mixed root 4, leaves 1669710 through 1689506 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrlllllrllllrrrr : start.l.r.r.r.l.l.l.l.l.r.l.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6cd34d9b0d9b1b31b360eb1b666c836c730d9b1a6cd871d630e6c731b334db06ce61b2b54ec0d99b31b361b36366361d96c8db33641d8d86ccd366cd83666cc6cd83b2d1d96a0ec6c1cd8e70d9ce0d96c9b61b3364d8359d8e398366c731b3639c1b2cd9b0d96a6cd81b39c6c03a6758c6d1ccc6b368cd8d6687633b1363a67631b0d9b61b361cc6d86b58d9b360d8db00d5b361ab366d816c753b2d0d86b64ad86cd8e63659b360ec365696c1cae94da35635ac66c6ac0db4d8d8736c6c1b363636366cd1b074d8e70d99a6d81acb39c371d41ad358d68d9b0d9b1b1b3606d636cd98363a98e71ab0d9b1a9b31ad3581b2b52b595aa355aca0e99d386e86e30
  decide +kernel

theorem part_lrrrlllllrllllrrr : start.l.r.r.r.l.l.l.l.l.r.l.l.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.l.l.l.r.r.r (by decide +kernel) part_lrrrlllllrllllrrrl part_lrrrlllllrllllrrrr

theorem part_lrrrlllllrllllrr : start.l.r.r.r.l.l.l.l.l.r.l.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.l.l.l.r.r (by decide +kernel) part_lrrrlllllrllllrrl part_lrrrlllllrllllrrr

theorem part_lrrrlllllrllllr : start.l.r.r.r.l.l.l.l.l.r.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.l.l.l.r (by decide +kernel) part_lrrrlllllrllllrl part_lrrrlllllrllllrr

theorem part_lrrrlllllrllll : start.l.r.r.r.l.l.l.l.l.r.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.l.l.l (by decide +kernel) part_lrrrlllllrlllll part_lrrrlllllrllllr

theorem part_lrrrlllllrlllrl : start.l.r.r.r.l.l.l.l.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlllllrlllrrl : start.l.r.r.r.l.l.l.l.l.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1aaf1535a2ae6c55a6cd8acd4562
  decide +kernel

theorem part_lrrrlllllrlllrrrl : start.l.r.r.r.l.l.l.l.l.r.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6cab359562b36559ab5158
  decide +kernel

theorem part_lrrrlllllrlllrrrrll : start.l.r.r.r.l.l.l.l.l.r.l.l.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1b638e4
  decide +kernel

theorem part_lrrrlllllrlllrrrrlrl : start.l.r.r.r.l.l.l.l.l.r.l.l.l.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd8d8d8bb19b0d9ad86e1738db03666c6c5b4e361b3366c35b30b9b46cd6c0366c6c6c5cce61b3636366c2db1c6ce03569ab46ad355a835366c6d1b360d66b45b1cb4d6cc2db81cec3ad1e06ad9b0dad0e74e3606cad98d99b1b361c3556a6aba06d635a346cd8d8d9b03655a6aad4566d29b8da8ad3650
  decide +kernel

theorem part_lrrrlllllrlllrrrrlrrl : start.l.r.r.r.l.l.l.l.l.r.l.l.l.r.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b36363636c6cd86c356cd872cdb1b360365b87643a9e1b67306b3836666b62d9b03a9d99a1b1a6cd8e636669b360d9586b5366c370dd3a1d80
  decide +kernel

theorem part_lrrrlllllrlllrrrrlrrrl : start.l.r.r.r.l.l.l.l.l.r.l.l.l.r.r.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b3634e71b0d9b1b31d8ec399b036cd1ad9b1b30356cd8750e6cd8d8766c6c6cd81b2b650d569aad46b63b0d96c6b606b4dd06b5368db50366c6cc763b0d9b06cd8d9b0ed87381ab66c6cc359b36366c06cb366c6cd836666cd8d9b03b334766681d39d86ec0eb1b8dc0e9c74c73b6074e639c0e736363c70758f1b61da3ad01ccd8d8ec6c366c6cd8763b401ab58ec746d8ec0d6a74cec740d5ad1b361ad4d66b00
  decide +kernel

theorem part_lrrrlllllrlllrrrrlrrrr : start.l.r.r.r.l.l.l.l.l.r.l.l.l.r.r.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6cd8e639b1ce0d9b1b1b8d86cd8d9b0ed873b00d9b1b1cc6cccd9b035b316b474f1e1b06e3728356ab46b46c6cd69d836369b039ce8d87366c1b36366c3d1db0366cd873d01b366c39c36c730d9b1b31ce366c1b363663c6c06cd9b1b360ee0d99b45b7036ccd1cf43c7681b666cc37873c036cc761ad9b30b7381d3d19e383b31e38f47b001cd8dc1b363c6763a0d9ad1acd680
  decide +kernel

theorem part_lrrrlllllrlllrrrrlrrr : start.l.r.r.r.l.l.l.l.l.r.l.l.l.r.r.r.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.l.l.r.r.r.r.l.r.r.r (by decide +kernel) part_lrrrlllllrlllrrrrlrrrl part_lrrrlllllrlllrrrrlrrrr

theorem part_lrrrlllllrlllrrrrlrr : start.l.r.r.r.l.l.l.l.l.r.l.l.l.r.r.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.l.l.r.r.r.r.l.r.r (by decide +kernel) part_lrrrlllllrlllrrrrlrrl part_lrrrlllllrlllrrrrlrrr

theorem part_lrrrlllllrlllrrrrlr : start.l.r.r.r.l.l.l.l.l.r.l.l.l.r.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.l.l.r.r.r.r.l.r (by decide +kernel) part_lrrrlllllrlllrrrrlrl part_lrrrlllllrlllrrrrlrr

theorem part_lrrrlllllrlllrrrrl : start.l.r.r.r.l.l.l.l.l.r.l.l.l.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.l.l.r.r.r.r.l (by decide +kernel) part_lrrrlllllrlllrrrrll part_lrrrlllllrlllrrrrlr

theorem part_lrrrlllllrlllrrrrr : start.l.r.r.r.l.l.l.l.l.r.l.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6b3566a8d5ac371b0b968d9ab46cd5a86ce70d9ce05b39d039c762c6d98e9b3606e3b341ab36673870d66b81a6b638d9c1e2cd963a71d383a59cb1b66c39c0d66b1b3636c6d83395c1aace5635cc71b38b6034ec6d86b635b00d5a9acd46ad46e3619ccd1b8e58dac6c359c3559ae6386b3703535b1c6ce03a7387387316b1d38d5ad1ab66c0da6cad60e9d1ce82ec71b81b2ace6ac55ca0d4
  decide +kernel

theorem part_lrrrlllllrlllrrrr : start.l.r.r.r.l.l.l.l.l.r.l.l.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.l.l.r.r.r.r (by decide +kernel) part_lrrrlllllrlllrrrrl part_lrrrlllllrlllrrrrr

theorem part_lrrrlllllrlllrrr : start.l.r.r.r.l.l.l.l.l.r.l.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.l.l.r.r.r (by decide +kernel) part_lrrrlllllrlllrrrl part_lrrrlllllrlllrrrr

theorem part_lrrrlllllrlllrr : start.l.r.r.r.l.l.l.l.l.r.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.l.l.r.r (by decide +kernel) part_lrrrlllllrlllrrl part_lrrrlllllrlllrrr

theorem part_lrrrlllllrlllr : start.l.r.r.r.l.l.l.l.l.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.l.l.r (by decide +kernel) part_lrrrlllllrlllrl part_lrrrlllllrlllrr

theorem part_lrrrlllllrlll : start.l.r.r.r.l.l.l.l.l.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.l.l (by decide +kernel) part_lrrrlllllrllll part_lrrrlllllrlllr

theorem part_lrrrlllllrllrll : start.l.r.r.r.l.l.l.l.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlllllrllrlrll : start.l.r.r.r.l.l.l.l.l.r.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x72d2b6c71ce1366c66d8e16c6cd8d366c6cd8360d6a6b54356a9b63392cdb1c6d8c586b4d5aa0cdb1c73866ce39c346cd8d366c6cd8396359a6c9b364d9b06cb981ab59355b287334b969366c6d86d8db069b536c369b60e5835a9cb2bb19cc41a8d9b1ac6d85a6cd8d9b0d9b360b1b36358d9b0cd9b1b361b4d9b0586cd35a359b0d9cc34d8d69b1ab61b361a7306cacd958d566cab06e26cd8d8d9b0d6366c6cd86cd8d9b06365a6cd1b361b2d93669b30d9b0366c6c6b361ab46acd9a3668366c659b36363631b2acd560d9a60
  decide +kernel

theorem part_lrrrlllllrllrlrlrll : start.l.r.r.r.l.l.l.l.l.r.l.l.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1b363659b2c366c6cb3658365a9b361ad366c0d9b1ac9b363659ac1aad4d69b340dc5a6c9b3634732d9367386c366c6c1b36354d9b1b2b506b364d9a68da8366c6cad586cd8d5a86b4d9b0d9b3606cd8d59ab0d9b1acd60d9b346cd681b2d366c6d8db0d8366c6c365a9b36366c1ad8d836c6ad46cd68365a6b4db0d8e986cd8d86cb4d9b1b63b0d0d6c6c1b36356366c6b403659b2d1acd86b358d9ac0
  decide +kernel

theorem part_lrrrlllllrllrlrlrlrl : start.l.r.r.r.l.l.l.l.l.r.l.l.r.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd635a9ab4369b836c7386cdc0
  decide +kernel

theorem part_lrrrlllllrllrlrlrlrrll : start.l.r.r.r.l.l.l.l.l.r.l.l.r.l.r.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1b3670d69ad4366b1acd683966a367386d3636c6c3b1e06cd86ce70d9e3c0d9b06d36369b037334799c86e6c636d8e0d9b1a6cd8d81b2cd9b0d59b06d63ac366ce39c1d9c7380d5b31ad2d8d9b01b35a3636b61ce0d9b1d87a3b01acd8d69b0e9d0db26b66c1b0ec761cc35a6c6b4d87386b6c366c361ce3731d03669b351cda35a1acd98d9ad600
  decide +kernel

theorem part_lrrrlllllrllrlrlrlrrlr : start.l.r.r.r.l.l.l.l.l.r.l.l.r.l.r.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1d8db0d8eb1d686c366d8db06cd6d86cd80db1b61b1b5a36cd8361b366cd8d9b00d96cc6d986b64da0dce339c46e66738c1ad35a366b4359ac6d40db361ad9b06c75a3ad0c793a35a6d86cd360d9b1b86cd8dc1ad9b0d66cd806cd364d69b1b235b1ad86cd8f1c7301b366c359b360dc3b346d9a1b0e9c6cd363669b06d8d8db1b0d66d86b4db00d9a69b34d91b3a366c6cd80763b0cd3b1d866359b1acd87386c6cdb0d9b0e6360e9c66738cc6cd8d9b0d8d8d9b1b361b1b00
  decide +kernel

theorem part_lrrrlllllrllrlrlrlrrl : start.l.r.r.r.l.l.l.l.l.r.l.l.r.l.r.l.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.l.r.l.r.l.r.l.r.r.l (by decide +kernel) part_lrrrlllllrllrlrlrlrrll part_lrrrlllllrllrlrlrlrrlr

theorem part_lrrrlllllrllrlrlrlrrrl : start.l.r.r.r.l.l.l.l.l.r.l.l.r.l.r.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x738e70d64d9b63b06b4d68365a762d0d69cd87386b4e1b273639b0e70da6c6d361d3b0366c1ad98d35b31b80da791d3a1ac9b36337186cb36c38d8d93669ac720
  decide +kernel

theorem part_lrrrlllllrllrlrlrlrrrr : start.l.r.r.r.l.l.l.l.l.r.l.l.r.l.r.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x75a36cd8363ad1d686c366d36369b06cd8d36c6c35b26b4d9b00d96c9b34d661b366c6b6036cd86db06e1b66c36cd8361b366c6cd839c6b4db0d69b01ad3666c8db3a036cd1b66866cc7668ecd0cd8734d8db1b0ec760d8d9a69b34d873a1b0768db434d8eb475866c366c6cd878e1b1ad3635a6c3a7436035b26b66c1b1d4c6d8d3669a26ad36359a3566a366c46b366c359b360e70db346d9b06c3d8c7986cd8db0d9b1b06cd8d8d99a6cd80d9b1b31ad398d9a1b3636730d67301d3ac3363a66359a71b13ad1d619b1d4eb0ce1ad3635a6c3a70d8d59b471b00
  decide +kernel

theorem part_lrrrlllllrllrlrlrlrrr : start.l.r.r.r.l.l.l.l.l.r.l.l.r.l.r.l.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.l.r.l.r.l.r.l.r.r.r (by decide +kernel) part_lrrrlllllrllrlrlrlrrrl part_lrrrlllllrllrlrlrlrrrr

theorem part_lrrrlllllrllrlrlrlrr : start.l.r.r.r.l.l.l.l.l.r.l.l.r.l.r.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.l.r.l.r.l.r.l.r.r (by decide +kernel) part_lrrrlllllrllrlrlrlrrl part_lrrrlllllrllrlrlrlrrr

theorem part_lrrrlllllrllrlrlrlr : start.l.r.r.r.l.l.l.l.l.r.l.l.r.l.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.l.r.l.r.l.r.l.r (by decide +kernel) part_lrrrlllllrllrlrlrlrl part_lrrrlllllrllrlrlrlrr

theorem part_lrrrlllllrllrlrlrl : start.l.r.r.r.l.l.l.l.l.r.l.l.r.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.l.r.l.r.l.r.l (by decide +kernel) part_lrrrlllllrllrlrlrll part_lrrrlllllrllrlrlrlr

theorem part_lrrrlllllrllrlrlrrl : start.l.r.r.r.l.l.l.l.l.r.l.l.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6cd8d68db1b43669b361ad366c0d66c6b2d9986cd8d96cb06b4d9b0d69b36039b3661cdb07334738e6721ad4d9a6cd836a6cd9b0366c6c6d8e0ec761ad368da6d00d9b46cd86b4db0d69b06cd8d5b28d9b1ad50d69b361ad366c073a370d3668da6cd9a1b366c1b638e70738d9c6c0366b1b61ad8e0
  decide +kernel

theorem part_lrrrlllllrllrlrlrrr : start.l.r.r.r.l.l.l.l.l.r.l.l.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1b3366366c3666cc6cd83671b3836d86db06cd8db0db1c0e66738c6ce70d9b8dc06cce718d9b371b806cd68da369b06d99b236b3660d9ad1b361b35a366c0366c6cd86cd8db069b36366c366c6d839686cd8d9ac366c6cd60d8d9b1b3986cd86cd9b0d9b06cd8d9c03666cc6cd86cd98d6c1cce46db0db43c71c86cd39c6c366c366738d86cd8369b1b360dacd986d9b306cd8d8d9b1b01b638e4adb1b61b63868d9b1b361b36366c1b1b366c366c366c6cd8367180e6d1e1b630
  decide +kernel

theorem part_lrrrlllllrllrlrlrr : start.l.r.r.r.l.l.l.l.l.r.l.l.r.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.l.r.l.r.l.r.r (by decide +kernel) part_lrrrlllllrllrlrlrrl part_lrrrlllllrllrlrlrrr

theorem part_lrrrlllllrllrlrlr : start.l.r.r.r.l.l.l.l.l.r.l.l.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.l.r.l.r.l.r (by decide +kernel) part_lrrrlllllrllrlrlrl part_lrrrlllllrllrlrlrr

theorem part_lrrrlllllrllrlrl : start.l.r.r.r.l.l.l.l.l.r.l.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.l.r.l.r.l (by decide +kernel) part_lrrrlllllrllrlrll part_lrrrlllllrllrlrlr

theorem part_lrrrlllllrllrlrrl : start.l.r.r.r.l.l.l.l.l.r.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6cab66c64d55b2b0d692d9b19a6ce346cad35686b49a2
  decide +kernel

theorem part_lrrrlllllrllrlrrrl : start.l.r.r.r.l.l.l.l.l.r.l.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b668d9b3660dc36cd18e71ab543666b46b3586cd835b4cd1ad35a35a369ac0d95a6cc56cca3656b46b2b51366a7346c8d9b1b1acd61b2d36686cad1aad94da26b358d90
  decide +kernel

theorem part_lrrrlllllrllrlrrrrl : start.l.r.r.r.l.l.l.l.l.r.l.l.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b3635366b1ab64366c6c9b36366c0d66c6b26b4d90d69b273661366b1ad646cd8d6c86cd8d9b0d9b1b3606acd63659ac359ac6ccce7198366c9b361ad366c06cd66c366cd9836c6763839c6d8e369c0d99a6cd86cd8d8d874d969b00d5a6b1c9b3658e6c0
  decide +kernel

theorem part_lrrrlllllrllrlrrrrr : start.l.r.r.r.l.l.l.l.l.r.l.l.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6ccd364d99b31b360d9b1a6cd8d83a75a1b36364d9b46cd80d99b1b26cd8d1b5369ad1b20d9b1b2726cd8d936613666cc6cd9b06ccd98d9b3606cd8d8d9b1b0768ed0d9b46cd86cd8db01ce339d18d9b361b34d8369b2d91b0e71b1d8ec31b371b8366d8db01b35a8da0e71b1b1b36e0cd986cdb0d8d8da71b0738d336c6d866cc371b86c6c73639b0e70d806cd8d9b0d9b1b360d8d99b361b361b3668d9b06cce60d9b1b1b361ac6cd8da6366c366c0359ad19b35a3c0
  decide +kernel

theorem part_lrrrlllllrllrlrrrr : start.l.r.r.r.l.l.l.l.l.r.l.l.r.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.l.r.l.r.r.r.r (by decide +kernel) part_lrrrlllllrllrlrrrrl part_lrrrlllllrllrlrrrrr

theorem part_lrrrlllllrllrlrrr : start.l.r.r.r.l.l.l.l.l.r.l.l.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.l.r.l.r.r.r (by decide +kernel) part_lrrrlllllrllrlrrrl part_lrrrlllllrllrlrrrr

theorem part_lrrrlllllrllrlrr : start.l.r.r.r.l.l.l.l.l.r.l.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.l.r.l.r.r (by decide +kernel) part_lrrrlllllrllrlrrl part_lrrrlllllrllrlrrr

theorem part_lrrrlllllrllrlr : start.l.r.r.r.l.l.l.l.l.r.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.l.r.l.r (by decide +kernel) part_lrrrlllllrllrlrl part_lrrrlllllrllrlrr

theorem part_lrrrlllllrllrl : start.l.r.r.r.l.l.l.l.l.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.l.r.l (by decide +kernel) part_lrrrlllllrllrll part_lrrrlllllrllrlr

theorem part_lrrrlllllrllrrl : start.l.r.r.r.l.l.l.l.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlllllrllrrrll : start.l.r.r.r.l.l.l.l.l.r.l.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6b4e35c96b926c365b2365acb59386cb642d56b29b2ec62d36c5b6316c1b2d9c1ab5397259cb92c365ace04d95b29b38cb6d1c46cd61ccadb1b86c4da1ad4ba9c16cd8d8cb66d86d84d8d9b1cc6c59b36366c36b42c369ce1cd86cd85b1b38d9b0d9b0d9b0d360d5a9b1ab5360d0
  decide +kernel

theorem part_lrrrlllllrllrrrlrlll : start.l.r.r.r.l.l.l.l.l.r.l.l.r.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x7370d8e71b0
  decide +kernel

theorem part_lrrrlllllrllrrrlrllrll : start.l.r.r.r.l.l.l.l.l.r.l.l.r.r.r.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1b34db1b4366cd8366d361b39c0ce71c35a6b3661b369a86b35a8d9b341a78f0e0d696ce1cb986b336c70b6678d8365b4c5b3606cd8d9b06ae635b0d9c73173637074ba62dc6c0d9b1ad35b01b1b36366c39b1cd81ae4b639c6c359b4e16e1ce39c0db1ad26b4d998365a738d86d38da70b98f1e1cc1b635935b386d3369c340e6c66e38366c6cd873639b00
  decide +kernel

theorem part_lrrrlllllrllrrrlrllrlrl : start.l.r.r.r.l.l.l.l.l.r.l.l.r.r.r.l.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1ce366c70ecd8d8d9b1b039b8d874d9b06e363c7839b1cf00d69b361ad36c1b1b68db4366721acd9b0d9a6cd83b1d0eb46d686cd8d9b00ec761cc6db1b1b381ce8d9b1c36cd8d8d9b1b01ad2e636d1ba1cb0d9c6ce16e3706d68dad0d9b1c03719c8d9b1b361b3686b635b0d9b0366c6c6cd8d86cd9b0d66cd81b3636730d9b1b360db361ad9b01b3671b383b638db1c0db6361cdb1b06cd8e78366c6e01b363636c6c35a6cd86cd36c0d9b1b61b363706b366c359b360371b1e71cc1ce366c6cd83b3636366c6c01ad4d9cc36596ce3526d8f0e6c6d80d9b361ab54d9b035a6cb6664735a1b5b0d9b3600
  decide +kernel

theorem part_lrrrlllllrllrrrlrllrlrr : start.l.r.r.r.l.l.l.l.l.r.l.l.r.r.r.l.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1ccd368e71b1b9c730365b2738e63371b18356c6cb366b06b4d69ad30358e6c7361e3c0d9b4d8da6c1b636366c35a6d86b4db01b338d9b1d60738e71b34d8d9b1b0359b34e81b363c37836c71c0
  decide +kernel

theorem part_lrrrlllllrllrrrlrllrlr : start.l.r.r.r.l.l.l.l.l.r.l.l.r.r.r.l.r.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.l.r.r.r.l.r.l.l.r.l.r (by decide +kernel) part_lrrrlllllrllrrrlrllrlrl part_lrrrlllllrllrrrlrllrlrr

theorem part_lrrrlllllrllrrrlrllrl : start.l.r.r.r.l.l.l.l.l.r.l.l.r.r.r.l.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.l.r.r.r.l.r.l.l.r.l (by decide +kernel) part_lrrrlllllrllrrrlrllrll part_lrrrlllllrllrrrlrllrlr

theorem part_lrrrlllllrllrrrlrllrrl : start.l.r.r.r.l.l.l.l.l.r.l.l.r.r.r.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6d8d9366a364da6c6b635b0738d9b0363719e3c0d96c9acd86c9ad4d966cd0e66cd06b91ce33c780d95b1cad1aad35586cd899b36391acb39c35c6d4366939c6366c720
  decide +kernel

theorem part_lrrrlllllrllrrrlrllrrrl : start.l.r.r.r.l.l.l.l.l.r.l.l.r.r.r.l.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6d9c68e738d8366c69b3639c0db1a6cd8e435967366139b6361cd9b06cd8e7836c6e0739c6c39ce360d9b1d8dc1b363c7601ad3635a6d0b9c3a761ce0d99ad16c74ec035ac9d466cd9c370d91d35ac8d8d731b369e06cd80d9a6c9b36366c1b536cd81b34d93a1b663b309b36366c366c6d836cd86b66c0d9b31b361b36367306d9a36cd80db6361b6706cd8d8db1b06db1b1b0ecd8d8e6c01b2e4b65d8c4d9c6cdc0d996cd8c9b3668366c4e5a5cb9273371c1b8d3670b66c6c6b6384dc6c7361b4d8d9b01b4d9b0d5a9b00
  decide +kernel

theorem part_lrrrlllllrllrrrlrllrrrr : start.l.r.r.r.l.l.l.l.l.r.l.l.r.r.r.l.r.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b8e663ccd0dc6d8d8d9c1d9b1b61b63603969673361ab662d8e71b039c6c6d61ce36718ed8e36c701ab353699d316c78f0d80e7471b68ec1b8cf1e0366c6c6d8d86d9b0d9b3606cd8db0d9b1b0db361b66c07363b0d9ae61d97301ccd9b61b4d8366c6c6cd8d86b66c366cd80d99c6ce668f33406ce8d69b3983746cd9b03666cd6c1b366b600
  decide +kernel

theorem part_lrrrlllllrllrrrlrllrrr : start.l.r.r.r.l.l.l.l.l.r.l.l.r.r.r.l.r.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.l.r.r.r.l.r.l.l.r.r.r (by decide +kernel) part_lrrrlllllrllrrrlrllrrrl part_lrrrlllllrllrrrlrllrrrr

theorem part_lrrrlllllrllrrrlrllrr : start.l.r.r.r.l.l.l.l.l.r.l.l.r.r.r.l.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.l.r.r.r.l.r.l.l.r.r (by decide +kernel) part_lrrrlllllrllrrrlrllrrl part_lrrrlllllrllrrrlrllrrr

theorem part_lrrrlllllrllrrrlrllr : start.l.r.r.r.l.l.l.l.l.r.l.l.r.r.r.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.l.r.r.r.l.r.l.l.r (by decide +kernel) part_lrrrlllllrllrrrlrllrl part_lrrrlllllrllrrrlrllrr

theorem part_lrrrlllllrllrrrlrll : start.l.r.r.r.l.l.l.l.l.r.l.l.r.r.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.l.r.r.r.l.r.l.l (by decide +kernel) part_lrrrlllllrllrrrlrlll part_lrrrlllllrllrrrlrllr

theorem part_lrrrlllllrllrrrlrlrl : start.l.r.r.r.l.l.l.l.l.r.l.l.r.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x72c
  decide +kernel

theorem part_lrrrlllllrllrrrlrlrrl : start.l.r.r.r.l.l.l.l.l.r.l.l.r.r.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6cdc366e0d9b1cd82dc70d69ccd31ad366c6cd8687364ec738e621cd8d66cb60e71d8ec05ce39c39e0371b5873a39d06cdb0dc6e05b70e1b2d36c6d86c35a5b1d3b0e7036c738d8e71b0c6b6366c7361ce37068359ad2d86b4b4e716c1d8d730d6c6b980ce71b361ce39c039b86c738d85ce39c366e0d9ce1cd826e3366c7381b8e74398dc6e1b82da70e9ad86d6365ad0738e70736c3b1ad839c74e81738d8e71b00
  decide +kernel

theorem part_lrrrlllllrllrrrlrlrrr : start.l.r.r.r.l.l.l.l.l.r.l.l.r.r.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1ce8e6b439c73b0371b61b8e7602d9ce1b60da5b1b8dc361b2d92d8dac6d61ce06b6399a4d6b1b38cdb1b0d06cb6371b1a39696c6d8d6c360ec6b26b636c71b8e1819cd8d9b0e71cd80e6b46d46e26d635b2d0e761b8172d39cc1ad8b639d1b33839c6d60d9b334c4d9ac5b1d8ec39c1cf0b639d1b34e06b98d9b1b3873636c1a3566b6339c380d63671b2738d9b00dc6e1a6e370d85b361cdb0e6c364e6c735b06ce702d9cc1b8dc34b639ab1cd68738973340
  decide +kernel

theorem part_lrrrlllllrllrrrlrlrr : start.l.r.r.r.l.l.l.l.l.r.l.l.r.r.r.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.l.r.r.r.l.r.l.r.r (by decide +kernel) part_lrrrlllllrllrrrlrlrrl part_lrrrlllllrllrrrlrlrrr

theorem part_lrrrlllllrllrrrlrlr : start.l.r.r.r.l.l.l.l.l.r.l.l.r.r.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.l.r.r.r.l.r.l.r (by decide +kernel) part_lrrrlllllrllrrrlrlrl part_lrrrlllllrllrrrlrlrr

theorem part_lrrrlllllrllrrrlrl : start.l.r.r.r.l.l.l.l.l.r.l.l.r.r.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.l.r.r.r.l.r.l (by decide +kernel) part_lrrrlllllrllrrrlrll part_lrrrlllllrllrrrlrlr

theorem part_lrrrlllllrllrrrlrr : start.l.r.r.r.l.l.l.l.l.r.l.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1b36370d9b1b82d366c6b61b3636c16c371ba1b3706e370e6e05b8e1ad359ad30e676350da6b346ce9b02e786c0e5c966d8ce4b1cd8d8e71c2d8d9ce1b61b3636c16c0e71c6e3859b3636c366c70b1b36370e6c6e0b98d9b46ce706cd8d9b05cc1ad2d64e8dc71b316d8e36c709ad80d366c6cd86cd8d6c16c6cd8d9b0d9b1b360d86b3666d0d9ab50d66ad86cd68358f1e1b0d9b39b1cd81b3586cd9cd8e6c0d66b06d3639606d8e36c62cd9b1c6d8e16366cd1b361b3636c1731b35a366c366b1b360ce606cd8db0d9b1d82cd9b1b361b36366c1b0d66b46cd86cd68d9b06731b36366b0d9b1b358359839725762e4a6cd8db0d9b1c2d366c6d86cd8db05a06e3390
  decide +kernel

theorem part_lrrrlllllrllrrrlr : start.l.r.r.r.l.l.l.l.l.r.l.l.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.l.r.r.r.l.r (by decide +kernel) part_lrrrlllllrllrrrlrl part_lrrrlllllrllrrrlrr

theorem part_lrrrlllllrllrrrl : start.l.r.r.r.l.l.l.l.l.r.l.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.l.r.r.r.l (by decide +kernel) part_lrrrlllllrllrrrll part_lrrrlllllrllrrrlr

theorem part_lrrrlllllrllrrrrl : start.l.r.r.r.l.l.l.l.l.r.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1ad38d6a70d4b55aa6ab551b492
  decide +kernel

theorem part_lrrrlllllrllrrrrrl : start.l.r.r.r.l.l.l.l.l.r.l.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6cd66c36ac39c6c2e5c8d9966ce2c6cd98db461acb369c1ad3664e6a1a6b638d9c0da55a6cda2b3943c559ce2ad134db31cd9c1d3cc1b6718ed36306ab398d59b41b63a8cda6c7381b33636c366cd86c36cc6d9b303666c6cd86d98369d1ce8366c6b61ab536c1b8d9b01ab652ba56ca35595ab5368a1acab4d656b09e3c30
  decide +kernel

theorem part_lrrrlllllrllrrrrrrl : start.l.r.r.r.l.l.l.l.l.r.l.l.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1acd8d9366b1ad358359ac366e1b4e1b26ce70d9b370366c1b34d9b03671ce1ac9b2d1b3636368d58d935c9a0d9b1966cd8e4c4d9ac6cd686b358d9ad06c6cd9b8dc0d9b0d9b1b360d9b1b381b338d9ad1d6835a6b43659b363b06b4d5b303719b1e2d0db1b1b361b70db06cd34d9b1b0da6d9b01b361b36c6d8366c6c6d8d86d9b0db60359b381ad9d0d8d6cc6d806cd8d8d9b1c2d8d9b1b1b3636c16c366c6b46cd85a6cd8d6366c3340e719ce30
  decide +kernel

theorem part_lrrrlllllrllrrrrrrr : start.l.r.r.r.l.l.l.l.l.r.l.l.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1ccd8d9367361b360b5c369b1b26b35a366c19b3839b1b1b25b1aad355b0d93360d959b3632c4d9cc6cd86ce6366c16c6cd68d9b0d9ac6cd8339874da3a6b60e71b839c735b06e39c0b71b1bc0d66c9ae4b639c6b06d34e686b64d6969cd8d0e69b636419cd8e70f1e01b6336c62d366c66d8e168db1b86c59b3639c362d0358
  decide +kernel

theorem part_lrrrlllllrllrrrrrr : start.l.r.r.r.l.l.l.l.l.r.l.l.r.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.l.r.r.r.r.r.r (by decide +kernel) part_lrrrlllllrllrrrrrrl part_lrrrlllllrllrrrrrrr

theorem part_lrrrlllllrllrrrrr : start.l.r.r.r.l.l.l.l.l.r.l.l.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.l.r.r.r.r.r (by decide +kernel) part_lrrrlllllrllrrrrrl part_lrrrlllllrllrrrrrr

theorem part_lrrrlllllrllrrrr : start.l.r.r.r.l.l.l.l.l.r.l.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.l.r.r.r.r (by decide +kernel) part_lrrrlllllrllrrrrl part_lrrrlllllrllrrrrr

theorem part_lrrrlllllrllrrr : start.l.r.r.r.l.l.l.l.l.r.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.l.r.r.r (by decide +kernel) part_lrrrlllllrllrrrl part_lrrrlllllrllrrrr

theorem part_lrrrlllllrllrr : start.l.r.r.r.l.l.l.l.l.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.l.r.r (by decide +kernel) part_lrrrlllllrllrrl part_lrrrlllllrllrrr

theorem part_lrrrlllllrllr : start.l.r.r.r.l.l.l.l.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.l.r (by decide +kernel) part_lrrrlllllrllrl part_lrrrlllllrllrr

theorem part_lrrrlllllrll : start.l.r.r.r.l.l.l.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.l (by decide +kernel) part_lrrrlllllrlll part_lrrrlllllrllr

theorem part_lrrrlllllrlrlll : start.l.r.r.r.l.l.l.l.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlllllrlrllrlll : start.l.r.r.r.l.l.l.l.l.r.l.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1b6336366c6b0b65b31b336c6d04d96979235966cad46d8d8d6585ab948d96cc5adb1b09d4bab4474b1b636358b6666cd1355a0
  decide +kernel

theorem part_lrrrlllllrlrllrllrl : start.l.r.r.r.l.l.l.l.l.r.l.r.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6cd8d66b0d9b1acd82d9ad1b35a13666c9b36366c16ad4d6b423566b1ac9acd63656ac1b34d935a6cd605b363652d69b24366c6cd86cd8d9b05b5a36b426cd366c3666cd82eb475a11acd6356ab0d66b1ab590d69b361ad366c0b66c6cb2d46cd8d65ab216b4d66c35a6cd820
  decide +kernel

theorem part_lrrrlllllrlrllrllrrl : start.l.r.r.r.l.l.l.l.l.r.l.r.l.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1ab363a746c56cb48d59b1d38d8ad9690d9b1aacd86cd8d59b02d9b1ab2d1b36359685b36366c366c6cd8235b361adb05d3a25d98ec2d926cd8d8db1b0d69b361acd9b03a366c6c6cd8d86b66c35b3605b41b6c36c3a742ba745b24db1b1b361b366c366d81c6cd36366c36cd86db02c1b2b365636b1b61b1a6d68dac2b6436566cac763b0d34ec761690674e8b64b65a4d969b361d93b059d328d96a5ab26b635b0ec760ae9d873850d566c74e8b64b56a1ab363a745b25b2d208
  decide +kernel
