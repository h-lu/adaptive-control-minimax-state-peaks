module

public import PeakReview.Proofs.MixM4.Part0119

/-! Mixed root 4, leaves 2355587 through 2375141 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrlrrrlrlrlrrlrr : start.l.r.r.r.l.r.r.r.l.r.l.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6ccd8d9b1b1b0d9b1b361b366c366c0d9a6cd86cd8d366c6c0d66c6b0b5a69b361b46b36366cd83b06b364d9b360dc1b34d9b0d669b360d9a6b418d9b1b361b366c366c1b36366c366c6cd81b36366c366c6cd86cd8366c6cd86cd8d9b0d9b01acd8d66b05ad366b438d9b3618d69ad35a1c6cd9b0c366c6cd86b4d9b06cd8d9b0d9b3606cd8d98d69b30d9b1b361b366c023669b361b3634d9b1b06cd8d366c6c86b25b36366c366c6c6d8d836c6c6cd86cd8db0d9b1b039726cd8d9b074b09b34d9b0d69b60b669b44d9a6cd14d9b1b361b63b05b36366c36c6d826cd8d9b0d9b1b360b666c6ccd840
  decide +kernel

theorem part_lrrrlrrrlrlrlrrlr : start.l.r.r.r.l.r.r.r.l.r.l.r.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.l.r.l.r.r.l.r (by decide +kernel) part_lrrrlrrrlrlrlrrlrl part_lrrrlrrrlrlrlrrlrr

theorem part_lrrrlrrrlrlrlrrl : start.l.r.r.r.l.r.r.r.l.r.l.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.l.r.l.r.r.l (by decide +kernel) part_lrrrlrrrlrlrlrrll part_lrrrlrrrlrlrlrrlr

theorem part_lrrrlrrrlrlrlrrrll : start.l.r.r.r.l.r.r.r.l.r.l.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6cd9c3671ccd82db44d6c6cd9c1788ec678c5d8cec6273638dc62da6c71b36311b363596b21ccd8b99b13667316d8cdb188d9b1ab50399b361b36366c16d35cc26b98d9c6cd82e6d11b38dc6359cd86e0d9b1b0b59a6ccd1399b1b8cdc61b36366c16b4d66b420
  decide +kernel

theorem part_lrrrlrrrlrlrlrrrlr : start.l.r.r.r.l.r.r.r.l.r.l.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1ccd8e6c71b8e0d9b1b360b66cd86cd8e66c1366c6ccd86cd8d9b05ae6399b3608d9b1cd86cd8e6c1b3636366ce1b360db1b1ad8db01b36366c16e3398e9ad871cda38366c6e1cd8d86cd8d8da6b0db1b1cda026cd8dc3636c6c6d36c1b3639b0366c6cd82d9b1b8cd986e3366369b1b87363604366c6cd86cd8d9b05b38d9b0d9b1b3609b36366c366c6cd82d9b386cd8d9b046cd8d9b0d9b1b0b71c6e31ace6c366c1b36361366c6cd86cd8d9b05ccd8e6c71b8c366c6cd820
  decide +kernel

theorem part_lrrrlrrrlrlrlrrrl : start.l.r.r.r.l.r.r.r.l.r.l.r.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.l.r.l.r.r.r.l (by decide +kernel) part_lrrrlrrrlrlrlrrrll part_lrrrlrrrlrlrlrrrlr

theorem part_lrrrlrrrlrlrlrrrr : start.l.r.r.r.l.r.r.r.l.r.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6b4d8e6c6e0d99b1ac366c2d9b1b31b33584db1c6e31b4d8dc366c6e06cd8d9b05b36399b0e66c6ce371823666c6cd8d86cd8d9b0d6c6cd81b34d9b0d9b1a6cd8d81b363616b3639b46c3669b8e6c1ce0d9a6cd86cdc1b34d608d9b1b361b3616cd8d9b0d9b1b09b2ad9950d67316b326ccb591ab535365a86cd8b719b31366c5b38dc6235a6b46b2d6906ad8cb66b619369b61b13669cd86e16b4c8d69a6cad41b36366c366c6c2d69b384d9956aa0
  decide +kernel

theorem part_lrrrlrrrlrlrlrrr : start.l.r.r.r.l.r.r.r.l.r.l.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.l.r.l.r.r.r (by decide +kernel) part_lrrrlrrrlrlrlrrrl part_lrrrlrrrlrlrlrrrr

theorem part_lrrrlrrrlrlrlrr : start.l.r.r.r.l.r.r.r.l.r.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.l.r.l.r.r (by decide +kernel) part_lrrrlrrrlrlrlrrl part_lrrrlrrrlrlrlrrr

theorem part_lrrrlrrrlrlrlr : start.l.r.r.r.l.r.r.r.l.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.l.r.l.r (by decide +kernel) part_lrrrlrrrlrlrlrl part_lrrrlrrrlrlrlrr

theorem part_lrrrlrrrlrlrl : start.l.r.r.r.l.r.r.r.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.l.r.l (by decide +kernel) part_lrrrlrrrlrlrll part_lrrrlrrrlrlrlr

theorem part_lrrrlrrrlrlrrl : start.l.r.r.r.l.r.r.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlrrrlrlrrrl : start.l.r.r.r.l.r.r.r.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b3636366c366c6cd86cd8366c6cd86cd9b06cd8d9b0d9b1b360366c6c9b358d9ac1b3636364d9b1b361b3603669ce70c6cd8d366c6c1b2d35366c68399b618d9b1b31b36361ace61b36366c366c6cd8369b36701b34d8d93669ce361b36360e6726d8d66c06cd8d9366c6cd83666c6c9acd98d9b0366c6c9b363641b36369ac360d969ad1b29acd636455acd6364b66c6c928
  decide +kernel

theorem part_lrrrlrrrlrlrrrrll : start.l.r.r.r.l.r.r.r.l.r.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6b39639726cd366c0d69ad1b2d0b666c6cd8d8d86cd8d9b0d9b1b361b3606d8d366c366c69b363606b4d9a6cd835868d66b1e2ce5872d35a369726e2d05b36366c366c6cd86cd8366c6cd86cd9b0d9b0366c6cd86cd8d9b0d9b3606cd8d9b0d9b1b361b360359b1cb35830e5d89b34d9b06cd36686cb925d8bc4d9b1b360e97626cd6366b40e6c5cdb09cb711b33670b6909b34d9b0db1a6cd83669b3634365a4b66c6cd86cd8d9b06cd6366d0d9b1b1b636072dc4e5c8d6cc5c8435a6c6b1ac9acd8d69ad0d969b2d05b3669b360d8d9366c6cd9b1b3606cd8d60c6cb4d5a35692d66b1ac90
  decide +kernel

theorem part_lrrrlrrrlrlrrrrlr : start.l.r.r.r.l.r.r.r.l.r.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1ad35a366b4365b26b42d672c6b4d9a6cd81ae4d68d684d69b46d3686b935c8d726b416b358d66b0d969cb46d2e4db17208d9ad1b1ad26cd8d9b0d96c9ad05ad3669b360d9a6cd0d724d69b36366c1b36366c366c6cd81cb939788d97208d96c9ad1ab49b2d9365b2366c5b26d2d905ad36358d64d69b1ad35a1b2d365a09ad35a35a4b65c9ad1ab490
  decide +kernel

theorem part_lrrrlrrrlrlrrrrl : start.l.r.r.r.l.r.r.r.l.r.l.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.l.r.r.r.r.l (by decide +kernel) part_lrrrlrrrlrlrrrrll part_lrrrlrrrlrlrrrrlr

theorem part_lrrrlrrrlrlrrrrrll : start.l.r.r.r.l.r.r.r.l.r.l.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1b36366c366c6cd82d99b1cd8d8db1c1b36366c1366c6cd86cd8d9b05b363719b30d9b1b3608d9b1acd61b36359ac16d8d8d9b60d9b1cd8366c6c6ce70d9b06cd8d8d6c6cd80d9b1b3609b36366c366c6cd82d9b1b86cd8dc1b3636369ad836c6c736c06cd8d9b04366c6cd86cd8d9b05b36366c366c6cd826cd8d9b0d9b1b360b66c6cd86cd8d9b046cd8d9b0d9b1ac2d9b1b366c6cd81b36361366c6cd86cd8d9b05b36366c366c6cd820
  decide +kernel

theorem part_lrrrlrrrlrlrrrrrlr : start.l.r.r.r.l.r.r.r.l.r.l.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1b36366c366c6b360b66c6cd86cd8d9b04d9b1b361b36366c16cd8d9b0d9b1b3608d66b1ad35a1ad35a3969ad05b36359ac366c6b35826b36369b4359ac6b4d682d9b1b361b36359ac10d9b1b361b36366c1b36366c366c6cd816cd8d9b0d69b360d9b1b361b36366c09acd635a6b4365a9ad0b66c6cd86cd8d61359ac6b4d61acd63969cb416cd8d9b0d9b1acd820
  decide +kernel

theorem part_lrrrlrrrlrlrrrrrl : start.l.r.r.r.l.r.r.r.l.r.l.r.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.l.r.r.r.r.r.l (by decide +kernel) part_lrrrlrrrlrlrrrrrll part_lrrrlrrrlrlrrrrrlr

theorem part_lrrrlrrrlrlrrrrrr : start.l.r.r.r.l.r.r.r.l.r.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1b36358d66c2d9b1b1b361366c6b3586cd8d66b05b36366c366c6cd8235a6b46b4d686cb64d685acd635a6cd366c0d9b1ac2366c6b1acd85b36366c366c26b2ad950d9b1b1b3616cd36366c6e0d99b1ad0d9b09b36366c366c6cd82e6c71b6386d8d8db0da6c6e06cd8d9b046b3635a6cd366c0d9b1ac2d99b1b36361b36366c35cc6cd81b34d9b0d9b1a6cd8d81b363611b36366c366c2d9b1b361b3613655b2a0
  decide +kernel

theorem part_lrrrlrrrlrlrrrrr : start.l.r.r.r.l.r.r.r.l.r.l.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.l.r.r.r.r.r (by decide +kernel) part_lrrrlrrrlrlrrrrrl part_lrrrlrrrlrlrrrrrr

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

theorem part_lrrrlrrrlrrlll : start.l.r.r.r.l.r.r.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6cd8db0d95a6c2d9b1b361ad8d84d9b1b361ab356366c16cd8d9b0d9b1b3608d9b1b26cd8d9b05b3638d93669b1b3608dd15b26ac6cb64ba49b2b64d95a3666cd86b66c1758ec26b64ae905ad2d8d8d64d566d8732d35609b36356a4b66c6c90b66c6cd86d8d85ad35366689b36366c366c6cd82d9b1ad35a11b363364b666c6cd84d56c96b366c21ab636364d66d86cd60b6669b26ccd98d9b04d9b1b25b34d921365b25cb64956b64ba4a8
  decide +kernel

theorem part_lrrrlrrrlrrllr : start.l.r.r.r.l.r.r.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x732d9c2d6c9359b3636705b671a23725a366c6c6cd85b3636366c272ad50b5b25d2799a2e91ac6cd8d8d9b0b5a66cd135a135b38d85d62799a2e91d2d3a5a1b36366c366c6cd82d9b1cc6cd8d9b04d9b1b386cd8d9b05ccd366c6cd823671c6cd8d85ab66c709b3366c6cd82d6cd8e6105d62ce96359ac3671b1b36366c16ad69ad09b3366c6cd82dacd846ad9a70baa4d6ce345d48235a6b46c74ec8b744d685acd33745a9a88
  decide +kernel

theorem part_lrrrlrrrlrrll : start.l.r.r.r.l.r.r.r.l.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.l.l (by decide +kernel) part_lrrrlrrrlrrlll part_lrrrlrrrlrrllr

theorem part_lrrrlrrrlrrlrl : start.l.r.r.r.l.r.r.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1b536a35a355b26d42d5a6b1b61b2b64d584da6c6cd86ad35a356a6b505b36366c395a6ad1ab535682366c6c9b36356a6c16d8d8d9366d86b3608d56c9b46b49aad4d5a8d96c9ab416cadc4d5a365b24d95cc9b2b646d3a2dcc6d84d95ad209ab536356a4b56a6c6ad242d66c6d86cad93616cd8d9b0d696c6c26cd8d9b0e569ab46ad3582d9b1b361ab356366c11b636364d9b61b360b66c71b26cd8d636c6c11d3b30add13568d99b25b2d924f31e457326cad91b38d9b0e71b360b666cd873366c1356cc56b6482d5d29ab51ab1cb64ba49ad2d5a8d59b0d6cd86b66c17598ecc26b64ad04d5a9b1ab496cd8d5921366c6c96ccd9255b3364b65b24a8
  decide +kernel

theorem part_lrrrlrrrlrrlrrl : start.l.r.r.r.l.r.r.r.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b4b4ec5d2365a8d96c9b336172d935b3826b42d69cb46cd1ae4db30ba7644d684
  decide +kernel

theorem part_lrrrlrrrlrrlrrr : start.l.r.r.r.l.r.r.r.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6cd8d8d9b0b66c66cd84d9b1ce1b36366c1738d366c6cd82365b316b648d9b1b1ab53616cd8d8d59b09b2ad950b6719b385ab6626ccd9b1b360b5b3639846b64ba46cd8d8d9b0b66c6cd1b3613655aa1366c6c6cd8d9b05b3366c6cd826ce34d9b1b360b59b3639846b366c6c2dccc4d738d176621b36366c366c6cd82d9b1b361b36366c1366c6cd86cd8d9b05b36366c366c6cd82366c6cd86cd85b3636366c6c26cd8d9b0d9b1b360b66c6c6cd8d9b0416b366c7382dccd135b363617588ecc5d2758b4366c6cd86cd8d9b05b363670d9b1b3609b36366c366c6cd82d9b1b1b36366c11b3636366c6c2d99b363613671a6cd8d9b05acd9b1b38208
  decide +kernel

theorem part_lrrrlrrrlrrlrr : start.l.r.r.r.l.r.r.r.l.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.l.r.r (by decide +kernel) part_lrrrlrrrlrrlrrl part_lrrrlrrrlrrlrrr

theorem part_lrrrlrrrlrrlr : start.l.r.r.r.l.r.r.r.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.l.r (by decide +kernel) part_lrrrlrrrlrrlrl part_lrrrlrrrlrrlrr

theorem part_lrrrlrrrlrrl : start.l.r.r.r.l.r.r.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.l (by decide +kernel) part_lrrrlrrrlrrll part_lrrrlrrrlrrlr

theorem part_lrrrlrrrlrrrlllll : start.l.r.r.r.l.r.r.r.l.r.r.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b0b66c6cd86cd8d9b04d99b31b363616ccd98d9a6cd08d66c6c9b36366b05b334d9365b26cd82366c6c9b36359b05b36364d9b1b3609b36364b669b242d9b1b361b36366c16cd8d9b0d9b1b3609ab53666cc2d69b336611b36366c366c6cd82d9b1b361b36366c1365b31b336616ad4d99b3086cd8d9b0d9b1b360b66c6cd86cd8d9b04d99b31b36366c16ccd98d9b1b3608d9b1b361b363616cd8d9b0d9b1b3609b34d9a366c6c2d99b31b36366c104
  decide +kernel

theorem part_lrrrlrrrlrrrllllrll : start.l.r.r.r.l.r.r.r.l.r.r.r.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlrrrlrrrllllrlrl : start.l.r.r.r.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1b366cc2d9b3584e97235a6ccd985b3666cc2762e4366b1acd9a1736366cd09b366b0b673446cd366366c6cd82d99b31b36366c1366b3585b359b082db45b626b46cd9a2dad135a1b8e6c2e6d84db45b88d66b1b34d9a16cd3669b309b5a2db104d69b1ad361d8b9358ec5c9ac16cd8d9b0d69b1ad3608d66ccd985acd99b309b62ec46d92eb361397621b34d8d9b0b669b31b36366c1356b16cd99ac2366c6c6cd85ad216b59ac2d6cd13968ecc5d272d0d99b31b36366c16b358d9b1b3426d9b0b6b11b336366c6cd82d66c6cd8d9b04d6cd85b5a209ad3635a6c365d89ad1cb42d66c6b361cb4d8e5a6c10
  decide +kernel

theorem part_lrrrlrrrlrrrllllrlrr : start.l.r.r.r.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x72d3635a6c366cd16d689ad1ad66c2eb44e5a0b5a6c6cd86d8bb135a3b17626b41366c6cd86cd8d9b05b36366c366c6cd82366c6cd87662e93968d5a9ab505b36366c3a5a6b46ad4d826cd8d9b0d66c6acd82d9b1b361b36366c10
  decide +kernel

theorem part_lrrrlrrrlrrrllllrlr : start.l.r.r.r.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r.l.l.l.l.r.l.r (by decide +kernel) part_lrrrlrrrlrrrllllrlrl part_lrrrlrrrlrrrllllrlrr

theorem part_lrrrlrrrlrrrllllrl : start.l.r.r.r.l.r.r.r.l.r.r.r.l.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r.l.l.l.l.r.l (by decide +kernel) part_lrrrlrrrlrrrllllrll part_lrrrlrrrlrrrllllrlr

theorem part_lrrrlrrrlrrrllllrr : start.l.r.r.r.l.r.r.r.l.r.r.r.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1ad99a2d6b361397235d26b436669b25acd63669b09b4b6c46b2d92e42eb17626b474b4d686b4d99b30b5a6ccd984ec5d88d99b34d985acd99b309b62ec41359b1acd86b4d8d616cd8d9b0d69b1ad3608d95a9b1d2d26cad3563b276617389ab416cd8d8d64d9b61b2cd5823669b26cd8d9b05b36c26ccd92e46cd8d92d6926cd366c35a6cd82ec71366c6cd86b4d9b05d388d9b1b361b36366c16cd9a366cd826cd8d8d9b0b5ac416cb358e593659b2c74e2d4e5a09b33366c2d935a3655a92d66c6b242
  decide +kernel

theorem part_lrrrlrrrlrrrllllr : start.l.r.r.r.l.r.r.r.l.r.r.r.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r.l.l.l.l.r (by decide +kernel) part_lrrrlrrrlrrrllllrl part_lrrrlrrrlrrrllllrr

theorem part_lrrrlrrrlrrrllll : start.l.r.r.r.l.r.r.r.l.r.r.r.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r.l.l.l.l (by decide +kernel) part_lrrrlrrrlrrrlllll part_lrrrlrrrlrrrllllr

theorem part_lrrrlrrrlrrrlllrl : start.l.r.r.r.l.r.r.r.l.r.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1b36366c366c6cd82d9b1b361b36366c13666cc6cd36685ab53666cc2366c6cd86cd8d9b05b36366c366c6cd826ccd98d9a6cd0b65b26ccd984366c6cd86cd8d66c16cd8d9b0d9b1b3609b36366c366c6cd82d9a6cd1b36366c11b36366c3566c2d9b1b361b36366c1366c6cd86cd8d85b34d9a366c6cd820b66c6cd86cd8d9b05b34d9a366c6cd826b4d99b30b66ad446cd8d9b0d9b1b360b669b346cd8d9b04d69b336616cd5a886cd8d9b0d9b1b360b66c6cd86cd8d9b04d99b31b36366c16ccd98d9a6cd08d9b1b361b36366c16cd8d9b0d9b1b3609b3366366c6cd82d99b31b34d9a104
  decide +kernel

theorem part_lrrrlrrrlrrrlllrrl : start.l.r.r.r.l.r.r.r.l.r.r.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b36366c366c6cd82d9b1b361b36366c1366c6cd86cd8d9b05b36366c366c6cd8235a6c6b4d86b4d68dc5b89ad05acd8d69b0d69b1cb93609b36366c366c6cd82d9b1b361b36366c10d9b1b361b36366c16cd8d9b0d9b1b3609b36366c366c6cd82d9b1b361b36366c11ad358d97272d0d69ad1b8b64e5c82d66c6b4d686b4d8e5a6b41366c6b361acd8e5a6c16cd8d9b0d9b1ad36082
  decide +kernel

theorem part_lrrrlrrrlrrrlllrrr : start.l.r.r.r.l.r.r.r.l.r.r.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6b3635a6b435a6c72d35a0b66c6b4d86cd8d69ac1366c6cd86cd8d69b05b36366c366c6b3608db45b89ad1b5a2db135a1e39b0b9b61371788d66b1b34d85ad359b309b58bb105cb9358ec5c9ad0dc5b272e46cd9ac2d9cd61397209b36366c35a6c6b4d82d9b1b361acd8d69b04366c6b4d686b363969ad05b3635a6c366c6b4d609b3635a6c366c6b4d60b66c6cd86cd8d9b046cb71365c8d9a5b8e6c26cb6c4366e16e26cd2d90b65c9ad1e36c2e6e13717886e2d93968dc6cd85ce6c27370b7104e5c9ac6b9361ab935a365a16b4d8d69b0d69ad1b62f135a082
  decide +kernel

theorem part_lrrrlrrrlrrrlllrr : start.l.r.r.r.l.r.r.r.l.r.r.r.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r.l.l.l.r.r (by decide +kernel) part_lrrrlrrrlrrrlllrrl part_lrrrlrrrlrrrlllrrr

theorem part_lrrrlrrrlrrrlllr : start.l.r.r.r.l.r.r.r.l.r.r.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r.l.l.l.r (by decide +kernel) part_lrrrlrrrlrrrlllrl part_lrrrlrrrlrrrlllrr

theorem part_lrrrlrrrlrrrlll : start.l.r.r.r.l.r.r.r.l.r.r.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r.l.l.l (by decide +kernel) part_lrrrlrrrlrrrllll part_lrrrlrrrlrrrlllr

theorem part_lrrrlrrrlrrrllrll : start.l.r.r.r.l.r.r.r.l.r.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6cd358d9b1b360b666c6cd8d9b04d9ab6616cd6a23671b36366c173366c6b426b666b0bab44366c6cd86cd8d9b05b36366c366c6cd826ccd98d9a6cd0b56a6ccd9846cd8d9b0d9b1b0b66c6cd86cd8d9b04d99b31b34d85b33663666cd082d99b34d9a16b666b09b62f11b59b0bb384eb17486cd8d9b0d9b1b360b669b346cd8d9b04d69b336616cd5a88d9b1b346cd8d9b05b34d6366c6cd826b4d99b30b66cb66104
  decide +kernel

theorem part_lrrrlrrrlrrrllrlr : start.l.r.r.r.l.r.r.r.l.r.r.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1b36366c366c6cd82d9b1b346cd8d9b04d9b1b346cd8d9b05b34d6366c6cd823669b1b36366c16b36366c6cd826b38d9b1b360b666cd8d9a10d9b1b361d98bc93968e56a6ad416cd8d9b0e969ad1ab53609b36366c35a6c6acd82d9b1b361b36366c11b36366c3566c6c2d9b1b361b36366c1366c6cd86cd8d85b36366c366c6cd820b669ac6cd8d9b05acd8d9b1b3609ace366c6cd82d99b36366846ccd9b1b342e5b34d6135b34d85d66c21b36366c35a6c6cd82d9b1b361b36366c1366c6cd86cd8d9b05b36366c366c6cd82366c6cd86cd8d9b05b36366c366c6cd826cd8d9b0d9b1b360b66c6cd1b36366c104
  decide +kernel

theorem part_lrrrlrrrlrrrllrl : start.l.r.r.r.l.r.r.r.l.r.r.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r.l.l.r.l (by decide +kernel) part_lrrrlrrrlrrrllrll part_lrrrlrrrlrrrllrlr

theorem part_lrrrlrrrlrrrllrrl : start.l.r.r.r.l.r.r.r.l.r.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b3366366c6cd82d66b1b34d9a136b45d88d99b31b36366c16ccd98d9a6cd09cd68b6c4366c6cd86cd8d9b05b36366c366c6cd826ad4d99b30b5a6ccd9846cd8d9b0d9b1b360b66c6cd86cd8d9b04d5a9b336616b4d99b3082d69b336616cd66b09cb46b4d99b30b66ccd984e5c86ccd98d9b1b360b666cc6cd36684d9ad16d88d9a6cd1b36366c16ccd98d9b1b3609b356a2dad104
  decide +kernel

theorem part_lrrrlrrrlrrrllrrrl : start.l.r.r.r.l.r.r.r.l.r.r.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360b66c6cd86cd8d9b04d9a6cd1b36366c16ccd98d9b1b3608d9b1b361b36366c16cd8d9a366c6cd826cd358d9b1b360b666c6cd8d9b04366c6cd86cd8d69b05b36366c366c6cd826cd8d9b0d9b1b360b66c6cd86cd8d9b046cd8d9b0d69b1ad360b66c6cd86b4d8d69b04d9b1b361b36366c16cd8d9b0d9b1b36082
  decide +kernel

theorem part_lrrrlrrrlrrrllrrrr : start.l.r.r.r.l.r.r.r.l.r.r.r.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b36366c35a6c6b4d82d9b1b361b36366c1366c6cd86cd8d9b05b36366c366c6cd82366c6cd86cd8d9b05b36366c366c6cd826cd8d9b0d9b1b360b66c6cd86cd8d9b0435a6c6b4d86b4d68db16e26b416b3635a6c35a6c72e4d609b36366c366c6cd82d9b1b361b36366c11cb4d8d69b0dad16d626b46d68bac4d682d69b1b361d8b935a3b1749ad04d9b1b361b36366c16cd8d9b0d9b1b36082
  decide +kernel

theorem part_lrrrlrrrlrrrllrrr : start.l.r.r.r.l.r.r.r.l.r.r.r.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r.l.l.r.r.r (by decide +kernel) part_lrrrlrrrlrrrllrrrl part_lrrrlrrrlrrrllrrrr

theorem part_lrrrlrrrlrrrllrr : start.l.r.r.r.l.r.r.r.l.r.r.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r.l.l.r.r (by decide +kernel) part_lrrrlrrrlrrrllrrl part_lrrrlrrrlrrrllrrr

theorem part_lrrrlrrrlrrrllr : start.l.r.r.r.l.r.r.r.l.r.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r.l.l.r (by decide +kernel) part_lrrrlrrrlrrrllrl part_lrrrlrrrlrrrllrr

theorem part_lrrrlrrrlrrrll : start.l.r.r.r.l.r.r.r.l.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.r.r.r.l.r.r.r.l.l (by decide +kernel) part_lrrrlrrrlrrrlll part_lrrrlrrrlrrrllr

theorem part_lrrrlrrrlrrrlrl : start.l.r.r.r.l.r.r.r.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6cb4dc5a359b16c8d969ab42d66b1ac6b4d613969ad1cda2e4dc5c86cb4e5a366c5b27368b6416b358d66b0d66b1cb39608d669acd85b26cd8d9c6cd82ec46ad4b66ccd84d721b38e4e6b1b360b66d84d9a6c96c85acd6359b0dc5a6b08d69ad1ae2d91b2d4d685acd635a6b43569ac26cb52ad6542d9b1b1b3616cd8d8d9b09b36366c366c6cd82d69ad1b36366c11b36366c366c2d9a6cc6cd3611acd8d6359ac2d9b1b346cd84d956ca84d6c96956b2a55b2ad54a8
  decide +kernel
