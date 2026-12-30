module

public import PeakReview.Proofs.MixM5.Part0005

/-! Mixed root 5, leaves 130546 through 152043 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M5

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrlllllrlrlrllr : start.l.r.r.r.l.l.l.l.l.r.l.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x738e6d86db039d86cd8d936d1b360366c9b4d9b06cd8d366c6c1b36364d9b1a0d9b63c1e3c36c6cd87366c0736c39b60d9b1b1b6360d9b1b361b6366c1b3636366c6c03569b4ba4b97246cd86ce596a35b0366c6cd86d8d9b06cd8d8d9b1b06cd8d9366c6cd8366c69b363606b58dc6c3727341b6366c366d8366c6c6d8d8366c6cd86cd8d9b06cd8d8d9b1b0369b31b3b19cc3a7872d01b35a5a35a366b1d80
  decide +kernel

theorem part_lrrrlllllrlrlrll : start.l.r.r.r.l.l.l.l.l.r.l.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.l.r.l.l (by decide +kernel) part_lrrrlllllrlrlrlll part_lrrrlllllrlrlrllr

theorem part_lrrrlllllrlrlrlrll : start.l.r.r.r.l.l.l.l.l.r.l.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1b366c366c366c6cd834d69b361ad366c1366c6c6c9b366c366c1a9b34d935a6cd82366c6c9b36366c1b3634d9b1ac1ab49b36364d9b1a350d9b1b361ad366c16b4d9b0d69b3609b3668d9b0d69b360cd69b361ad366c11b36366c366c6b60d9b1b1b36360d4d9b1b361b36366c1b3636366c6c1cb20
  decide +kernel

theorem part_lrrrlllllrlrlrlrlrl : start.l.r.r.r.l.l.l.l.l.r.l.r.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1e38e6c6d8369b1cd86cd8db0366c366c6d8dc36c7606cd834d9b361b361b36366c18d9b1b1ad361b36366c1acdb0d6d835a6c6cd81ccd9b06b3635b0d9b1b60ec761b3635b0366c16cd8d9b1b361b0d9b0d9b361b3608d9b361b361b36366c1b36366d0d9b1b3606cce4e5a1b363669b361b0e9b1cd8366cd86cec6c0d9b1cd4da1b36369cd0369a6cd1b320
  decide +kernel

theorem part_lrrrlllllrlrlrlrlrr : start.l.r.r.r.l.l.l.l.l.r.l.r.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1ad8d8db1b0d9b1b360d9b1b61b36361b363636c6c0d9b360e9b1cd86cd8d9b06cd8d8d9b1b0d9b1b3606cd83669b46cc366cd86cd86cd9b0d9b0728d9b1a6cd8d86d8d366c1b34d366c6874c9b3636366c6c366c6cd8366c6d86cd8d86d8d8db1b03ac674c1aa6cd8d8d9366c6cd8d9b0d86cd830d9b1b1b26cd9b0d9b06cd8da4d9b1b4da06ccd98d9721cce98d9365366c6d26a0
  decide +kernel

theorem part_lrrrlllllrlrlrlrlr : start.l.r.r.r.l.l.l.l.l.r.l.r.l.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.l.r.l.r.l.r (by decide +kernel) part_lrrrlllllrlrlrlrlrl part_lrrrlllllrlrlrlrlrr

theorem part_lrrrlllllrlrlrlrl : start.l.r.r.r.l.l.l.l.l.r.l.r.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.l.r.l.r.l (by decide +kernel) part_lrrrlllllrlrlrlrll part_lrrrlllllrlrlrlrlr

theorem part_lrrrlllllrlrlrlrr : start.l.r.r.r.l.l.l.l.l.r.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6d8d9b0e9b360b66c6cd86cd8d9b04d9cc78e39b1b606cd86b6366e38366c1d2d1b366c366c366c6cd83435b1b361b6366c1b36366c366c6d819b366c366c366c6cd8366c6cd86cd8d9b03966839b61b85b6366c36c6cd826cd6c366c36d1b360d366c6cd86cd8d9b061cd6c39b60d9b1b61ad8db03366cd86cd86cd8d9b06cd8d9b0d9b1b606a0d9b1b361b36366c1ad36c35a6c19b36366c366c6cd835a6cd86b4db0346cd8db0d9b1b0db1b1b6360cd9b1b361b3636c1b3635a366c6b41cb21ad366c369b360d69b1b360b5a6cd86b4d9b06b4db0d9b606366c6c6cd8d86d8d8d9b05b3636c366c6c366c6c6d8d8340
  decide +kernel

theorem part_lrrrlllllrlrlrlr : start.l.r.r.r.l.l.l.l.l.r.l.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.l.r.l.r (by decide +kernel) part_lrrrlllllrlrlrlrl part_lrrrlllllrlrlrlrr

theorem part_lrrrlllllrlrlrl : start.l.r.r.r.l.l.l.l.l.r.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.l.r.l (by decide +kernel) part_lrrrlllllrlrlrll part_lrrrlllllrlrlrlr

theorem part_lrrrlllllrlrlrrl : start.l.r.r.r.l.l.l.l.l.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b35a6cd835aa356ca4d66ad468d6c6c6cd86cd8d86cad946cd26cd8c2
  decide +kernel

theorem part_lrrrlllllrlrlrrrl : start.l.r.r.r.l.l.l.l.l.r.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b3636366c6c366c6cd8366c6c6cd8366c366c698d9b1b1b361b23656a55b2a3656ca6ad1366c6c6cd869b3636366c26cab551b2b65348
  decide +kernel

theorem part_lrrrlllllrlrlrrrr : start.l.r.r.r.l.l.l.l.l.r.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6ce70db0d936731ce39b1b81b360d68d9b1b26cd8d9b06a366c6cd86ad46c9b49b36364d0d9b1b26cd8d91a4da6ce61b361b35b0d9b069b36366c366c6cd831b8dc366c7360d69a6d8d86d8d366c0d9b0e71cd8dc1d3639b0d9b1b3606cd836c6762366cd86cd86cd8d9b074b906cd9b0d9b0d9b1b360d9b1b361b36366c0d6366c6c6cd86cd8d8d9b072d0366c6c9b36366c1ad1b36364d9b1b3609b36364d3669b246cd8d366c68d26cd8d9b0d9b1b360d9b1b361b3636c0d4d9b361b361b36366c1a9b36366c366c6cd82366c6cd86cd8db06cd8d68db1b41a9b3636366c366c6b0d940
  decide +kernel

theorem part_lrrrlllllrlrlrrr : start.l.r.r.r.l.l.l.l.l.r.l.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.l.r.r.r (by decide +kernel) part_lrrrlllllrlrlrrrl part_lrrrlllllrlrlrrrr

theorem part_lrrrlllllrlrlrr : start.l.r.r.r.l.l.l.l.l.r.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.l.r.r (by decide +kernel) part_lrrrlllllrlrlrrl part_lrrrlllllrlrlrrr

theorem part_lrrrlllllrlrlr : start.l.r.r.r.l.l.l.l.l.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.l.r (by decide +kernel) part_lrrrlllllrlrlrl part_lrrrlllllrlrlrr

theorem part_lrrrlllllrlrl : start.l.r.r.r.l.l.l.l.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.l (by decide +kernel) part_lrrrlllllrlrll part_lrrrlllllrlrlr

theorem part_lrrrlllllrlrrl : start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6
  decide +kernel

theorem part_lrrrlllllrlrrrll : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x78e39b361b6c0b66a7366c16d8d8d9369ad86cd823671b34e6d819cd366c6c88d9e385b6d0f0db46cd874d9b026cdd1e0b9b1b86b6366c36c6cd810e66db0f073c366c9b8d9b01b3539b360d9b1a6cd8d835b1b26cd8d06cd8d59b0da1b3c70f1c7366c39b6036d8786d8d8db1b06d8d9b0db1b360d9b1b1b36360359b361d60373c1ec1b6369b1b360db286b5636a361b366c39b6367380d9ce1b61b361ad8d9b8e0d9b1b3603a71cd8da1cf0d9b1cd836c6cd8d8366c0d9b1b1b361b3636361b2b650d5a9ab1b2b6947380
  decide +kernel

theorem part_lrrrlllllrlrrrlrlll : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1d3a366e3c1ccd9b1cd80dc6e635b63b00b9c736370736c36c36c6c6d8d81b366c1b3c70f1e1b3639b0366c1378e1bb1c1d8f0d9b1b360db8761b63636c6c074f30e66cd8e6c1e38d9b1b36016e36366c36c6c6cd8366cd86b6c1b36363666c0d9b1b360db1d86cd8d9b076c3b0d9b1ad81b366c08d9cc7339b1b606cd9b1cd86c1b635b8e0d9b3605b36366c6cd86c366c366cd86cd831dc3b0d9b1b1ce360e9d86cd8d366c6c0d9b1b0e66e36366c1d8e39c6c6cd81b366c0b66c6cd86c6cd366c3a707339c1b36366c6cd86c36763606a0
  decide +kernel

theorem part_lrrrlllllrlrrrlrllr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x6ee1e0de6c3b80e6c6d86cd8d9b06b4e6c36c69b360378e1bb1c1d8f0d9b1cd836c761b36366c02d6c6c6d8d86cd8d9b06cd8d9b0d9b1b60d9b1b1b63606cd9b073636c366c6cd839b1b1b8d86d8d8d9b0366cd81a8d9ad9366cd81b721ad36689adcd8770366d9c37360366c6d86cd8d9b06cd8d9b01a6cd8d366c6c366c69b6360d9b1b26cd8d0e71366c6c6cd8d86cd8d9b06cd8d9b0d9b1b60d9b1b1b3636074e8e70236786cd3a6c1d366c686c9ce39b1b83cc7706cd8d8db1b0366c19b3636364d9b1b36366c361b360d61adc36c6c35b28d92e67386c9a0
  decide +kernel

theorem part_lrrrlllllrlrrrlrll : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.l (by decide +kernel) part_lrrrlllllrlrrrlrlll part_lrrrlllllrlrrrlrllr

theorem part_lrrrlllllrlrrrlrlr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x78cb746b6c760d9b4db01b378e1bb1e0139d16d8e36d139d1adb1d836b6023727a705ada760dd0d9376386ec7606cd8d826d2db61b1b24356e9b60ee09ccb66f1c3763c073a6e6047638ba6d86cd8ec71b06e366b604f4c7616ec70d74ec0d9b1b0db1b986cd8e9e1b020
  decide +kernel

theorem part_lrrrlllllrlrrrlrl : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l (by decide +kernel) part_lrrrlllllrlrrrlrll part_lrrrlllllrlrrrlrlr

theorem part_lrrrlllllrlrrrlrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6adc784d96cdb1bb1c0dd36c08e65b6d0dc279d0ec2da6e61b363671b06b6c366cd810d6c9aec7846ae64e65cd9ad839b6820dd1e16d8d9b0e6b609bb0d6c7336c6e03746d367380b6731e38e6c6e06cd9b06d8d9e38366c18736d0dd0b6d1b361b6366c1369b3986cd9b06b6c366cd816cd8db1b86c366c366cd86cd8341ccb6d1e139b6c1b6c16cd6c366c36d1b3608e71736c36d826d8d9ad839b60b66cd86cd86cd8d9b040
  decide +kernel

theorem part_lrrrlllllrlrrrlr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r (by decide +kernel) part_lrrrlllllrlrrrlrl part_lrrrlllllrlrrrlrr

theorem part_lrrrlllllrlrrrl : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l (by decide +kernel) part_lrrrlllllrlrrrll part_lrrrlllllrlrrrlr

theorem part_lrrrlllllrlrrrrl : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1ce364d9b468e6cd6c1b51ab6526cd8c2
  decide +kernel

theorem part_lrrrlllllrlrrrrrl : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1d2db1c6d9b0da135ca8d5b4a939c73366c366cd81b66ce07336366c356a1a6cd8d8d9b1b0d9b1b360d9b1b1b1b6360d9b0d46d4ab656a546b52ad9588
  decide +kernel

theorem part_lrrrlllllrlrrrrrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x74ec2da71b26ec35b1b604e96e38da48d96b636493997366b9839b68274f0bb1d86cda7360dad06e8d6e3c1b39b1b6011d8f0b6d1b6361d366b604db385b3636c366c20da6c6c9b6c35b1b606a6ce70db0d935b1ccdb1b81b360d46d8da3692d9b1b361ab51b2686b6364b66c6c926e369ad839b682da6ce61b361adb0d9b04d731b367606ce369cd8366cd06d8de38399b8f0736370d9b1cd8066e3c39b1cd835a69b6361b3634db1b0366c399b8dc1cd8e6c366c6cd81b360e5836d1b361d366c19ad8d9b0d9b0d9b361b3609b3636c366c3366c6c6cd8680
  decide +kernel

theorem part_lrrrlllllrlrrrrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.r (by decide +kernel) part_lrrrlllllrlrrrrrl part_lrrrlllllrlrrrrrr

theorem part_lrrrlllllrlrrrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.r (by decide +kernel) part_lrrrlllllrlrrrrl part_lrrrlllllrlrrrrr

theorem part_lrrrlllllrlrrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r (by decide +kernel) part_lrrrlllllrlrrrl part_lrrrlllllrlrrrr

theorem part_lrrrlllllrlrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r (by decide +kernel) part_lrrrlllllrlrrl part_lrrrlllllrlrrr

theorem part_lrrrlllllrlr : start.l.r.r.r.l.l.l.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r (by decide +kernel) part_lrrrlllllrlrl part_lrrrlllllrlrr

theorem part_lrrrlllllrl : start.l.r.r.r.l.l.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l (by decide +kernel) part_lrrrlllllrll part_lrrrlllllrlr

theorem part_lrrrlllllrrllll : start.l.r.r.r.l.l.l.l.l.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1b36366c366c6cd82d9b1b361b36366c1365b26b366c16ccd93669b08da6c6b49b3635a9b41b536365366c6b62d905b36364d9b1a88d66cd86b66c1b36366c3666c16b66c3b360b59b1ad846cd8da6c366c6cd8366c6cb51b36356a0b66c6cd86cd8d9b06cd8d6366b04366c6cd86cd8d86cd8d8d9b05b334d99b0d9a6cd826d3635366c6ad50d669ad3682d9a9b3511b36363666c366c6cd82d66c6b61b36366c1366c6b51b635a86b368d9b416cd58d9ab0d9ac6cd6082d6c9d9a16ad8d6c26b46ccd8d9b0d9b0b6a46b635b0d6c6b60ba744d9b1b3616ad484
  decide +kernel

theorem part_lrrrlllllrrlllr : start.l.r.r.r.l.l.l.l.l.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1ad4d68d6cd876686b3635b05d63a2ec7610d69b1d63a3b1d82d5d3a20d5d29ad1acd8d6c366c6cd82ec761ad8ec11ad34ec761ad8ec1763a3b1d820b666ad9346ad96d06add1ba168d6b4b504
  decide +kernel

theorem part_lrrrlllllrrlll : start.l.r.r.r.l.l.l.l.l.r.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.r.l.l.l (by decide +kernel) part_lrrrlllllrrllll part_lrrrlllllrrlllr

theorem part_lrrrlllllrrllr : start.l.r.r.r.l.l.l.l.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x74ea2ea766135a3666c96cd36493a65d63a26b51b36366c3666cd8366c6cd86cd8d9b02d6c96ad920e9d85ad3b09ad1b34d3668a763a2ec7613a65d28d9b1b1b361b36366c16b635b082d96b49ab544d9b1b1b3616cd8d8d9b09aab6546cad94a6ccd8d6366b0b656a4d95aa514
  decide +kernel

theorem part_lrrrlllllrrll : start.l.r.r.r.l.l.l.l.l.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.r.l.l (by decide +kernel) part_lrrrlllllrrlll part_lrrrlllllrrllr

theorem part_lrrrlllllrrlrl : start.l.r.r.r.l.l.l.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6b4d8d5d326b4366c6b4d6835a6b4758e8bb361d984d5d321ad363574c9ad02d99ad361ab5a6c1b335a9b0d66b4d8135d8da1e616ccd9b0d9b3609ba2d6c9d9846d8e364e9d86cd82d9b1b26cd8d9b04e5b25b3364874cbb361d613574c8dc7361b3706cd8d9b0d9b1b3605b3670d7360b66c6cd86ccd9b041b34d9b0d66cd82d9b1b361b36366c135b26b6685b2d9359b3608d9b1b49b36369b06d3635a4d9b1ad4da05b36364d9b1b223b361d9b05acd9b0d6cd827668ec2ecd8766846cd8d9b0d9b1b360d9b1b4d86cd8d9b02d9b1b361b36366c1b36366c366c6cd8105ad35a35a3a5ad989ad0e9d174eb09ad1b4b668d6c66cd82d908
  decide +kernel

theorem part_lrrrlllllrrlrr : start.l.r.r.r.l.l.l.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6b535a3a5ad924d69ad1d3a2ecc766135a0d974e89ad1ab64b65b249ad4d68d6cd1d9b05b3366c366cd8274ba902d96b49b2d6913696cc5b3636366c26b472ad9526cd8d8d9b0b66c6c6cd84d56aa3656ca514
  decide +kernel

theorem part_lrrrlllllrrlr : start.l.r.r.r.l.l.l.l.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.r.l.r (by decide +kernel) part_lrrrlllllrrlrl part_lrrrlllllrrlrr

theorem part_lrrrlllllrrl : start.l.r.r.r.l.l.l.l.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.r.l (by decide +kernel) part_lrrrlllllrrll part_lrrrlllllrrlr

theorem part_lrrrlllllrrrlll : start.l.r.r.r.l.l.l.l.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlllllrrrllrlll : start.l.r.r.r.l.l.l.l.l.r.r.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360d9b1b361b36366c0d9a6cd1b66c1acd6360b66c6cd86cd8d86cd8d9b0d9b1b3606cd8d9b0d9b1b0d99b346d41366c6cd86ad86cd8d9b0d5a86d9b0d8d9b05b3635366c6ad4366c69b63608d66b1b36366c1ad366c6cd81ad3635a6c16cd35a366c6cd8359b1b36366c0d69b1ad3609b36366c35a366c6cd86c36cd86c6cd82d9b1b361ad9b06cd8d9b0da1b66c36366c10
  decide +kernel

theorem part_lrrrlllllrrrllrllr : start.l.r.r.r.l.l.l.l.l.r.r.r.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1b36366c366b46cd682d9b1b361b36366c1366c6cd86b3635a6c16cd8d9b0d9b1b3608d9b1b361b358d85b36366c366c6cd826cd8d9b0d66b1b0b66c6cd86cd8d9b04359ad1b35a1d8cf13b176239c674ec21b36366c3969d8b91d8bb13ad176206b4d8d69ac3a5d89ad1b8b64366c6cd86b4b66905b358d8d7524d9b1b361abac76135d3a20d69b1cb49ad368e6696e2d902366c6b61b36366c16b6368d9b1b3609b36366c366c6cd82d9b1ad86cd8d9b046b6368d9b1b360b69a6cd8d9b04d9b1ad86cd8d9b05ad36366c6cd821b36366c35a6b46b4d68366c6cd86cd8d9b0366c6cd86ad66c1b36366c35a0b66c6cd86b4e5a366b41b36366c366b1b3606cd8d9b0d69b1ad358366c6cd86ad410
  decide +kernel

theorem part_lrrrlllllrrrllrll : start.l.r.r.r.l.l.l.l.l.r.r.r.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.r.r.l.l.r.l.l (by decide +kernel) part_lrrrlllllrrrllrlll part_lrrrlllllrrrllrllr

theorem part_lrrrlllllrrrllrlrl : start.l.r.r.r.l.l.l.l.l.r.r.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1ad366c6cd835a6b4d68366b351b5a0d69b36366c1ad35a6b41b356a36b40d9b1b361ad1b36366c35a1b66c36366c1b36366c366c6cd8366c6cd86b66c0d9b1b361b1b363668d80b66b46d686d68ec1b35a36b43ad1d81b36366c3636cd1b0d8d9b1b361b1b34d9a361b6636366c04
  decide +kernel

theorem part_lrrrlllllrrrllrlrr : start.l.r.r.r.l.l.l.l.l.r.r.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1b36366c366c6cd8366c6cd86cd8d9b0366c6cd86cd8d9b06cd8d9b0d9b1b3602d9b1b361b36366b416cd8d9b0d9b1b3609b36366c366c6cd82d9b1b361b36366c10d9b1b361b36366c1b36366c366c6cd81b36366c35b48d9b1b361ad05b36366c366b46b4e5c8366c6cd86cd6359ad0366c6cd86cd2ec5c9ad06cd8d9b0d96c82366c6cd86cd8d9b06b4d9b0d9b1b3606cd8d9b0d9b1b360d69ad1b36366c05b36366c366c6cd8366c6b61b36366c0d9b1b361b36366c1b34d9a366c6cd809b36366c366c6cd835b1b361b36366c0d9b1b361b46cd8d9b0d82d9b1b361b36366c1b36366c366c6cd81b36366c35a366c6cd86b410
  decide +kernel

theorem part_lrrrlllllrrrllrlr : start.l.r.r.r.l.l.l.l.l.r.r.r.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.r.r.l.l.r.l.r (by decide +kernel) part_lrrrlllllrrrllrlrl part_lrrrlllllrrrllrlrr

theorem part_lrrrlllllrrrllrl : start.l.r.r.r.l.l.l.l.l.r.r.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.r.r.l.l.r.l (by decide +kernel) part_lrrrlllllrrrllrll part_lrrrlllllrrrllrlr

theorem part_lrrrlllllrrrllrrl : start.l.r.r.r.l.l.l.l.l.r.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x74b4eb1748d69ad0da69b36366c16b366c6cd826b4d8d9b1b360b666cd8d9b046b66c6b60bad8da13666cd8d9b05ad9b1ad08359ac6cd875a6c2ecc4d6cd8d685da6c23b31749da6c2eb103b3176275a2f11d2d3a5a1b34da366c6cd82d6c6cd8d9b04d69b336616cd5a88d9a6cd8d9b05acd9b1ad826b4d9a6cd0b59acd9841acd6366c359ad35a16b5b09b5a2ec475a6c2ecd136b45d6880
  decide +kernel

theorem part_lrrrlllllrrrllrrr : start.l.r.r.r.l.l.l.l.l.r.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x75b1b42ecd135ad35a175b08ecd1762769b0bb310d9b1b361b36366c16b6368d9b1b3609b34d9a366c6cd82d66b1b36366c11ad8da366c6cd82da6c6cd8d9b04d9b1ad86cd8d9b05ad368d9b1b36083a5a758ba46b4e9686cd366c6cd82d9b3635b04d69b34d9a16cd9ac2366cd8d6c175b1b426b366c6cd82d6b4d6840dad176272d1ad68bad13b1721ad366c6cd82d69ad36684d9ad16d688d66b1b36366c16b4d9a6cd826cd5ac2dad1072d363b1726b0dad1d876385b366b0b6b44eb45d880
  decide +kernel

theorem part_lrrrlllllrrrllrr : start.l.r.r.r.l.l.l.l.l.r.r.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.r.r.l.l.r.r (by decide +kernel) part_lrrrlllllrrrllrrl part_lrrrlllllrrrllrrr

theorem part_lrrrlllllrrrllr : start.l.r.r.r.l.l.l.l.l.r.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.r.r.l.l.r (by decide +kernel) part_lrrrlllllrrrllrl part_lrrrlllllrrrllrr

theorem part_lrrrlllllrrrll : start.l.r.r.r.l.l.l.l.l.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.r.r.l.l (by decide +kernel) part_lrrrlllllrrrlll part_lrrrlllllrrrllr

theorem part_lrrrlllllrrrlrl : start.l.r.r.r.l.l.l.l.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlllllrrrlrrll : start.l.r.r.r.l.l.l.l.l.r.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1b36363724d9b1b361ae713682da6c6b49b363569ad04d9b1b25b363648d9c9b46cd26b4d68d945366c6c9b36366c1b36364d9b1b605b36364b66c6c91b36354db1a28
  decide +kernel

theorem part_lrrrlllllrrrlrrlr : start.l.r.r.r.l.l.l.l.l.r.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6cd8d8da4d9b1b361b35a35b882d9b1b1ad26cd8d9b0d5a9b2d904d9b1b1b3a496d3635a48da6d1b49ad935a36514d9b1b361b36366b41b36366c366cd816cd8d9b0d69ad0d9b1b361b3609b36366c35a72e46cdc4366c6cd86b4d68d69ad02d9b1b361ad4d6a1b36366c35a6b411b36366c369b64366c6cd86d36a0da9ad46d8b66e11b4da3696b620cd9b26cd1ae49b5369a8d7389b3b106b535a39c535a6b4738e70ce9c604366c6c6c9b36366c366c1b3634d9b1b05b36364d9b1a26cd8d5366a29b36366c366c366cd86cd8366c6c6cd8d82d9b1b361b361b36366c366c1b3636c366c6c1366c6b2d46cd8d5a86cd5a366b416cd8d5366c6ad436c69b35820
  decide +kernel

theorem part_lrrrlllllrrrlrrl : start.l.r.r.r.l.l.l.l.l.r.r.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.r.r.l.r.r.l (by decide +kernel) part_lrrrlllllrrrlrrll part_lrrrlllllrrrlrrlr

theorem part_lrrrlllllrrrlrrrl : start.l.r.r.r.l.l.l.l.l.r.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1ab64b5b3635b04d96c96b66c6cd823a5d48d69d86c6c6c96cd8d8d924eb4d85d989d6c6d0bb4d11d4ba4ecc5d21d8e8d8d6c366c6c35b1b1b36366c0b66c6cd86cd8d86cd8d6c366c6cd813696c9acd9b1b05ad8cd9369a6cd820da5b25acd9b1b309ab52d66ccd84752ea46cd8d8d92d9a6c926b66c6b42eb4d84d6b5175a23b317589d98bac4366c6cd86cd8d86cd35b0d9b1b3605ab5366c35a6cd826b63364da69b360b669b26b4d9b040
  decide +kernel

theorem part_lrrrlllllrrrlrrrrl : start.l.r.r.r.l.l.l.l.l.r.r.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6cd3668d9b1b360b59ac6cd8d9b04d69b34d9a16b4d66b08d9b1b361b363616cd35a366c6cd826b4d9a68b5a6ccd984366c6cd86cd85b36366c366c6cd826cd3668d9b0b666cc6cd8d9b046cd8d9366c6cd82d9a6c9b36366c10d69b34d9a16d359ac26d68bad11ad366c6cd82d66cd36684d9ad16d6886cd8d9b0d9b1b360b669b346cd8d9b04d69b36366c16b4d9a6cd08d9b1b361b36366c16cd366c366c6cd826ad4d9b1b360b5a6cd366840
  decide +kernel

theorem part_lrrrlllllrrrlrrrrr : start.l.r.r.r.l.l.l.l.l.r.r.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6b63b0d9b1ad83b1d8763b0366c6cd82ec74763b06bb186cd8d9b04d9b1ad86c763b0d86cd8d9b05b363b1d1b0d9b1b3608e9d1d8ec1b46cd8d85ba4d8d9b1b3609d8ec3635b0d9b1b0ba5b1b46cd8d9b04366c6cd366c361ad35a3685b36366c35a6b46b4d6826cd8d9b0d69b1b0b66c6cd86cd8d9b046cd366c3635a6cd0da4d9b1b361b1b3635b0d86d360b66c6c9b36366c10da6c6cd8d9b05acd9b1b3609ad368d9b1b360b669b36366c11acd9b1b360b5ad8da13666cd8d9b05ad9b1ad821b36366c366c6cd82d9b1b361b36366c1366c6cd86cd8d9b05b36366c366c6cd82366c6b63b0d86cd8d9b05b36366c366c6cd826cd8d9b0d9b1b360b66c6cd86cd8d9b040
  decide +kernel

theorem part_lrrrlllllrrrlrrrr : start.l.r.r.r.l.l.l.l.l.r.r.r.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.r.r.l.r.r.r.r (by decide +kernel) part_lrrrlllllrrrlrrrrl part_lrrrlllllrrrlrrrrr

theorem part_lrrrlllllrrrlrrr : start.l.r.r.r.l.l.l.l.l.r.r.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.r.r.l.r.r.r (by decide +kernel) part_lrrrlllllrrrlrrrl part_lrrrlllllrrrlrrrr

theorem part_lrrrlllllrrrlrr : start.l.r.r.r.l.l.l.l.l.r.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.r.r.l.r.r (by decide +kernel) part_lrrrlllllrrrlrrl part_lrrrlllllrrrlrrr

theorem part_lrrrlllllrrrlr : start.l.r.r.r.l.l.l.l.l.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.r.r.l.r (by decide +kernel) part_lrrrlllllrrrlrl part_lrrrlllllrrrlrr

theorem part_lrrrlllllrrrl : start.l.r.r.r.l.l.l.l.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.r.r.l (by decide +kernel) part_lrrrlllllrrrll part_lrrrlllllrrrlr

theorem part_lrrrlllllrrrrll : start.l.r.r.r.l.l.l.l.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlllllrrrrlrlll : start.l.r.r.r.l.l.l.l.l.r.r.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6cd8db0d8d6c761b0d9b1b360b66c6cd86cd8d9b04d9b1b361b36366c16cd8d9b0d9b1b3608ec66c74cd86cd8d85ad8d68d9b1b3609b36366c366c6c2d9b1ad86cd8d9b04366c6cd86cd63686cd8d9b0d9b1b3606cd68d9ac39727633b846b3c9d9c18366c6cd86b4e5c8d69d9b0bcc405b3636369366c6cd86cd63682d9b1b1aec926cd8d9b0d7b18f4c26b74410da6c6cd8d9b05b3366c6cd826b635a366c6cd82da6c6cd8d9b046ccd9b1b360b5b3635b04da6c6cd8d9b05acd9b1b36086cd8d9b0d9b1b360d6c6b61b36366c0d9b1b361b35a366b41b36366c366c6cd80b66c6cd86cd8d9b06cd8d9b0d9b1b3606cd8d9b0d9ad1b358366c6cd86cd8d9b010
  decide +kernel
