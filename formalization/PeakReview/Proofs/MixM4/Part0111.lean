module

public import PeakReview.Proofs.MixM4.Part0110

/-! Mixed root 4, leaves 2179818 through 2199813 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrlrlrllrlrrrlllr : start.l.r.r.r.l.r.l.r.l.l.r.l.r.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1b36369b636366c0e7169cbc4d68369b1ad361b2d39e19b036366c6c6d8d86e366c371b606cd8db0d9b1b0d9b1b361b36366c06cd8d9b636366c06cd8d9b0d9b61cd8366c6c6cd8d86cd8d9b0d9b1b360366c6cd9b1b3601b8cb94399c9b36366c1b36366c366c6c6cd8d81b58cdacd98639a730db319b66072e4e68d726d8d8d9b036cd1b66b06c6cd86d99b0cdb336618e9cc76340731b3636c366c6c366c6cd86cd8d9b0366c6cd86cd8d9b06cd8d8d9b0d9b361b3603669b636366c1b36366c6c0d9b1b1b6361b36366c366c6d81b3636c366c6c366c6cd86cd8d9b01ad36369cc6d8d8d9b00d999a0
  decide +kernel

theorem part_lrrrlrlrllrlrrrlll : start.l.r.r.r.l.r.l.r.l.l.r.l.r.r.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.r.l.r.l.l.r.l.r.r.r.l.l.l (by decide +kernel) part_lrrrlrlrllrlrrrllll part_lrrrlrlrllrlrrrlllr

theorem part_lrrrlrlrllrlrrrllr : start.l.r.r.r.l.r.l.r.l.l.r.l.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1ad3669b360d9a6d8d0e5935a6c6cd366c6cd81ce33636c66d0358d9b1a6cd8d86cd8d9366c6cd81b3634d9b1b21b26cd8d8db1b0d9b1b361b3636c0d9b1b1b36361b36366c366c6cd80d9b1ae072d34dc643a66d986ad946b3689c6cd8d8d8d9b1b1b360d95b28d64d6683966b1ad266cd8d93944
  decide +kernel

theorem part_lrrrlrlrllrlrrrll : start.l.r.r.r.l.r.l.r.l.l.r.l.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.r.l.r.l.l.r.l.r.r.r.l.l (by decide +kernel) part_lrrrlrlrllrlrrrlll part_lrrrlrlrllrlrrrllr

theorem part_lrrrlrlrllrlrrrlrl : start.l.r.r.r.l.r.l.r.l.l.r.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1b2d35a6c39c5ce31ce2dc60d969b2d1ce2e718e71738c0cd9b36366c1b366c6c6d8d81ce33639749ad06d36366cd8d9b039c5b1cf0b681b0d69b46d361ce2e718d686cb4d9b0e71738c6cb66066cd9b1b1b6360db1b1b361b3636c366c6c0e976273391cb60da6cd8d9b06cd9b1b1b6360763b0b66c3a5d273390360db1b616cd873a2dc6c1b6366c39c3635b1b1c1b636c2d9a39c5ce3439b1b361ce1b1adc35b0f1b83606cb8d726c39c66cc6ccd83659b8ce1ce33663c6e1a6cd01b51b2e636c5d8c3716e30d69b361b4d7381b1b4da383a66d1d9c337306ba4d9cc1b4d6cd836371b0d72673036a0
  decide +kernel

theorem part_lrrrlrlrllrlrrrlrr : start.l.r.r.r.l.r.l.r.l.l.r.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1ad35a358e5c9365b26b4d686d36c2e786365d303635a6d8d366c1b34d9b1a1cb26b4d8da6cd8d8db1b039e19b46d8cda06b0d69b1ad266b8d5b28d6c4c35c9731ad1ace272e358d691b44
  decide +kernel

theorem part_lrrrlrlrllrlrrrlr : start.l.r.r.r.l.r.l.r.l.l.r.l.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.l.r.l.l.r.l.r.r.r.l.r (by decide +kernel) part_lrrrlrlrllrlrrrlrl part_lrrrlrlrllrlrrrlrr

theorem part_lrrrlrlrllrlrrrl : start.l.r.r.r.l.r.l.r.l.l.r.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.l.r.l.l.r.l.r.r.r.l (by decide +kernel) part_lrrrlrlrllrlrrrll part_lrrrlrlrllrlrrrlr

theorem part_lrrrlrlrllrlrrrrll : start.l.r.r.r.l.r.l.r.l.l.r.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6b6366c6cd83b0d9b1b36366c1d8366cd8e673071b36366c733983b0366c6e3361b36366c1b36366c6cd81b36366c366c6cd8366c6cd8d9b01b68e36d1c366b1b1b35b0d8366c6cd835b1ad1cce6371b0366c6cd9b0d8d9b361b06cd8d9b06ce366c399b1b8cdc600db1c56b670e29caba546cd8d9b0d6cd82b66c6b361b3366c14d9b361b456ce366c36cc286b535a36995b66329caba540
  decide +kernel

theorem part_lrrrlrlrllrlrrrrlr : start.l.r.r.r.l.r.l.r.l.l.r.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1b36366c366c6cd8399cc733661b36366c0d9b1b361b36366c1ccd8d99b8c366c6cd80d9a6cd86cd9b06cd366c366cd81b366c366cd8366cd86cd9b01b358d9ac1b8cdc636c66d8e0da6cd86d86b4d9b0db06cd8d9b0e6d0d9b1b361cda01b36366cd86cd9b06c359ac6b35836c66d8e1b638e6d1c1b36366c6cd8735a1b00d66b1acd61b2d93667321b36366c366c6cd81ad9365b2365b26cce64366c6cd86b4d9b01acd639672c3999ccc6d8d8da0d9b1b361acd635a6c0d66b1cb3961ccce663719b1b63306cd8d9b0d66b1acd600d5ca9ad51b2ae66ce1b614d5ae638a1b4da3572a6d40
  decide +kernel

theorem part_lrrrlrlrllrlrrrrl : start.l.r.r.r.l.r.l.r.l.l.r.l.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.l.r.l.l.r.l.r.r.r.r.l (by decide +kernel) part_lrrrlrlrllrlrrrrll part_lrrrlrlrllrlrrrrlr

theorem part_lrrrlrlrllrlrrrrr : start.l.r.r.r.l.r.l.r.l.l.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1acd635a6c365a6b0d9b1b35a6e3606b360daa359ac6b3586cb64e5a72d06cd8d9b0d9b1acd606d0dc5b1ac6cb49ce2d8d96c366e16cc6b4b981b1b3669b360d9a6cd8d0d64d9b1b36c6c6cd81b2ce58358365a6b1b29acb65a36666cc1b36364d9ac6b3581b591b2d35a365359b1b2368366c6cd86b361a6cd39b470d9cd86e0d9b1b0d9986cd8d9b0d9b1acd8336c71b8c735b0d8e6d1b06cd8d9b06b6381b3636359366c6cd9b1b3606cb358358d99a736361b36c1b3634d86c9b636366c36c6e0d9b1b1b36361b8d9b0d9b360366c6c1b3369c06cd8d9366c6cd60d8d9b1b1b26cd8d9b0d9b06c359ac6c99b36364d40
  decide +kernel

theorem part_lrrrlrlrllrlrrrr : start.l.r.r.r.l.r.l.r.l.l.r.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.l.r.l.l.r.l.r.r.r.r (by decide +kernel) part_lrrrlrlrllrlrrrrl part_lrrrlrlrllrlrrrrr

theorem part_lrrrlrlrllrlrrr : start.l.r.r.r.l.r.l.r.l.l.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.l.r.l.l.r.l.r.r.r (by decide +kernel) part_lrrrlrlrllrlrrrl part_lrrrlrlrllrlrrrr

theorem part_lrrrlrlrllrlrr : start.l.r.r.r.l.r.l.r.l.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.l.r.l.l.r.l.r.r (by decide +kernel) part_lrrrlrlrllrlrrl part_lrrrlrlrllrlrrr

theorem part_lrrrlrlrllrlr : start.l.r.r.r.l.r.l.r.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.l.r.l.l.r.l.r (by decide +kernel) part_lrrrlrlrllrlrl part_lrrrlrlrllrlrr

theorem part_lrrrlrlrllrl : start.l.r.r.r.l.r.l.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.r.l.r.l.l.r.l (by decide +kernel) part_lrrrlrlrllrll part_lrrrlrlrllrlr

theorem part_lrrrlrlrllrrlll : start.l.r.r.r.l.r.l.r.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6e62
  decide +kernel

theorem part_lrrrlrlrllrrllrl : start.l.r.r.r.l.r.l.r.l.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x73398e6730da6c71b1ad8d8d8d6c6c6e037318d9b366c1ccd9b0dcc0d9b1cce61b36366c71b36381b49cd9b0d6ce1c0d9b361b36361cd616cd9c366cd836d09b34d8d9b0d9a6cd86cd82d9cc6e359b3061b363636c6c35b1cd9b02d9b1b1b3366c11cd62e4db45a366c5b366b09b2db10da736c16c9ccd9c2d906b6366cd8370b5b1b361b84d9b1b361b36366c1cd9b05b38d9b0d9b360e6b608d9b361b1b5b06cd8d8db416cd8d9b0d8da73366c0d9b361b1b4d9b36030dc5a72c735b0b936d1686da32db19369b366c1e16d366cc3880
  decide +kernel

theorem part_lrrrlrlrllrrllrr : start.l.r.r.r.l.r.l.r.l.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1cb4e58db45a6e2d0db169b8b46cd9b0b939ad85a0d9b1acd61acd8d66b0359ac6e2d3968732e64db45a6d8b41b36366c366c6b3580da6cd9c16e26cd9b0b91ccd9b0d9b1b360b9ad868d9cc6cd8d9b05cda21b36366c6cd82db44d6c6ce366c16e2366c6cd86cd8d85b4d9ac31b38d9b0d9b1b360b66cd841b36366cd86c396366b46ad91b36366c366c1b4d6a366c6cd86d80dc5a72d1b4d9b0b64e6b61720735b0b4db45a35b1b38d9b05b89b4d9b382dc4369b3985c9b366c2e46cd9c366c6cd82e6d84d9b1b36366c16da20d66b1b8b4e5a1cb358db45a6e2d00
  decide +kernel

theorem part_lrrrlrlrllrrllr : start.l.r.r.r.l.r.l.r.l.l.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.r.l.r.l.l.r.r.l.l.r (by decide +kernel) part_lrrrlrlrllrrllrl part_lrrrlrlrllrrllrr

theorem part_lrrrlrlrllrrll : start.l.r.r.r.l.r.l.r.l.l.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.r.l.r.l.l.r.r.l.l (by decide +kernel) part_lrrrlrlrllrrlll part_lrrrlrlrllrrllr

theorem part_lrrrlrlrllrrlrl : start.l.r.r.r.l.r.l.r.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x72
  decide +kernel

theorem part_lrrrlrlrllrrlrrll : start.l.r.r.r.l.r.l.r.l.l.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d8d9b86cd8d8366cd86d1b36366c366c6cd80d9b1b1b61b36366c35a1acd8d9b0d99b31b36366c0366cc6d9b0d9c1b4e686d3663733035a9ad1aad355aa1b58d6836b1c6d9b0e1b4e6cd83706ccd8d8d9b31b0da7366c0d99b1b61ad81cae9935728d9b196d8e26d3632dad8710d9b1b5039c9e46d8d3a1b36366c35a366c6cd86cd8d9b0366cd86b46cd8d9b0d9b1b3601b66c369c36d38366b61cc7398366cd86cd98db07366ce1b606cda6c366cc6d0e6cd98db006b4d68d6a6b4399ad3681b66c38e6cd870d9b361c6cd9b0e0d9b1b361b1b366c1ac6cd8d9b0d9b0d9b3670366c6cd86c6cd9b3600d69b1b632db1c4e57321b36369b00
  decide +kernel

theorem part_lrrrlrlrllrrlrrlr : start.l.r.r.r.l.r.l.r.l.l.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6ce399c399c73383719b1b2d86d8e63730db61c9b9039c6b35a1b60db19b631b6336d186cd8d9cd86c6d61b366c3636b601b36369b0e66cd80e671cce1cce399c1ccb4d5a366c69b46ce33981ada70e1b5a336d8636b467366c30d9b1b3583671b361b980
  decide +kernel

theorem part_lrrrlrlrllrrlrrl : start.l.r.r.r.l.r.l.r.l.l.r.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.l.r.l.l.r.r.l.r.r.l (by decide +kernel) part_lrrrlrlrllrrlrrll part_lrrrlrlrllrrlrrlr

theorem part_lrrrlrlrllrrlrrrll : start.l.r.r.r.l.r.l.r.l.l.r.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1b36366c366c6cd8366cd8366c6cd86cd8d9b06d366cd80d9b1cce61b36366c1ad39c6cd81b36366c366c6cd835b1b36366c036c72791b634f21b36366c356b4366c6cd86cd8d9b0366cd86ad91b36366c366c6cd8035a6b46ae54d687335a6d0399cc78cdc61b4d9ce0d8d69ce366c1b0d6c6cd8d9b06d86cd8d9b1b360db01ad358e55b6389aae6435a6c6b4d680
  decide +kernel

theorem part_lrrrlrlrllrrlrrrlr : start.l.r.r.r.l.r.l.r.l.l.r.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360da6cd9b0366c6cd86cd8d9b06b4d9b1b360399cc733986cd8d9b06b6366c6cd81b363666e30d9b1b360d9b1b36366c0366c6cd86b46cd8d9b0d9b1b3606cd8d6a366c6cd86cd9b01b36366c35a72366c6cd86cd8d8366c6cd86cb5a1b36366c366c6cd8035a6b472ae953572a1b4e35a6b40f19b8c76336c61ad8d9b1b360db0d6c6cd8d9b06d8366c6cd8d9a1b61b36366c6cd836d01ae535a3731c56cd9b0dcc272adcc710d69b46b54d680
  decide +kernel

theorem part_lrrrlrlrllrrlrrrl : start.l.r.r.r.l.r.l.r.l.l.r.r.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.l.r.l.l.r.r.l.r.r.r.l (by decide +kernel) part_lrrrlrlrllrrlrrrll part_lrrrlrlrllrrlrrrlr

theorem part_lrrrlrlrllrrlrrrr : start.l.r.r.r.l.r.l.r.l.l.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6cd8d9b1b360db0d9b1b36366c1b60d9b1b36366c1b61b36366c6cd836c0e59cb1b36366c36366c6cd8d9b0366cd86c6ce70d9b3600d69b1ad35a1ada7035b1ad1b6336c636d19b5a306cd8d6a6d0d9c6b360366c6cd9b06d86cd8db0db06cd8d9b1b360db0d9b1b36366c1b606b396399c73381b38d69ad0dcc1ad8d68db19b631b6336c60d9b1b4d873359b00
  decide +kernel

theorem part_lrrrlrlrllrrlrrr : start.l.r.r.r.l.r.l.r.l.l.r.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.l.r.l.l.r.r.l.r.r.r (by decide +kernel) part_lrrrlrlrllrrlrrrl part_lrrrlrlrllrrlrrrr

theorem part_lrrrlrlrllrrlrr : start.l.r.r.r.l.r.l.r.l.l.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.l.r.l.l.r.r.l.r.r (by decide +kernel) part_lrrrlrlrllrrlrrl part_lrrrlrlrllrrlrrr

theorem part_lrrrlrlrllrrlr : start.l.r.r.r.l.r.l.r.l.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.l.r.l.l.r.r.l.r (by decide +kernel) part_lrrrlrlrllrrlrl part_lrrrlrlrllrrlrr

theorem part_lrrrlrlrllrrl : start.l.r.r.r.l.r.l.r.l.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.l.r.l.l.r.r.l (by decide +kernel) part_lrrrlrlrllrrll part_lrrrlrlrllrrlr

theorem part_lrrrlrlrllrrrl : start.l.r.r.r.l.r.l.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b2d36d168d9cc5b235b169ab4366c6cd8d8d86b1b336366c6c6c1ad35a0dc5a6e2d1b366c2e4e6b61721cd6c2d36d168d71acd85b26d366ce0b906b36366c6cd9b0db06b0d66b1b2d39680d9b1b33616cd1ad8d9b1b360b6d11b336364cd66cc6cd8d84e67266d8d66c21b3364d9b1b360b66d84d9b1b25ad21b34d8d9b1b1b0d9b1b361b36366c366c0e5a6a6b64d6c86cd8d366c6d0365b89ae46b4b40d9cc716d366c389b364dc6d836709b34d9b0e70b669b11ad39639c5b2371a5b2d06ce364b64ad9694399b44
  decide +kernel

theorem part_lrrrlrlrllrrrrl : start.l.r.r.r.l.r.l.r.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6a
  decide +kernel

theorem part_lrrrlrlrllrrrrrl : start.l.r.r.r.l.r.l.r.l.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b3636359b38399c366c69b36361ad9366cd80dc6c6d61cd3a0d9ac6b46c3666d8c6e361b34db1b0e70d9a6c1b4d8d56b2366c0d9b1a6ce36456b4a6ccad6a50
  decide +kernel

theorem part_lrrrlrlrllrrrrrrl : start.l.r.r.r.l.r.l.r.l.l.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6cd8d8d9b0d9b1b361b360da8d9b1b361b366c1b36366c366c6cd81b0d9b1b26cd6359ac1b1b370d98d9366c6cd9b06cd83560d9b1a6d8d686cd8d9366c6cd81b61b3635366c6c8d8366c6cd86cd866cd8d99b0d1b36366c366c6cd82d9b1b36366c1c86cdc36364d9b1b366c1b360d63666c6c9acd98d9b1b06cb906cd8d9366c6cd82d99b26cd6366c18d9b1b25b36364c0
  decide +kernel

theorem part_lrrrlrlrllrrrrrrr : start.l.r.r.r.l.r.l.r.l.l.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1b3636366c3671b360e366c6cd86cd86ce70d9b1b3606366c6c6cd86cd8d98d9b06c3666c6cd8d8db066cad948d9b1b3616d26ce6366c6cd82db446cd8d98d9b0b59b3186cd8d8db0d9b0b655a8366c6cd8d9b06da1b8e6c366c6cd839ad06ce70d9b1b360e6b60d9b1b361b36366c1b366c06cd9b0d8e71b361b366c0e670d9b1b361b1b36366366c6c1b366c368d9b1b361b36366c01ad3635a6b435b4e06cd8e5cc36b61c7366c386cd98e366cd870366b1ab94d686ce359ad00
  decide +kernel

theorem part_lrrrlrlrllrrrrrr : start.l.r.r.r.l.r.l.r.l.l.r.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.l.r.l.l.r.r.r.r.r.r (by decide +kernel) part_lrrrlrlrllrrrrrrl part_lrrrlrlrllrrrrrrr

theorem part_lrrrlrlrllrrrrr : start.l.r.r.r.l.r.l.r.l.l.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.l.r.l.l.r.r.r.r.r (by decide +kernel) part_lrrrlrlrllrrrrrl part_lrrrlrlrllrrrrrr

theorem part_lrrrlrlrllrrrr : start.l.r.r.r.l.r.l.r.l.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.l.r.l.l.r.r.r.r (by decide +kernel) part_lrrrlrlrllrrrrl part_lrrrlrlrllrrrrr

theorem part_lrrrlrlrllrrr : start.l.r.r.r.l.r.l.r.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.l.r.l.l.r.r.r (by decide +kernel) part_lrrrlrlrllrrrl part_lrrrlrlrllrrrr

theorem part_lrrrlrlrllrr : start.l.r.r.r.l.r.l.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.l.r.l.l.r.r (by decide +kernel) part_lrrrlrlrllrrl part_lrrrlrlrllrrr

theorem part_lrrrlrlrllr : start.l.r.r.r.l.r.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.r.l.r.l.l.r (by decide +kernel) part_lrrrlrlrllrl part_lrrrlrlrllrr

theorem part_lrrrlrlrll : start.l.r.r.r.l.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.r.l.r.l.l (by decide +kernel) part_lrrrlrlrlll part_lrrrlrlrllr

theorem part_lrrrlrlrlr : start.l.r.r.r.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1cb5b363698672e4dc8e6731cce60e86da64db6366c370d6c7031d4d9b1b1b236ccd86cd8d69b0d9b1ad03719b1b26cd8e7618ec7603b26ce36364799a6c81e9d99a19d21d932b0
  decide +kernel

theorem part_lrrrlrlrl : start.l.r.r.r.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.r.l.r.l (by decide +kernel) part_lrrrlrlrll part_lrrrlrlrlr

theorem part_lrrrlrlrrll : start.l.r.r.r.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6ad2b5a726d26b44d956b4e5a36a23659b296b4e3a4d4e96d4e1ad08e9d50b5a9ad1ab5c91ad35a16ab5395cc8d5cc5ae6235a6b09ad35a356a6b435a6b4e42d5a9ad1b38b6713657321acd68d6a6b046b4ad694d56cd8c8d69355aca72e4ad99b2586cb690cd99b6385b336c6c31b3634b66c646b526d38d9c2d9c6ce1366c6cd1b363619b3636366c6d830d5ad26ab59906a1ad2e716d68c4d695ad35a32135696d4e3a70d4956ce32cd9b1b1a58d566cab0d6a4cd9b1b1b3619b3636366c31b2b3656a1aad5268a8
  decide +kernel

theorem part_lrrrlrlrrlrlll : start.l.r.r.r.l.r.l.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6
  decide +kernel

theorem part_lrrrlrlrrlrllrll : start.l.r.r.r.l.r.l.r.r.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1cd8e366c36668d96cd8e1b3636360d5a9b650d959b2b84d6636c66cdc361b3635b0d9c1e5366c6cd86cd8d81b2b651b2b5356d289ad94ba9350
  decide +kernel

theorem part_lrrrlrlrrlrllrlrl : start.l.r.r.r.l.r.l.r.r.l.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1ab64db1b1b23669b36361b36c366c0e9b3636346d9b0da6cd86d80d66c9b36391cd9b1b20d9b1b26cc6cd9366c684d9a6cd8d9b06ccd6366cd81b36366c366c6d81d3b0d9b1b361b36366c06acd9b1cc36c6d86cd836669b36366c1b36366c0eccd1b36366c36c6c1b666cc366c6cd86d36c01b36366c366c6cd8366c6ce0d66c6cd86ccd98d9b06cd8d8d9b1b0366c6cd86cd86ccd86cd8d6366c366c6d1b00d5ad29ad54726d2d6c935a0
  decide +kernel

theorem part_lrrrlrlrrlrllrlrr : start.l.r.r.r.l.r.l.r.r.l.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1b36364d9b1b360d99b360d99c6c9b36366c366c1b3634d9b1b03666c9b31b3364d9b1a0d9b1b266cd8d931366c6cd86cd8d9b06ce386cd8d9b0d9b0d9b361b360db1b1b3606cd9a366c366cd86cd8366c6cd835a6c6cd8d86cd8d8d9b3606cd8d8d9b1b01b3636c366c6e0d8d9b1b361b36366c1b0d9b1b1b361c6cd8da366c3680d666d360
  decide +kernel

theorem part_lrrrlrlrrlrllrlr : start.l.r.r.r.l.r.l.r.r.l.r.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.l.r.r.l.r.l.l.r.l.r (by decide +kernel) part_lrrrlrlrrlrllrlrl part_lrrrlrlrrlrllrlrr

theorem part_lrrrlrlrrlrllrl : start.l.r.r.r.l.r.l.r.r.l.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.r.l.r.r.l.r.l.l.r.l (by decide +kernel) part_lrrrlrlrrlrllrll part_lrrrlrlrrlrllrlr

theorem part_lrrrlrlrrlrllrrl : start.l.r.r.r.l.r.l.r.r.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b3364d9b1b360e66c9b38d9b035c9ae435a6a74e6684d6b26d468d9b1ad86cd8d686cd8d9b0d9b1b1b36073366c3671b360e66cd8e1ccd9b1b406b66366c366b361b360db31ce3986b670e71b035cc6cc74e71c7301b4d6b235a0d9b1c6c9b3635b0d9b06cd8e36c4d9b1b46cda6d8366c073364e66c86b4d8d94d66c6b489acb656ca4d5b2a3691b36366c366c366c6cd86cd8366c6b61b36c6d83673a06cd8d9b0d9b1b369b403671b36361ad36366c6cd81b38dc6e1b0d9b1ce39c366c035a6b46cd8e3661b335a366c66cd8c1b2cd9b0dc5b31ad0d969ac738d8e365b301b3636366c672366c6cd86cb663580d6ad26adc65ca46d36a80
  decide +kernel

theorem part_lrrrlrlrrlrllrrrll : start.l.r.r.r.l.r.l.r.r.l.r.l.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6cd8e70d9b1b360d99cce636730366c6cd86cd8d9b06b6363719b1cce9c0371b1b39c366c1b66c6d0738dc366c6cd83666cd8d9b00d9ac6cd86ccd98d9c6cc1b36366cd86c6c366c6cd81acd6366b0d99ccc6ce3998366c6cd86cd8d9b01b36366c359ac6cd836cc6c6b668db074e36c6d81b36366c0d9b1b361b3366359ac1b3636c6d86d636c0d9ac6cd80366c6c56cd8d9b0e71b3829b4e2b9c6ce1b39851ce39c35b0ad9b1b4d86cd8d9b05366c6c56cd8d9b0e71b382872ae67386d85356b638a36995b38d9b0d9c29cab67386d140
  decide +kernel

theorem part_lrrrlrlrrlrllrrrlr : start.l.r.r.r.l.r.l.r.r.l.r.l.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1b36366c35a6b4366c6cd86cd8d9b035a6cd86b935a1b36366c35c9b360366c7386cd8d9b0738dc366c6cd81b36366c35a6cd8366c7386cd8d9b00d9c6cd8d9b0738e70e67381db1b0d9b1b361b36366c0738d8d9b1b360e71b386cd835b363706cd8d9b0d9b1b3601cb9b1b0d9b1b383b31b36366c366c6d80d99b3639c1b36366c1dc6c366c6cd86cd8d9b00372a749ab66536a46b4e5a0
  decide +kernel

theorem part_lrrrlrlrrlrllrrrl : start.l.r.r.r.l.r.l.r.r.l.r.l.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.l.r.r.l.r.l.l.r.r.r.l (by decide +kernel) part_lrrrlrlrrlrllrrrll part_lrrrlrlrrlrllrrrlr

theorem part_lrrrlrlrrlrllrrrr : start.l.r.r.r.l.r.l.r.r.l.r.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b363635b0d9b1b1b360d9b1b361ad35a1b36366c366c6cd80d99b26cd8d9b06ccd93671b360396c9ccd1ccd9b1b0e71cc1b64db1c68d6cd8d86d8db0e701ae4d4e9b38d035aa9b546ad651cb4366c6c6cdd0d86b669b06cd8d9b0d9b1b360d69b1b336c6399d38073364e66cd8d83b26d9b1b01acd8d94d59ac6cce3670366e1b4d86c9b36366cdc0d9b0366c6c9ad8da363641cce34ad9b1b46ce14d9b1b15b36366c39c73828e719ce3615b4d8e4d9b46cd828d95cccdc629ab99940
  decide +kernel

theorem part_lrrrlrlrrlrllrrr : start.l.r.r.r.l.r.l.r.r.l.r.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.l.r.r.l.r.l.l.r.r.r (by decide +kernel) part_lrrrlrlrrlrllrrrl part_lrrrlrlrrlrllrrrr

theorem part_lrrrlrlrrlrllrr : start.l.r.r.r.l.r.l.r.r.l.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.l.r.r.l.r.l.l.r.r (by decide +kernel) part_lrrrlrlrrlrllrrl part_lrrrlrlrrlrllrrr

theorem part_lrrrlrlrrlrllr : start.l.r.r.r.l.r.l.r.r.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.r.l.r.r.l.r.l.l.r (by decide +kernel) part_lrrrlrlrrlrllrl part_lrrrlrlrrlrllrr

theorem part_lrrrlrlrrlrll : start.l.r.r.r.l.r.l.r.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.r.l.r.r.l.r.l.l (by decide +kernel) part_lrrrlrlrrlrlll part_lrrrlrlrrlrllr

theorem part_lrrrlrlrrlrlrl : start.l.r.r.r.l.r.l.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlrlrrlrlrrl : start.l.r.r.r.l.r.l.r.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6ad69635aa364d6a71ab658733983365b3616c6cd8d9366c6cd8361ccd2d9c7261ab65626ccd92d366c6cd86cd8d9b06c3666ce169b36366c366c6cd8360d966ccd98b61aacd9c69606b4356aa6d46a5b38d2cd9b1b1b3870d56ac356aa4d0
  decide +kernel

theorem part_lrrrlrlrrlrlrrrl : start.l.r.r.r.l.r.l.r.r.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b8cdad0d70d5ac9369b619ce8d686e336b41ad2b66c6cd863556b4c0d5a36669b6361ccd93666cd81ad35a1b4d39ac2733a63671b61b36358399b1b38d86cd98e66cd80d731b39c1ad1d3730e71b1b3606b4d4e9b334072d34d726c0
  decide +kernel

theorem part_lrrrlrlrrlrlrrrr : start.l.r.r.r.l.r.l.r.r.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1ad3369a8d99b3619b366c3660db466e35a0d695b34d9b0c6ad643598e9a9b66686b66c366c3a6cd8d9b01b3a636669b363581cce4d9c6ce0d68d7273366c1ccce71b035a69d39981ad34d8366c6d19b3366c391b38ad9b1b36186ccd6335b31b30d6c6c66ccd9b0e41cab66c6cd86355b4e28d995b3636631cab66c6c506a6b71b0d9b1b0ecc73398d9b03666ce3706b6361b66c36731b36036cc6cd87366c6cd81ad9b0d9b0e9b36366c03671cd8738e70673636366c6cd8366c6d0738e70e6730cd9b1cd86cd8d9b06b63606e3639c6c366366736361b363660e71b8738e7066cd8d9b1b360d9b1b40366b46cd80
  decide +kernel

theorem part_lrrrlrlrrlrlrrr : start.l.r.r.r.l.r.l.r.r.l.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.l.r.r.l.r.l.r.r.r (by decide +kernel) part_lrrrlrlrrlrlrrrl part_lrrrlrlrrlrlrrrr

theorem part_lrrrlrlrrlrlrr : start.l.r.r.r.l.r.l.r.r.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.l.r.r.l.r.l.r.r (by decide +kernel) part_lrrrlrlrrlrlrrl part_lrrrlrlrrlrlrrr

theorem part_lrrrlrlrrlrlr : start.l.r.r.r.l.r.l.r.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.l.r.r.l.r.l.r (by decide +kernel) part_lrrrlrlrrlrlrl part_lrrrlrlrrlrlrr

theorem part_lrrrlrlrrlrl : start.l.r.r.r.l.r.l.r.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.r.l.r.r.l.r.l (by decide +kernel) part_lrrrlrlrrlrll part_lrrrlrlrrlrlr

theorem part_lrrrlrlrrlrrlll : start.l.r.r.r.l.r.l.r.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel
