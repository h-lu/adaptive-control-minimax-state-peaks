module

public import PeakReview.Proofs.MixM4.Part0094

/-! Mixed root 4, leaves 1866394 through 1885525 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrlllrlllrlrrrrlr : start.l.r.r.r.l.l.l.r.l.l.l.r.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1b363668d9b1b360d9b1b361ab66c0d9b1b336686b36366c6cd80d9b1b36366c1b34d8d9b1b3606cd9a6b0d99b3636680dacd1b4db0d9b41acd99b30e6c6e06cd8d9b0d6cd8366c6cd86b41b36366c36666b30d99b361b3336660d9b1b361b36366c1b36366c366c6cd8036b16b3665ca26cb6a4366c6cd86cb46b4e5c86ccd8d9b1b360d9a6cc6cd8d9b01b363668d9b1b360d9b1b361ad0d9b1b3636686cd8d9b1b3601ad9ac36d86c399acd61b360e9ad8da1d8db1c0dacd86cda36c1b35a6c39c6c1b36366c359ac356cd86ccd601b2da4d720
  decide +kernel

theorem part_lrrrlllrlllrlrrrrl : start.l.r.r.r.l.l.l.r.l.l.l.r.l.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.l.l.r.l.r.r.r.r.l (by decide +kernel) part_lrrrlllrlllrlrrrrll part_lrrrlllrlllrlrrrrlr

theorem part_lrrrlllrlllrlrrrrr : start.l.r.r.r.l.l.l.r.l.l.l.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x73670ec730d6c6ccd986cd8db30366c6cd86b66c1b36366c35a86cd8d99b30d9b1b3366036c6d8d86ce70d9c1b93986d9a366b61b60d9b361b6360f387390365b526b90f1b386d8e47361d8dc6c36c6ce0d99b31b34d9b06ccd98d81b363936718e726cc366cd86cd86cdb0d9c1cd9c3b1cc06b935a0db1cda1b1b6366b60d86cd636366c371b60d66b1b6686ccd98d86d8db01b358d66b435a6cd606cd9b0d9b0d8d9b361b4d66b06e0da6d8db0734db1b36c035b1b3586b40
  decide +kernel

theorem part_lrrrlllrlllrlrrrr : start.l.r.r.r.l.l.l.r.l.l.l.r.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.l.l.r.l.r.r.r.r (by decide +kernel) part_lrrrlllrlllrlrrrrl part_lrrrlllrlllrlrrrrr

theorem part_lrrrlllrlllrlrrr : start.l.r.r.r.l.l.l.r.l.l.l.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.l.l.r.l.r.r.r (by decide +kernel) part_lrrrlllrlllrlrrrl part_lrrrlllrlllrlrrrr

theorem part_lrrrlllrlllrlrr : start.l.r.r.r.l.l.l.r.l.l.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.l.l.r.l.r.r (by decide +kernel) part_lrrrlllrlllrlrrl part_lrrrlllrlllrlrrr

theorem part_lrrrlllrlllrlr : start.l.r.r.r.l.l.l.r.l.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.l.l.r.l.r (by decide +kernel) part_lrrrlllrlllrlrl part_lrrrlllrlllrlrr

theorem part_lrrrlllrlllrl : start.l.r.r.r.l.l.l.r.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.l.l.r.l (by decide +kernel) part_lrrrlllrlllrll part_lrrrlllrlllrlr

theorem part_lrrrlllrlllrrl : start.l.r.r.r.l.l.l.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b366c34d9acd613669b361b1b668d835b1b33661b631b363666cc391b36366c35b360d9b1b361ad0359ac6ccd985b3366359b309e2db11b33663669b3436c4d99b31b34d9b07239b46736882d9ad866cd9b09ad1b4d66cc3935b1b336618e5c86cd98db0b6c7139723666cc6cd366c16b366366cd09b62db104
  decide +kernel

theorem part_lrrrlllrlllrrrl : start.l.r.r.r.l.l.l.r.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6b6366c369ad82e6b61b84d9b1b361b36366c16b4d9b0d9ad08d9b1ad3686cd8d69ac1a6cd8d9b0d69b3609b36366c366c6cd8369c366c6cd86cd8d9b0720db471729b366c36c2db1c46b6359b0d6d0b5a6d1366c6cd86b6366c16b4d9b0e6d082
  decide +kernel

theorem part_lrrrlllrlllrrrr : start.l.r.r.r.l.l.l.r.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6b36399a6c366c6b35a0e9366c6b361b36366c1a366738c6cd8d9b06d8c6cd3668d9b1b360e439a731b1ce6371a35a6d986cd8d81ce33535a35b1cc6ce31b3906b4da1cb4d8e726cc6c359ac732d399a0d69c1cd8ce6e1a366c6ce7035a6b3586da0d9b1b636c361b36367360735a380d9b1b361b4d9b05b4d9b0db426cd8d9b0d9b1b360b66c6cd86d366c11acd68d9c66a6e2d4359b1ad356839366c6b4d61ad8d66c1366c6d361b36359b0726cd8d66c366c6cd8302
  decide +kernel

theorem part_lrrrlllrlllrrr : start.l.r.r.r.l.l.l.r.l.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.l.l.r.r.r (by decide +kernel) part_lrrrlllrlllrrrl part_lrrrlllrlllrrrr

theorem part_lrrrlllrlllrr : start.l.r.r.r.l.l.l.r.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.l.l.r.r (by decide +kernel) part_lrrrlllrlllrrl part_lrrrlllrlllrrr

theorem part_lrrrlllrlllr : start.l.r.r.r.l.l.l.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.l.l.r (by decide +kernel) part_lrrrlllrlllrl part_lrrrlllrlllrr

theorem part_lrrrlllrlll : start.l.r.r.r.l.l.l.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.l.l (by decide +kernel) part_lrrrlllrllll part_lrrrlllrlllr

theorem part_lrrrlllrllrlll : start.l.r.r.r.l.l.l.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6b59b33661ab64d9a6cd819bb1b619d8db0c35a6cd8d9b030e5d89b91acd98e6cd0d66cc6e0e70d99b26cd8d9b06ccd98e6cd81b80
  decide +kernel

theorem part_lrrrlllrllrllrl : start.l.r.r.r.l.l.l.r.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1f166c36ccd91b36399cc366c6d3606ce6b0d6c6cd87635b01d99b31b36366c0eb366366cd01d4e9c7387670f30db1b36c06cd398d9a6b1e6380dacd46cd8e9b1ce0d66c6ad39a0365a733639b1b361b0738ce718d9b1cce7006cd8d9b0e9ad835b1b361ad0e9d87a1ae8e836cb661b36366c369b3606b4d6cc359b361b6039c6c6e31cd3639c7381ad358d5a6b360d9b1acd681ad8e71b0ec6cb60d6c6b35a1ad90765a366c738e61b36359cc0db33661b36366c366c6cd800
  decide +kernel

theorem part_lrrrlllrllrllrrll : start.l.r.r.r.l.l.l.r.l.l.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1b339d86399b1ce360d66b1acd8d9b06cd8d69ad0366c6e31b36399b06cd8d69ac369b3580ea6cd8e71b0d9b1acd81d96c8d9b1b361b36366c03c59d8e8d8f8761b81b38e6399a3c738734369b1b6361b36367074db1b83b1b360359a6ccd872b356366c6ce1ce39806cce74639c6e1d8e8d8359a6cd86ce398e66371cc6cd06b4d68d5a6ccd01d2e71e36c1e63b0e7606cd363669ac7380f38b473363a71b636c0d9b1b34e600
  decide +kernel

theorem part_lrrrlllrllrllrrlr : start.l.r.r.r.l.l.l.r.l.l.r.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1d4e71b636c1e63a3b1b606b36366c7380eccf11b3639c6d8db0366c6b4d80d6d8db0cec6d861b2d366c6cd80d9b33586cd8db3073a1b59ac366ccd9838766c6d83a6d8d83b387983b35b0e6c1cdb1b81acd99b30d9b1b66807670f30db1b60d9a6d986cd8d874ec0e7619b36366c366c6cd81cd9ad1b60e9b6360ed8d87670079d8673a235b636c33b1b6180
  decide +kernel

theorem part_lrrrlllrllrllrrl : start.l.r.r.r.l.l.l.r.l.l.r.l.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.l.r.l.l.r.r.l (by decide +kernel) part_lrrrlllrllrllrrll part_lrrrlllrllrllrrlr

theorem part_lrrrlllrllrllrrr : start.l.r.r.r.l.l.l.r.l.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x73ac8c
  decide +kernel

theorem part_lrrrlllrllrllrr : start.l.r.r.r.l.l.l.r.l.l.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.l.r.l.l.r.r (by decide +kernel) part_lrrrlllrllrllrrl part_lrrrlllrllrllrrr

theorem part_lrrrlllrllrllr : start.l.r.r.r.l.l.l.r.l.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.l.r.l.l.r (by decide +kernel) part_lrrrlllrllrllrl part_lrrrlllrllrllrr

theorem part_lrrrlllrllrll : start.l.r.r.r.l.l.l.r.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.l.r.l.l (by decide +kernel) part_lrrrlllrllrlll part_lrrrlllrllrllr

theorem part_lrrrlllrllrlr : start.l.r.r.r.l.l.l.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x7ca3b2d91b36366c35b1b3606ae6cc366c6cd8735b01d66cc6b5a0eb58da075366c738d86cd8d66c0db33646cd8d9b0d9b1b360365a6cd8d9b06ccd98d9b1b3601ad8d9b0f60e6d1c3d1788eb646cd9b0db06da36c703666cc6cd8d9b06cd8d9b0da6b606b6366c3a6b60da6cd86d81d4d9b1b361b36366c0ecb646cd8d9b0d9ad800f9ad8782ecd636c1da7035acd986cd8d9b0d6c6cd81ce9ad87a07666cc6cd9b03b358db00f9275b0bb44b6d46cd9a3706cdb1c00dc99d9c3c8d35a6ccd986cd637061d8ec3397623cc71b1da70f30e700
  decide +kernel

theorem part_lrrrlllrllrl : start.l.r.r.r.l.l.l.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.l.r.l (by decide +kernel) part_lrrrlllrllrll part_lrrrlllrllrlr

theorem part_lrrrlllrllrr : start.l.r.r.r.l.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6bb13c35b1b47339c1d86cd9b0e9d836cd81b366c7336c60e35b1b4738e70766038dad8d6866ccd9b3838762dad8d6861cd99b361b366c0ed9b03cb9c3c87666b580d9b1ccd8763b06d9b07666cd86cd983ad9ac01d836ec6d8673a2359ccd8db1ad860ce56e5d8c6e43073b138d6c6d1ce39c1b661cce66c3b1ce0db3635a06cdb1c6d8e1d8cdb1c0e39731b91d8e366c71b06da603a0
  decide +kernel

theorem part_lrrrlllrllr : start.l.r.r.r.l.l.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.l.r (by decide +kernel) part_lrrrlllrllrl part_lrrrlllrllrr

theorem part_lrrrlllrll : start.l.r.r.r.l.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.l (by decide +kernel) part_lrrrlllrlll part_lrrrlllrllr

theorem part_lrrrlllrlrllllll : start.l.r.r.r.l.l.l.r.l.r.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlllrlrlllllrl : start.l.r.r.r.l.l.l.r.l.r.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1b363569ad0d9b1acd82d9b1acd86cd8d9b04d9b1b361b36366c1c9b36366c366c6cd823671a738c734e61ad8d9b0d9c366c6d61cc3b1b631b63981ccb53568d996ce26ccd39c41b68c732d35a36c6d8726d38c76393c60d69ac738b94e65a8391ad366c7360e69cc6cd98d8d9ac6c0d69ad1b34e63668369b361c366c6cd36c6c6cd81b36365a6b41b68c0
  decide +kernel

theorem part_lrrrlllrlrlllllrr : start.l.r.r.r.l.l.l.r.l.r.l.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1b371e0da6d8db035a6c6ce4d8366cd878366c6cdb1b606cd8d69b06da30d99ce346cd8d9ce0735b0e1b339c6366c6cd83c43666cd1b1b3366361cd9ac39b3606cd8d9b0d9b1b360d9a6cd86d9b036c6ccd986d8d66cc073939a3668ec6d8e1b639c1b36366c36366c6cd86c06cd635a6ce2e50d6c6cd81b34e6cd8736c0d9a6cd86c6cd366c361b4d66cc366b366039a731ad1d8d9c36c72366c0d9b1ad3561cd6c07366c39b60e636c6ccd9a1b6359b306e3c0d69cdac39b06cd8d9b0d8db361b0d9ac6ccd9a1b6359b300d9b1acd61cd9b036d86d86c6cd9b30d9b35839c1b36c6d835a6cdb30d9b01b4d9b0ed00
  decide +kernel

theorem part_lrrrlllrlrlllllr : start.l.r.r.r.l.l.l.r.l.r.l.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.l.l.l.l.l.r (by decide +kernel) part_lrrrlllrlrlllllrl part_lrrrlllrlrlllllrr

theorem part_lrrrlllrlrlllll : start.l.r.r.r.l.l.l.r.l.r.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.l.l.l.l.l (by decide +kernel) part_lrrrlllrlrllllll part_lrrrlllrlrlllllr

theorem part_lrrrlllrlrllllrl : start.l.r.r.r.l.l.l.r.l.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlllrlrllllrrl : start.l.r.r.r.l.l.l.r.l.r.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6ad35a359b0d934d69ac6ccd4d9a1b36365b21a366cdb06b1b26e26cd8d9cd8db0366c6ad0f10d9b361ad1b8d686b4d98db306ad49ce26b4d9a6cd83669b334359366c60
  decide +kernel

theorem part_lrrrlllrlrllllrrrl : start.l.r.r.r.l.l.l.r.l.r.l.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6cd8d8d9366cd86d83671b26cd6366c0d9b1b26ccd8d90d9a6d13566ad46cad991b2366c6c6cd8d86cd6366c366c6cd81b36366c366c366cd86b60d99b346cd8d86ccd98d9b1b3601b6398db1c8e6730da6e31b66c36c706cd8d36c6d01b358d69b32e50da6cd80d66c6c9b366366c1b36e06ccd8d936686d8d366c689b358d5a8e46cd6366c36c6cd836c6e0d99b361b36361b33668d9b3606cd9b30e6cd603669b3636366c6c1b3634db1b0d9b1b26cd8db00d9b1ad3568735b00
  decide +kernel

theorem part_lrrrlllrlrllllrrrr : start.l.r.r.r.l.l.l.r.l.r.l.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6cd636366b1b0db1b60d99b31b361b336636cd81b639cd80d9a6c6e363ac0d9b1ab395a1b4d8366b1b1b361b636c1b3366363666cc6c36d86db01b34d8e69cc6d06b6366c36d036c6d86c7398e6cd839c1b36c6d8366c69b6361b4e6e01ad8d9b0dc1b8f0d8e6d86db06c366e3c1ace6d61b6039ad8780
  decide +kernel

theorem part_lrrrlllrlrllllrrr : start.l.r.r.r.l.l.l.r.l.r.l.l.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.l.l.l.l.r.r.r (by decide +kernel) part_lrrrlllrlrllllrrrl part_lrrrlllrlrllllrrrr

theorem part_lrrrlllrlrllllrr : start.l.r.r.r.l.l.l.r.l.r.l.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.l.l.l.l.r.r (by decide +kernel) part_lrrrlllrlrllllrrl part_lrrrlllrlrllllrrr

theorem part_lrrrlllrlrllllr : start.l.r.r.r.l.l.l.r.l.r.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.l.l.l.l.r (by decide +kernel) part_lrrrlllrlrllllrl part_lrrrlllrlrllllrr

theorem part_lrrrlllrlrllll : start.l.r.r.r.l.l.l.r.l.r.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.l.l.l.l (by decide +kernel) part_lrrrlllrlrlllll part_lrrrlllrlrllllr

theorem part_lrrrlllrlrlllrll : start.l.r.r.r.l.l.l.r.l.r.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlllrlrlllrlrl : start.l.r.r.r.l.l.l.r.l.r.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1ad35a35a6b4365b3622d96cd89ad9135a6b1ccb535686cd8d69ad05ad3635a6b435b1acd608e55aa72ae546cd9b0e2cdb1c5366cd86c59ad638b06cd8e3569ac6d819ab4d568dc6572a6d8e2b950d9b16cd8e826d8db0b6c7136c6c66ce2366c6cd86b4d866b4d9b0d9b360c6cd8d9b0d9b0cd9b361b35a1835a732d46ad4cd996d8e20e4d9c5a732d46cd9b0d8b665366b46d866d8d886b4d68d569b38b41a0
  decide +kernel

theorem part_lrrrlllrlrlllrlrrll : start.l.r.r.r.l.l.l.r.l.r.l.l.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1b66c366cd86c366b3586d68d839b63878e60d6ccd986cd8d9b0d9b3606b4d99b30d69b361b076366cd86d83b46d8e0359b346cd9b06cc6cd9b0d6c31b366b0db1c366d87306cd8d9b0d9b1b360d9b0d9b1b361b36366c1b360d9b33661ad366c361b3666cc366cd86c0359ac6b4d68735b0366cd986ce1ad35ac39c1ce63c686cd99b30d9b1b361b0d69b33661b360ec6d68db06d8db1c06b636c336c6c4d9b1a6ce30d9b1b361ad366c19b34d9b0d9b360c6d366cc3670d9b1ad61b3806d366b436c0
  decide +kernel

theorem part_lrrrlllrlrlllrlrrlr : start.l.r.r.r.l.l.l.r.l.r.l.l.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1b36366c366c6cd834d9b1b361b36366c18d99b31b36366c1b361b34d9a366c6cd8366c0d9b1b361b36366c1b8cc6cd8d9b0d9b1b360e586ccd98d9b1b360d6c9b43669b346cd8d9b06d360366c6cd86c66b58e29b36366c366cd83359b361b35a186cd8d9b0db360cd9b1b361b366c16366c6cd86cd8d9b069b36366c366c6cd83035c9b4366c6cd86b6366c19ad8d9b0dad831b36366c359b360cd9a6cd86cd9b061b36366c366c6cd835366c6cd86cd8d9b068d9b1b361b36366c1b361b36366c366c6cd83506d8e2b95366cd1b616d328d9a6cd86d859b366c370b1b36366c366c6cd83366c6cd86d9b0606b4e0
  decide +kernel

theorem part_lrrrlllrlrlllrlrrl : start.l.r.r.r.l.l.l.r.l.r.l.l.l.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.l.l.l.r.l.r.r.l (by decide +kernel) part_lrrrlllrlrlllrlrrll part_lrrrlllrlrlllrlrrlr

theorem part_lrrrlllrlrlllrlrrr : start.l.r.r.r.l.l.l.r.l.r.l.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6b6368b6c6c4db1b19b388d9b1b361b366c19acd9b0d9b3431acd98d9b34366366cc6b6183569ccb51b32b9536c6d16d8e20e936716a738b991b35a36c2d994d6c6d866d8d886b4d5a355a9b38b5068dc67326cd1b5b0d9c366d8730e69cc1ab4d5a36c6c66ce2738ce6606da31ccb535a366c69b38c7339835a6b1ccb53568390
  decide +kernel

theorem part_lrrrlllrlrlllrlrr : start.l.r.r.r.l.l.l.r.l.r.l.l.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.l.l.l.r.l.r.r (by decide +kernel) part_lrrrlllrlrlllrlrrl part_lrrrlllrlrlllrlrrr

theorem part_lrrrlllrlrlllrlr : start.l.r.r.r.l.l.l.r.l.r.l.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.l.l.l.r.l.r (by decide +kernel) part_lrrrlllrlrlllrlrl part_lrrrlllrlrlllrlrr

theorem part_lrrrlllrlrlllrl : start.l.r.r.r.l.l.l.r.l.r.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.l.l.l.r.l (by decide +kernel) part_lrrrlllrlrlllrll part_lrrrlllrlrlllrlr

theorem part_lrrrlllrlrlllrrl : start.l.r.r.r.l.l.l.r.l.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlllrlrlllrrrl : start.l.r.r.r.l.l.l.r.l.r.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6cb56a355b3235a4b65ab46b2d9c5ce21ad4d684d5a9ab51b32d51b496b4d68d99732732e6435a6c6b64235c966cd8cd9b1b0c6ccb366c6986b49a6cd8cdb1b0cd999b6361ac366c699b3634d90d6a4d0
  decide +kernel

theorem part_lrrrlllrlrlllrrrrll : start.l.r.r.r.l.l.l.r.l.r.l.l.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1b4d9b18d6b3586cd9b0dc0d9b1a6cd8d683599ac6cc9b36350d666c9b631b366c61365ad1ab46c8db361b366c36c1b366b0db46c1cdc70f1cc1b666cc366c6cd86cd8366ccd986b4d9b0d9b60366cd86ad61b3635ac06ccd98d9b1b0d9c3666cc6cd9b06ce0db346cdb0d86d9b0db1c0d99b1b26ccd98d9b06d8d366c1b4db360d9b1c9b3636c01b2da365ad0da6b40
  decide +kernel

theorem part_lrrrlllrlrlllrrrrlr : start.l.r.r.r.l.l.l.r.l.r.l.l.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1b3636364d9a366c6cd86cd8d86d360d66c9b6363646cd366c6cd8366c6c0d9b1b31b26b4d1ad935a6b1b20d9b1b266cd8d93644d6c9b46366c6cd86cd8d9b06cd86cd8d9b0d9b1b360d1b36366c6cd8366c6c3666cc6cd8d9b06d8d81b36366e0d9b1b0d731b4366c6ce706cd8d9b06b9360d669b36366c1b356c8da1b3366366c6cd8366b46d01b6366c366c336c6d86d86366c6cd86cd8d866cd8d9b0da6cd830d9b1b26cd8d9b06b1b36364d9b1b360d6681b4db236c0
  decide +kernel

theorem part_lrrrlllrlrlllrrrrl : start.l.r.r.r.l.l.l.r.l.r.l.l.l.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.l.l.l.r.r.r.r.l (by decide +kernel) part_lrrrlllrlrlllrrrrll part_lrrrlllrlrlllrrrrlr

theorem part_lrrrlllrlrlllrrrrr : start.l.r.r.r.l.l.l.r.l.r.l.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1b36366c359b360d98d9a6cd86cd9b072366cd986d8e1b36366b0d9c0d9b1b361b36361b361b36366c366c6cd836706cd99b0d9b1b61b60d9b1b34d9a1b366c360366c6c5b63689b3636336c6c46cd8d366c6cd834d9b1a6cd8db06b039ad618d9b361b3619b35a36c31b358db0e4d6c6d8686cd8d9b0d9b1b360d9c366c6cd86cd366c18d66c6cd8d9b06d68d86ccd98d66cd836701b6362d9c4da717388d66cd86d9a16cd9b0d89b366c366b0cd9ad1b6106d8c36c6e386d8e61b4d86d366d18db361b63839cc73906d8d34db1b18d9a6e30d99a6cd8da1ab91b36c365cc06b635a6c3706d8e636c68d9b0db1b6361b66c36c707398e6836717326e33646cd98db0e4d6c6d868db61cc6d8d0366cd8780
  decide +kernel

theorem part_lrrrlllrlrlllrrrr : start.l.r.r.r.l.l.l.r.l.r.l.l.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.l.l.l.r.r.r.r (by decide +kernel) part_lrrrlllrlrlllrrrrl part_lrrrlllrlrlllrrrrr

theorem part_lrrrlllrlrlllrrr : start.l.r.r.r.l.l.l.r.l.r.l.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.l.l.l.r.r.r (by decide +kernel) part_lrrrlllrlrlllrrrl part_lrrrlllrlrlllrrrr

theorem part_lrrrlllrlrlllrr : start.l.r.r.r.l.l.l.r.l.r.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.l.l.l.r.r (by decide +kernel) part_lrrrlllrlrlllrrl part_lrrrlllrlrlllrrr

theorem part_lrrrlllrlrlllr : start.l.r.r.r.l.l.l.r.l.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.l.l.l.r (by decide +kernel) part_lrrrlllrlrlllrl part_lrrrlllrlrlllrr

theorem part_lrrrlllrlrlll : start.l.r.r.r.l.l.l.r.l.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.l.l.l (by decide +kernel) part_lrrrlllrlrllll part_lrrrlllrlrlllr

theorem part_lrrrlllrlrllrl : start.l.r.r.r.l.l.l.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360d366c6cd86cd8d9b04d6c6ccd98726d8d99b308d9ce1b36366c39c1b3635a6c1cd6c386ce70d9ce0d9b1acd83c46ccd98d9b1b39836d18d99b31b36366c1c8366c6cd86b6366c16cd8d9b0e6b609b36366c366c6cd82d9a6cd86b4d9b046cd8d69ac366c6c2d9b1b361b36366c1366c6ce781b36361a6cd8d9b0d9b1b36082d9b1b361b36366c16cd8d9b0d69b3609b359b30b66cd9846cd8d9ce0d9b1b360e4d9b1b361b36366c1366b1b33668726cd63666cc21b4d9b0dc2db471359b346d685b58d88d9b1b361ad8d9b05b36366c39ad826cd8d9b0d9b1b360b66c6cd86b366c104
  decide +kernel

theorem part_lrrrlllrlrllrr : start.l.r.r.r.l.l.l.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1b3635a6b4366c6cd82d9b1ad361ad8d66c1366c6b361b36366c16cd8d9b0d9b1b3608e71732732d46cd8db0cdb1b1369b469b636306ad35a3671732732e641a6ad4d5a369c5b389b38b990d69ac72b4d5a09cb4d68e69e31b3435a6b1ccb5396a0f135a6b1b3364d686cd8d69ad0720d9ad8785b68c9b36366c39b42da6cd86e11ad3635a6b4369ad0b66c6b4da1ada1366c6b4d686cd8d85b36359b0db1b36082d9b1b4d8735b05b4d6c3c26cd8d9b0d6c6cd82d9b1b361cd6c11ad358e65cc9ccb50d66c6b4d682d66c6b4d686b6359ad04d9b1ab4d686cd8d66c16cd8d66c366c6cd821cacdb471728da6cd61d16d326cd8d9b0e6b60b69b361e104
  decide +kernel

theorem part_lrrrlllrlrllr : start.l.r.r.r.l.l.l.r.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.l.l.r (by decide +kernel) part_lrrrlllrlrllrl part_lrrrlllrlrllrr

theorem part_lrrrlllrlrll : start.l.r.r.r.l.l.l.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.l.l (by decide +kernel) part_lrrrlllrlrlll part_lrrrlllrlrllr

theorem part_lrrrlllrlrlrllll : start.l.r.r.r.l.l.l.r.l.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlllrlrlrlllrlll : start.l.r.r.r.l.l.l.r.l.r.l.r.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1b33668d9b1b360d66cc6d9b036d1da0cd9a6cd1b36366c16ccd98d9b1b3609b365b22d6ad443669b361b1b33668d86d359b30d9b35819b36366c368d9b1b361b4365a9b33661ab4d99b3034366c6d986d8d878e16ccd98d9b1b360d99ac6d9a0ec70c6b36636366c36c6e0b669b361b1b66c361b359b2366b5060
  decide +kernel

theorem part_lrrrlllrlrlrlllrllr : start.l.r.r.r.l.l.l.r.l.r.l.r.l.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1b33668d9b1b360d99b346cd8d9b0366cd61cd9b0366c6cd86cd8d9b06cd8d9b0d9b1b3606cd63666cd0d9b1acd980e69cc6ccd9a36cd83666cc6c1b36366c365b235b361ad90d9b1b361b36366c1b36366c366c6cd80359ad1ad35686d359ac0d99b31b66c1b3366361cdb0e6d81b34d9b0d9b1b360d9a6cd86cd8d9b036c6b3661b6359b301cce4d99b31b1b66360ec731b6346cd366c36cd83669b361b01ad8d69ad0dad80
  decide +kernel

theorem part_lrrrlllrlrlrlllrll : start.l.r.r.r.l.l.l.r.l.r.l.r.l.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.l.r.l.l.l.r.l.l (by decide +kernel) part_lrrrlllrlrlrlllrlll part_lrrrlllrlrlrlllrllr

theorem part_lrrrlllrlrlrlllrlr : start.l.r.r.r.l.l.l.r.l.r.l.r.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x7366c39b60d8d9acd986cd66cc1ce0d9cd8e6c1ad366b3661b360369b361b68366c6cd86c6cdb30d9b0e706cd8d69b36366c06d68e0d99ce346d8db0d8d9b587361cc1b5a386ccd98d9a73639b0d8390
  decide +kernel

theorem part_lrrrlllrlrlrlllrl : start.l.r.r.r.l.l.l.r.l.r.l.r.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.l.r.l.l.l.r.l (by decide +kernel) part_lrrrlllrlrlrlllrll part_lrrrlllrlrlrlllrlr

theorem part_lrrrlllrlrlrlllrrll : start.l.r.r.r.l.l.l.r.l.r.l.r.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1b58bb13636b16d89b0d69b336616b4d99b309d2e46b4d99b30b5a6ccd984e9720e9726c74b9361b366b0b66cd44d6366ccd616cd5a89ac0
  decide +kernel
