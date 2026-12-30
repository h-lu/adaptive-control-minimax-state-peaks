module

public import PeakReview.Proofs.MixM1.Part0053

/-! Mixed root 1, leaves 1060334 through 1079834 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M1

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_rlrrllrrrlllllrr : start.r.l.r.r.l.l.r.r.r.l.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x6b535a35b346d685ad9b0db342758e8b6b4758435a6c758e8bad1d139974e20b5729ac6cd9b0d6cd0b59b361ad9b04db347585ad9a36b421ad36b47616d68eb09d38ba7104d9b1d32e9c4d7321ad35a9ad05ad3b1d1758e89ccba710d672b94d608
  decide +kernel

theorem part_rlrrllrrrlllllr : start.r.l.r.r.l.l.r.r.r.l.l.l.l.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.l.l.l.l.r (by decide +kernel) part_rlrrllrrrlllllrl part_rlrrllrrrlllllrr

theorem part_rlrrllrrrlllll : start.r.l.r.r.l.l.r.r.r.l.l.l.l.l.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.l.l.l.l (by decide +kernel) part_rlrrllrrrllllll part_rlrrllrrrlllllr

theorem part_rlrrllrrrllllrl : start.r.l.r.r.l.l.r.r.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1b3635a6b43669ad35a0b669ab9935a1ad35a6b4135a6b4d686b5a6c16b35a6b435b3608d6c9ad91b35cc86cd6a366d41ccbb193b1c5b668e88d9b634b66c6b610d9ab51b36a06b4d68d73a26b6435a6b46b9935b8839974e26b946b66366d0b66c6cd86b4d9b04da6d85acd9b0d6cd821ae535a36c716b63a2763b0b6cd1d68404
  decide +kernel

theorem part_rlrrllrrrllllrr : start.r.l.r.r.l.l.r.r.r.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x6b4da35a6b435a6c6b935a0b5a6b4738b6cc7584d9763a21ad363a7174e89ab9904d9b1b4da1b34d69b416cd8d7326b43669ad35a08d6c9ad1ae9c4d73886b64d7235cc9ae9c41b636c2d99b361b36366c139c5b366c366cd82366cd873616cd8d9b0d9b1b09ad98d6cc2d9b1b361b36366c10d6c716cd366c35b09d3a2d6cd86d9a11b632d9b1c9366cd86db05b36366c366c6d8206b4da35b26b435a6b46b64d68365b635b09ae9d11d3b0b666cd86ccd9b04e716cd98d9b36086cb6c7584e5d388db1ad85b36366c366c6cd8274e8b66cd86cd9b0404
  decide +kernel

theorem part_rlrrllrrrllllr : start.r.l.r.r.l.l.r.r.r.l.l.l.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.l.l.l.r (by decide +kernel) part_rlrrllrrrllllrl part_rlrrllrrrllllrr

theorem part_rlrrllrrrllll : start.r.l.r.r.l.l.r.r.r.l.l.l.l.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.l.l.l (by decide +kernel) part_rlrrllrrrlllll part_rlrrllrrrllllr

theorem part_rlrrllrrrlllrll : start.r.l.r.r.l.l.r.r.r.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b0b66c6cd86cd36135a6b1b5395d321b34d9b05b34d9cae9435a6cd82366c6c9b36366c6c1b3364d99b36304
  decide +kernel

theorem part_rlrrllrrrlllrlr : start.r.l.r.r.l.l.r.r.r.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x72bb1936b4716b66c3a2366cd8cb66c690d9ab51b360b95d29ad6c38b5b361d11b366c65b363486cd5a8d9b04e9d1758e89ccba711b36366c366c2d9b1b361ad361359b361ad9b05b34d9b0d66cd821ab9935a36c65ad8c9ad9a3a2d6cd86da105d63a2eb4744e9c5d388d9b1b361b4d85b36366c35a6c26cd366c359b360b669b361ad366c10e5729ab1b632d6c64d6cd86d85ad9b0db082366c6cd86cd8d86cd8cd9b186ce2b66c64d9b1b361b3616cd8d9b0db1b08d9b3632d9b1c90d9b362b66c646cd836715b3629b36366c366c2d9b1b361b3611b3633667226cd9b15b3632304
  decide +kernel

theorem part_rlrrllrrrlllrl : start.r.l.r.r.l.l.r.r.r.l.l.l.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.l.l.r.l (by decide +kernel) part_rlrrllrrrlllrll part_rlrrllrrrlllrlr

theorem part_rlrrllrrrlllrr : start.r.l.r.r.l.l.r.r.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1ad4d6c8d9ae64366b46cd82e574c9d8cb6cd1c46cdb196cd8d486cd6a366c135a6b46b9c4d6c86b4d68d6c9ad905ccba7135ca35b31b616cd366c369b609b4db0b59b361ad9b0435a9ad1ccb6c64ec745b668ec208d9b1b361b36361b36366c366c6c1ad935d388d9ab664366b646cd83715b36326cd9c36c2d9b1b361ad8d846cd9b196cd8d921b3665b3632366c04d9b1b361b363616cd8d9b0d9b1b09ad35a369ad4366c6cd682d69ad1b5357286cd8d9ad046cd8d9366c6cd8d8366c6c9b36366c6c08
  decide +kernel

theorem part_rlrrllrrrlllr : start.r.l.r.r.l.l.r.r.r.l.l.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.l.l.r (by decide +kernel) part_rlrrllrrrlllrl part_rlrrllrrrlllrr

theorem part_rlrrllrrrlll : start.r.l.r.r.l.l.r.r.r.l.l.l.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.l.l (by decide +kernel) part_rlrrllrrrllll part_rlrrllrrrlllr

theorem part_rlrrllrrrllr : start.r.l.r.r.l.l.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1d8e8ba71399732366c6b4d686b4d69ad05b34d5ca6b4359ad35a09ad35a6b435ad360b59ad361ad9a10e56a6b46b366b435b360b5b361b5a135b347585b5a3a20e65a9aa6b4e57326b50d9ad3582d6732e64d586b5a135ad361b5a16b5a3ac21ab535b347585d63a2758e8ba7103569ad1ad9b0dad0b5b346d6136b1d16d63a21ad35a3ac745d389d38b9906ad4dad1d85d63a2763a2e9c43574e2e539940
  decide +kernel

theorem part_rlrrllrrrll : start.r.l.r.r.l.l.r.r.r.l.l.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.l (by decide +kernel) part_rlrrllrrrlll part_rlrrllrrrllr

theorem part_rlrrllrrrlrllllll : start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_rlrrllrrrlrlllllrlll : start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1b36374c9b94366c6d360b729b1d8e2d9b361b66c13996d9b0eb421b36395d9a3b09aeb1d104d9b1b361ad366c16cd8d5d68e89ba710d9a6e64d8235e70ec26ec74478e2d9b1b361b36139c5ce366c366cd821b94dcc8d5b63278cb66cd86d841d9b0ed0b66c6cd86cd9b04ed8785ccd9b0d9b3608d9b1cd86d8cd9b06b6366c36c6cd8366c66cd8c1395b63b09e38b5b361d9b046d8ce6c6d8366c66ccd9b021bb1c4dca39c5ccd9b0d9b3609b2d9b361b66c10da9b4738b5b361b66c1356d9b0ecd820ec745b366c36cd8278e2d6cd8766c11ce366c366cd8366c66cd8c36c6cd87366c1b363366c609ccb6cd8766c1395d9b0ec2366cd86d9b06cd8cd9b1b3606d9b0dad8366c66cd8c104
  decide +kernel

theorem part_rlrrllrrrlrlllllrllrl : start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1bce1d84dd8ec23a745ce366c39c6cd82732e66cd86cd9b0435e70f309bb1d8474e8b9c6cd8738d9b04e7173366c366cd820d9b361b66c16cd8d9b0d9b1b3609b6c36d82d9b1b361b36366c11b36366c366c6cd8366c746cd8e835b1b361b6366c1b363366c609b66c3b382d9b1b361ce366c13b61da16cd8d9b0d9b3608d9b1b361b36366c1b3638d9b1b3606b6366c36c6cd8366c66cd8c10dd3a26e711b5b361ad9b036b66c373809ba744dce2365b366c366cd826b5b361b9c1079c3ce0d9b1b361b366c0ed87a1b363366cd80b9c6cd8738d9b06cd8cd9b186d8d9b0db1b360d9b36304f3876173366c366cd827638b66cd86d9b04738d9b0e66cd8366c66cd8c36c6cd86d366c1b363366c6082
  decide +kernel

theorem part_rlrrllrrrlrlllllrllrr : start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6cd8dd8ec26e9c4366c6e993728376389ba647670ec2e71b361b366c13b4785b366c35b36086e5363b1c5b366c36cd82738b6cd8766c10366c6e64da86cd8da6c1b94d8e9c6b66c3b360733676681366c72b6cd87984d758ec202
  decide +kernel

theorem part_rlrrllrrrlrlllllrllr : start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.l.l.r.l.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.l.l.r.l.l.r (by decide +kernel) part_rlrrllrrrlrlllllrllrl part_rlrrllrrrlrlllllrllrr

theorem part_rlrrllrrrlrlllllrll : start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.l.l.r.l.l.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.l.l.r.l.l (by decide +kernel) part_rlrrllrrrlrlllllrlll part_rlrrllrrrlrlllllrllr

theorem part_rlrrllrrrlrlllllrlr : start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x6cd9b0d9b360b66c6cd86cd8d9b04d6c6b616cd8d9b0d9b1b3608d9b1b361b36366c1b36374e26d90da6c6e9c4dcc81b3366c3666cd8366c6d4da1b3636a6d01366cd86cd9b05b36366c3669b3609ad8d6cc2d9a6cd86b366c11b36366c366c6cd8369b46ec761374e21b4d8dcc9ba7440d9b1b361b36366c1b3636c9b50d9b1b9936c808
  decide +kernel

theorem part_rlrrllrrrlrlllllrl : start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.l.l.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.l.l.r.l (by decide +kernel) part_rlrrllrrrlrlllllrll part_rlrrllrrrlrlllllrlr

theorem part_rlrrllrrrlrlllllrrll : start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1b368d9af14366c6cd82d9bb191b3572a1b36366c1366c6bb61c4dd8e886cd8da9ba6416ec71374e23b1c5b63636c276c3c2e66cd86cd9b0436a6c6ad4e56b6c3a208d9b1b361b36366c1b363366c6cd81ad4d5b6c3b08d9e2b66c64366e51b360da9b63b0b66c6cd846ce2d9989b356a304
  decide +kernel

theorem part_rlrrllrrrlrlllllrrlrl : start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd5cd8db08d9ab6714366d46cd8366cd8cb66c7246b4c6cd8c365b366c366cd826ad9b361ad9b046db0f0b66c6cd86cd84ed87b05b36366c366c6cd821ab9b1d84d96cd9b0db3608d5b3629ec3c2d9b1b361b36106cd8d9b0db1b0b66c6cd86cd8db04db1b361b6366c16cd8d9b0d9b1b3608d9b1b361ba3b0d9c1b36366c366c6cd8366c746cd8eb0139b196cd8d9c26d366c36d82d9b1b361b36366c11b636366c36666ce366082
  decide +kernel

theorem part_rlrrllrrrlrlllllrrlrr : start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1bb1c4dd388e65d8d8db09ccb99b361b366c10da9b51ab5356db0ec20bce1c5b366c36c278e2d9b361b66c11b3634b66c6cd84db1b361d366c16cd8d9b0d9b1b36086aec64e5766c3b08da9b63c2d9b1b36104da9b46ad6cd86d9b04d6e70f3821b3635766c3ce09af3876105cadb361d9c135766c3b08d9b361ad9b05b36366c366c6cd826d9b0dad82d9b1b361b36366c10de70ec26ec7446d9b0ed82d9b1b361ce366c13b61db05b36366c366cd8208
  decide +kernel

theorem part_rlrrllrrrlrlllllrrlr : start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.l.l.r.r.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.l.l.r.r.l.r (by decide +kernel) part_rlrrllrrrlrlllllrrlrl part_rlrrllrrrlrlllllrrlrr

theorem part_rlrrllrrrlrlllllrrl : start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.l.l.r.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.l.l.r.r.l (by decide +kernel) part_rlrrllrrrlrlllllrrll part_rlrrllrrrlrlllllrrlr

theorem part_rlrrllrrrlrlllllrrr : start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360b66c6e9936c86cd8da9b9904d99b361b38d9b05b36369b4366c6d3682366c6cd86cd8d9b06d4dcc8d9aec64366d46cd81b36366c366c6cd836c9b46b73876c135e70f3086d936a35e389af38798404d9b1b361b36366c16cd8d9b50d9b1b3609b36366c366c6cd82d9b1b64da1b36369b411b36366c366c6cd82d9b1b361b36366c1366c6cd86cd8d9b05b536c8da9aec784366d46cda820
  decide +kernel

theorem part_rlrrllrrrlrlllllrr : start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.l.l.r.r.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.l.l.r.r (by decide +kernel) part_rlrrllrrrlrlllllrrl part_rlrrllrrrlrlllllrrr

theorem part_rlrrllrrrlrlllllr : start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.l.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.l.l.r (by decide +kernel) part_rlrrllrrrlrlllllrl part_rlrrllrrrlrlllllrr

theorem part_rlrrllrrrlrlllll : start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.l.l.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.l.l (by decide +kernel) part_rlrrllrrrlrllllll part_rlrrllrrrlrlllllr

theorem part_rlrrllrrrlrllllr : start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x74e8b6b1d139974e2366cd86b366c16cd8da9b4366c6d3609ad98d6cc2d9a6cd86b366c10e574e26b51acd9b0d6cd82d69b361acd9b04d6cc75a16b66c35b3420dad1d616b668eb4274e8bac7446cd8de63b09bb1c4366c6e9937282da9b1d9c3b0b66cd86b66c13b4785ad9a36b421b363b1c5b5a3ac2732ea7441366c6e53686b4d9b05b363a71758e89cae9c43669ab94d821d38ba71395ca3669b94da1acd9b05b34e574c9ae50d69b3609acd9b0d6cd82d69b361ad9b040d729ad1b636c2d9b361ad9b04e716b663ac21ad363b1d16d68eb09d32e9d10732e9c4d6a359b361ad9b06b4d9b0d66cd81ad9b0dad0d6a6b6681359b1ad9a36b0b5b361b5a13ac745b5a3a202
  decide +kernel

theorem part_rlrrllrrrlrllll : start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.l.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.l (by decide +kernel) part_rlrrllrrrlrlllll part_rlrrllrrrlrllllr

theorem part_rlrrllrrrlrlllrll : start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_rlrrllrrrlrlllrlrllll : start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6e9d137388d96cd9b0d9b3609ad6cd86d9c10dd3a26e711b2d9b361b366c135ad9b0db3820dce1b9c16cd8d9b0d9b1b3609db0f60b66c6cd86cd8d9b04738d9b0e71b360d9b19b3630da6cd86d8d9b06cd8cd9b1826e70dce0b66c6cd86cd8d9b04ed87a16cd8d9b0d9b1b3608e71b361ce366c1b363366c6cd81b6366c36c6cd8366c66cd8c10db26d46b73879c13763b086d936a35b9c3ce09bce1d841d8ec399b361ce366c0e71b339c6cd80b66cd86cd9b06cd8cd9b186db0e6d8366cd8c13b1d85b36366c39c6cd8278e2e71b361b366c11b366c366cd8366c66cd8c39ad8736c1b363366c6082
  decide +kernel

theorem part_rlrrllrrrlrlllrlrlllr : start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.r.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1b3637326d90d9b1b9936c8379c3b09bb1d11e63b0b66c6cd86cd8d9b04f1e16ce366c399b36086ec71374a3cc761738d9b0d9b3609e3c2d9b361ad9b040d9b1b4da1b36369b41bb1c4dd3239c6cd9b0d9b360733666b66c04dca6c74e2d9b361b66c13996d9b0ecd8202
  decide +kernel

theorem part_rlrrllrrrlrlllrlrlll : start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.r.l.r.l.l.l.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.r.l.r.l.l.l (by decide +kernel) part_rlrrllrrrlrlllrlrllll part_rlrrllrrrlrlllrlrlllr

theorem part_rlrrllrrrlrlllrlrllr : start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x6cd8db26d0d9b1b64da0d763b09ba7446e35b361ad9b0366cd6cd809af3879c13763b08ec761738d9b0e71b3609ce2d9b361b366c10366c6d361b36369b06e7136c8e73b06e704dd8e89b9c46cd6cd86b66c0d9b35b36020b6c9b646bb1d84d73a21b9c4db235b9c373826bb1d841b36cd86b66c0d9b35b3602ec761b363366c61e3c366cd8c13b1d85ccd9b0e71b3609ce2d9b361b366c11b670d6cd8366c66cd8c36d86db06cd8cd9b1821b4da36c6d84da9b46e9d84dce88373b06e705ce366cc39c6cd826cdce1ad9b0366cdb380bb1d8738cd9b1878f0d9b38c104
  decide +kernel

theorem part_rlrrllrrrlrlllrlrll : start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.r.l.r.l.l.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.r.l.r.l.l (by decide +kernel) part_rlrrllrrrlrlllrlrlll part_rlrrllrrrlrlllrlrllr

theorem part_rlrrllrrrlrlllrlrlr : start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1ad8d6c2d9b1b361b36366c13a745b3366c3666cd82366c6cd86cd8d9b06cd8da6d0d9b1b4da06cd9b0d9b360d9b1b361b36366c04d6cc6b6616cd8d9b0d9b1b3609b636c2d99b361b3366c11b36366c366c6cd8366c6d4da1b3636c9b40d9b361b366c1b36369b0d9b1b4d808
  decide +kernel

theorem part_rlrrllrrrlrlllrlrl : start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.r.l.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.r.l.r.l (by decide +kernel) part_rlrrllrrrlrlllrlrll part_rlrrllrrrlrlllrlrlr

theorem part_rlrrllrrrlrlllrlrrllll : start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.r.l.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_rlrrllrrrlrlllrlrrlllrl : start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.r.l.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6b7386e704d79c3ce08ec7616cd8d9b0d9b1b3609e38b9c6cd8738d9b0435b9c373826bce1e704763c2d9b1b361b36366c13c71738d9b0e71b360839c6cd8738d9b05b36366c366c6cd8274d9b0e6b60b66c6cd86cd8d9b046cd8d9b0d9b1b360d9b19b3638366c6cd86cd8d9b06cd8cd9b182738d9b0e71b360b66c6cd86cd8d9b04e9b361cd6c16cd8d9b0d9b1b3608d9b1b361b6361b363a36c7381b36366c366c6cd8366c66cd8e810
  decide +kernel

theorem part_rlrrllrrrlrlllrlrrlllrr : start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.r.l.r.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1b2d9b361b61356cd9b0d6cd823c65b3636709db0f60b66c6cd86cd8d9b0435b6326ad9b361b611b53c65b36366c20db1b61cd85b36366c366c26d8d9b0db1b360b66c6cd86cd8d9b046cd8cd9b1b360d99ce1b33670272ad9b14db1b361cd85b36366c366c2366c66ce8d9c1a0
  decide +kernel

theorem part_rlrrllrrrlrlllrlrrlllr : start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.r.l.r.r.l.l.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.r.l.r.r.l.l.l.r (by decide +kernel) part_rlrrllrrrlrlllrlrrlllrl part_rlrrllrrrlrlllrlrrlllrr

theorem part_rlrrllrrrlrlllrlrrlll : start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.r.l.r.r.l.l.l.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.r.l.r.r.l.l.l (by decide +kernel) part_rlrrllrrrlrlllrlrrllll part_rlrrllrrrlrlllrlrrlllr

theorem part_rlrrllrrrlrlllrlrrllr : start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6e9c4dcc8d96cd9b0d6cd826b5b386e704374e26e646cb66cd86db04d6b66c373820b73879c16cd8d9b0e66cd827b0f42e71b361b366c11b38d9b0e71b360b66c6cd86cd8d9b04db1b361b6366c16cd8d9b0d9b1b360879c3b0b66cd86b66c13c716cd9b0db3608d9c6cd873616cd8d9b0db1b09b6366c366cd82d9b1b361b36366c104da9b46f387613763b086d4d8de70f309bb1d841763a2d9b361b66c139c5ad9b0ecd82366cd86cd9b05b36366c366c6cd826db0db60b66c6cd86cd8d9b04395b66c3b3826aecd87611b366c36cd82d9b1b361b36366c136d86db05b36366c366c6cd8208
  decide +kernel

theorem part_rlrrllrrrlrlllrlrrll : start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.r.l.r.r.l.l.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.r.l.r.r.l.l (by decide +kernel) part_rlrrllrrrlrlllrlrrlll part_rlrrllrrrlrlllrlrrllr

theorem part_rlrrllrrrlrlllrlrrlrll : start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.r.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_rlrrllrrrlrlllrlrrlrlrl : start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.r.l.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6bb1d84dd3a23716cd9b0d9b3609b2d6ce1ad9b0435e70f3826ec7611d8e8b9c6cd8738d9b04e716cd9b0e66cd820ec761b36366c366c6cd81e3b436719b36366c05b366c366cd8366c66cd8c39ad8735b06cd9b1826cd9b0d9b360b66c6cd86cd8d9b04db61b6c16cd8d9b0d9b1b3608d9b1b361b36366c1b363366c61b6366c36c6cd8366c66cd8c10
  decide +kernel

theorem part_rlrrllrrrlrlllrlrrlrlrr : start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.r.l.r.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1ab7386b66c135d8dce08ec761738d9b0d9b1b3609ce2d9b361ce366c10d5b366c35b3609adb386e70479c3c2d9b1b361b63613d1e16cd8d9b0d9b1b3608366cd86cd9b05b36366c366c6cd826db0db60b66c6cd86cd8d9b046cd8d9b0d9b1b360d9b19b3630db1b361b6366c1b363366c609ce366c39c6cd82d9b1b361b36366c1369b361d366c16cd8d9b0d9b1b3608d9b1b61b361b363366c1b36366c366c6cd8366c66cd8c10
  decide +kernel

theorem part_rlrrllrrrlrlllrlrrlrlr : start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.r.l.r.r.l.r.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.r.l.r.r.l.r.l.r (by decide +kernel) part_rlrrllrrrlrlllrlrrlrlrl part_rlrrllrrrlrlllrlrrlrlrr

theorem part_rlrrllrrrlrlllrlrrlrl : start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.r.l.r.r.l.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.r.l.r.r.l.r.l (by decide +kernel) part_rlrrllrrrlrlllrlrrlrll part_rlrrllrrrlrlllrlrrlrlr

theorem part_rlrrllrrrlrlllrlrrlrr : start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6d936a35b9c3ce09bce1e610db26d46b73879c1379c3cc20ec761738d9b0d9c6cd82738b66cd8738d9b046cd9b0d9b360b66c6cd86cd8d9b04db61cdb05b36366c366c6cd821d8ec2d9b1b361ce366c13c71738d9b0d9b3608e71b361b366c16cd8d9b0d9b1b3609cd6c39ad82d9b1b361b36366c10369b1bb1d84dd3a21b4d8dd8ec26e9d10738b66cd86cd9b04d96b66c35b3608ec6e61b36366c366c6cd81e3b4366c66cd8d9b0139c5b366c366cd826cb66cd86d9b046cd9b0d6cd82d9b1b361b36366c136d86db05b36366c366c6cd8202
  decide +kernel

theorem part_rlrrllrrrlrlllrlrrlr : start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.r.l.r.r.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.r.l.r.r.l.r (by decide +kernel) part_rlrrllrrrlrlllrlrrlrl part_rlrrllrrrlrlllrlrrlrr

theorem part_rlrrllrrrlrlllrlrrl : start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.r.l.r.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.r.l.r.r.l (by decide +kernel) part_rlrrllrrrlrlllrlrrll part_rlrrllrrrlrlllrlrrlr

theorem part_rlrrllrrrlrlllrlrrr : start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360b66c6d3686cd8da6d04d9b361b366c16cd8d9b0d9b1b3608d9b1b361b36366c1b5368d79c3cc26ec7610da9b46bce1e704dd8ec206cd8d9b0d9b1b360da6c6e9d137321b4d8dd3a26e6404d9b1b361b36366c16cd8da9b4366c6d936826cd9b0d9b360b66c6cd86cd8da6c11b36366c366c6cd836c9b46b738784d79c3cc21b536a378c9af387840d9b1b361b36366c1b4da3763b09ba744369b46ec761374e8808
  decide +kernel

theorem part_rlrrllrrrlrlllrlrr : start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.r.l.r.r.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.r.l.r.r (by decide +kernel) part_rlrrllrrrlrlllrlrrl part_rlrrllrrrlrlllrlrrr

theorem part_rlrrllrrrlrlllrlr : start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.r.l.r.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.r.l.r (by decide +kernel) part_rlrrllrrrlrlllrlrl part_rlrrllrrrlrlllrlrr

theorem part_rlrrllrrrlrlllrl : start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.r.l.ok :=
  Work.join start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.r.l (by decide +kernel) part_rlrrllrrrlrlllrll part_rlrrllrrrlrlllrlr

theorem part_rlrrllrrrlrlllrrl : start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_rlrrllrrrlrlllrrrl : start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1ae9d135ce23a745b366c366cd826cb5b1ad84365d389ae51d3a2d9b361b366c1365ad8d6cc20d6cd1b585ad9b0d6cd09d8e8b6b475846cd8d9b0d9b1b360dca6c6b5b361d9c0db3ce026cd8d5b66c3cc26bac7610366c6cd86cd366c1b36373b06e704d9b1ba70dcc209d8e8b6b4744e9974e2366c6cd86b4d9b06cd8d75a3b09ba710d9a6e9c4da81ad366c366cd83669b9349acd9b010
  decide +kernel

theorem part_rlrrllrrrlrlllrrrrll : start.r.l.r.r.l.l.r.r.r.l.r.l.l.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6cd9b0d6cd0b5a6cd86b66c135b347585ad9a36b42366c6bce1e613763b086cd8dd8e89bb1c416f31d84dd8e88db361d9b05b36366c39c6cd8276c3b42d9b1b361b366c10dd389b9479c3b0b99b361b366c13b4716cd9b0db360826cd8dce26d4366c6e53682dca6c763a2d9b361ad9b04f1c5ad9b0db3421b363a65b66c3ad09caeb474410
  decide +kernel
