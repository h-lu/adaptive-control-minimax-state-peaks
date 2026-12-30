module

public import PeakReview.Proofs.MixM4.Part0054

/-! Mixed root 4, leaves 1080377 through 1099883 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrrrlrrlrrlrrrrllrrrrrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.l.l.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6b4da369d0d69b46b4e839b31b616b66c4d6c87638d9b0b9b3986d843a675386b4d68d69b435a6b46b4d680d96c9b2d91b2d935b21ae4d68d96c9ad90398d69b46b4db21ad35a35a6d06cd8d6a6d435a6b36072d9ad3684d6d2396cda6d09b362d90e5b36c7609adb11cb66b63684d6d88366c6ab5355a86cd8d5a9ab501b5a3a8d6b46d60d9b361b66c0d726b46b62e4d686b64d68d6c9b2d06cd8d5a6ad0d9b3601e70e0
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrrllrrrrrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.l.l.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6b4da35a76435a6b46b4da0d9b361b35a0d6cd26b646b9b135c8736636c2e5b39c26b641b366c366cd80dac751ad68dac1b6361ad35a35a6b435a6b46b4d68366b46cd80d8d969b4734ec1ad35a365a6db106cd8da9b4366c6d36819cb9ada135c8d6c9ad8b4365b4d6c6b609adb11b2d9acd6c135b20d59ab1b8ad3715a1b36355a9aad409b5a3b30d6b46d960d99b361ad9b02d69ad1b62d36d21ad935a35a6b41ad359b0d69ab35810
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrrllrrrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.l.l.r.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.l.l.r.r.r.r.r.l (by decide +kernel) part_llrlrrrlrrlrrlrrrrllrrrrrll part_llrlrrrlrrlrrlrrrrllrrrrrlr

theorem part_llrlrrrlrrlrrlrrrrllrrrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.l.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1acd68d9b1b60ba674c6d3a3a61b36366c1366c5b34d9b0d9b1b608d6c6d86b635b05d3398e99d30d69b361b366c09ad8b6c4d6b62366c6b61b36366c10d66cd1b636c16d38e98d69d1d38366c6cd826ce70b669d3361b63b046b358d9b1b360ba674c6d3a3a61b366c366cd81367316cd366c366c6cd820
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrrllrrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.l.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.l.l.r.r.r.r.r (by decide +kernel) part_llrlrrrlrrlrrlrrrrllrrrrrl part_llrlrrrlrrlrrlrrrrllrrrrrr

theorem part_llrlrrrlrrlrrlrrrrllrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.l.l.r.r.r.r (by decide +kernel) part_llrlrrrlrrlrrlrrrrllrrrrl part_llrlrrrlrrlrrlrrrrllrrrrr

theorem part_llrlrrrlrrlrrlrrrrllrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.l.l.r.r.r (by decide +kernel) part_llrlrrrlrrlrrlrrrrllrrrl part_llrlrrrlrrlrrlrrrrllrrrr

theorem part_llrlrrrlrrlrrlrrrrllrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.l.l.r.r (by decide +kernel) part_llrlrrrlrrlrrlrrrrllrrl part_llrlrrrlrrlrrlrrrrllrrr

theorem part_llrlrrrlrrlrrlrrrrllr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.l.l.r (by decide +kernel) part_llrlrrrlrrlrrlrrrrllrl part_llrlrrrlrrlrrlrrrrllrr

theorem part_llrlrrrlrrlrrlrrrrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.l.l (by decide +kernel) part_llrlrrrlrrlrrlrrrrlll part_llrlrrrlrrlrrlrrrrllr

theorem part_llrlrrrlrrlrrlrrrrlrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1ad368d69d90d69b46d3a0db18d5acd6349ad991ad9a4d9b16c86b59ab18db22d6cc9ad41b39c366c0da7474c74e3a61a6b5365a366c5a6b66c435a9ad1ad3568366c6b6034d69d91b64e86d3a3a741cc5ad9b1366c5b2366c5b3989ad2d9b10d6cc9ad46b64d65a0d9ce1b3609d38e98e99cc34b66c5a6cb46cb66c4db4d886b4d68d969ad9b106cd8d6c10
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrrlrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1acb4d6cd88d96cd89b5b10d69ad1ab4d6cc8366c70b696b3668e626cd8b6691b362d6b1b3636c1366c5ce621b2d69b346c4d6d32365ab58ec626cd8b9a41ce366c36738135b362751d9386d3a36c9d06c5b362d9366c5a369b16d26cb66c435b29b362d1b362d9365a0d9b1b3608d96cd89b66c46da6c4ec1ab4db3235b3627641b363b05b362d66b1b36366c1371b16cd69d08dcc6c5b358d9cc6cd826b4d68d9b10d96b358db1c26cd8b67246cd8b69b363b04d9b16cd8839c6d3686ce7026d993a2eb361c4ec9d175388b69b16d26cb66c46ad3568d9b13733636c21b362d9365a366c5b49b366c41b39c366c10
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.l.r (by decide +kernel) part_llrlrrrlrrlrrlrrrrlrl part_llrlrrrlrrlrrlrrrrlrr

theorem part_llrlrrrlrrlrrlrrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.l (by decide +kernel) part_llrlrrrlrrlrrlrrrrll part_llrlrrrlrrlrrlrrrrlr

theorem part_llrlrrrlrrlrrlrrrrrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1b4e8d396356a9ab5472a6b4d68e710da71ad4e8d4da71ce20
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrrrlrlll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6ab5536715b3362c39c6e34b366c6998366ad51b35b0366c6d83566a9b362cd99b14794e366c699ca6cd8d2c1b355aa39c6cd81b0d9b1b615b3639b0b1b8d8ad9b1b36161b8d9b0d9c33366c6d3686cd9b072636c6d86f0699b36366c366cd839306ab994e6576328d995b38b1b38ad9b1cd8581b3639b06cd8d9b0b366c6d853731b166cd8d9b0b0d9ad1cae64e65ce21ce366b41cc729b358d96738b0d6c6b4da0b1ad4d6a365a9b4e2da9d10d9b46b35a8398d359ab1b38b4dc9d1686cd68d69ab505836c657638a6ce2b6c7851b362cdb1b198dcd86c666cd9b4366c33039b80
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrrrlrllr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1ad356a355aa72ae650db1b35a839359ad1aad4e656a86d366ad418d5a9aad4732bc653995d8e286b4d68d5a9ab50731ab4d5a3995aa738ae650d69ad1ab5355a830
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrrrlrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.l.l (by decide +kernel) part_llrlrrrlrrlrrlrrrrrlrlll part_llrlrrrlrrlrrlrrrrrlrllr

theorem part_llrlrrrlrrlrrlrrrrrlrlrllll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1c
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrrrlrlrlllrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6d35a6b4366cd8334d9ad1b35a14d9b1ad35a1b366c199b35a8d9ad0a369c5b4e26d3a2db27446ce70dcc3366b61b66c1371ac69b359b0d6ce821ab5355aa366c5b3626b4d8cd69b1067361ab53966cb0d66ac6cb39c5829b4e2d935b27645ad4db22366b1b1b38d86cd8d974c2d66cb44355a9aae546d363366365b26b45b2d9356c8c0b9b4359cb1b8b39c586acd58e6c59b4da2d050
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrrrlrlrlllrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.l.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x6b35a35b1d9169ace8b435a6b4732e4e996c83336b474d68535a6b46e2e4d686b4d68e65a9b2d90666d68d69ad0a365b26cb9917389acd68b9b445acd96c3359ad84dac66d6226cb64d6c8b69b44d69ad19b4d7222e65b31cb919cb58d95a89acd7238d5a6b2d9111b1ad2d5ac4d6a5ace5889b4b4da5a2e671cb135a6b466cc6d4d6c8b6b116b5a38e70d6ad172238d696b3626ad4b659cb110
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrrrlrlrlllr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.l.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.l.r.l.l.l.r (by decide +kernel) part_llrlrrrlrrlrrlrrrrrlrlrlllrl part_llrlrrrlrrlrrlrrrrrlrlrlllrr

theorem part_llrlrrrlrrlrrlrrrrrlrlrlll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.l.r.l.l.l (by decide +kernel) part_llrlrrrlrrlrrlrrrrrlrlrllll part_llrlrrrlrrlrrlrrrrrlrlrlllr

theorem part_llrlrrrlrrlrrlrrrrrlrlrllrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6cd9b0d9ce0
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrrrlrlrllrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x736366c3673834cd6c6d3686cd9b0698d9ad1b361cd6c1a66b358da6c366cd834c366c6cd86cd8d9b05cb64da1ae64db2366d363474e6720da6d46e64da83365b26b641b36366c35b1ad82d69b4369b47367236d81b4d8da6c16cb64d6c80
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrrrlrlrllrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6cd8d9b0d69ad1b360ec70cd69b46b69d135b21ad35a35cc9b641d8e18d9b1b361ad35a366c1ce1b361b4d8da6c35a6b46d360e70c371b85b6c3709b8d8b71b11ccd69ad0d97381b398d5b26b51b0db1b3a360b9c6cd8d6c1acd96c39b1b3606cda70dac6cd366c04d9ad368c6ce6616cda70d5b1ad1b63b03731ad368db1d808d66acd586cb5a6b406cd8b66c4d9b16cd88d9ad35a1adb039b361b616d8e6d60e709cd636c2da6cdb1d0736c11b3566ac365ad35a00
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrrrlrlrllrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.l.r.l.l.r.r (by decide +kernel) part_llrlrrrlrrlrrlrrrrrlrlrllrrl part_llrlrrrlrrlrrlrrrrrlrlrllrrr

theorem part_llrlrrrlrrlrrlrrrrrlrlrllr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.l.r.l.l.r (by decide +kernel) part_llrlrrrlrrlrrlrrrrrlrlrllrl part_llrlrrrlrrlrrlrrrrrlrlrllrr

theorem part_llrlrrrlrrlrrlrrrrrlrlrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.l.r.l.l (by decide +kernel) part_llrlrrrlrrlrrlrrrrrlrlrlll part_llrlrrrlrrlrrlrrrrrlrlrllr

theorem part_llrlrrrlrrlrrlrrrrrlrlrlrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1b358d96738b0d6c6b4da0b39d14d69b1b38b6744d686b4da35729ad05a6e36d0a366c5a6cd8b45b634b6c6d84d974e226b2d9c4d722db1a5b2466b4b653656a26b5358b56b89adb11365b88b5b361b66c16cb635a5b360c6e36b42db1b5a11366c5ad3689b8b9c45b66c363396cd86c636b46c5b5a362238d696b526b4b56a4435b1b166ce29b369b436ce0cd36b4736851ab4b64e70d8d5a94e65ce2732e711b8d336c6e18da696d8da21ad35a36716ce21ce1b86b4d69c35a9ac2838
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrrrlrlrlrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b35b0d9ce0
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrrrlrlrlrrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6cd8d8ccd9b1b19a8d9b361b6199b359ad0d9b360d30d9725b4e1ab52d936c70d69b06cd8d9b0d9b1b0b5a74365cc9ab9c46ad636699b36306b4d68d6cc8749b2d936c80
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrrrlrlrlrrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b4da35b26d4366c6cd683b1c3359ad1ccb993b1c5d8e21b3635a9ad41ce1d388d9ac6cd61ad35a366b073866b4d68d9c5b6389b2db1d10d69ad1ab53572839c34366ccc736685b4e8d9cc73367026cd68b9ad11b369b4365b06cd8cd9b18d9b1a6cd8c2d9a6cc6e3636706d8d336c6d86e04d65b389acb67116ccd371a688d9ab51b2db01ccd69b42e66cd6c6d0d7304d9ac5b372742366b4d686b70369b1a6b4d631cce4d96c9b2d1a16b636c366c6d835b386d9c1cdb035b1b46cd8e6c1b2d8d730db1cd809b38b66c4d99ad368c2db1b1d8c6e70d8ec706ce3b1c35b1b1d8e046cd5ac365b3600
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrrrlrlrlrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.l.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.l.r.l.r.r.r (by decide +kernel) part_llrlrrrlrrlrrlrrrrrlrlrlrrrl part_llrlrrrlrrlrrlrrrrrlrlrlrrrr

theorem part_llrlrrrlrrlrrlrrrrrlrlrlrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.l.r.l.r.r (by decide +kernel) part_llrlrrrlrrlrrlrrrrrlrlrlrrl part_llrlrrrlrrlrrlrrrrrlrlrlrrr

theorem part_llrlrrrlrrlrrlrrrrrlrlrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.l.r.l.r (by decide +kernel) part_llrlrrrlrrlrrlrrrrrlrlrlrl part_llrlrrrlrrlrrlrrrrrlrlrlrr

theorem part_llrlrrrlrrlrrlrrrrrlrlrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.l.r.l (by decide +kernel) part_llrlrrrlrrlrrlrrrrrlrlrll part_llrlrrrlrrlrrlrrrrrlrlrlr

theorem part_llrlrrrlrrlrrlrrrrrlrlrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x7638ae6536715e38a366d1b36199b36366c2c6d9b0db0ccd9ad86cd8660d56a6cad51b638adb1c5366c56d8db0a0db1d8355a732b51b3636c2b536c6c59b286ad356a3b1c56ca6ce2b71418db1d857638a738aec7146cd9b0d9b0ccd9b361b36198db361b6199b366c366c330732b54e656ca366c6d856cd8db0b1b362cd9b1b61606d8ec1ccad4e656a366b46cd859b29b6362cd94356a6ad46d8ec2b9c5366c59cec2830
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrrrlrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.l.r (by decide +kernel) part_llrlrrrlrrlrrlrrrrrlrlrl part_llrlrrrlrrlrrlrrrrrlrlrr

theorem part_llrlrrrlrrlrrlrrrrrlrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.l (by decide +kernel) part_llrlrrrlrrlrrlrrrrrlrll part_llrlrrrlrrlrrlrrrrrlrlr

theorem part_llrlrrrlrrlrrlrrrrrlrrlllll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1cdb1c36b4b646ce98d6c0e6726cd8d8d9b0726cd8e366356a6cb991acd9a46b4d68d6c835b1b40ed8e1b674e86b606e8b4e4e966b4d99a3636a46ce98db00
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrrrlrrllllr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x6d633935a9b61b48d6c74366c71b31b34b669366c66cd88d9b1cc6e370e435a6b46acd581b3a7435cc0db36387661ad8ec1b36366ce0d9b1b3606ce1b369ac8d9b361b36c6c0d9b1acd9b36036716d8d89b3356c6d11b36398d9d1b31cc399d8e1b36366c3c606cb9c4d96ce23666cd8c6ccdb1b180d9d31b6036d8a6b98da1cb3669b346e34d986c6b4d5a235d31ae981b66c6c366c6cd86cd8d9b02da71b399a366cd8d9813b31b33663669b3605cd9b3608d69b361b3731b06d66b41b3663ac1b363666c3671b31b3360e66b63686cd8d9b0d9b1b60359b346ce366c1ad36668d9cc6d363c74036731b363986ce70db1b1d8e06cd98d9b1b8d806d3680
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrrrlrrllll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.l.l.l.l (by decide +kernel) part_llrlrrrlrrlrrlrrrrrlrrlllll part_llrlrrrlrrlrrlrrrrrlrrllllr

theorem part_llrlrrrlrrlrrlrrrrrlrrlllr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x6cb674358e6d8786e3136b1d1b58e86e362d9b1367316cd8839c731ce3986cb66c361b3635a6b46b4da1ad35a366d00da72e8d63671cc4738e363399cc6cb66c3580
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrrrlrrlll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.l.l.l (by decide +kernel) part_llrlrrrlrrlrrlrrrrrlrrllll part_llrlrrrlrrlrrlrrrrrlrrlllr

theorem part_llrlrrrlrrlrrlrrrrrlrrllr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1bd236e43669e46cd8d8dc3c83791b1b366983b3a74366c1db398db01b751b836b4a7335a743674e01e67386ce60f5cc6b40f3b0dc1ba66b4e873369d007c9db1c1e4db63a03b3a361ece636c0771c3d336743673800
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrrrlrrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.l.l (by decide +kernel) part_llrlrrrlrrlrrlrrrrrlrrlll part_llrlrrrlrrlrrlrrrrrlrrllr

theorem part_llrlrrrlrrlrrlrrrrrlrrlrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1b3638d9b1c366c6cd86d9b03a71b6386d35a366d90d9b46cd80d96cd8e1b2db186cb66c6365b21ae3356b46365ada30d96b4d5a31b2d6c603974e1e4366c6c6d8e1ad368d6c8d9b1b41ad8e86cd8d9b0d9b1b0d69ad1b32d99366c5b3621acd68d96c8366c6d81ad68db4c366d1b60d9b1b3586cd8d9b039c369ae46cd9b21b368d9b06ad356a36716d8e26cb6c710d9ac72b5365cc81ad8db00d9b6361ccd366c6cd86cd8db01cb4d68e5a6d0d96b631ad91b2da4d96c81b9386cd99c9b638db1c0d9731ac6d8cdb18d99d8c1b2d98d6366c66cd8c6cb66c60396b4e876c700
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrrrlrrlrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6ccd8d9b1b0b9c731ce3b06cd9b0d9b06366c6cd85ccd8e66c366d86cd823671cc5ccce6366c6c6cd826cd8b6c4e5b623669ccd86cd8d9b0d9b3810d9b17334d9c26b4d98b99b1cce1b36398472dad1399b16cce6366c6c20
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrrrlrrlrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.l.r.l (by decide +kernel) part_llrlrrrlrrlrrlrrrrrlrrlrll part_llrlrrrlrrlrrlrrrrrlrrlrlr

theorem part_llrlrrrlrrlrrlrrrrrlrrlrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6db1b0d66d8d839d0de91adb29c83ad1b1b3683966ce34d9c68db361b9c1b387366c36d0ec7036376386cad4ec706cd8d935b1a39c366c6c6cd86cd8d86d8e80d5b331ab6661b1b2d358d969ac39d00
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrrrlrrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.l.r (by decide +kernel) part_llrlrrrlrrlrrlrrrrrlrrlrl part_llrlrrrlrrlrrlrrrrrlrrlrr

theorem part_llrlrrrlrrlrrlrrrrrlrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.l (by decide +kernel) part_llrlrrrlrrlrrlrrrrrlrrll part_llrlrrrlrrlrrlrrrrrlrrlr

theorem part_llrlrrrlrrlrrlrrrrrlrrrllllll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.r.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1b3670b693669b34738d9c399ce05ad8d9b1b3608e6ce16c9ad639c6cc7339c0b9ad98436ce1b46b4da39c7387339c0d9b36366c05ad98b69359b31ce39c399c16b6366c6cd820e6673361b66361b4e666ccb41cce9c366e0d9b1b3606d4e666e60db50d9b1b361b36366c073363730d356b1b2e635a0d6c6d86d8d6c1acdb0d99b36074e39b4371c6b636c0359cc6d98db074d66ccd07336c70e66d8e0d9cc6ce6018
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrrrlrrrlllllr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.r.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1adc6c36cd3660d9b1b38e61b3639c7380b73346b366c6c86cdc6c3999ccc6cd8d9b0d9b1b0136b36686cd366c3669b3605cd9b1b3608e599ace636cc6c1b59b41b3598eb0738d8d9c366c6cd8738d8366c6c6cd874d83669b361b3a36639c6ce06cd366c6c36c6d680da6b646d366b4c1b4d6a369b3560366c6e361b63639c1b636367386cdc0db361b1cd68d9b40733636c6730d99b31b33358074e0
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrrrlrrrlllll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.r.l.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.r.l.l.l.l.l (by decide +kernel) part_llrlrrrlrrlrrlrrrrrlrrrllllll part_llrlrrrlrrlrrlrrrrrlrrrlllllr

theorem part_llrlrrrlrrlrrlrrrrrlrrrllllrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6b69b1b0d9b1b361b36366c0d6b35a361b36366c366c6cd80d6b358d86cd8d9b0d9b1b3606b59b46c366c6cd86cd8d9b00dc70d96c6b4733989ad8d7326b9906b3668d96d31ad0d9ace99a06adb1359ac6cd88d9a6d869b39731ad01b4d8e636731b2d86399d31b36365b0e0d9a6b61b36366c1ccd399cc39c1b36366c6cd8359b3473c036719b2d8d68c6ccd5b1ad461ad8da36c760d9cc6ce61cf0399b63a1b36366c36c76006d3a0
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrrrlrrrllllrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.r.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x6cd9b0db36836cd360d99b66c1b66c0da7334736721b4d9b30da7335b1b01b364e6b0e71b4d6c035cc6d8366d8db0d51ad33666c6d9c3606cd8d9ad366c06e70d8e636cd86c635b1ad1d8e1b62da6d0d72360e71ad8738e1b3670d986cd8d9b0d9b1b0e707339c36730d9b361b360d9ad1b361b36366c1e36c0366c66cd8c6b363359b186cd8d98db1b1cc36c6c7363b06d9b0d8db1d801ae635cc0
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrrrlrrrllllr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.r.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.r.l.l.l.l.r (by decide +kernel) part_llrlrrrlrrlrrlrrrrrlrrrllllrl part_llrlrrrlrrlrrlrrrrrlrrrllllrr

theorem part_llrlrrrlrrlrrlrrrrrlrrrllll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.r.l.l.l.l (by decide +kernel) part_llrlrrrlrrlrrlrrrrrlrrrlllll part_llrlrrrlrrlrrlrrrrrlrrrllllr

theorem part_llrlrrrlrrlrrlrrrrrlrrrlllrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.r.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x78b4e6d6172366c5ab5a1cb439b3616c9ad98e71b31ce39c0b9b5a11e2d9b139ad61720da6ccd366c6cc1ad58d9b1b31b36366c06e8e6b66816e2e6ad9a135c86d4e65a6b990db50d9b1b361b36366c0ba6ccd8d9b1b306b998d9b1b361b36366c06da8e9ab666810
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrrrlrrrlllrlr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.r.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x6b6639c6cc738e702d99b38d1b36366c366c6cd813a6cd85b58d99b1b36366c08e6b6616d4d99a6cd8d98272db44359b31ce3670e71ce06ce398dce0d9b1b361b36366c06d8e71b83999cce61b36366c366c6cd805ad39c67382d66ce31b36366c366c6c139b3616d4d99b1b36366c08356ccd1b361cd5ccb41b398d9b0d9b1b3606d359b4374366c6cd86cd8d9b01b38d36d8335ccc72d35836c746b58db06b35687336c70d9ac0d5cc6e6361cd5ccd06ce6366c366c6cd804
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrrrlrrrlllrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.r.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.r.l.l.l.r.l (by decide +kernel) part_llrlrrrlrrlrrlrrrrrlrrrlllrll part_llrlrrrlrrlrrlrrrrrlrrrlllrlr

theorem part_llrlrrrlrrlrrlrrrrrlrrrlllrrl : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6cd9b0d8d9a6cb61ce3670e67381b366c6cd80b9ae1726d98e66cc7339c0b9b510d6ad35a8d86cd8d9b0d9b1b3605b366c368d9a6cd8738d9c39c7381b6366c6cd808d5ccd1ad935a1cd5ccb41b5ccc38732d8d6c8dc4d5ad1ae64d6ce20d6cc6ccb635b321cd73301cd8e4d9a371b1b0d9ad1d3c1acd5a26cdc36986d35b343698dc6c04
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrrrlrrrlllrrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1b3637386c36cd365b0366c6ce8db41b36366e035b1ce363671ce06d6cc1b3636730d9b1b360366c6b4d61b65b1ad06cd8db86c366c6e3701ad39c731b9c0db34d9b0366c6d8e8da6c1b36399b80369b43596d31ae473626cce99a35cc9ad06ae668d731ad0e6ae99a06b6a4e9731ae61cda23671cc6e7066ae668d9731ad01d33639974e0e6e0d666c6b62d69b04d99b2d87636c1b3365b0c359b346b3635a9ad06b3668c6d6359acd836b1839726b46d8ec1b362d9365b231b2d9365b236c760e716c9ce2d9c461ce36639c6ce0d9ad46cd6c0d9b1b31b36366c18d9a6cd86b3598d9b3a06cd35a6c6c3601ce0
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrrrlrrrlllrr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.r.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.r.l.l.l.r.r (by decide +kernel) part_llrlrrrlrrlrrlrrrrrlrrrlllrrl part_llrlrrrlrrlrrlrrrrrlrrrlllrrr

theorem part_llrlrrrlrrlrrlrrrrrlrrrlllr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.r.l.l.l.r (by decide +kernel) part_llrlrrrlrrlrrlrrrrrlrrrlllrl part_llrlrrrlrrlrrlrrrrrlrrrlllrr

theorem part_llrlrrrlrrlrrlrrrrrlrrrlll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.r.l.l.l (by decide +kernel) part_llrlrrrlrrlrrlrrrrrlrrrllll part_llrlrrrlrrlrrlrrrrrlrrrlllr

theorem part_llrlrrrlrrlrrlrrrrrlrrrllr : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6b4e8dad89e0d69b46d3b20e5b35a6d09adb11cb66d36135b621cd9ad36836d82e5b369b09adb103a71d4e1ad35a365a6d9b10d726b46b4d680ec71d8c764e3b186b66d361366c5b6235b26b46e26b358d9b10d6cd989ada46cd2db135a6b46d206cd8d9b3626d66b41b3566b50dc1b2d36cd88d9b3626d66b400d69b46d3a1ad368da741d8cd9b361b6702e6b661b6c13b19b36636cd816cd6cd821d63a3ac7435c9ad1ae4d686e362d726b4074e8e639c730d6d89ada46b9365b21b4d72366b40d9b1b2d35a3669b66c435a6b46b4db36200
  decide +kernel

theorem part_llrlrrrlrrlrrlrrrrrlrrrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.r.l.l (by decide +kernel) part_llrlrrrlrrlrrlrrrrrlrrrlll part_llrlrrrlrrlrrlrrrrrlrrrllr

theorem part_llrlrrrlrrlrrlrrrrrlrrrlrll : start.l.l.r.l.r.r.r.l.r.r.l.r.r.l.r.r.r.r.r.l.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6e99ad3a1b3a7036cd8d8d9b1369b40eb45a6cd366c68d8d6c91cdad0dd06d8e3663669a6cd31b363b1c366c6c1b634db1a36c69b06d363569ab40e99ad3a1cce9c03d33674399ce07657381b6539b51ba8359b634d9b1b236c69cc36356a6ad11ae635b00
  decide +kernel
