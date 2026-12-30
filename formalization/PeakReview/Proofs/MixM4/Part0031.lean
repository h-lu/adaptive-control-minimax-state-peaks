module

public import PeakReview.Proofs.MixM4.Part0030

/-! Mixed root 4, leaves 607974 through 627773 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrrrllrlrllrllrr : start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6cd8d9b0d35a9b46b4da1ad3a369d06d8e0d69ad19cce98e6730d0d9b1b361c9ad368d9b1b66c0d6746b360d9b1b606b4d6339d1e63a1d339c1b63b00d96c6ad19ccba70e65b23986cd3365b1b2d9186cd358ce9d1d3a1d33a61b6383596ce6366c39036794e86b60
  decide +kernel

theorem part_llrlrrrllrlrllrllr : start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.l.l.r (by decide +kernel) part_llrlrrrllrlrllrllrl part_llrlrrrllrlrllrllrr

theorem part_llrlrrrllrlrllrll : start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.l.l (by decide +kernel) part_llrlrrrllrlrllrlll part_llrlrrrllrlrllrllr

theorem part_llrlrrrllrlrllrlrl : start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1b2d9b1b2d84d6c8d96cd8d9a26cd90da5ad3668b1ada46cb5a6ad135b20db1d0d9b1b2d86ccd98d96ce0c6b6365b1b2d906cd366c35a9d1ad4e86ce2d6a740db36366c06cd8d9b0b5a73346d8e1366b1b36366c2366c6cb61b38d9c3666ce0c6d8d9b1b2d806b4d68e65b2732d90d66b1ad35a06d3a0
  decide +kernel

theorem part_llrlrrrllrlrllrlrrll : start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1b3a635b0
  decide +kernel

theorem part_llrlrrrllrlrllrlrrlrl : start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1ad8da2db1d136c6d176388d9b1b3619b36366c26cd8d9b0b66c6cd843656ca6cad51ab635a2d6c6e44d6c6d16b636a20
  decide +kernel

theorem part_llrlrrrllrlrllrlrrlrr : start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6b64da369c35b26d1b4da0d6c74366cd89d86d69ad0e1b2d936c8d9b4da27606b4d69ac366cd81b63a0e99d31b4ce986b4d8da6d0da71b1ad93683b1c0d729b51ad9b136c1ad5368d6a6d41b363366c6cb618e5b4d688d69ad19b398d9b0e61b363669ad860d9b2d935b21d9b06cd86cd8cd9b1b361a396b4d68c0d9d31ad81cce4e6730d96ca6b646cb69b44db21b64da2d96ca6b6403671b1b4d874cd8e66c1b6386b4db236b361e0d69b46b4ec0d6c6cd86cda0db1c1b3398d99cc3a4e99c9b538e61b36366c1d21b4d8da70da6c6ce0db1c366b4d61d875a6c31b364ec36cd87606cd8da6b4366cd81ad8e83a6731d33986b64da36c9b436a6d1b536836c700
  decide +kernel

theorem part_llrlrrrllrlrllrlrrlr : start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.l.r.r.l.r (by decide +kernel) part_llrlrrrllrlrllrlrrlrl part_llrlrrrllrlrllrlrrlrr

theorem part_llrlrrrllrlrllrlrrl : start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.l.r.r.l (by decide +kernel) part_llrlrrrllrlrllrlrrll part_llrlrrrllrlrllrlrrlr

theorem part_llrlrrrllrlrllrlrrr : start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6cb6365b239996b4da1cccb6710d66b1b2d8d96c8366c6cd8366c6cd86b3a3670d6746ce81b4d9b1b3606ce6366c0d9b1b3616ccd63666c8c6b358d9b1b3611ccd8d9b06cd8d968e7174e1b2b990d9b36365b036731b36036731b60
  decide +kernel

theorem part_llrlrrrllrlrllrlrr : start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.l.r.r (by decide +kernel) part_llrlrrrllrlrllrlrrl part_llrlrrrllrlrllrlrrr

theorem part_llrlrrrllrlrllrlr : start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.l.r (by decide +kernel) part_llrlrrrllrlrllrlrl part_llrlrrrllrlrllrlrr

theorem part_llrlrrrllrlrllrl : start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.l (by decide +kernel) part_llrlrrrllrlrllrll part_llrlrrrllrlrllrlr

theorem part_llrlrrrllrlrllrrll : start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6ce6366c2e996c9d32e991366c6b6173358d97308d9c6cd87336705ab668da65a89b2d4d97323669b3358435a6b16ce98d9b0d26d362d96c9ab511b39c366c2e9c5d3274cbb2711366c6b616ce366365b3820d66c6b4d36616acd65ac26d62da45acd668ad6cd14d9ac5ca1ad3a35a68da716b4da0e36696b31ad362d9a44d9a6ce616ad3596c88b5a66c6cb4d68e5a619acd8d9a5acc26ad3596a35ad110
  decide +kernel

theorem part_llrlrrrllrlrllrrlrll : start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6
  decide +kernel

theorem part_llrlrrrllrlrllrrlrlrll : start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6d4cb56d3345366c5d28d9b174a6b62d9b10d66b46c5b4e34da746d30c9b32d5d33451b538b574cd1936d1b172835b1acd68356b3456b3668a74ad9474adac535b16a1b4cd35a6d1b4c33666c6cd2d6984d6cc5acd5a22d5d33456cd3666c29cada941b0d9b16a72e46d8b693686ada94d9c5a366c5a6d2da41b1ab535a35a6c3696d26d16b5396830
  decide +kernel

theorem part_llrlrrrllrlrllrrlrlrlr : start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.r.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6ccb6726cd864d9b16ad68a37386c5aba668c9b362db1b10d96cd8d96c31b66c466cd8b99a6cd86c4d9b16ad6320d66b1b32d69a19ab4d65ac89b362dac46cd35a66c2d66b3613696c874ce9c399d30d9a6cd1b4cb5a6c1366c6cd365ac0e719ce235a6c74c6b4da35a7419ad34d98da6c5ad3609b3a70b5a6ccd8418d96d3626d91b35ac4f06b536c8d9b4d89b71072e4e62db16a6b4359ad16d5a26cb916d4b6c4db1a20d96b26cad91b61ab64d56c8dc0
  decide +kernel

theorem part_llrlrrrllrlrllrrlrlrl : start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.r.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.r.l.r.l.r.l (by decide +kernel) part_llrlrrrllrlrllrrlrlrll part_llrlrrrllrlrllrrlrlrlr

theorem part_llrlrrrllrlrllrrlrlrr : start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6d4adac5366c5ca366c5d29b62d0d66b466b34e65b309b2dad116d4ad5acd14d9b174a0dc3969ac5ab535a1b3568b6b13968b6b45b272d118da5a6b472d346b93662d6c5a9ad066b4d3598d66c5ab4d608d9b16a6d2d1b62d39a1cada94d9b16a366c5a9b62da41c6ad35a359b0da95b26ad46ae4d6831ad3358db169ad1cb4c3359b1ad34d6610
  decide +kernel

theorem part_llrlrrrllrlrllrrlrlr : start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.r.l.r.l.r (by decide +kernel) part_llrlrrrllrlrllrrlrlrl part_llrlrrrllrlrllrrlrlrr

theorem part_llrlrrrllrlrllrrlrl : start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.r.l.r.l (by decide +kernel) part_llrlrrrllrlrllrrlrll part_llrlrrrllrlrllrrlrlr

theorem part_llrlrrrllrlrllrrlrr : start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6d4e8ec9d0e9c753a0db1d82d9b16ca6cb51b3636c2d4d96cd886b6535a8d9b16cc9b2d9b106b6366c139974c9b2e645ad368e5b627435a746ad9b13b20d88d6cd89d91b1ad59ad43c346d9c4ea3636d8d89d91b05b4dcc2d3a5ad88da96cd89e4366c5d29b362d9b11ccd3730b66c4e96b620e6d09b536366c3a666d4d82e96c9d16d326cb66c4d722e5b6274443a674c733987631ad4d68d96a6b6710da6c5ad4d68366c6d81b34d9a34da746b993a1ccb69d076381a7538ec9c3a674c366c760b66c5b326cb66c46cd36c2d9b1366d373086b664d5a8d9b16cd26ad9b106cd68d9cc1365d3361b2d916ad9b13b235ad89d0d69d46b66c4ec8366cd820
  decide +kernel

theorem part_llrlrrrllrlrllrrlr : start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.r.l.r (by decide +kernel) part_llrlrrrllrlrllrrlrl part_llrlrrrllrlrllrrlrr

theorem part_llrlrrrllrlrllrrl : start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.r.l (by decide +kernel) part_llrlrrrllrlrllrrll part_llrlrrrllrlrllrrlr

theorem part_llrlrrrllrlrllrrrl : start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6ce2d9b1b361366c6ce235a9ad1b36366c31b4d8d5a9ad40da5b36365b09ae711b2d9b1b3618d9c6cd8835b1d8365cc6cb9919acb64d996cc89ad356c2d9ab511b3358da66b4c33669acd3584d66cd85b5886cd8d96c8d99b386cb69c1369ad1b2d8d96c83666b0e99b4e1ccba61a6b34b5a68da6c5ad36231b36365b0cd66c732d98418
  decide +kernel

theorem part_llrlrrrllrlrllrrrrll : start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x74e8
  decide +kernel

theorem part_llrlrrrllrlrllrrrrlrl : start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6d8db0b4da6d85a359ab51b356a169b356a366ad0b43b1c5c9d38b46cd8d9b0b71366c6cd85b20
  decide +kernel

theorem part_llrlrrrllrlrllrrrrlrrl : start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6b64da35b26d0d6c9b46b64da0db1d0d9cd89d8735a6ad83c1b2e536c8e6c6b636c279c06cd66b0d9b3607383699b4e1b32da706b4d8d726d0da66c6b64da0c3996ce29ad9c46ce2d5a9ab51366b4da21ab994d6a3996cd8a6b67106b6366c33669b2d84e716d5a23669b3619ad359ac26d8b6c435b1ad1b36356c2735a6ad81b361b36366c34da66b4c732da7418d9b19b34d9b083a741b4e36c70da71b538365729ad1b62d4d686adc4da2d9b16d629b2e500
  decide +kernel

theorem part_llrlrrrllrlrllrrrrlrrr : start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1ab535a8d96ca6d90d6c9b45b2d94d6a0d9c7172e4d61b36c4dc3639c6d5a1e1ad063a66cc6d336986cd2d69a35a6c5ad3620da6d1b3589b36c1ab5a366ad4370738b66d19367388d69ad1ad8d5b09b359ab501cad4e5a36c5a9ad0d9b345b589cb45b5a2b694db16a072cdb1c788d66b1cb4d635a680
  decide +kernel

theorem part_llrlrrrllrlrllrrrrlrr : start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l.r.r (by decide +kernel) part_llrlrrrllrlrllrrrrlrrl part_llrlrrrllrlrllrrrrlrrr

theorem part_llrlrrrllrlrllrrrrlr : start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l.r (by decide +kernel) part_llrlrrrllrlrllrrrrlrl part_llrlrrrllrlrllrrrrlrr

theorem part_llrlrrrllrlrllrrrrl : start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.r.r.r.l (by decide +kernel) part_llrlrrrllrlrllrrrrll part_llrlrrrllrlrllrrrrlr

theorem part_llrlrrrllrlrllrrrrr : start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x74ce63a6730cd6a6d1ad4da1b4d8b5a9b41cc366c6cd8674ce98e99d30c399cc74ce61cc6b64d68e66c9b67035a9ad46b64d60db1d06cd8d9b0cd99b6387336706c0d9b1b2d86d362da7139996d3886b358e66c6cb607336366c1ccd8e66c34d6a6d1ad4da1ad4da35a9b41d8c3669b3619d33a63a674c340d9d386b60
  decide +kernel

theorem part_llrlrrrllrlrllrrrr : start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.r.r.r (by decide +kernel) part_llrlrrrllrlrllrrrrl part_llrlrrrllrlrllrrrrr

theorem part_llrlrrrllrlrllrrr : start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.r.r (by decide +kernel) part_llrlrrrllrlrllrrrl part_llrlrrrllrlrllrrrr

theorem part_llrlrrrllrlrllrr : start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.r (by decide +kernel) part_llrlrrrllrlrllrrl part_llrlrrrllrlrllrrr

theorem part_llrlrrrllrlrllr : start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.r (by decide +kernel) part_llrlrrrllrlrllrl part_llrlrrrllrlrllrr

theorem part_llrlrrrllrlrll : start.l.l.r.l.r.r.r.l.l.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.l.l (by decide +kernel) part_llrlrrrllrlrlll part_llrlrrrllrlrllr

theorem part_llrlrrrllrlrlr : start.l.l.r.l.r.r.r.l.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6d36369c369b1b382d66b16cb64d96c89b2d5a6ad11acb66c6cd84d6b4d6886b4ad9b1b3614d96cd8a365b2d9365b226b59b104e99cc732d86b64da36c9b435b29b46d936823a7474e1ccb986cb65cc6cb64635b36356c22e65d38ea74399d30e46ccd9b1b36184d5b2d9365a89ad66c45ad9b1ab6135ad38886cd8d9b0d5b329b6711ab56a6b5135b3636886d4ec2d6a9e640369b1b386d4da36705b2d9b1ac4db48d8d9ab4d5a1b61b0d96cd89b691b1ad66c4db23609ccd8e66c2d6ca6d1b53686ad94da8da6d047336366c2d6ad3589b646d9936a1ad94da8da9b413669ab1b4e3a70da9c73820d6a6b51ab94d5ca1ad35a35a9ad40
  decide +kernel

theorem part_llrlrrrllrlrl : start.l.l.r.l.r.r.r.l.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.l (by decide +kernel) part_llrlrrrllrlrll part_llrlrrrllrlrlr

theorem part_llrlrrrllrlrrll : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1acd6355a9aad435b1ad35682bd1cd68535a6ad1aad4d56a1acd6356a6ad415d68d9ab50a366c7615b8a6cd8db0ae6c51b36359ac367360ad9b85366c6acd586cd9b056d8d9b4286ab953995e328d9b1b615b8d8a6cd8db0ad9ad1b361415ab5356a8d5a9ab560a6cd8db0ae6c5366c6d856d8a366c6acd586cd9b056d366b0a738d66b0d9b360ad9ad850e995d8e29ccaec7146cd8d9b0ad9ad1b3614d9b1ad856cd68d9b0a0ad5a9aad51aad53566a850d9ad86cb6173635b09ad359ad0d96d82d9ad1cb6116b4d5a8d56a9aaec71436c6cda0ad6a6ad51b35aa14d5a9ab51cab6c714e656cd8ec286d35a35a9ad5056ab56395a6cac366b1aace55a0a0
  decide +kernel

theorem part_llrlrrrllrlrrlrlllll : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x6b53a369b13a9c6d3a0d57329aad51ab64d6c89b2d9b1365cc8d5aa6b503729e46b54e8d69b44d6c9d1ad4d680
  decide +kernel

theorem part_llrlrrrllrlrrlrllllrl : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1b3638d9c3d3c8e59cb59b03673c80d66d8759b06cd8ec1b93596b4d237a46b8d8dac720dc6c6cd80d96cd8c6cb647363366c6365cd8c1b8cda6b51b0d96c8d9b466ad4e5732386cb66d180e59d3c8f4771c0dd0de8781d9a6c33b18f2769c1adb0d8dad1c872d33b19cc6b66c3606f2370dd1ad301b363396cc635cc366c5acd3589b2d90da6b51b1b335a6c3671ad9368361b3366c6c1ab4e65b32335c9b46cd86ae4d68d9ad06366d19b36300
  decide +kernel

theorem part_llrlrrrllrlrrlrllllrrlll : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.l.l.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6cf0e3671c356c5ad35a1ce2d66b40d9b4d91b3c1b36366c1b2d5a8d97283749a5ad35a1d98cb66b11cdb13c393969b691b4c35b1ad80da6b1b358735a8d9ac1b3336718d9b1b3606b4d68d6b0d69ad1acd68356cd874ccd603969b634e706cd8e3670d69a474ce98db1b0d9c369b646ce1b368d9b06d35a366c886d9ac6cd86d9b03966b4d68dad0366c5ad35a1b2d91cccd9c6366d1ab5a00e59cb1b2cd961b2cd963659b62c0
  decide +kernel

theorem part_llrlrrrllrlrrlrllllrrllr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.l.l.l.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1ccba70d72399c9ccd86cda6b4365b0366b1b362d69b43596cd883a674c733986cd6366b0e9ce86e3581b3635a6d1b31ad368d67403665b3635a706cd8b56c6b11ccd8db0db1b9c1b63b0366c6b4e8da74396d3a00d5b26ad91b3636c2dc4dc6c5b621b4da395b389cad9c40
  decide +kernel

theorem part_llrlrrrllrlrrlrllllrrll : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.l.l.l.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.l.l.l.l.r.r.l.l (by decide +kernel) part_llrlrrrllrlrrlrllllrrlll part_llrlrrrllrlrrlrllllrrllr

theorem part_llrlrrrllrlrrlrllllrrlr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.l.l.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1d8e370f4d8db0396d86b1ace71b35a1ae700e71c9ce8e61d8d8ec4dd86ce1b8dc037c86e1b363b363700e65b389ccb9b1d846cd2db61b135a5ae4da21b4d6a395b3883cd8e61b6c6c1b65b4da1b2c3969ab66b0d581d8d8ec4dc6ce1d8dc0ecd351b66cc6cd807b383e60eec361bc83b3636c1db1b601b362d35a6d168d66d35a16c8d65a6ce2d1acd8b40
  decide +kernel

theorem part_llrlrrrllrlrrlrllllrrl : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.l.l.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.l.l.l.l.r.r.l (by decide +kernel) part_llrlrrrllrlrrlrllllrrll part_llrlrrrllrlrrlrllllrrlr

theorem part_llrlrrrllrlrrlrllllrrrl : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.l.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1ad4d5a8d8d5ac6ccb69c61b0e719b35a360d5a732d16ab4d66c5b226cd68b66ad10d5ca6ae51b1b4e2db26c7236716d9368c361b368cd5ca6ae51b0732d93996c8b5a6d16c9ad368cdc44d69ad1732d939c5b388c0
  decide +kernel

theorem part_llrlrrrllrlrrlrllllrrrr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.l.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b6366b1acd2399a791b36396ce1b0366d1b359836d8e1b65a7381cb4d9a3936c71b31b36363706d8e81d9ce1b60f69c0da9ba361acd65b2369d01b791ab4b59a60ed8e1ed8e07936d8e8035a6cb98d9686d9b1b3606e99cc733983acd606cd9a4dab635a0d6b636c1d66b01cce399c3671b0e9366b646ccdb34db01b36366c1b366c366c1c8db1b61adb0726e64e8dacda1d8369d1b53a0d9ad1b360c36a6d1b473361b4e1b336ccda0f30d9b1d8356a6b361ad8da70391ab5a356b6435ad1ad6839acd687a1b46b69361b64eb83636ad871ad060d69cc5b38e3670d99b0c6b4d68b99ce1cce61b363b061cb4e93967363473836c71cc66ce8e8e71c366cd86cc3900
  decide +kernel

theorem part_llrlrrrllrlrrlrllllrrr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.l.l.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.l.l.l.l.r.r.r (by decide +kernel) part_llrlrrrllrlrrlrllllrrrl part_llrlrrrllrlrrlrllllrrrr

theorem part_llrlrrrllrlrrlrllllrr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.l.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.l.l.l.l.r.r (by decide +kernel) part_llrlrrrllrlrrlrllllrrl part_llrlrrrllrlrrlrllllrrr

theorem part_llrlrrrllrlrrlrllllr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.l.l.l.l.r (by decide +kernel) part_llrlrrrllrlrrlrllllrl part_llrlrrrllrlrrlrllllrr

theorem part_llrlrrrllrlrrlrllll : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.l.l.l.l (by decide +kernel) part_llrlrrrllrlrrlrlllll part_llrlrrrllrlrrlrllllr

theorem part_llrlrrrllrlrrlrlllr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x74e398e66c366c6e0b5a9ad46d36cc86d368d9b41b366c366c18d96cc6cb645ad36c8db389d8369d1b64e8366c6cd830e99b1ccd87333616d36cd235b361b66c6d0366d1b3b360366c6b94d78a1b39c0db1c1b38e70e71ce0b6d8d89d66c1b1b65b1ad83acd60e9d06d993a8d8db2761b076380d99b31b31b3639c370d9b1b306b358d8e9c738733986cd8dc06c6b4d2d9c71cc6ce361356c6b174e8e6399cc366c6d820
  decide +kernel

theorem part_llrlrrrllrlrrlrlll : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.l.l.l (by decide +kernel) part_llrlrrrllrlrrlrllll part_llrlrrrllrlrrlrlllr

theorem part_llrlrrrllrlrrlrllr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1d8ce6366c36731d686ce1b3639c0dc3cb1b3359a13a5ad9389d2d6a9d06b4da36676631ad1365b26d91b32ece1e46c4d56cc81ce35b29d6a700de2d39d66cc1c6ec3067a2738dc364d9a3673874f23a9e506cd8dc1b9b0d839c731b26c738e70ea76711ce0d9b1d38369b03b31b71a17389acb91d358e62d9a4d5a0d9b1b86cc6cd8db0d986cd81b638ad9c535aa7472a366b39721b3856cd8db0a6cae5c994d95b28d6c6d850da6d1b2ad994d6ca746ce280
  decide +kernel

theorem part_llrlrrrllrlrrlrll : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.l.l (by decide +kernel) part_llrlrrrllrlrrlrlll part_llrlrrrllrlrrlrllr

theorem part_llrlrrrllrlrrlrlrlll : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1ae54d6a36c715b398db0a6d938b5b1d850da71ae54e56a0
  decide +kernel

theorem part_llrlrrrllrlrrlrlrllrl : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6b4d68d69ad0d6c6cd68398d5ac6b35a1b366b41a35a6b46ad4d6a1b35a35a6b41cc6b35a35a6ad0d6c6b4d683435a9aad51b32d9c4d9c5ad8f086cda35a6b41b3636c1ab4d56a8d9c5b3626b362d6c6d84359ad1ad35a0db1d81ab54d5aa36716b636c26cb66c6d10d69ad46ad535cc8366c6d8355aa6ab546cb636c2d96c6b61359ac66cb635b0c1ad356a355aa72ae6506b636c035b1ad19ad8d689b2d9b0d96c8d365ad86cb6461b36366c366e0e6366c6cd686cd9b07235a6b46d3686cd9b41cc6b4d68d69ab50da6cd683980
  decide +kernel

theorem part_llrlrrrllrlrrlrlrllrr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1b4d68d9a66cd6c6c0d9b1b3660db2d2d691b4e369c6a9ce35a9d0366d3c80d9b362761d9b0c6d36c8db361d81d32e9d869366c5e32366c5ab663989b358db1ab10d9b8d1cdc61b1ad9a4d696b53480db347666c1c6dac31e93d8e0f2753a43a7671b06d8e398eb63b00e791ce1cecc39e901e8aec5366c6cd86cd8d6391ad8d9cc6cb981acd98da6d1b36872d9b0374ce6399cc06e9366c6cd88d99b1ba46d366c6cd800ece70d9c1b66d3a1b3606d368d9d83666cd839b1c6cc6ce9c35b01cce4f38d6d9c0d9c0ecc67631b368d666b3439b1b36600
  decide +kernel

theorem part_llrlrrrllrlrrlrlrllr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.l.r.l.l.r (by decide +kernel) part_llrlrrrllrlrrlrlrllrl part_llrlrrrllrlrrlrlrllrr

theorem part_llrlrrrllrlrrlrlrll : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.l.r.l.l (by decide +kernel) part_llrlrrrllrlrrlrlrlll part_llrlrrrllrlrrlrlrllr

theorem part_llrlrrrllrlrrlrlrlr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1b4e398d9c730d6c9ad46d35a1cd8da6b40d5b346b5368db1c35a9b46d3a035b26b46b64d686ad935a356c9ad0399c7331b3361b64da8d9b60da6d1b0d9c6cc1b36366c366369b1b6386d3636706cd8e6c0399b1b86cd9b0d86b3668da7474e1b2e606b4d8d69b0d69b1ad3681b36366c71b38369cce6399b0366c6cd86d3635c9b00e56a6b946d38b5b1c64db1c5ad936887335a9b940
  decide +kernel

theorem part_llrlrrrllrlrrlrlrl : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.l.r.l (by decide +kernel) part_llrlrrrllrlrrlrlrll part_llrlrrrllrlrrlrlrlr

theorem part_llrlrrrllrlrrlrlrr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1ad99a6d8e3660cdd863599b8db0d8d86b339c6cd87386c1cb4d365a686ad998d5b38c35b035ca9cae546d8cad9b1b61c936a6c5b363a3486e8d6a9ab5037ccd06cecdce0dacd60dc740761bd0de71b0386d8d68db0d8da6b46d868d9ab46b4d6876366c1b6386cd68d69ad0ec6cd839835a6cd86cda1ad3686ccd86b4e99e4c3a69d98d0d69ad0d99b03665b3273b0d8d39d86c61b4d8d9398d69b1b2681aae953572a366c6d865b35a74366c326b63a2b674e86b6190da6d1cabb153574a80
  decide +kernel

theorem part_llrlrrrllrlrrlrlr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.l.r (by decide +kernel) part_llrlrrrllrlrrlrlrl part_llrlrrrllrlrrlrlrr

theorem part_llrlrrrllrlrrlrl : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.l (by decide +kernel) part_llrlrrrllrlrrlrll part_llrlrrrllrlrrlrlr

theorem part_llrlrrrllrlrrlrrllllll : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1b362d69d0d9b16cd88e59a6e933635a13a99d63a86cd8b664d9b16cd883a666b4e8e46cd8b69c366c5b3621d3966d3340d9b1b361ad8d9c16d6938d369d47930d69ad1b35a09d8bac3a5d2359b361d33635b046b4da3698d9c5ad3a0d6c6cd87335a36c13a675386cd8b698d9b16ce203659cb1b8b36586cad3656366b85a6cd8b40ce56cd86da4ccd45b4cd36969b47930e26cd2d6a366c5b362356732d446cd8b698d9b16ce2356732d1396d4e1b2d4d6b206d6938d35a6da4768c369ad1ad35a0b5a5a6d91b6931ad36968d69d906cd84e5b361ba533985b4cd3a5a7474c388d66cd87338d85e4ccda7468d89ad8b6a366c5ad88d59ab441ad35a3569acd604
  decide +kernel
