module

public import PeakReview.Proofs.MixM4.Part0060

/-! Mixed root 4, leaves 1197853 through 1217668 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrrrrrrlrlllrrlllrrlll : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6e34e639b1c399729b346cd8db139b035a6b61cd68396b63a1acd8d5a6b340d9b466d36a30db19cc6ce386b936c6366cc66cd81bb06cd8d9a35a6c6ce60c6b3399b1ad0d8d9b1b34d610d69b346cd8d939b606d35a366c69b3641e356a39d6a06d98f235ab1b660d5a9ab61ab5356c81cb5a4e5b2370d6ca6b991ce06b4d9b0d66b436c6d8369b35878366c6d869b3635a6b41acdb1b0e6cd9a0369b1b3661b4da366c0f25adb1c3c87336366359b346ccd80d696cb7126d2d973891ce1b2b9c6c64d95b38d9c388e6c0359ad4d6a34e7186b35a6b469ce3037a29bac75a168752d95b2935b2b9c520
  decide +kernel

theorem part_llrlrrrrrrlrlllrrlllrrllr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6cdce0e36c63ad1eb40db4c66d9c6d8386d968dad9036cd8e36c61b6666cd8e0399a7b4706db3838d98e6b47ad01e6723736c38d980d696b3561cad6466c9b4cb56ca6b436996cb71362339c45ab4d95a35a6ad436596cd6a0d8dad1b5a139b15ca6b51b4ad9b135728738ad9b14d6a356d29ab6506e1b4d5a8e5ab508c6b5358cd93665ad4d89b2d9b119ce23365b361b66c1b1b5a36b42732d9b1368b5a9ab650e65a5b4da83a74396ad46ad6a118374e8b9d11f3174e886b56ca4ecadc520
  decide +kernel

theorem part_llrlrrrrrrlrlllrrlllrrll : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.l.r.r.l.l (by decide +kernel) part_llrlrrrrrrlrlllrrlllrrlll part_llrlrrrrrrlrlllrrlllrrllr

theorem part_llrlrrrrrrlrlllrrlllrrlr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1cb4da6c7316ae8e5e0c372798b5b1b10d5a9cd68e6c2b96b4e1ad9c1686d4dc715b98da28366b51ad682e55ad35723272d35a6ce1ad36706770c1cab9c5366b46cd685a6b6636cc2d0d5ca9b3639b0b4db31b46681b359a366b341b30
  decide +kernel

theorem part_llrlrrrrrrlrlllrrlllrrl : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.l.r.r.l (by decide +kernel) part_llrlrrrrrrlrlllrrlllrrll part_llrlrrrrrrlrlllrrlllrrlr

theorem part_llrlrrrrrrlrlllrrlllrrrl : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6b3671c7239ac74d6836ad9a0dab59a18d9b19b361cd8e1ccd9b18d99cdb01b5a39e074b96cc6d0d69ac7535a072bb18e66c6cc6cd98e66c0dab66680dad1cd6a15a9ad4d6b48ad46ad4d6c356a6acd96832d94d69accd9a19728735a8d6ad42d365ad272b5a6168b56a6acd5a1ab54d59b2b4196ca6ad38db19b0d5a9b1cadac35a0cb7140de8a6ec75a17886b55aa35aad50359acd856cd9a29d2b651ad9a2b6b14d66b47286ccd635a6d1cd343359b1ab4d5a135b3466cd9b08b59a6ccd8d9865b36359a6b0a6b58cb6b450757628d69ab51ad2d5a80
  decide +kernel

theorem part_llrlrrrrrrlrlllrrlllrrrr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1ab566ad9193969ad399b0da6ae60ceada1835738a5ad5a8d6ad42d35ac9ab5a45a26ad4b5ab51ad69169b2b5a6395b322d10da356c9ce2b56b39191ab539672c356a6cb371606d636c1d0
  decide +kernel

theorem part_llrlrrrrrrlrlllrrlllrrr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.l.r.r.r (by decide +kernel) part_llrlrrrrrrlrlllrrlllrrrl part_llrlrrrrrrlrlllrrlllrrrr

theorem part_llrlrrrrrrlrlllrrlllrr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.l.r.r (by decide +kernel) part_llrlrrrrrrlrlllrrlllrrl part_llrlrrrrrrlrlllrrlllrrr

theorem part_llrlrrrrrrlrlllrrlllr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.l.r (by decide +kernel) part_llrlrrrrrrlrlllrrlllrl part_llrlrrrrrrlrlllrrlllrr

theorem part_llrlrrrrrrlrlllrrlll : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.l (by decide +kernel) part_llrlrrrrrrlrlllrrllll part_llrlrrrrrrlrlllrrlllr

theorem part_llrlrrrrrrlrlllrrllrl : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1ab4d5a6ad0d59ab4d5a0
  decide +kernel

theorem part_llrlrrrrrrlrlllrrllrrll : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6b53569ab4369acd683366b46cda1356a6ad35686b4d69ad066cd68d9ad08d95a9b2b51b3636c32db1d85369b196d8ec286ad4d5a8db1c57329b38ae7141c6ad53566ac359ac6acd5609b2b53656a366c6cd856d8ec29b362b6c7614356a6ad46d8ec2b9c536715ce28363566ac6ace561ad35a3559aac10
  decide +kernel

theorem part_llrlrrrrrrlrlllrrllrrlr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1acd6356a6ad4359ac6ad35682db46d684d69ad1ab5356a1acd63569ab416d68d9ad08db1d856a6ce2b946b4b56a6ad4365b362336b46b5a44d996b4d5a86ad9b119b5a35ad221d8e2b54e715aa365b3626cb6466b64e5b226b66c4d6c8cd96c9b2d91066b4d5a8d69acd609b63b0ae535a6b45ca35a5ad35a1b2d9b119b5a35ad226ccb5a6b4356b4d68336b46b5a443b1c56a9ce2b651b2d9b1365b23365b26cb644d6cd89ad919b2d9365b220cd69ab51ab5359ac10
  decide +kernel

theorem part_llrlrrrrrrlrlllrrllrrl : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.r.r.l (by decide +kernel) part_llrlrrrrrrlrlllrrllrrll part_llrlrrrrrrlrlllrrllrrlr

theorem part_llrlrrrrrrlrlllrrllrrrlllll : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.r.r.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x6b4da35ce1d835a9ad1b34db0366c6cd835aa6b51ad94d9a1ad4da335b29b2d41b36366c0da9d1b58d6c1b361ad4da3669b0d6a6b46b536836c6d80d98d9acd686e706d9a6cd83b06cb5366c8d9b63586d9b01b366b0d9ad81b63b06ad9b19366c728d9b1b2d86ad6326cd8d96c6b640d5b3629ce2d946b2d99369ad874c835a6b3586cd9b0346b66336e318d6cc66b9c70c3670dc729b61b8d5b1ad90db81b2d94d9a366c7326cd9b406cd68d9ad060
  decide +kernel

theorem part_llrlrrrrrrlrlllrrllrrrllllr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.r.r.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x6d3639ce1c35a9b46ce6d0db0366c6cd83a70d6ca6b46cda3c5366da06ad94d6a35b8a6cd41b6366c1369d1b536c1b38726b4da36c6c35a9b46cd360e708d9ad8d6c1d86d66cd0f06e35a6b43738366cd8d9b07681b359b0d9b3606d8db06cb635b236c539b1b5a0d66cd1ad35a1cdb03996cdb0a6d35a37146cd8d96c35b319359ad1ad35b20366b46cd6831acd968b5a6cad436cc65acdc5a2366c6c6e31ce394db0d6c6cd686e073b410
  decide +kernel

theorem part_llrlrrrrrrlrlllrrllrrrllll : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.r.r.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.r.r.r.l.l.l.l (by decide +kernel) part_llrlrrrrrrlrlllrrllrrrlllll part_llrlrrrrrrlrlllrrllrrrllllr

theorem part_llrlrrrrrrlrlllrrllrrrlllr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.r.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x6b4d8d69d0d9b16b4da0d999ccd86d38cdb19b07239c6ce1b32d69b0d996b4da0369c731ad3a36c9c1ae535a35a9b2d0db26d16b94d681ad8d69d1b64e1ad368d69d00d9b1b361b3366c1c9b4e398da71b38366c6d8346cda369b4365b361b2d9861ad368d69d0d69ad1ad3683b1c6c5b64da26d8e362ec71b10e99b53a1ad368d69b4366c5ad35a00
  decide +kernel

theorem part_llrlrrrrrrlrlllrrllrrrlll : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.r.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.r.r.r.l.l.l (by decide +kernel) part_llrlrrrrrrlrlllrrllrrrllll part_llrlrrrrrrlrlllrrllrrrlllr

theorem part_llrlrrrrrrlrlllrrllrrrllrll : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.r.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6cd8e39c70ec761cec0d6cd8761cda3b06d35a366ce34366d1b360365b49cb645cb64d6c89b2d69b4635b323365b26cb644359b36371b83b1b81d2e4d9ad8d6c351b366c366cd8d9b01b36371b371b006cd638d9b1b0da66cd8d83a70da5b3589b2d9b11357326b466b3635a6b4369b1acda0d1b4d8cdcc9b5187386b58b65a738b91365acd5a220
  decide +kernel

theorem part_llrlrrrrrrlrlllrrllrrrllrlrl : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.r.r.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6b6c6e0db36366c0eb4366d99b07439a6b646d8d8cd9c731b3636c1a87339a399b636303ad6266d66cc70e1b36366c35a64d9a6cd86cb6356c0d99b346b3635b341d359b36035b26cd8d9b0d66b11b398d9d0d66c359b3473358d6cc00d96a738b946c6b4d635a6c35a6b46ad4d6a0da1acd5a36366ce2e646c1ce1ad4b56ca4da5ab65226ce2d69b43997388cd6d86b1b35c1ab4d68d66b06c8e57326b519ad35a35a6b435a9b46b4d683439c356a5ce2b9b1626ad4b9c59b38b110
  decide +kernel

theorem part_llrlrrrrrrlrlllrrllrrrllrlrr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.r.r.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6ce339c6cd8366e361b66c6cd80d9ccc6ce6cd80e6b1a6d35a874d8d9b40d738d875b11b2e71b0db36381adc539c728d9b1ad86b326cd8d6c6b640d6ca6b651ad4d9b1a80d96b4d5a31b2d6b18672da4e5b226d32e65cc9ad18d96b4da30cd96ad49b2d910
  decide +kernel

theorem part_llrlrrrrrrlrlllrrllrrrllrlr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.r.r.r.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.r.r.r.l.l.r.l.r (by decide +kernel) part_llrlrrrrrrlrlllrrllrrrllrlrl part_llrlrrrrrrlrlllrrllrrrllrlrr

theorem part_llrlrrrrrrlrlllrrllrrrllrl : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.r.r.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.r.r.r.l.l.r.l (by decide +kernel) part_llrlrrrrrrlrlllrrllrrrllrll part_llrlrrrrrrlrlllrrllrrrllrlr

theorem part_llrlrrrrrrlrlllrrllrrrllrr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6d8e398d9d1d8e0d9ad86cd836c7435a6cd91b4d66c36cd81b4d68e666cd9b01b366c366d076383a66cd61b633a61b386cd936c36ce1c35a6d1b66c3b0366b46cd83a7035b49b45cb664d6c86d6c38d8b6cc6d186b6359b0db34d6836cd8d98768366c66cd66c1b66c36b3580d9ac6cb4d6a1ad359ad0366c6d81ae4d68d966b435a6ad1ad35a0db34db0761ad1ccd66cd18d6c86cd6a6b436d0d8dacda1d86cd81ad8db00d9c6cc6cd361d8e1b36366e60dc6d8366d1cd8391b4e371d0da6c39c35a6d1b9c3b06cda359b606cd8d9b0721cb9366c6c35b1b4366d9b0761b36386b6369b0d9b06d8ec0d9ac5ad35a1d32d9ac46d9b0ec3b61c3666e706d9b0ec0d9b361b35b036c7600
  decide +kernel

theorem part_llrlrrrrrrlrlllrrllrrrllr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.r.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.r.r.r.l.l.r (by decide +kernel) part_llrlrrrrrrlrlllrrllrrrllrl part_llrlrrrrrrlrlllrrllrrrllrr

theorem part_llrlrrrrrrlrlllrrllrrrll : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.r.r.r.l.l (by decide +kernel) part_llrlrrrrrrlrlllrrllrrrlll part_llrlrrrrrrlrlllrrllrrrllr

theorem part_llrlrrrrrrlrlllrrllrrrlrl : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd366c34b66c6cd869359ad16b4d9b0c8d5b31b2d466ce6399b4c3c70c6e35b0d96a6cb6443669cd86c6cd8d9b0d86b63366c6cd861b1b34d9b0e70ce6731b39876384d71ad19b34d9b0d883669b361ae369b0d56b4d81b66c6cd81b5369b1b6386b4da369b03ab5a06cd8d9b0d6c6d8e1c8d9b1b36365cc0d9a6ce61ad368d69b435a6d1ad3681b6731cce601ce2d39c5a366c6cd866d8ec26d8da336c7610d969b2d1cd8db0cf1c4d9b19d8e206ce9d1a9cb9c0d9b4d80
  decide +kernel

theorem part_llrlrrrrrrlrlllrrllrrrlrr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1cd36c366c6d8369b36366c0da71cc6d368d9c0d9c6cc73361b639b0d9b0d9b0733670d6c366c6ce1b36366c1ce03671b6361b4d9b1cd81acda71ce06b4e66c36cd8d9b03671b31ad35a35b26d00e5a6b91ab6535a8db1c64db1b1ad94d6a06ce96a738da740366c7361d3c706ce39c369b4da1cb6d01b8ce635b46cd986d366c0d726d3639ce1d0d9b46b36c01e4e36c6c74e43669b5b0dc1cb4d9b1b361b8d9b0078e2e535a6d19d8e88d366b5a1cb68731b368d6c31ad38d5a6b4356b4d68398d9ab586cb6861b0d674cb51b1b638cf1c4d74e1ad1a6b637230d80
  decide +kernel

theorem part_llrlrrrrrrlrlllrrllrrrlr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.r.r.r.l.r (by decide +kernel) part_llrlrrrrrrlrlllrrllrrrlrl part_llrlrrrrrrlrlllrrllrrrlrr

theorem part_llrlrrrrrrlrlllrrllrrrl : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.r.r.r.l (by decide +kernel) part_llrlrrrrrrlrlllrrllrrrll part_llrlrrrrrrlrlllrrllrrrlr

theorem part_llrlrrrrrrlrlllrrllrrrrll : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1ccd3a6730d69b46b4da1ad4d68d69ad039b398e674c0da9cdb13c3c6365a6d91b59ad0f01dccc0da674c6d38da706d362d6a6b439996d3621b363699b4c6d3369c06cd3c66c35a9b46cd36b581ad4d68db16a6d0374ce6369c76300d996b361b6362dc7116b34d69a6cc326b3535a366c5ad35835a6cb511ad35a35a6b0d5ca6b46b53968365a9b32d644d99acd635a1acd8d56cc06d8e36e1c369b1ce70e8366c6cd83365a6d1b34d86b94d68d9b4729b3606c4d96cd61b4b6c466b3535a6c6cd0c8e6d61e196ada535a86cd6c6b6436e0d8b65b3366c26b6a446cd36366366b51ca6ce1b58db0d83709ad35a3659ad0d69b2b46b64d5a0d65a9b34b66440
  decide +kernel

theorem part_llrlrrrrrrlrlllrrllrrrrlrlll : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.r.r.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6d38e98e65b4e0d5b31ce0d9cc6b5a70d5b3620e6674cd86b35a3670dacda074e666b4e8e6036696b4dc9d0738d70d6b1cc473398d9c730d9c6d8ec0d9b1ad368da70d5b4e80359ab1e370b369b1686b358ec7166ce2d036c6d835a65b36629ad6356b236c51acd358d6cd835a53666b361ad35a06b2d9a5356996cd98a3556a9ad3636635b4d835a506b4d68d69ad42366c71b58d8d66cd072d5b334706cd70da35b1b1b2d8d6c8366c66ce36636ce8356cd01ad2e5a6c3666cb64d81ce1ad35b2394db1b2366cd1b35a1cd835ac65b358a6cb635b23946cd358d6b4d0da5356b346b35a036b4735a08
  decide +kernel

theorem part_llrlrrrrrrlrlllrrllrrrrlrllr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.r.r.r.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x6b635b0d66b1371b3635b0366b1b3635b06d9a6cd80d6c6c6a6cd8d9b11b34d9b0d69ac369b36366c0359b3196cd9b0a6b62b6c51ad32d9b314d96c6ad91d8a1b666c3b360d5ccc3365ad29b32d9b3140f38c791cb66c6c3b36306cd8b94dc6c8d9b361b35a1cd8395b3629b368e51b3635b0db14d9b46b35a00d6a5ccb4e71689b2d69ab445b4da26b4cb9d1ce86cd84d996ad4d688b69b6910
  decide +kernel

theorem part_llrlrrrrrrlrlllrrllrrrrlrll : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.r.r.r.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.r.r.r.r.l.r.l.l (by decide +kernel) part_llrlrrrrrrlrlllrrllrrrrlrlll part_llrlrrrrrrlrlllrrllrrrrlrllr

theorem part_llrlrrrrrrlrlllrrllrrrrlrlr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.r.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1b2d8d6c8d6b1366c6b35a0d99b361b6361cdad03996cd366c346cd635b146cd8d96c35b318d9b1ad8d6c80d69ad1ad356a0ce5729b2d46b35a394d9c86cd98adb14e95b28db15b629ad35a8e5073c23719b6386b661cd8d8e5b835b19b36c3607936c8672d3639a68e56a72d1b58d4e68388d66d3346d8d8736b41cd5acd0e1ad3a3698d6d3a0dac6367386b58d6b20d5d3346b34d98dacd81cd5b33406b4d5a8d69acd607386b35a394d9c8dac6d61ce0da95b629ad35b23946cd8d6b0e535b346d680e6d68472d98b59cb0d6c66d3636c1a72d6cd1c364339a69b31b58d4e68d9b1b0710
  decide +kernel

theorem part_llrlrrrrrrlrlllrrllrrrrlrl : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.r.r.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.r.r.r.r.l.r.l (by decide +kernel) part_llrlrrrrrrlrlllrrllrrrrlrll part_llrlrrrrrrlrlllrrllrrrrlrlr

theorem part_llrlrrrrrrlrlllrrllrrrrlrrl : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.r.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b70e3636d26d0dce1e1b1b68e360d6c6d8366c6a7366b41b366c6b60eb581b2e5366cd88d6c6b4d686d66b406cd66b0d9b3606d8ec0d69ad1ad35a1b358b5a6b41ce70e3636cda1c6c366e26d86c6da6d0ec360ec740e5b326b51ae6c4da721ad94d6a35b349b362d906b58dcc6c36b4d9a0e667330d9ccd8e71cc1d66b41b3639c366c7380d9ac6b64d6873669b2d81acd61b4e6731b9836b36683671cc6ce39c03674e1b3606ccd6c8d6b35a383659ad1cb5b20d5acd68a6b651b2d6b19366c5cc872d69b2d135b23365acd68c9ad9900
  decide +kernel

theorem part_llrlrrrrrrlrlllrrllrrrrlrrr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.r.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1ad94d6a35ca6cb435b49b45ad94d6a0da6b635b21b9b06d9a6cd83b06cd68e64e6d35a0d9b3635b075ac06b4d66b0d9acd60763b0359ad1ad6c1ad35a3966b641adc4da2d5b629ad4373871b16b66c4dc88366c5b26cd9b11b6366c4dacd681ae64d968d66b51b26cd9b106b58d2e99a74e3a6193996b668a36a6e16ae99a3272e50db1d33a635d306d66cd073339985b358ec70ba669d38e986c4d9b16ad9a3206da63a35b362e1b660e5ca6b62d1b362d39ad886adac535a8e5cc9acd68d00
  decide +kernel

theorem part_llrlrrrrrrlrlllrrllrrrrlrr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.r.r.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.r.r.r.r.l.r.r (by decide +kernel) part_llrlrrrrrrlrlllrrllrrrrlrrl part_llrlrrrrrrlrlllrrllrrrrlrrr

theorem part_llrlrrrrrrlrlllrrllrrrrlr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.r.r.r.r.l.r (by decide +kernel) part_llrlrrrrrrlrlllrrllrrrrlrl part_llrlrrrrrrlrlllrrllrrrrlrr

theorem part_llrlrrrrrrlrlllrrllrrrrl : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.r.r.r.r.l (by decide +kernel) part_llrlrrrrrrlrlllrrllrrrrll part_llrlrrrrrrlrlllrrllrrrrlr

theorem part_llrlrrrrrrlrlllrrllrrrrrl : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b2d8d56c8d9a6cd869366c6b635a88d9b1b3986cad9b13656cd886cd8d9b1b360356a6cb516cd8d9b0d26b35a35ad191b33698e65b4c3669b361d8e18d9b1b2e6355b20366c6cd86c6ccd98da66d3831b3633669b36119ccd98da66cc362d99ac6b4d8d69a1935a6b916b366c286cd366c3699b4e1aad69b03a6cd8d9b039c71b38d834da66cc6d3369c1d8f066b5368d69b435a9b46b535a0d89b36c363366b1b33698640
  decide +kernel

theorem part_llrlrrrrrrlrlllrrllrrrrrrl : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b4d8db1c369b46b4d8355a9ae5365a1ad8b56a9ad40e5ce86b4d8da6356d1ad3680ee19c9ce70ec3ce186d8b53668db1b61ce0d6ca738d46cd8d6c394d9b1b5806d966cd8e37180e6d1ad3686cd9b41b36366d1cc36c706d3a371b60d5a6b4d686b8b5a9ad01ae636c36cd878369b61b39c3b035b29ae51ad94d9b1ca1ad4d6a8d6a6cb940e974e1b34db0d9b3687835a9b46cd39b800d9b1b615ca6d3632e51acd6355a6ab50d6a6ad356832f1b5a14d69b1b33586b4cd5a6b4197636b4286d8f0b64d9b16c8cd9acd686cd6b06c5b68e6c29ccd5a6b435ad360d8b9ad1b36140
  decide +kernel

theorem part_llrlrrrrrrlrlllrrllrrrrrrr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6cce6366cc3b1d8335a6d1b4d86d368d69b41b63b06366e1cc66ce63666d30e6236c71b1d8cd86d8e3636c71b076386cd4db0d9b368760d96a6d1b8d36c0d9b1b360e46cd8b59ad0e56cd88d99cc6d38db1c1b636c1c8366c6cd86d8f06d8da6d0d9b60db1e06e3670e70d99b4c7336987381cc6d38ec6366d1b4e0d9b1b360e9c356a6d1b34db06b4d68d5a9b3641b36366c1c8e5d31b4ba61c9b4e36c70d69b46d9360db1b60c0
  decide +kernel

theorem part_llrlrrrrrrlrlllrrllrrrrrr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.r.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.r.r.r.r.r.r (by decide +kernel) part_llrlrrrrrrlrlllrrllrrrrrrl part_llrlrrrrrrlrlllrrllrrrrrrr

theorem part_llrlrrrrrrlrlllrrllrrrrr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.r.r.r.r.r (by decide +kernel) part_llrlrrrrrrlrlllrrllrrrrrl part_llrlrrrrrrlrlllrrllrrrrrr

theorem part_llrlrrrrrrlrlllrrllrrrr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.r.r.r.r (by decide +kernel) part_llrlrrrrrrlrlllrrllrrrrl part_llrlrrrrrrlrlllrrllrrrrr

theorem part_llrlrrrrrrlrlllrrllrrr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.r.r.r (by decide +kernel) part_llrlrrrrrrlrlllrrllrrrl part_llrlrrrrrrlrlllrrllrrrr

theorem part_llrlrrrrrrlrlllrrllrr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.r.r (by decide +kernel) part_llrlrrrrrrlrlllrrllrrl part_llrlrrrrrrlrlllrrllrrr

theorem part_llrlrrrrrrlrlllrrllr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.r (by decide +kernel) part_llrlrrrrrrlrlllrrllrl part_llrlrrrrrrlrlllrrllrr

theorem part_llrlrrrrrrlrlllrrll : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.l (by decide +kernel) part_llrlrrrrrrlrlllrrlll part_llrlrrrrrrlrlllrrllr

theorem part_llrlrrrrrrlrlllrrlrll : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x738
  decide +kernel

theorem part_llrlrrrrrrlrlllrrlrlrl : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1ab53656e28d6a738adc6da160
  decide +kernel

theorem part_llrlrrrrrrlrlllrrlrlrrl : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6b4e9c2daf311b91b5cca36a1b68db04d69acd8d36d1d81da3c39986e8de7038dba18da7169ad9c36339c46cd8d4ce64d9b1b8d86cd8d86c6d35a369a21ad399a3566cd8db0d86ad69b441b58db03cbcc479721d6a3b48c0
  decide +kernel

theorem part_llrlrrrrrrlrlllrrlrlrrr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6d7988ed0dad51da8722e5a7368e62d96e1cb611e4f316b63621ab5371e15ada4e5b48a3aa738ad749b514391371bce071b8c732cdcc6e45a335a695b29b38d9b0d9c6cd832e7450d5b4e2d19b36368ce64d0797623ae43ab51d41cd8e3663ad1ec0dcc66db0e1b5a3ad0373638d986d99b3303669ed1c1b638d98eb47b406e5a6d8e3660369ad46b5a85a6d2d698e56b4c2d16ad4d66b0d6b1b360cb714d5a6d1acd86ad4da3569ad065cf0a1b68d8b4e56b4c72b5168b5b1b361b66c19ce26b5368d6a6b43596d36833c6e8460f9c2e9d11f3174e88756a8ead480
  decide +kernel

theorem part_llrlrrrrrrlrlllrrlrlrr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.r.l.r.r (by decide +kernel) part_llrlrrrrrrlrlllrrlrlrrl part_llrlrrrrrrlrlllrrlrlrrr

theorem part_llrlrrrrrrlrlllrrlrlr : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.r.l.r (by decide +kernel) part_llrlrrrrrrlrlllrrlrlrl part_llrlrrrrrrlrlllrrlrlrr

theorem part_llrlrrrrrrlrlllrrlrl : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.r.l (by decide +kernel) part_llrlrrrrrrlrlllrrlrll part_llrlrrrrrrlrlllrrlrlr

theorem part_llrlrrrrrrlrlllrrlrrll : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x763b0
  decide +kernel

theorem part_llrlrrrrrrlrlllrrlrrlrl : start.l.l.r.l.r.r.r.r.r.r.l.r.l.l.l.r.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x736370e4b994d9ad61b368763867368e6c28dac71ab4d9c5e323686ccda6c7066d2d6b139732272b536745ce236366d1b619cd8db09b35a6d0d730cd9b472d846ce0d9ab46c78cb94d69b45ad8e2360de0d5ac5ce2ce9b1626b62d59ce2d110
  decide +kernel
