module

public import PeakReview.Proofs.MixM4.Part0111

/-! Mixed root 4, leaves 2199814 through 2218933 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrlrlrrlrrllrllll : start.l.r.r.r.l.r.l.r.r.l.r.r.l.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6b6368d9b1b360d9b361b60db346cd9b0d6c0d9b1b361b36366c1b366386cd9b0d9b31b60366c6cd8d9b06cd8d9b0d99b36076366c6cd86cd8d9b01b3635b0d9b1b360d9b1b361b360db361b36366c3666cd80366c6cd86cd9b069b34d9b0d9b343691acd9b0d9b30cd9b361b361c86cd8d9b0d9b1b360db1c366c6cd86cd8d9b06cd9b0db0366c6cd86cd8d9b06cc6cd8d9b0d9b1b360d6cc700da69b4d1b9a0
  decide +kernel

theorem part_lrrrlrlrrlrrllrlllr : start.l.r.r.r.l.r.l.r.r.l.r.r.l.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360cd9b1b361b36366c1b638366c6cd86cd8d9b066cd8d9b0d9b1b360d98366c6cd86cd8d9b066cd8d9b0d9b1b360d9b31b06cd8d9b0d9b1b360cd9b1b361b36366c1b6360366c6c56cd8d9b0d9b3609b638ad9c6cd86cd9c11b36366c366cc3366c6cd86cd8d9b06399ce1b6166cd8d9b0d9b1b360c0da70
  decide +kernel

theorem part_lrrrlrlrrlrrllrlll : start.l.r.r.r.l.r.l.r.r.l.r.r.l.l.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.r.l.r.r.l.r.r.l.l.r.l.l.l (by decide +kernel) part_lrrrlrlrrlrrllrllll part_lrrrlrlrrlrrllrlllr

theorem part_lrrrlrlrrlrrllrllr : start.l.r.r.r.l.r.l.r.r.l.r.r.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b0d98d9b1b361b36361b36366c360d9b1b361b36366c1b386cd8d9b0d9b1b360d9b31b0366c6c6cd86cd1b36366c366c6cd8366c1b34d8d9b0db1b1b0d9b1b361b36366c1b36c360366c6c7316d8d9b0d89b36363663366c6cd86b366c186cd8d8d9b0cd9b1b1b361836698d66cd8d986cd8d9b0d9b07366c6cd86cd81b36366c6cd8366c6cd86cd9c0ec6cd8d9b0d9b3601ad98d9b1b1b30d9a6cd8d9a1b36366c366d80e6d3631b66c366cd86d806cd8d8d98d366c6cd86cd9b0723666c6c9b336366cd836c60d9b1b1b361b31b3366c369b181b4da356c8e9c0
  decide +kernel

theorem part_lrrrlrlrrlrrllrll : start.l.r.r.r.l.r.l.r.r.l.r.r.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.r.l.r.r.l.r.r.l.l.r.l.l (by decide +kernel) part_lrrrlrlrrlrrllrlll part_lrrrlrlrrlrrllrllr

theorem part_lrrrlrlrrlrrllrlrl : start.l.r.r.r.l.r.l.r.r.l.r.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6ce636c2d9ac6b6135b1c5b3636c2366c6cd873366c19b36366c359b360e473366c36730b66c6cd86cd9c18356d389ae51cab66b1b61355b36368839366c6d866cda346b6368b66c61b36366c366cd83698db361b4e0d66cd86cd61c9b366c3981b38b99399732366c6d85ad8da26b6368b6c6c41b48
  decide +kernel

theorem part_lrrrlrlrrlrrllrlrr : start.l.r.r.r.l.r.l.r.r.l.r.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b342d66cd86cd61a366cd86cd85b366c366c2366c6cd86cd8d9b0726cd8d9b0d9b1b360db186cd8d9b0d9b1b360cd9b1b361b36366c1c836c716d8d89aadb1c46ccd9b0d8b66cd86cd84d9b386d16cd9b0d9b0839366c6cd8726d8e61b3635b0e4db61c86cd8d9b1b360d9cc6d0ec6cd98db0369b1b3366c1b6386d8db1b01b6362db1c4da716ce2366cd86cd866cd8d9a391b36635b0b66c6d8681ba70e0
  decide +kernel

theorem part_lrrrlrlrrlrrllrlr : start.l.r.r.r.l.r.l.r.r.l.r.r.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.l.r.r.l.r.r.l.l.r.l.r (by decide +kernel) part_lrrrlrlrrlrrllrlrl part_lrrrlrlrrlrrllrlrr

theorem part_lrrrlrlrrlrrllrl : start.l.r.r.r.l.r.l.r.r.l.r.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.r.l.r.r.l.r.r.l.l.r.l (by decide +kernel) part_lrrrlrlrrlrrllrll part_lrrrlrlrrlrrllrlr

theorem part_lrrrlrlrrlrrllrrlll : start.l.r.r.r.l.r.l.r.r.l.r.r.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1b36366c366c6cd8366c6cd8d9b0366c6cd86cd86cd8d9b0d9b1b360366c6cd86cd8d9b06cd8d9b1b3981b36366c366c6cd8366c6cd86cd8d9b00d6cd86cd98db06d9b361b606cd6c6d0d9b361b60e6cd9a36c06db1b0d9b361ad83b3366c366cc0d6cd8d9b06cd9b0d6c1cd99b361b36600e55b6329ab951b32b9c6ce1ad853956ce6368a1ad368d5ca9ae540
  decide +kernel

theorem part_lrrrlrlrrlrrllrrllr : start.l.r.r.r.l.r.l.r.r.l.r.r.l.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6ccd9b1cd836731b360e9b36366c366c6cd80dc6c6cd8d9b073398d9b0766366c6cd86cd8d9b00d738d86cd8d9b074e71b38738e701b3366c6e0d9b1b360ecc738d9c39c7380366c6cd86cd8d9b06ce6361b36366c6cd8366c6cd86cd8d9b01b36366c366c6cd836c6c366c6b61b36366c1b36366c366c06cd8e70d9b1b360e71b386cd835b36366c1b36366c366c6cd80d9b1b361b36366c1b398d86d36366c6cd8366c6cd86ccd9b0035a72d1ad90
  decide +kernel

theorem part_lrrrlrlrrlrrllrrll : start.l.r.r.r.l.r.l.r.r.l.r.r.l.l.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.r.l.r.r.l.r.r.l.l.r.r.l.l (by decide +kernel) part_lrrrlrlrrlrrllrrlll part_lrrrlrlrrlrrllrrllr

theorem part_lrrrlrlrrlrrllrrlrl : start.l.r.r.r.l.r.l.r.r.l.r.r.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd8d9cc366c6cd8366cd8d9b0366c6cd86cd8d9b06cd8d9b1b360366c6cd86cd8db1b1b06b66c6b606ce6366c366c6cd83671b36366c0366c6cd86ccd986cd8d9b0d9b1b3606d9b0d6c6d0eb63681b36366c35a6b0d9b1b3361b36360d9b1b361b4cd9b21b36366c366c6cd80366c715b36366c399b3609b32b5b387147339c35b0ad9b1b361b36366c1366c6c56cd8d9b0d9ce0a1aae54d6a8d956cd9c38a6ab6c7140
  decide +kernel

theorem part_lrrrlrlrrlrrllrrlrr : start.l.r.r.r.l.r.l.r.r.l.r.r.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6b9b1b8366c6cd839b36366c3671b380d99b3639c1b36366c1d366c6cd8738d9c0366c6cd86e335a1b36366c366c6cd81ad366c39c66cc366c6cd86cd8d9b00d9b1ce1b36366c1b36366c399b381b66c366c6cd86cd8d9b01b36366c366c6cd83671b361b360d6cd8d6c1b36366c366c6cd80738d8d9b1b360e71b38738d83b346cd8d9b0d9b1b6039c6c6cd8d9b0738d9c399ce06db1b0d9b1b361b36366c00da9b51ae54da86b4e5a0
  decide +kernel

theorem part_lrrrlrlrrlrrllrrlr : start.l.r.r.r.l.r.l.r.r.l.r.r.l.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.l.r.r.l.r.r.l.l.r.r.l.r (by decide +kernel) part_lrrrlrlrrlrrllrrlrl part_lrrrlrlrrlrrllrrlrr

theorem part_lrrrlrlrrlrrllrrl : start.l.r.r.r.l.r.l.r.r.l.r.r.l.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.l.r.r.l.r.r.l.l.r.r.l (by decide +kernel) part_lrrrlrlrrlrrllrrll part_lrrrlrlrrlrrllrrlr

theorem part_lrrrlrlrrlrrllrrrl : start.l.r.r.r.l.r.l.r.r.l.r.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b36366c366c6cd8399ce1ae60db361b3366c366cc0d9b1b361b36366c1b398db06cd6c6d0d9b361ad80db1b1b36366c1ce3670e71ce076366c6cd86cd8d9b01b3639b0d9b1b360e71ce1b360db361b36366c366c6cd80366c6cd86ccd9b0726cd8d9b0d66cd836c61b3366c36730cd9b1b361b366c1c86cd8d9b0d9b1b360db1c366c6d86cd8d9b06cd9b0db0366c6cd86cd8d9b06ce1b36366c366c6cd8366cd1b40359ad1ad0ec72791b6398f21b36366c35b0d9b1b36366c0d9b361ad1b36366c366c6cd806cd9b0db1c36d8e0d9b361b3873660d6cd86b63686d6c6d06cdb1b0d6c6d0e6b636806b4da35a9ad0e66d3680
  decide +kernel

theorem part_lrrrlrlrrlrrllrrrr : start.l.r.r.r.l.r.l.r.r.l.r.r.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b3366c6cd8366c6cd86cd9c0e6cd8d9b0d9b360366c6cd8d9b06cd8d9b0d9b381d8d9b1b361b366c03666cd8d9b0738e70d9cc1cd9b1b361ccd9b01b36366c6cd839c738733983a6cd8d9b0d99b3600d9b1b361b36366c1b98e1b36366c6cd8366cc6d81b36366c366c6cd83698db1b1b36366c1ad8e06cd8d9b0d9b1b360d9c6cd86b60d9b3636c1b36366c399b360366c6cd86cd8d9b06ce6361b36366c6cd8366c6cd86cd9b003671b5361acd68366c6cd86cd86b4d9b1b3606cd8d9b0d8d9b1b36366c06cd8d9b0d9b1b360d69b36366c0d9b1b361b366c1b36366c6cd806d8d9c3b4e0db361b4e1da7036b1b63876c706d9b0db1c3b63806b94d68e55ad98e26ab950d69b46b4d680
  decide +kernel

theorem part_lrrrlrlrrlrrllrrr : start.l.r.r.r.l.r.l.r.r.l.r.r.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.l.r.r.l.r.r.l.l.r.r.r (by decide +kernel) part_lrrrlrlrrlrrllrrrl part_lrrrlrlrrlrrllrrrr

theorem part_lrrrlrlrrlrrllrr : start.l.r.r.r.l.r.l.r.r.l.r.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.l.r.r.l.r.r.l.l.r.r (by decide +kernel) part_lrrrlrlrrlrrllrrl part_lrrrlrlrrlrrllrrr

theorem part_lrrrlrlrrlrrllr : start.l.r.r.r.l.r.l.r.r.l.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.r.l.r.r.l.r.r.l.l.r (by decide +kernel) part_lrrrlrlrrlrrllrl part_lrrrlrlrrlrrllrr

theorem part_lrrrlrlrrlrrll : start.l.r.r.r.l.r.l.r.r.l.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.r.l.r.r.l.r.r.l.l (by decide +kernel) part_lrrrlrlrrlrrlll part_lrrrlrlrrlrrllr

theorem part_lrrrlrlrrlrrlrl : start.l.r.r.r.l.r.l.r.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlrlrrlrrlrrl : start.l.r.r.r.l.r.l.r.r.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b53935a9b50d96b42d995ccd9b0d7309cab6731b446b6362b66c6cd86ce366c18d995b36366c366cc21ad535a8d56d329ab9504d96b46ad916ae54d6a8e55ad8e29ab6994369c9ad53908d72a6d46cb55aa1ce3619ce39c3662d9b1b361b363618d6c7166cd8d9b0d9c6cd830db1c6c5b8d8b1b36363670cd9b1b361b6366c1835699cccadc7146ace6658364733635a9cc3666cd0b6566ce366c36730c6ab66c6c586d8e2cd9b1b361b38d9c18d95738d9c36730c1ab6994d72a355b36362c6ad9941a0
  decide +kernel

theorem part_lrrrlrlrrlrrlrrrll : start.l.r.r.r.l.r.l.r.r.l.r.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x72ad9b1b3618d56cd8d6c2369b16cd8d9b0c72ad9b1b3618356ca9ad51ab6994d5b2a0d3671b361ce39c1b31ce36366c6cd8366c6cd81ce39c36730cd9b1ce1b36366c1b363606cd8d9c6ce0da70d738d86cd8d9b039c6e1ce39c1b31b38d9b1cd8366c6cd807339c366c3366c6cd86cd8d9b0635b1b166cd8d9b0e71b3830e71ce1cce619b36366c366c6cd8366c1b398d9b0cd9b1b361b36366c181ad360
  decide +kernel

theorem part_lrrrlrlrrlrrlrrrlr : start.l.r.r.r.l.r.l.r.r.l.r.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1b3635b0b9c6e1ccd868d6c6c5b398d9b0c366c6cd85b3366c346cd8d8b66c6cd868355b36366c26ada651b2ad9b1b31355b36366c20d366c6cd8d9b06cd8d86b9c6c39c7387339c06cd8d8d9b1b360da70d99b3639c1cce6366c06b71b0d9b1b0ecc738e70d9b03666cd8d86cd8d87670e71ce1b39806cd8d9b0d9c6ce0cd9b1b361b36366c1b36360e71b38738e7066cd8d9b0d9b1b360da6c0d9b1b361b36361c9cd8d8d9b1b0d9cc6c1b38d9b0e71ce0cd9b1cd86cd8d9b06cd8d806b6360
  decide +kernel

theorem part_lrrrlrlrrlrrlrrrl : start.l.r.r.r.l.r.l.r.r.l.r.r.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.l.r.r.l.r.r.l.r.r.r.l (by decide +kernel) part_lrrrlrlrrlrrlrrrll part_lrrrlrlrrlrrlrrrlr

theorem part_lrrrlrlrrlrrlrrrrl : start.l.r.r.r.l.r.l.r.r.l.r.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6ad9535aa355b36366c26ad950da9c9ad536a0ce67386ce619b36366c366c6cd836c6c1b36366c3366c6cd8738d9c1b30738d9c399ce0cd9b1b361b36366c1b36360e6731b3619b36366c366c6cd836c6c06ccad9c6cd86ce618e55b39c35b08d9b1b3616cd8d9b0d9c6cd831b32b9c6ce1cce70606ce0
  decide +kernel

theorem part_lrrrlrlrrlrrlrrrrr : start.l.r.r.r.l.r.l.r.r.l.r.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1b2ad9cc6cd86355b36366c2366c6d17339c366c31cab66c6cd860d5b2a6b546ad9b1ad84d5b2a0cd9b1b361b36366c1b31b36366c366c6cd8399cc6cd81b38d9c39c73839366c6cd86cd8d9b06cd8d81b3639b0d9b1b360da70e71b1b36366c1ce39c36730366c6cd86ce36706cc6cd8e70d9b1b360d9b1b3601ce3670e67383366c6cd86cd8d9b072399cc6cd85b36366c3671b360c3671b361ce39c19b36366c366c6cd836c6c1ce39c399cc3366c6cd86cd8d9b06cc06d360
  decide +kernel

theorem part_lrrrlrlrrlrrlrrrr : start.l.r.r.r.l.r.l.r.r.l.r.r.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.l.r.r.l.r.r.l.r.r.r.r (by decide +kernel) part_lrrrlrlrrlrrlrrrrl part_lrrrlrlrrlrrlrrrrr

theorem part_lrrrlrlrrlrrlrrr : start.l.r.r.r.l.r.l.r.r.l.r.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.l.r.r.l.r.r.l.r.r.r (by decide +kernel) part_lrrrlrlrrlrrlrrrl part_lrrrlrlrrlrrlrrrr

theorem part_lrrrlrlrrlrrlrr : start.l.r.r.r.l.r.l.r.r.l.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.l.r.r.l.r.r.l.r.r (by decide +kernel) part_lrrrlrlrrlrrlrrl part_lrrrlrlrrlrrlrrr

theorem part_lrrrlrlrrlrrlr : start.l.r.r.r.l.r.l.r.r.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.l.r.r.l.r.r.l.r (by decide +kernel) part_lrrrlrlrrlrrlrl part_lrrrlrlrrlrrlrr

theorem part_lrrrlrlrrlrrl : start.l.r.r.r.l.r.l.r.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.l.r.r.l.r.r.l (by decide +kernel) part_lrrrlrlrrlrrll part_lrrrlrlrrlrrlr

theorem part_lrrrlrlrrlrrrll : start.l.r.r.r.l.r.l.r.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6
  decide +kernel

theorem part_lrrrlrlrrlrrrlrl : start.l.r.r.r.l.r.l.r.r.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd8d8d9a34d9b1b1b31b2366c6cd86b366c1a6cd8d9b0d9b360e4366c6c9b36366c1ae46cd8d9366c6cd83996d8c0d96d8c5b3369c26cccb666436935b31acc6d7186cd366cd836c70ec6d8e06d366cd836719b638371b363366c6c06ccd9c3359b31a36665acd074e35a30d9b1b26c9b3364d9b1856a6b4e6636ce30ada50
  decide +kernel

theorem part_lrrrlrlrrlrrrlrrl : start.l.r.r.r.l.r.l.r.r.l.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b363636668d9b1b361b360d69b361b3366399c86cd8d9b0d9b1b360366c6c9b36396c1b3638d9366c6cd86cd80d99b26ccd8d9b06cd8e4d9b1ce073b30d9b1b26cd8d9b01ccd9399a3a6cd8e40d5aa9b951ab5a51b538366c6cc6cd8d86b661ccd8e6730d9b1b360d69b36366c06cce364d9a6b1b39c360da6d66c06cd8d366c6b4366c6c6c9b36366c366c0d9b1a6cd8d90738d8d2b66c6d1b36136731b456cd8d9b0d9c6cd8236719ce3615b4d8d9366c6cd823556b4a6ab6540
  decide +kernel

theorem part_lrrrlrlrrlrrrlrrrl : start.l.r.r.r.l.r.l.r.r.l.r.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1ada6c366ce1b60db366c35b0366cd8db06cd9c35b07366cd86b6036d8d86ce6366c1d9c6cd86cd981b366c7360d9cc6cd839b36366c366ce00d9b1b61b36366c1b3366c36c1b66c366c6cd86cd981b36366c366c6cd8366cd870d9b6361b366c35b01b36366c6c366c6cd86d8d83a6cd8d9b0d9b1b0366c6b61b36366c1b36366c399b381b66c366c6cd86cd8d9b00369b46b9536a1b38da6c0d9b1b361b36366c1b366c1b36366c366c6cd8366cd81b36366c366c6cd8366cd8366c6cd86cd8d9b06cd9b01d8e63cc36c731e60d9b1b361ac6cd8d98d9b06cd9b0d5a8d9b1b361b366c01aadb1c4d74a3731c56cd8d9b0d6ce09b4cae66cd86d8435a6b46b54d680
  decide +kernel

theorem part_lrrrlrlrrlrrrlrrrr : start.l.r.r.r.l.r.l.r.r.l.r.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6cd8d8d6366c6c6cd836cd86cd8da1b66cc6d80d9b1b1b2d1b36366c366c0d99b361b3636361cd9b1b1b306ad94db28356a9ad51ab6546d383666cd86c6cd8d9b1b360dad06cd8d9a6c3686cd8d8d9b1b31b360d95ca1ae2b666c64db196cd9c3a2366c6c65b3636366c235a9ad40
  decide +kernel

theorem part_lrrrlrlrrlrrrlrrr : start.l.r.r.r.l.r.l.r.r.l.r.r.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.l.r.r.l.r.r.r.l.r.r.r (by decide +kernel) part_lrrrlrlrrlrrrlrrrl part_lrrrlrlrrlrrrlrrrr

theorem part_lrrrlrlrrlrrrlrr : start.l.r.r.r.l.r.l.r.r.l.r.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.l.r.r.l.r.r.r.l.r.r (by decide +kernel) part_lrrrlrlrrlrrrlrrl part_lrrrlrlrrlrrrlrrr

theorem part_lrrrlrlrrlrrrlr : start.l.r.r.r.l.r.l.r.r.l.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.l.r.r.l.r.r.r.l.r (by decide +kernel) part_lrrrlrlrrlrrrlrl part_lrrrlrlrrlrrrlrr

theorem part_lrrrlrlrrlrrrl : start.l.r.r.r.l.r.l.r.r.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.l.r.r.l.r.r.r.l (by decide +kernel) part_lrrrlrlrrlrrrll part_lrrrlrlrrlrrrlr

theorem part_lrrrlrlrrlrrrrl : start.l.r.r.r.l.r.l.r.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlrlrrlrrrrrl : start.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1ab5535ca8d5acb0e968b671b1b16cd8d8d9b0c7339c368b66c6cd873366c11b38d39b1b0cd9b1b26cd8d9b06c1aad694d5b2868d6a956ccd2d9b1b262b0
  decide +kernel

theorem part_lrrrlrlrrlrrrrrrl : start.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b334cd99b31a8d9b1b3619ce3639c738364359b3619b4d730d6835a59ccd39c730c6ab6690d935b31b33474e71b61cc1b3366c6e0d9b1b436cd86ce3670e71ce01d353731b0e6a7636606cd8e4d9b1b360d636699b26cd8d8d9b073339c6c0d99a69cb64e6606b4d360
  decide +kernel

theorem part_lrrrlrlrrlrrrrrrrl : start.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b36366c2d9c6cd8738e7068d9b1b45ce39c399cc30d9b1b3616ce370e71ce0d1b36366c2e71ce1ce39c1a0e55cce70d9b09ab66c6b611accb9c6d1cc4d56ce6366c20d9366c7361b36366c1b36361b36366c6cd83671b361ce39c06cd8d9b0d9b1b360da70d9b1ce1b36366c1ce39c399ce01b36366c6cd8366c6d0d738d86cd8d9b0e71b380e6c6c6cd8d9b06cd8d86ccd9b1ce0e71ce1ce39c01b36366c366c6cd834d9b1b361b36366c1ae638366c6cd86ce367066cd8d9b0d9b1b360db18366c6cd86cd8d869b36366c366c6c399d86c1b36366c366c6cd834d9b1b361b36366c1b363601b36360
  decide +kernel

theorem part_lrrrlrlrrlrrrrrrrr : start.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6ccd8cd9b1c6cc6a366c6cd85b36366c366c6cd8343666c6738cd98d436665b38d8e631ab54353666ce1cce346d366c6c6ce073636366c6cd8366c6d0d6cd8db06cd8d9b0d9c6cd806ccd98d99a3731b363636701b3636366c35366c6c6cd8738e30d959b2b941ce38d0
  decide +kernel

theorem part_lrrrlrlrrlrrrrrrr : start.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.r (by decide +kernel) part_lrrrlrlrrlrrrrrrrl part_lrrrlrlrrlrrrrrrrr

theorem part_lrrrlrlrrlrrrrrr : start.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r (by decide +kernel) part_lrrrlrlrrlrrrrrrl part_lrrrlrlrrlrrrrrrr

theorem part_lrrrlrlrrlrrrrr : start.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r (by decide +kernel) part_lrrrlrlrrlrrrrrl part_lrrrlrlrrlrrrrrr

theorem part_lrrrlrlrrlrrrr : start.l.r.r.r.l.r.l.r.r.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.l.r.r.l.r.r.r.r (by decide +kernel) part_lrrrlrlrrlrrrrl part_lrrrlrlrrlrrrrr

theorem part_lrrrlrlrrlrrr : start.l.r.r.r.l.r.l.r.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.r.l.r.r.l.r.r.r (by decide +kernel) part_lrrrlrlrrlrrrl part_lrrrlrlrrlrrrr

theorem part_lrrrlrlrrlrr : start.l.r.r.r.l.r.l.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.r.l.r.r.l.r.r (by decide +kernel) part_lrrrlrlrrlrrl part_lrrrlrlrrlrrr

theorem part_lrrrlrlrrlr : start.l.r.r.r.l.r.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.r.l.r.r.l.r (by decide +kernel) part_lrrrlrlrrlrl part_lrrrlrlrrlrr

theorem part_lrrrlrlrrl : start.l.r.r.r.l.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.r.l.r.r.l (by decide +kernel) part_lrrrlrlrrll part_lrrrlrlrrlr

theorem part_lrrrlrlrrrll : start.l.r.r.r.l.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x74cae9b334765b07386acd6a26acd99b1c356ac39c475333a9d139c6c731b3346cd8d6366c366c6c6c1ab5357286acd588536d98d9b1b1b360ecd8d8d9b036ca7650d59ab513666cd871ac6d4ea228
  decide +kernel

theorem part_lrrrlrlrrrlrlll : start.l.r.r.r.l.r.l.r.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6cd68eb0da7435a4d9ac6d8736366c3b3606cb663566b40d5ac9ad4726b5356b48e9ad036674c7327633718e6c71b4e06b3366c359b0d9365b31b34d35a6c1b4d5a80e6cc7661d3a1b3626acd998d5ac3691d8cd39c4d99a9acd61ad35a1ad20
  decide +kernel

theorem part_lrrrlrlrrrlrllrl : start.l.r.r.r.l.r.l.r.r.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6da64d69b331b3636c6c1d663a6b63606d3671a3b36341ab4d66a235d8ec39d0d6c706d36371b0d9b1b383b1b6361d8dc6c0d6cc6cd9b0e61b34db0d9b46d81cd66cd86cd83a6cd9b0db00d99a738c6ccd98d9c721b334d64d9c6c6ce34035a6cd361ce86b64e1cd663b309e63cc36c6d9a0d9a6d86cd8d874ec0e9d866cd8d9b0d9b1b36074d9b1b1b383b363636600
  decide +kernel

theorem part_lrrrlrlrrrlrllrr : start.l.r.r.r.l.r.l.r.r.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1ae761ba1b0d99a6ccc73661ad8da36c6c36e1b63606b366c3999b8d83746ccdb1b01ad8d35cc6b43569ab40dd38ec743669b36361ce836c6b46d86d3a0397670c74766c3c3b361f03b46766c3d01b6368da70d6d1b6360da6c726cd8d9c0d9b1b361b3636c1d9b0d9b1b3606cd8d6c35b1c35ad86cd8db00d9c66cd8e4732d9c61ad8d8cd6c6c6d8c369b19b4d8d901d39b361e61d8d9b0f381d9c3b0e6cd876701b38e70e6c39c727360d6c6d8d87661b36366c39b3800
  decide +kernel

theorem part_lrrrlrlrrrlrllr : start.l.r.r.r.l.r.l.r.r.r.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.r.l.r.r.r.l.r.l.l.r (by decide +kernel) part_lrrrlrlrrrlrllrl part_lrrrlrlrrrlrllrr

theorem part_lrrrlrlrrrlrll : start.l.r.r.r.l.r.l.r.r.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.r.l.r.r.r.l.r.l.l (by decide +kernel) part_lrrrlrlrrrlrlll part_lrrrlrlrrrlrllr

theorem part_lrrrlrlrrrlrlr : start.l.r.r.r.l.r.l.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1aeae64736669ce363981b86e930
  decide +kernel

theorem part_lrrrlrlrrrlrl : start.l.r.r.r.l.r.l.r.r.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.r.l.r.r.r.l.r.l (by decide +kernel) part_lrrrlrlrrrlrll part_lrrrlrlrrrlrlr

theorem part_lrrrlrlrrrlrrll : start.l.r.r.r.l.r.l.r.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x758ea33674e136578a35a66b63586b35a1ad26b3669a3667269b3639683a9ab581ad35a3365b2740eac7586a732c6ccccd9a6cc359ad0d693666b46a0
  decide +kernel

theorem part_lrrrlrlrrrlrrlrl : start.l.r.r.r.l.r.l.r.r.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1d35b0d9a6cd83c6ccd35c6c0e9ac75a0d966b351366c6ce1b36367074ec371b1b8d81d8d6c366c6cd83c73398e67301cb2d8d9b1b386ccc3596c6ccd8d99a0365a733366c361acd9987326cb396968d969b2d92d835a66b4e039e1b1d31cd63ac275b1b360f3a0f1ec1b836c6b61b36366c1b66c6cd81b4d9b1b0ecd3601b334d9b1b0d9636669b36361b3339b1c0d99a6c9b334d9c68355ab136c6c6d8d86c6cd8db0db1b0db1c6cc1b363670d9b1ce0d998d9b1b361b36366c1b363636c6c06cb3666cc68d959b3636300
  decide +kernel
