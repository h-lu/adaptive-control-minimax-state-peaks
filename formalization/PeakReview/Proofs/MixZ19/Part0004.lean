module

public import PeakReview.Proofs.MixZ19.Part0003

/-! Mixed root zero, proposed leaf ranks 17504374 through 17526251. Every instruction is checked by kernel reduction. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M0

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lllrrrlrlrlllrlrr : start.l.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x7336766c0e6738359d386bb31d03569ab946cd686b4d8dad074359d9c3a1b39c1d99c8f341ad356a366b435a6c6cd6823671a9b3351acb591ab536669733486b368d66c35a6b1aad606b4e35a6c3666ce09ccd368d56b0d66c7334b99a4399b386ce8d66c0d69b1ad3686ce366c10e66e1b39c1b9c3c781b36364e86ce70d6e0f19b0d9c731b31b41b358d66c39c73835c9b91b334d9686ce366c0da6c6d86ccd98366c3671b366c61ccd9b0793a35a6b439c6cccd606b4d8db43671b606cd80
  decide +kernel

theorem part_lllrrrlrlrlllrlr : start.l.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.l.l.l.r.l.r (by decide +kernel) part_lllrrrlrlrlllrlrl part_lllrrrlrlrlllrlrr

theorem part_lllrrrlrlrlllrl : start.l.l.l.r.r.r.l.r.l.r.l.l.l.r.l.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.l.l.l.r.l (by decide +kernel) part_lllrrrlrlrlllrll part_lllrrrlrlrlllrlr

theorem part_lllrrrlrlrlllrrl : start.l.l.l.r.r.r.l.r.l.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6b4d68
  decide +kernel

theorem part_lllrrrlrlrlllrrrl : start.l.l.l.r.r.r.l.r.l.r.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6ce70d9b839c6e8dd81bc0d9b17389cbb135a2d690e59b1ae61b3b4db079a0de875a06cd8b66c4e95d29cae51ad397220e71b386e39c1ce8dd9a0e9d1dc3b0374793906cd35a71a89cce639c7383761bc1e3b0de06ecd83760f4ec1d89dc3ad00e6731ad3635a6c10f867278e39c61ad2d66a46cd4d8dd1d344d9b1cd46bb31d60f31e61cb90e7340d9a9ad3659ac10
  decide +kernel

theorem part_lllrrrlrlrlllrrrr : start.l.l.l.r.r.r.l.r.l.r.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1ce356b34371b0e761b35a1b8db03a71b1d38e61d0e75a1ad3358738d6c1e4e8d69b660e71b381b2d935a8e9b435a6c6b4d83a0d6cc6b51b1b4da361b35a356a8d6a6b5072cd6c26ce34b66693665b323666cd31b3367186d0e5a6b1ab586ad3968d56a83699b4e1b336610d9b1c6cce1b34c6e363e0d9ce1d8366ce1d06d368d8e718d68da4d9b1ab586e3706cd668d66b436c6b60733399b06d20
  decide +kernel

theorem part_lllrrrlrlrlllrrr : start.l.l.l.r.r.r.l.r.l.r.l.l.l.r.r.r.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.l.l.l.r.r.r (by decide +kernel) part_lllrrrlrlrlllrrrl part_lllrrrlrlrlllrrrr

theorem part_lllrrrlrlrlllrr : start.l.l.l.r.r.r.l.r.l.r.l.l.l.r.r.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.l.l.l.r.r (by decide +kernel) part_lllrrrlrlrlllrrl part_lllrrrlrlrlllrrr

theorem part_lllrrrlrlrlllr : start.l.l.l.r.r.r.l.r.l.r.l.l.l.r.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.l.l.l.r (by decide +kernel) part_lllrrrlrlrlllrl part_lllrrrlrlrlllrr

theorem part_lllrrrlrlrlll : start.l.l.l.r.r.r.l.r.l.r.l.l.l.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.l.l.l (by decide +kernel) part_lllrrrlrlrllll part_lllrrrlrlrlllr

theorem part_lllrrrlrlrllrl : start.l.l.l.r.r.r.l.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1ad3635a6b4366c6cd683366b46b4d686cd8d9ac18d5a9b33516ad4d99b3608d69b16b53626b635a3569ad069ad35a356a6b1399ad1ad35a0d1b2d98d96cc2b666ce1b336614366c6cd86cd8d66c1b1b36366c366c6cd8361b3366c3666cd82d66cd1b2d9a11b363671ad0d9a6b1cce635a0d366c6cd86b4d8e66c6b41a366c6a6cd8d66c16cd8d9b0d9b1b36820b66b1b35a1b36366c1a6cd8d9ac35a6cd8346ad4d99b360b56a6b66846b4d68d69b1366b1b38d6835366b46ad8d686cd8d9ac1b23666cd86ccd9856ccd69b0d99b30a1acd9b0da6cd83639b1b86c366b1ad916d8da2366c6cd86cd8d66c1b26cd8d9b0d6c6cd8366c1b36366c3669b360b59b361b3366c104
  decide +kernel

theorem part_lllrrrlrlrllrrl : start.l.l.l.r.r.r.l.r.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1cb36c3671cc730da6b58366c5b3626b4d68d69ad036b1acda1cda1ad36366c4d9b1ad360366c6d38e61ad8da6c1b2b653656ca1ad8da6c39ad0d56ca6ab650366c6cc6d38758d635b361e606ae668d969cd981b2d935a2d996cc9ab5135a6c5ad3621b334e730d666e63a0da9ab666835a6c5ab535a26b4d68d9b106cda359b0d9a6b46ad60d9cc6d38e60d99b4e1b33661399cc6b638d9b06b36369b06ccd9b0d99b3820da69b4d9a1ad336731b21ae68d9b1acd606cd6c39ad8365a9b2d90db1b8753a06d4d6d0d731ccee1e0366c6d361ad35a35a6b40d9ac6d4d9b06b4e5a3678c6cc0d6c6cd86ce63c673c06ccb664d69b1acd886d35b0da6ce60d5b26b4d366403c9d0
  decide +kernel

theorem part_lllrrrlrlrllrrrl : start.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x74e8
  decide +kernel

theorem part_lllrrrlrlrllrrrrl : start.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1ada3966c36731e38eda1e035a6c6b4d86b4d68d5a9ad036b1ad86b63678c1b36366c35a6c6b4d680d9b1b361ccd8e786cc1ab653699ad3606b6366c35a6cd8356ca6b4cd69b00e59b1b9398770ced35b076d03cc786ec3b635b006cd8b66c4e5729ab51caf14d5a81ada3966c36770f07633b4d6c1dc035a6c6cc9ab535a356a6ad01b398e71ce0dc6c6cd873ad0de0ec7873c0356c9b2b5a64366c6cd87638d98dc76d06e3606cad993665ad3880
  decide +kernel

theorem part_lllrrrlrlrllrrrrr : start.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6d38d6c6d0d6ce1ae61ad98d73036669b1cd98e7035a6c5ad4d89ad35a35a6c436672731d3670db1d06b58e59b906b4d8b569b135a6b46b3620d9b1b386b358d5ac1b363671cc1ab535728738d8d66d1b360d9b1ccd8395b29cad940d66cd86d9b06cd399a1b363669b38d9074e36c6d0db1d1ad35b301ad93635a6d0d69b1ad360e1b670f30d9b386b983b361d9b06ce364d66836672731cd98dc9d0365b26b45b32d9935a89ad362d69b106cd366355a8d96cc9ab54366c6cd86b4d6356c0e5c9ae44d66b1ab586ccd399a355a8738d9c359b46cd81b2d98d96cc20
  decide +kernel

theorem part_lllrrrlrlrllrrrr : start.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.r.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.r (by decide +kernel) part_lllrrrlrlrllrrrrl part_lllrrrlrlrllrrrrr

theorem part_lllrrrlrlrllrrr : start.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r (by decide +kernel) part_lllrrrlrlrllrrrl part_lllrrrlrlrllrrrr

theorem part_lllrrrlrlrllrr : start.l.l.l.r.r.r.l.r.l.r.l.l.r.r.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.l.l.r.r (by decide +kernel) part_lllrrrlrlrllrrl part_lllrrrlrlrllrrr

theorem part_lllrrrlrlrllr : start.l.l.l.r.r.r.l.r.l.r.l.l.r.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.l.l.r (by decide +kernel) part_lllrrrlrlrllrl part_lllrrrlrlrllrr

theorem part_lllrrrlrlrll : start.l.l.l.r.r.r.l.r.l.r.l.l.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.l.l (by decide +kernel) part_lllrrrlrlrlll part_lllrrrlrlrllr

theorem part_lllrrrlrlrlrlll : start.l.l.l.r.r.r.l.r.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1ab3658d5a8d69b46cc3659b2c6ad46b358d5ac0cd96732c6ad46cb64d96c8d986cb3658d66a3659b2c6cb36581b0d9729b3369c16cb6535a66b4d8239c74e8738d86d33935a9d1ad381b1ad4d68d69ad0da6d1b360d6a6c6d386b358d68d5ac6b40e9ae41cb4e5a3a2da5ad386cce9c1b97210d59b2c6b51acd635a86ccb666365b23566ac6b506c6acd58d5a8d59ab1acd5836666cc6ad46acd5a356a0d86b4cd69c3666b4e0b5a6c6b4da1ad335a6c11cd6359ac39d1b58359ac6ad4738d66b0374359ac6b3561b4da359ac1acd6355ab0d9b1acd606b935c8369b1b4e1ad36369b05ad4d8d5a9b435a6b46b53608365b26d8b64d8db1726c0c
  decide +kernel

theorem part_lllrrrlrlrlrllr : start.l.l.l.r.r.r.l.r.l.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x6ccd3671cc2d6a6d1b31ad6368db1b4136c5cb39722366c6d16cd363672d0c6adb190da71b4e1b4e369c16b58d68d6a6b4365b326b51ad4d6831b35a2d9749b2da611cce4e6730cdc6c6cd86b5368dc6c1c366c5cb9399cc20d96c9b62dac4d8e96d89b02
  decide +kernel

theorem part_lllrrrlrlrlrll : start.l.l.l.r.r.r.l.r.l.r.l.r.l.l.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.l.r.l.l (by decide +kernel) part_lllrrrlrlrlrlll part_lllrrrlrlrlrllr

theorem part_lllrrrlrlrlrlrll : start.l.l.l.r.r.r.l.r.l.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x72e53696d30
  decide +kernel

theorem part_lllrrrlrlrlrlrlrl : start.l.l.l.r.r.r.l.r.l.r.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1acda39c6b34366c6d8dc0e71ad8db0738d9c0d9b1b3a1b38e60d9ad0da746b4d686b8d66b06cec74399ce06b4da35a6c366c6cd81b36366c6b603566b31b2cd586b635c359ab06cd9b18d969b2d0e6731acd606b4cd69c3699ad3819b34d99a3569ad0d66b31ab3560d9b1b361b366c1ae63671b06cccd6359b035a6c6b4da1ad38d726c0d9b0399ce1b39c1b358da6c1b3366c1ad3968738d9b0d9ce0d9b1b360d9b1ce1b38d835a72d076636c3a6d0e9d874f30399cc73361d3a39c0e9c6c6d8e0db136c6b86b4d686d8dc36cc6d981b36366c39c6cd81cd68d69ad0db46c1b20
  decide +kernel

theorem part_lllrrrlrlrlrlrlrrl : start.l.l.l.r.r.r.l.r.l.r.l.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b35b1ab660ecd6839c74e8738e740d9c6cc36a738d9b07366b60738da6c39c74e06d368e70da6c7380e71b2d98d721b396c9ae41d36c3a6d983a7474f206b361ad935b23666cc6b4cd9b18369b46ccd98da5b363035b31ab586b66356cc1b58dac36cc6b6603a71ce1cce6035b16b4d686b62db10
  decide +kernel

theorem part_lllrrrlrlrlrlrlrrr : start.l.l.l.r.r.r.l.r.l.r.l.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1ad8d9b1c356cc6b3360da6d1b38d99b0369b3351b36359ac1b3636c6b6035a6d1d3a1b4d8e740d9b1c6cd8c6ccd8d8d9b1c1acd68d666cd839b1b381b3535a8d5a9b3350da6c6b38d6981ad35a35a6b4356c9ad1ad35a0365b31b34cd9c1ab4d69686d35a3a5ad8c6b906b33671a3659b32c36cc6b661b4d681d2e9365d306cccd98d999b0d9b166cccc3599b331b2d991acd8d6365c83666a6b351b2d365a1b2d98d99b0d969b2c0d65ad361b335a6c0366b1b361cb0
  decide +kernel

theorem part_lllrrrlrlrlrlrlrr : start.l.l.l.r.r.r.l.r.l.r.l.r.l.r.l.r.r.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.l.r.l.r.l.r.r (by decide +kernel) part_lllrrrlrlrlrlrlrrl part_lllrrrlrlrlrlrlrrr

theorem part_lllrrrlrlrlrlrlr : start.l.l.l.r.r.r.l.r.l.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.l.r.l.r.l.r (by decide +kernel) part_lllrrrlrlrlrlrlrl part_lllrrrlrlrlrlrlrr

theorem part_lllrrrlrlrlrlrl : start.l.l.l.r.r.r.l.r.l.r.l.r.l.r.l.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.l.r.l.r.l (by decide +kernel) part_lllrrrlrlrlrlrll part_lllrrrlrlrlrlrlr

theorem part_lllrrrlrlrlrlrr : start.l.l.l.r.r.r.l.r.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x74e8e7436d360e9d1ce874e8e740d9b0db1b61b936cc1b35a6b6606d370db31b60e9c74ec06cd8d9c0dc6c6e4738dc371b071b372366b0d9b4e0da6b46cd61d3a39b0366b03a5d272e437361e1b39c386c6cda6b43cda0e71d3a1e70366c1b4d8dc6c6d0cdb4e1b69874e8e70db4e06d06d2db1396d88399b1b361ce39d06b8d9b60d66b606cd86d89b36399cc39c74db039c6cd36359ad0738d9b0399c6cd0d9ad0738d6b0e71b835ac6b51ad8d6835b0e4d66b1acd961cd8e6b06b358d966cb0d9cc6b3581cb9365cc1c86ce70f0d9ad1ce0d68e71d3a1e6c1b35b0d9b81b360dc6c6ce46b4da371b06c73a39c366d360d9b1ad873a39c0d9b03a5b3586d2db1039ad0
  decide +kernel

theorem part_lllrrrlrlrlrlr : start.l.l.l.r.r.r.l.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.l.r.l.r (by decide +kernel) part_lllrrrlrlrlrlrl part_lllrrrlrlrlrlrr

theorem part_lllrrrlrlrlrl : start.l.l.l.r.r.r.l.r.l.r.l.r.l.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.l.r.l (by decide +kernel) part_lllrrrlrlrlrll part_lllrrrlrlrlrlr

theorem part_lllrrrlrlrlrrll : start.l.l.l.r.r.r.l.r.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6b4d8d5a9b0d69ac6ad35a0ad69b1ab4d86b3635a6b414e9d915d3b228d56ca6b46cb64d68d46cb354d68d966cb1ab5066ab535a365b26b468d5a9ad1b2cd94d5a831b2cd96c8b65a9b2d9118d9b16b4d89ad35a35a6b419ad358d9b1366c6b35a0c6cb64d5b22b56c9ad9146acd635a3659b2c6ad435b1ad1acd635a0cb669ad1ab354d5a1ad358d66c6b419365b4e1b3367056cb5a6c3666b4d8282
  decide +kernel

theorem part_lllrrrlrlrlrrlr : start.l.l.l.r.r.r.l.r.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6b4d8d69b0d69b46b4d82b5a6c6ad4d86b4d68d5a9b05374574ec8a369c729ad36369b05ab535a35b26c68d66ac6b46ad9635a09cd68b966cb64468d69ad1ad361ad3635a6b415ad35a356a6d0d69b1ad35a0a6b935b22b65b26cb6451ad4d8d6a6d0d69ad1ad4d682cd66ac6b46b3658d686ad35a359ac6b4198e5c9b2d915b2d98d96cc282
  decide +kernel

theorem part_lllrrrlrlrlrrl : start.l.l.l.r.r.r.l.r.l.r.l.r.r.l.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.l.r.r.l (by decide +kernel) part_lllrrrlrlrlrrll part_lllrrrlrlrlrrlr

theorem part_lllrrrlrlrlrrrll : start.l.l.l.r.r.r.l.r.l.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6e8
  decide +kernel

theorem part_lllrrrlrlrlrrrlrl : start.l.l.l.r.r.r.l.r.l.r.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6b98e8d9a6b60d6cd879c1b38d9399a83671cc6d31d8d9c35b38760365a9b1ab4d686b4d8d5a9ad04d9c69cc74d98d731d06b663999b981ad362d5a6b1359b16b4d883666c6ad1cccb99a355a86ce3663669ac6ad81d935b226ccd8d99b1ab4366c6cce60ec9d910d6a6b66c1b36364d9a86b58d6a35a71ad30766c3b30d9c69ad9c0ecd8761b33606b4d68d69ad0e65cc9ad1ad2d69365b209d8e35a7983a746b536836669d8e1cd8ecd879c0365b26ad1ad35a1b2d9358d96c9b2d9046cd8d9366c6a365a6ad0d6666cd31b33339998366731b3987334d9a1b3634d9c68d59b330365b4c6cb660db0d996cd1b2b546cd2d64e6696cc86b4e8d66c399a9b346b2d41ad2d698d96b4d820
  decide +kernel

theorem part_lllrrrlrlrlrrrlrrl : start.l.l.l.r.r.r.l.r.l.r.l.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6cccd998d9b1b32366c66b26cccd990d66c6c6ccd8e1b34d8d98d9c6c6c0d9b1b361b3366c1b36366c366c6cd81b36364d99b23666c9b33640d96c9ad1ad35a1b2d935a35b26d0366c366c6c9b33646cd8d9366c6c8733634d9b18d99b1c7334c1ad9b0f30d99b361b3660d9a9ad46ce35366a06cb64d68d69ad0d5a6b46cb535a06cd8369b199b363631ce2ce6586cd8cd366c6c6366c666cd8cc1b38b64e65b239966cb0d9a699b33631b36333671981d9396c866ce34cd9998d966cb0d9b1b19b334c6ce33366660d9b1a9b38d1b2cd61b2d4d5a8e65a6cb40d6c9b2d90e0
  decide +kernel

theorem part_lllrrrlrlrlrrrlrrr : start.l.l.l.r.r.r.l.r.l.r.l.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1ad8d8e71366c6c8d9c69738c8d9b1b386c6cd8d98c6b636398cd9b1b10d99b26b6706ce35399a1b363664d99b2366c6c5b33620d69b1ab535a1b2d4d8d5a9ad04d99b26e61cccb6686ce39935b2366c6c5b3348763670d9a7435b361d86ccd935a81ad36356a6b435a6c6cb64d6823659ab1ab51b38cce6663659b2c1ccd3663568d969b38d1ab3581b1c73336635a39999b29ab350d66c6b1ccd366359ac0d88
  decide +kernel

theorem part_lllrrrlrlrlrrrlrr : start.l.l.l.r.r.r.l.r.l.r.l.r.r.r.l.r.r.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.l.r.r.r.l.r.r (by decide +kernel) part_lllrrrlrlrlrrrlrrl part_lllrrrlrlrlrrrlrrr

theorem part_lllrrrlrlrlrrrlr : start.l.l.l.r.r.r.l.r.l.r.l.r.r.r.l.r.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.l.r.r.r.l.r (by decide +kernel) part_lllrrrlrlrlrrrlrl part_lllrrrlrlrlrrrlrr

theorem part_lllrrrlrlrlrrrl : start.l.l.l.r.r.r.l.r.l.r.l.r.r.r.l.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.l.r.r.r.l (by decide +kernel) part_lllrrrlrlrlrrrll part_lllrrrlrlrlrrrlr

theorem part_lllrrrlrlrlrrrrl : start.l.l.l.r.r.r.l.r.l.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6c
  decide +kernel

theorem part_lllrrrlrlrlrrrrrll : start.l.l.l.r.r.r.l.r.l.r.l.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6b3670d999ad330d69ad46cd835a69b346ccb66c6c86b63665b330369c6d386b64d8da704d66a6b351b34d33666986b6366d8359ad3606cecd8366c6c9b38d90d9c6cccd9b1a06b4d68d69ad0d97326d1acb5a4d6a08d66cb46ad961acd58d9ac1ae366c6c359ab0d66cb46ad60735a19acb53665b23659b2c3659accc6cb36658366c731b33986acd686ad366c68d59ab0396c9cb6430
  decide +kernel

theorem part_lllrrrlrlrlrrrrrlr : start.l.l.l.r.r.r.l.r.l.r.l.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6cd8d9366c7323671a5b36364366c69b363591acccd9b1b10d99b361cb66c1ccd399a1b36364d9c6cd8366c6a6ccd40d96c9b1ad3686b53635a9b413671b4d872d9b06ce35399a86ccd64d99b2366c6c5b3639906b98e8d9cc6b60d6cd876706ccd4e66ce01b2d9368d6a6b4356a6c6cb64d68236573326ab546ccd9c6365cc8e1b3366356a3665b326ab541ba26ccb99a355a8d9c65ccd26cad94359ac6ad87334e668d56a0f26b910
  decide +kernel

theorem part_lllrrrlrlrlrrrrrl : start.l.l.l.r.r.r.l.r.l.r.l.r.r.r.r.r.l.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.l.r.r.r.r.r.l (by decide +kernel) part_lllrrrlrlrlrrrrrll part_lllrrrlrlrlrrrrrlr

theorem part_lllrrrlrlrlrrrrrrl : start.l.l.l.r.r.r.l.r.l.r.l.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6d35b0d9ad0e9b61cda0e66cc6cd61cce6367303969ccc3693666c6cd358d86b336366c6c6c1ad8d5b0d726cb6606cd3668d9b1acd83666cd86cccd66c0e66cd86ccd71a06e4e8e9d0da9b47381b358359ab1ad61b358d6a1acd9635ac366b1ad606c66b4ccd9b198d96738b0d66b4b46b3658366969b362d91b2ce6586b35998d66b4b039ae430
  decide +kernel

theorem part_lllrrrlrlrlrrrrrrr : start.l.l.l.r.r.r.l.r.l.r.l.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1b34b64d9b19ae23665a6cd8cd90d59ad3361b2cd9b198359b1b361b34d9c35a6d06cb635a6d1b3606b4d9b1b2365a6b4b640da5d26b4cda70366c35a6cd1b389ad35b0e711b38b64e716c86cd8d68d8e71b1b3618d9b1b19ad8d8d8c1b36370da6d0dc6c6d360da6d1b386cd8e70359cc6cd2738d8d991b362d935a6b46c81ad3365b26c35a6c6cb64da06cd83659ce2c6b3586cb3658d5ac1b2ce658d5aa3659b2d1ab6581b19ccb3658d5aa366c666ce331b2cd960d96c6ad86ad46ce2d39968d966cb03630
  decide +kernel

theorem part_lllrrrlrlrlrrrrrr : start.l.l.l.r.r.r.l.r.l.r.l.r.r.r.r.r.r.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.l.r.r.r.r.r.r (by decide +kernel) part_lllrrrlrlrlrrrrrrl part_lllrrrlrlrlrrrrrrr

theorem part_lllrrrlrlrlrrrrr : start.l.l.l.r.r.r.l.r.l.r.l.r.r.r.r.r.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.l.r.r.r.r.r (by decide +kernel) part_lllrrrlrlrlrrrrrl part_lllrrrlrlrlrrrrrr

theorem part_lllrrrlrlrlrrrr : start.l.l.l.r.r.r.l.r.l.r.l.r.r.r.r.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.l.r.r.r.r (by decide +kernel) part_lllrrrlrlrlrrrrl part_lllrrrlrlrlrrrrr

theorem part_lllrrrlrlrlrrr : start.l.l.l.r.r.r.l.r.l.r.l.r.r.r.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.l.r.r.r (by decide +kernel) part_lllrrrlrlrlrrrl part_lllrrrlrlrlrrrr

theorem part_lllrrrlrlrlrr : start.l.l.l.r.r.r.l.r.l.r.l.r.r.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.l.r.r (by decide +kernel) part_lllrrrlrlrlrrl part_lllrrrlrlrlrrr

theorem part_lllrrrlrlrlr : start.l.l.l.r.r.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.l.r (by decide +kernel) part_lllrrrlrlrlrl part_lllrrrlrlrlrr

theorem part_lllrrrlrlrl : start.l.l.l.r.r.r.l.r.l.r.l.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.l (by decide +kernel) part_lllrrrlrlrll part_lllrrrlrlrlr

theorem part_lllrrrlrlrrllll : start.l.l.l.r.r.r.l.r.l.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x7a2f33d3a0e1ea0b745ccd70da746b435b1b4d81ab98e9c9e63a0e6d81ad8d9ce0e7435a6b46b4d686cd8d66b40e9b61c6cd635a6b4366c6cd807a723d8e8368d9a6b661acb646ce36699ad3074e3a70e9d1ab6039c9798e8d96d0dd986b33590e56c734e9c03a71ad1b33723666c86b6399cc1acd8d68d8d99ad1ad46c35a6b46ad35a06ce63a71ae839b60d5a6b46b4d635a361b35a35a6b401ce8f4393b1b6686b6399cc1b35b0e6d80db1ad86e635e743c073a3c873a3c8d9ac6cd6878e366c37686f078f0e700ed1b59b06ce63c71bc3800
  decide +kernel

theorem part_lllrrrlrlrrlllr : start.l.l.l.r.r.r.l.r.l.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x79e16e236b6c6d863cec3033b1b7071b36c369b4366d1ad439c73a1ce39b01cec336c746b4d86b4d6cc365ad06ce70e9c74e01ce3670e71b360d6c6ce60d69ad1b1ad8da3706ce35a35b1ad0399ce1ce36741d36c1ab58d68d66b1ad1b439c7386ce35a01b370d9b8398d6a6b586cd8e1b8e6c3683ce1ae706d1ad366a3666b30d5ac6b35983a746d36873a366d00e71ad86b8d986cdc361b4e398e71a36c6c7363073a369b4366d1acd9836731ce39c0d9ac6b51b61ad635a366c1ab6359a8d6c6b46c01b398dad835ce1bc0db1ad874d78c0dc66cd8e71cc39c6cd86e36078b66c6cd873363c71b3600db61e1bc26b8db60d9d8f06dd80738cdc70da6c7346e39c27363668d763c1cce706eb0f1c800
  decide +kernel

theorem part_lllrrrlrlrrlll : start.l.l.l.r.r.r.l.r.l.r.r.l.l.l.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.r.l.l.l (by decide +kernel) part_lllrrrlrlrrllll part_lllrrrlrlrrlllr

theorem part_lllrrrlrlrrllr : start.l.l.l.r.r.r.l.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1aae6b635ac1b5b1ad981b98d9b81acbb1d0e6758ece03a9e72035d9ce1b361b6383ad9d83b0f38738036d31a6b343e4cf47583a1d1bd1e1e3872d0d6918
  decide +kernel

theorem part_lllrrrlrlrrll : start.l.l.l.r.r.r.l.r.l.r.r.l.l.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.r.l.l (by decide +kernel) part_lllrrrlrlrrlll part_lllrrrlrlrrllr

theorem part_lllrrrlrlrrlr : start.l.l.l.r.r.r.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6e9b5a1788d72e638e6c763c1b60f25ae70e0723e28ed899b639acd60da6b60db1b361b8366c6cd9b06cdb06d8d9ac39b01bc76871b88e9b3398d686d68d99b386b506d68e6b4d681b5a6b43a6cce635cc0db1b3606b36366c3669b1ad360d9b361b4d9b0369b361acda35a6c1b639acd801cb39c74d6c1b8f039b61d3b06e31cb66cd86cd8e66c0e761b6366c01cda334e5b35a36c1d38d835b1b4e9c1cda1cdb0e1ba2d9b1cce61ad8d9b0396b4d9b0e6c03d25ab9b46e86c80
  decide +kernel

theorem part_lllrrrlrlrrl : start.l.l.l.r.r.r.l.r.l.r.r.l.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.r.l (by decide +kernel) part_lllrrrlrlrrll part_lllrrrlrlrrlr

theorem part_lllrrrlrlrrrllllll : start.l.l.l.r.r.r.l.r.l.r.r.r.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x763a3666c72dc0f1c6f0f6037663b306bc766c0359b31b363366c6c1cce6399cc1ad3666cc35a6b3660738e70e71ce0f1c73b0738e7803766c3b21af61d981e93d9306b358d9b1b1b3634366730d9a6cccd9986cd8d8ec7035a766c1b3363399a61b66c370d9999acc03666b1acd986ccd8e666c86b36c359b60d99b1b334db01ad8d730d69cb4366731b336706ad8d5b301b3366c68d6c8d99b361ad98359ac6b46ccd99a35b206d368da6d0e71ad1b8d68738d68e71ad01b334e365a8d99cc71cce4c366c6cc6cd8d986cd8d9c3671b381b33b1c0f31d1ad3a1cb53b3839699ad30366c731b3636706ce33671a1b8d9b0d9b360d99a6cb6072d35a356b0d9c731b38e61ccce6606cd8d9b0d9b1b3600
  decide +kernel

theorem part_lllrrrlrlrrrlllllr : start.l.l.l.r.r.r.l.r.l.r.r.r.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x792ecc790ec99cb58ece03a7a60d9c6c66ce3991b3398cd99b186cd8d8d9b1b0d9b1b1b363660e66c1ad4d6cc399a9ad43671b26ccd47334ce5a603a7b38741c6ce3535b38399b19ccd4359b1ad1b38e633671b183cc746d3b06b670ece0e66a6b500e5a9ad9c1ad335a61b3398d99cc3666c7339835b074e36743cc746b4da06ccd36668d96c8d5b1ab986ad60d9a6b1acd68d5a8366c6cd86cd8d9b01e63a35a70e5a9e61ad3359835cc74ce740e669b346ad46d1b38e63671cc36667330db06ad8d5a35a6b46b3586d00
  decide +kernel

theorem part_lllrrrlrlrrrlllll : start.l.l.l.r.r.r.l.r.l.r.r.r.l.l.l.l.l.ok :=
  Work.join start.l.l.l.r.r.r.l.r.l.r.r.r.l.l.l.l.l (by decide +kernel) part_lllrrrlrlrrrllllll part_lllrrrlrlrrrlllllr

theorem part_lllrrrlrlrrrllllrll : start.l.l.l.r.r.r.l.r.l.r.r.r.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1ae635b60d6c6ce60d96c9ab646b535a1b2d9356c8d96c9b2d9035b26cd8d9b0d9721b66366c6cd872d906d9366c6cd86cb6435b31b36366c365b20367386cd86ce70d9ce06b6368b69c4d9b1ad19ad8d68c1ae635b0d6c6b983569ad1ab535a1b2d35a365b26ad00
  decide +kernel
