module

public import PeakReview.Proofs.MixZ24.Part0039

/-! Mixed root zero, proposed leaf ranks 22883842 through 22906185. Every instruction is checked by kernel reduction. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M0

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrrrlllrllrlrlrrrrlrrl : start.l.l.r.r.r.l.l.l.r.l.l.r.l.r.l.r.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1d9b362d991b36a1b35a5b32366d41b36366c366c6cd80ee719cc3d99b31b60366c65cce986cd8ceb4d680d9b66c66cc1b3632d4d9b15b367180dccc7c86e99b0f5a606d98db32366d999ac00eb31e91ceccc19b362d99b135b16b66235d3276435b16ccd89b2d9cc46b9936c836696b26cd8b666cc46d4db21acb5935a5b36236a6d901f452d9b1b361b33617386cd8e673a0d99ba30c6cd8d8d9b1b342d8d9a6cd1b34d9a17381b39c366c366c2d9a69b344ec71d68ec16acd35a6b08e65d35b0db09b2e9ae441b3632e70d9b198d9b1b361b3636617386cd8e99cc3666cd830d9b196b29d8e39c2d69ad1ad11ab5365b5b0e200
  decide +kernel

theorem part_llrrrlllrllrlrlrrrrlrrr : start.l.l.r.r.r.l.l.l.r.l.l.r.l.r.l.r.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1adb1aba741cb6365b06dc356cd8396c6b2e701b636c36c6d836c6f186d8d5ce803abc9e0ee360d9731ad9c0d5cb670dad81b5b361d606ccbd1e8355d8e80ecd879c1b63cc1bc637237a386e9803b19b63b0731da63b8db03b336c6c072b719a1cad96c36a366e64ec83659b2d1b1b2d8d65b0d6cb601ec718cd96c66c6cd8b9c366c5c8d96c61aacd8d65b19b2d300
  decide +kernel

theorem part_llrrrlllrllrlrlrrrrlrr : start.l.l.r.r.r.l.l.l.r.l.l.r.l.r.l.r.r.r.r.l.r.r.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.l.r.l.r.l.r.r.r.r.l.r.r (by decide +kernel) part_llrrrlllrllrlrlrrrrlrrl part_llrrrlllrllrlrlrrrrlrrr

theorem part_llrrrlllrllrlrlrrrrlr : start.l.l.r.r.r.l.l.l.r.l.l.r.l.r.l.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.l.r.l.r.l.r.r.r.r.l.r (by decide +kernel) part_llrrrlllrllrlrlrrrrlrl part_llrrrlllrllrlrlrrrrlrr

theorem part_llrrrlllrllrlrlrrrrl : start.l.l.r.r.r.l.l.l.r.l.l.r.l.r.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.l.r.l.r.l.r.r.r.r.l (by decide +kernel) part_llrrrlllrllrlrlrrrrll part_llrrrlllrllrlrlrrrrlr

theorem part_llrrrlllrllrlrlrrrrr : start.l.l.r.r.r.l.l.l.r.l.l.r.l.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1ae66c6ce3986b98d7303acd65b23670d9b2d91b38366ac6cd9c3b06cd8d9c039c766c1b68ee073a3706b3668dd0763a3b361db183a39726731e4ce61b2d4d97239c35a9e47380396b36635ac1ad9d6473a1b36a3670738e70e71b3806e38dc70dc6c368d69ac3d1c6dc8f41ccdc1d93363b2791cc3969cb900eb6363663747075b1ada1b35b06cd68d9c06b99b1ce3986d37303b365a8e70d9ad4738366b1d8c6cd8d9c01e669ccc3b363670e6c6e035ad61ccce661ada764731b368e707339c399b3800d66ad0
  decide +kernel

theorem part_llrrrlllrllrlrlrrrr : start.l.l.r.r.r.l.l.l.r.l.l.r.l.r.l.r.r.r.r.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.l.r.l.r.l.r.r.r.r (by decide +kernel) part_llrrrlllrllrlrlrrrrl part_llrrrlllrllrlrlrrrrr

theorem part_llrrrlllrllrlrlrrr : start.l.l.r.r.r.l.l.l.r.l.l.r.l.r.l.r.r.r.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.l.r.l.r.l.r.r.r (by decide +kernel) part_llrrrlllrllrlrlrrrl part_llrrrlllrllrlrlrrrr

theorem part_llrrrlllrllrlrlrr : start.l.l.r.r.r.l.l.l.r.l.l.r.l.r.l.r.r.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.l.r.l.r.l.r.r (by decide +kernel) part_llrrrlllrllrlrlrrl part_llrrrlllrllrlrlrrr

theorem part_llrrrlllrllrlrlr : start.l.l.r.r.r.l.l.l.r.l.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.l.r.l.r.l.r (by decide +kernel) part_llrrrlllrllrlrlrl part_llrrrlllrllrlrlrr

theorem part_llrrrlllrllrlrl : start.l.l.r.r.r.l.l.l.r.l.l.r.l.r.l.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.l.r.l.r.l (by decide +kernel) part_llrrrlllrllrlrll part_llrrrlllrllrlrlr

theorem part_llrrrlllrllrlrrl : start.l.l.r.r.r.l.l.l.r.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_llrrrlllrllrlrrrl : start.l.l.r.r.r.l.l.l.r.l.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b8d9b0d9b3436c71cc2e9c4db1d6873670eb34e606e8d9cc1b6c3ad0d9b36606b48d9b49b64d9b11b34dd21b34d9b48d9a6cd05b89b2b5b0e71b16ccd98d9b08d9b1b39c61b369ac0d56a6cd8b66c6c6ce11b535b20e761b32d6c1b3636719b30d9b33581b8d996a8dc6d40e4366c6cd86cd85b8e26ce36366c366c7360c6d368e6366d1b3a0b59ad135b29cb66c46b535b3486cd6ca366b506cea36750d9c6cd810
  decide +kernel

theorem part_llrrrlllrllrlrrrr : start.l.l.r.r.r.l.l.l.r.l.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6b4da9b3588d69ba435a6cda46b36682e713595ce1ada359ae606cd8e70d9b0b6366c6e31b361c7381aacd9b16ccd8d9c2366ae641cd9c3acd3660d995ce1aada366d80dc6cad46f0d81c8d9b3689bc46d3686d4d9ac4d9b3688dc9b416c9ccd8e71b0b66b646ce86cd8d9b04e674c5b93a3a635b26d1d3a08d96d3689d90d9cc5ce8d8d9c7309ad2d9a74cd846cb69e13b20d9c6c6ce16ccd8d9b09b4e3731c2d9b646ce86cd8d9b411abc64db21b362d99b1b313673173a363671cc2357326e71030d69b4731b368d9c16b35a26b2d5397336235a9ad9a4366b651b35a836751b3a86cd8d9b0274cd8da746c2da4e5cce626b66c46d693b21cb66c4e5cce6235ad26b5a41d93c8f2636c9d91d4e810
  decide +kernel

theorem part_llrrrlllrllrlrrr : start.l.l.r.r.r.l.l.l.r.l.l.r.l.r.r.r.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.l.r.l.r.r.r (by decide +kernel) part_llrrrlllrllrlrrrl part_llrrrlllrllrlrrrr

theorem part_llrrrlllrllrlrr : start.l.l.r.r.r.l.l.l.r.l.l.r.l.r.r.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.l.r.l.r.r (by decide +kernel) part_llrrrlllrllrlrrl part_llrrrlllrllrlrrr

theorem part_llrrrlllrllrlr : start.l.l.r.r.r.l.l.l.r.l.l.r.l.r.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.l.r.l.r (by decide +kernel) part_llrrrlllrllrlrl part_llrrrlllrllrlrr

theorem part_llrrrlllrllrl : start.l.l.r.r.r.l.l.l.r.l.l.r.l.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.l.r.l (by decide +kernel) part_llrrrlllrllrll part_llrrrlllrllrlr

theorem part_llrrrlllrllrrlll : start.l.l.r.r.r.l.l.l.r.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_llrrrlllrllrrllrl : start.l.l.r.r.r.l.l.l.r.l.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x7334e71a36a6d46d8e1d38ac3666cc6cd8e6369b1cc0cead47613999ccc732ce71586b366365b1aac19b63b08eb51d86c766c1b5a3b0d8ec1b336399b0da6cd8364ed1d1b4e660d9b1b361ab6366c1b2756c8ec3641ce364d9a8db1b60d6c9b51b636835b361d86c9ad66b06cd9b0db360d396cd806c9d8e8ce9c6366c6c9b38d9b06d63b06cd8d93668db1d80e65b26cd9b0d6cd83a70d9a6b9874c0d9b06d68ec33b0d9ae1b616366c6cd86cd8d9b056b66c3b431b38d98d9c6cc2b66cd86d6c183b1c59d8e2c6b4d9b0d9b360cec718d9c6cc6cd985763a3033a719ce31d8e2cec7161b2d935a6c731cac1c0
  decide +kernel

theorem part_llrrrlllrllrrllrrll : start.l.l.r.r.r.l.l.l.r.l.l.r.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1b36366c35b1b360cdb47618d9c731b38e615ad6c36c23671cc6cd8e7056cd8d9b0d9b1b360c6cd399b0ad9b1b386cd8d9c14366cd86cd9b0672d86b366366ce0aec711b363670d9b1b360ad69b361b366c18e66c6ce39856cd8d9b0d69b36083369b31d3872b1b366c36b4363b0d9b361b5a1986b36c34d9b18dad1d86c66da3b0b04
  decide +kernel

theorem part_llrrrlllrllrrllrrlr : start.l.l.r.r.r.l.l.l.r.l.l.r.r.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6d366c366cd8364f16ccd98366c6cd86d366c1c9d8e366c0d9b1b4d86cd8d71b0726cce66399b0d6a6cd8366c61b36359b0d9b1b360ad9b1b361b336366c1b20d9b361d5b21b361d69ad06cd9b0dad8336cd81b3635d86b8366c73b0dd80d98d9ce3361d99ccc1b4da0d9b1b361b36366c1c9b4d9b0d9b360d90364d9c6cd86cd9b076386cd3663a741b39c66c3b2e660d66b43ad8d6c0d9b361b65a1b361d9b01ad9b0db0d35b386d868d5ab64c6cd8d91b366c366cd81d5a3b0d8c1b360
  decide +kernel

theorem part_llrrrlllrllrrllrrl : start.l.l.r.r.r.l.l.l.r.l.l.r.r.l.l.r.r.l.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.l.r.r.l.l.r.r.l (by decide +kernel) part_llrrrlllrllrrllrrll part_llrrrlllrllrrllrrlr

theorem part_llrrrlllrllrrllrrr : start.l.l.r.r.r.l.l.l.r.l.l.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1acdb0e70da6c730dad1d86c761b5b0ec33b036c71b1b38d86d93668db1b60ec7160d939d38ce9c61d96c86cd8366c731cac6da3b0cec36b1d8586ce363671a3b1c59d8e2c19ce667330ead4360
  decide +kernel

theorem part_llrrrlllrllrrllrr : start.l.l.r.r.r.l.l.l.r.l.l.r.r.l.l.r.r.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.l.r.r.l.l.r.r (by decide +kernel) part_llrrrlllrllrrllrrl part_llrrrlllrllrrllrrr

theorem part_llrrrlllrllrrllr : start.l.l.r.r.r.l.l.l.r.l.l.r.r.l.l.r.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.l.r.r.l.l.r (by decide +kernel) part_llrrrlllrllrrllrl part_llrrrlllrllrrllrr

theorem part_llrrrlllrllrrll : start.l.l.r.r.r.l.l.l.r.l.l.r.r.l.l.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.l.r.r.l.l (by decide +kernel) part_llrrrlllrllrrlll part_llrrrlllrllrrllr

theorem part_llrrrlllrllrrlrl : start.l.l.r.r.r.l.l.l.r.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_llrrrlllrllrrlrrll : start.l.l.r.r.r.l.l.l.r.l.l.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1ad362d9b1b3613696c9ad636239b16b639c26e4da6c435a6c66cd8d8d98d86b58b64d6c6b6186cd8b669cc4e5b26b639c20b66c6cd86cd8d9b06c6cd9b0dab60d86cd8d8d9b1b0cd69b361b366c1b06cd368d9a6cd0b71b1b361b36371b070d9b31b385b36368d9b1b3421ad8d9b0db0d8e96c366c6cd86e366c1b1b5b0ec360d9b1b1b31c6cd8d9b0d9b0d86ce366c3a70b66c6cd86cd8d9b04136c9e472e713b21b3b49c1b4b5a4e5b2365ce26d90dc9c72d9ac4ec816b4d68b66c6cd86cd9b04d69b173339988d69b85b3635b09cd8b5b1b10d9b1a6ce345b366c36c26d362d9cc6ce611b358e62d9b1b1b36344d69b16cd8d882365ba63d226d90
  decide +kernel

theorem part_llrrrlllrllrrlrrlr : start.l.l.r.r.r.l.l.l.r.l.l.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6e366c367360cec66cd8399b1b3985a6dc3b0c35a6cd8d19b36366c36c6cd8361acd98b4d9b1a6cd8d1836c7616766c1b3636c2b961b3634d99b360cd9b361d1ad0d9b1b3616c6cd9b0d9b360c0d8d9a6cd1b3874e2c7366c3b0d8ec366cd86d6c1b1cb606d8da36366c730ec71c761b63b0b81c359b316cd89b362d9b11b398e1ad2d6c4da5ad235b26d41b34d6c2e5366c5b36235b18d9b16cd89ad8b66c46b64d817638b36c716366cd86cd9c176389b33662db1d843959ccac6d8ec338d9b1b617282367318
  decide +kernel

theorem part_llrrrlllrllrrlrrl : start.l.l.r.r.r.l.l.l.r.l.l.r.r.l.r.r.l.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.l.r.r.l.r.r.l (by decide +kernel) part_llrrrlllrllrrlrrll part_llrrrlllrllrrlrrlr

theorem part_llrrrlllrllrrlrrrl : start.l.l.r.r.r.l.l.l.r.l.l.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x762d69b13736235e26d0d9b16cd98d89ae4da6c478b66b44de20b66c6cd8d85b36366c366c6cd826b6362d9b1b1b36366c11ccd9c2d9b1d386cd8db274139b45ce367421b3636366c6cc2d9b1b361ab6366c1b0d69b3616cd8d9b0d9b1b360c366d1cd3685b3636c9b4366c6cda09ad35b0b69b46cd36841367931b347336d270d9e4c16d362d9b38d135b4d88d6cd89ad0d6c6c5b3634d9b1a26d362d9b11cd8b671b384d6cd882365ae4d7309d90
  decide +kernel

theorem part_llrrrlllrllrrlrrrr : start.l.l.r.r.r.l.l.l.r.l.l.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b39c62d9b1b386e366c1b435ac59ce33671ce08da6c5ad3671a272d35a6c43671a736367066cd9b0db835b06ccd9b0b39c6ce1b366c186b6362d9b1a6cd8d9b070d6969ad3671a20b9ad8761b1da1b366c36e0d8db06cd8d9b0d9b1b360e366cd87686c3671a6cd8d9c16d366c366cd8381d8e363b0db1d871d835b1b361b366c1b1d8cd686cd8d9b0d6c6cd838dad1d86c04da5ad272da46d9387336c9c1ad8b66c4d696cd88db270e5b49b91ad93a05b8e6366ce0bb1c4d99b316d8ec23673316cd8d9c366cd826d32e6673398436e1d85e1b3635b0b946ce3366c68b66cd86d84d9b16ce636730823674e1d0
  decide +kernel

theorem part_llrrrlllrllrrlrrr : start.l.l.r.r.r.l.l.l.r.l.l.r.r.l.r.r.r.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.l.r.r.l.r.r.r (by decide +kernel) part_llrrrlllrllrrlrrrl part_llrrrlllrllrrlrrrr

theorem part_llrrrlllrllrrlrr : start.l.l.r.r.r.l.l.l.r.l.l.r.r.l.r.r.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.l.r.r.l.r.r (by decide +kernel) part_llrrrlllrllrrlrrl part_llrrrlllrllrrlrrr

theorem part_llrrrlllrllrrlr : start.l.l.r.r.r.l.l.l.r.l.l.r.r.l.r.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.l.r.r.l.r (by decide +kernel) part_llrrrlllrllrrlrl part_llrrrlllrllrrlrr

theorem part_llrrrlllrllrrl : start.l.l.r.r.r.l.l.l.r.l.l.r.r.l.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.l.r.r.l (by decide +kernel) part_llrrrlllrllrrll part_llrrrlllrllrrlr

theorem part_llrrrlllrllrrrll : start.l.l.r.r.r.l.l.l.r.l.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_llrrrlllrllrrrlrll : start.l.l.r.r.r.l.l.l.r.l.l.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b0d9a6cd86d8366c6ac6cd8e1b36366c39c6cd80eb3661d9b1b361b36075a6b43b36364d9b1a0366c66cd358d9b076336c741d98ecd8366c66ce366c035a6b43ad8c719b66c3ac31b339c366c356c74366c6cd86cd8d9b06ad4d9b0d9b3601ccb669b31b61d381b3358d66b0366c6b4cc6cd8d86ce366c366cd81b2d5ccc6366c6d48e66cd86cd9b01ab62d69ad0d6cd8d366c6cd80d6738c74ce741ab986b4d1da638da6ccd01b36366c366cd835b361b60d9b1a9b346b670db03b3661e6731cce606d8cd935b336601acd61d63b0cdb1d86366c6cd61b36366c1b366c36b41b36364d9b1b360d9b361b5a03997326cd8d9b0d9b360eac70e66cd86cd9b0763a035a6b40
  decide +kernel

theorem part_llrrrlllrllrrrlrlr : start.l.l.r.r.r.l.l.l.r.l.l.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1b636c2e64d9b45cc8b66c69ccd91b366c37306b65366a8d6cd86d8139c5b2738b516cd935b360db1d0d9a9ad1b63a0a3559aac6d8e8b53b1d1586cd8e9c56732b036746c6ce3615ad9366a36c6d8356ca6d51b636827334e662b66a6d1d386d4da8e9c146cd8e9c6733135a6cacd9580
  decide +kernel

theorem part_llrrrlllrllrrrlrl : start.l.l.r.r.r.l.l.l.r.l.l.r.r.r.l.r.l.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.l.r.r.r.l.r.l (by decide +kernel) part_llrrrlllrllrrrlrll part_llrrrlllrllrrrlrlr

theorem part_llrrrlllrllrrrlrrlll : start.l.l.r.r.r.l.l.l.r.l.l.r.r.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6ad366c366cd83b1c35a6cd86cd9b076383566ac763b0d3671a36706cd8ec719ce31b306cd8d9b0e65a6cd81b534e71a738d1cc366c73339c6360d9b1b361ad366c036cd8756a19b366c36b0c6cd8e659ccb0d9b1ab3560d6a6cd86cd9b0366c6cb66346cd8da986b4d9b0d9b3600d5a9ab50
  decide +kernel

theorem part_llrrrlllrllrrrlrrllr : start.l.l.r.r.r.l.l.l.r.l.l.r.r.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1b39c6c6c373339c60e666ccd0e5b36366c366c6cd80da6cd86ce719b06cd878b666cc6ccd980d9b1cc6c75b0f3839e701cccd9c6c3b1d1d8ec06b3668d86cec71a6ce360eb9c30da6c6cd1b64d8d9a073363667706cb60d9b1cec3576035a6c35ac6cd8e6361b39d1a6ce3606ad935b2036673339c6361b3635cc6686cd8d9b0d9b1b3606ce719b0ead90d66b0ecd8d9b01b39c34e9d875b035730d96b1b2d983ccc66cd8d9a366c6cd80e71a6c763b0e7606b39c63a74763b01acd6361e66738c3b48d6c9b363500d69ad0
  decide +kernel

theorem part_llrrrlllrllrrrlrrll : start.l.l.r.r.r.l.l.l.r.l.l.r.r.r.l.r.r.l.l.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.l.r.r.r.l.r.r.l.l (by decide +kernel) part_llrrrlllrllrrrlrrlll part_llrrrlllrllrrrlrrllr

theorem part_llrrrlllrllrrrlrrlrl : start.l.l.r.r.r.l.l.l.r.l.l.r.r.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6ad4d9b1ce1b0d9ce34d9c683b1c365b26cd86cd9b07638359e707333b07b0f60db1c66b0763b0e760f4766c1ce06ce336718ece1d1ad8c3b1c5ce27633b181cccec3658db361d1a6cdb30e61b360d5c6ac74cce3ac7466b036719b1ad8cd58738b9c4d9b00dccce661d19ae719b0ead90c733639d98738366733ad80d696ce34d86e718366c6b38e65c1b36371b06ad4d9b0d9b38cd803656b29b1b2b361b2b3636566c0
  decide +kernel

theorem part_llrrrlllrllrrrlrrlrr : start.l.l.r.r.r.l.l.l.r.l.l.r.r.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6ae399639c69b38366ac6ad9c0d9b1acec399706cd8dd86c0d99ccc731b38d8d9b1cc3986ad936399b386d1cc1b3639971ccb0d9b1ab356035b34d9a36731b3981d5b31cad946ad58e56d286b8d6a35b46ad501ccd9c398ec75c1d9ce039674e83666b1b34d9a0dce34672b653728d9cc3657326c72b4ec600d9b1b8dc1b36366c1ce34e71a366c35b19b399ce01b3563999cc366c6ad8366c6cd86ccd8d9b01d9b1b3986cd8d83b3635a6b4366c6cd80e96cd3668d99b341ad9b1ad361b36366c00d96a6cb50
  decide +kernel

theorem part_llrrrlllrllrrrlrrlr : start.l.l.r.r.r.l.l.l.r.l.l.r.r.r.l.r.r.l.r.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.l.r.r.r.l.r.r.l.r (by decide +kernel) part_llrrrlllrllrrrlrrlrl part_llrrrlllrllrrrlrrlrr

theorem part_llrrrlllrllrrrlrrl : start.l.l.r.r.r.l.l.l.r.l.l.r.r.r.l.r.r.l.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.l.r.r.r.l.r.r.l (by decide +kernel) part_llrrrlllrllrrrlrrll part_llrrrlllrllrrrlrrlr

theorem part_llrrrlllrllrrrlrrr : start.l.l.r.r.r.l.l.l.r.l.l.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x73366c366cd836c760d9b361b366c1b63a0d9738ce71a31b36366733186cd8d9b0d9b1b3606ce719b0dab660d9b0d6cd80d7386d8731ae636c3986cd8da64d9b1b360e66cd86cd9b0366c6ad49b363646cd9b0d9b3600d9ac356a6cd9b0d6cd839366cd86b6707306ec7619b63a306b4d68366cd86b9c1b6386cd35ce0da706d99ccc3b50d8ecd8366cd86d6a1b1d81b6368e636c6d1b0d9b1b26cd8d91b366c35cc1ad936c8d9b361b601b361b535b386d866d8ec34374e33a718366c0
  decide +kernel

theorem part_llrrrlllrllrrrlrr : start.l.l.r.r.r.l.l.l.r.l.l.r.r.r.l.r.r.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.l.r.r.r.l.r.r (by decide +kernel) part_llrrrlllrllrrrlrrl part_llrrrlllrllrrrlrrr

theorem part_llrrrlllrllrrrlr : start.l.l.r.r.r.l.l.l.r.l.l.r.r.r.l.r.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.l.r.r.r.l.r (by decide +kernel) part_llrrrlllrllrrrlrl part_llrrrlllrllrrrlrr

theorem part_llrrrlllrllrrrl : start.l.l.r.r.r.l.l.l.r.l.l.r.r.r.l.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.l.r.r.r.l (by decide +kernel) part_llrrrlllrllrrrll part_llrrrlllrllrrrlr

theorem part_llrrrlllrllrrrrl : start.l.l.r.r.r.l.l.l.r.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_llrrrlllrllrrrrrll : start.l.l.r.r.r.l.l.l.r.l.l.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1e3b360db8769b039d686ce0e7646d8eb41cdb0e9c0d68dc3b3661d9b1b360759ac3b3634d9b181d9a3ad360eb4d8799b1b31d301e4ecd835b16ccd9b039d9a1d99b3601ad3668c355b1b3633706ccd98b4d9b1b1b3186b4d9c63596a6cd398c1b70ecd83665b1b36337036786ad35a6071b1d2d6c6c3ad366c68366c6cd86ad86cc75cc638d9b1836696c7386b59ac6c1b36366c366c2d8d9b1b8dc1b3706b4d80ecd1d99b306d8b6635b36607639c3acd8d8366c5b1cc74b5a6c035b10
  decide +kernel

theorem part_llrrrlllrllrrrrrlr : start.l.l.r.r.r.l.l.l.r.l.l.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6b4d9a366c6cd86d8356c75a6b40eb4766cc1e363ad35a03666b4d987336c706e8da7666c03669b344dac71a6cd9b0db0e9c1b36366c366c366cc70d9b1c6cd8d1b36366c366cd8073336c66cd8db06d8c1b9336396c99b08db196c759ac1b366c36c2d396cd81cd8cd8e5b358366c731b33616c6d8d9b0db0d981b3633669b60ec65766c0f1b1d9b06d8cb6396c81ad85b366c36c3a70d9a6b706d8e0d6d331b36351b36366c366cd81b666c3b0d9b0ecd80db1c69b638d86cd8d3668d6cd86d835aa6cd1b366c36c0366b10
  decide +kernel

theorem part_llrrrlllrllrrrrrl : start.l.l.r.r.r.l.l.l.r.l.l.r.r.r.r.r.l.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.l.r.r.r.r.r.l (by decide +kernel) part_llrrrlllrllrrrrrll part_llrrrlllrllrrrrrlr

theorem part_llrrrlllrllrrrrrrll : start.l.l.r.r.r.l.l.l.r.l.l.r.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1ad62d9366c6cd8d9a18da5a6b36639c2396c9ad636709b9369b843666c5b26cd8d8d98c6b58b4d9b1b3636186cb64d9a731396c9ad639c20b6366c6cd86cd8d9b0726cce66366c35ac6cd835ac6c1b363670d9b1b360b366c6cd86ccd8d9b06d21b368d9c366c6cd82d8dd86e1ae36873b0dd8371b81b3839c6c6d38e6166b3635b26d90d9b1ab4db20b606cd8d9b0d9b0da70db31d46b4d6a0d9b1b361b36366c16c6b66366c366cd835b18366c6cd86cd85b1b3b4371b8366e0d6c6c1b3639c366c6cd82d8dd86c6cda1ba378371b071b01b48
  decide +kernel

theorem part_llrrrlllrllrrrrrrlr : start.l.l.r.r.r.l.l.l.r.l.l.r.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6ce3366c66b60d99b16c9b3636366c30e96ce386b2d4d9a7310e766c1aad8d9b19b81b3b43566ce3038d8d6b66361d9b1b31b4d8d981b36366c366c369b0d5b31d46cb5365b206b4b639c35b3399a39c0d9b1b361b3616c738eb60dc6b8366e0d6b1b01d5a6b43b363668d9b1b3603a5ad6361d96cc6cd8d980eb4d879c6c6cc6d306b4b639c35b33668e7006b588
  decide +kernel

theorem part_llrrrlllrllrrrrrrl : start.l.l.r.r.r.l.l.l.r.l.l.r.r.r.r.r.r.l.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.l.r.r.r.r.r.r.l (by decide +kernel) part_llrrrlllrllrrrrrrll part_llrrrlllrllrrrrrrlr

theorem part_llrrrlllrllrrrrrrrl : start.l.l.r.r.r.l.l.l.r.l.l.r.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b0dc6cd8336b61d86cd60d9c6c6cd8e7059b366c366cd8390d69b363619b36366c366c6cd835b06ccd9a2cd9b1b1b36366c18366cd86d87274b66c1ce3670d9b360b636c761b21b3634d99b360cd6c6cd86b61b360e66c738d85b1b36366c366c6cd830368cd99b4c6cd8d986cd8d9b0d9b3606d6c3b0d9b0ecd81b4d9b0d9b360da63b1c6ce34d9b1a0d9b1b361b4d9b072763b0da6d01b36364d9b360d6cd86d835b2738d946cd9b0db0366cd876986cd86b99cc6ce606d366c39b3360d9396ccd9806cd88
  decide +kernel

theorem part_llrrrlllrllrrrrrrrr : start.l.l.r.r.r.l.l.l.r.l.l.r.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1b63366c3738d3671a0dc6cd86d87274cd66b40d9c65b1d2d69b06cd8e70d99b0b6366c6cd86cd86cc0ecd9879c6c6cce606d8ce635ccce6607663ad3968367196c72d69b00d66cc4d9b1b361b36366c1b366c366ccd81b36366366c6cd8371b361b366c06d8ce66738d0db363670d9b1b360369b361b661b361d2d9c7386cd8d9c01b36366c366cd836b1d8366c6cd86cd9b06d9c36c0d9b1d86cd8ec1b36366c359b1b3606d8cd99b30f3398e673006cd8e99b08
  decide +kernel

theorem part_llrrrlllrllrrrrrrr : start.l.l.r.r.r.l.l.l.r.l.l.r.r.r.r.r.r.r.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.l.r.r.r.r.r.r.r (by decide +kernel) part_llrrrlllrllrrrrrrrl part_llrrrlllrllrrrrrrrr

theorem part_llrrrlllrllrrrrrr : start.l.l.r.r.r.l.l.l.r.l.l.r.r.r.r.r.r.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.l.r.r.r.r.r.r (by decide +kernel) part_llrrrlllrllrrrrrrl part_llrrrlllrllrrrrrrr

theorem part_llrrrlllrllrrrrr : start.l.l.r.r.r.l.l.l.r.l.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.l.r.r.r.r.r (by decide +kernel) part_llrrrlllrllrrrrrl part_llrrrlllrllrrrrrr

theorem part_llrrrlllrllrrrr : start.l.l.r.r.r.l.l.l.r.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.l.r.r.r.r (by decide +kernel) part_llrrrlllrllrrrrl part_llrrrlllrllrrrrr

theorem part_llrrrlllrllrrr : start.l.l.r.r.r.l.l.l.r.l.l.r.r.r.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.l.r.r.r (by decide +kernel) part_llrrrlllrllrrrl part_llrrrlllrllrrrr

theorem part_llrrrlllrllrr : start.l.l.r.r.r.l.l.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.l.r.r (by decide +kernel) part_llrrrlllrllrrl part_llrrrlllrllrrr

theorem part_llrrrlllrllr : start.l.l.r.r.r.l.l.l.r.l.l.r.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.l.r (by decide +kernel) part_llrrrlllrllrl part_llrrrlllrllrr

theorem part_llrrrlllrll : start.l.l.r.r.r.l.l.l.r.l.l.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.l (by decide +kernel) part_llrrrlllrlll part_llrrrlllrllr

theorem part_llrrrlllrlrl : start.l.l.r.r.r.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x752bd45a72d366c6cc3acd6c0d58d5cb4dc6c7381d40cea4ead89ecd8c766c6b4399b387333666d81cf0f1d681ad3a7407a4bb89d9c6b075b1d075a6b36371c0eb3371ae1b301cae7901d3b3366366839c7619cec3b5a0dc7380eccc7a73361d639b1e06ce8ec761d98f33601b4cd74f2006bb0b4da75901dce3c3b18669b98bb3339c6d86cc1e66d3d06b6079c731b370ec1d8ccf63c87376076301e4ce7903d3199e8f30eb935d8839760d5d9c3a1861d40
  decide +kernel

theorem part_llrrrlllrlrrllllllllll : start.l.l.r.r.r.l.l.l.r.l.r.r.l.l.l.l.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1abce1d0ce71ce19dc6c35e60f31d81ad8bcc79c1d6c0376923d1d661d726b41aec1caeccc7a431db63c1d9c6e06ae66db0399ec7601b66730db37436c0d96b61b32d9c6c6ce366c01b4f30db5b0f0771c0dc9b46db19cc36b366c36c00eaec36393b3863d8ecd83676075ad1b41b633b5b0db340e5b35a35ac0399b3867670f3b0dc0dc66b8d800
  decide +kernel

theorem part_llrrrlllrlrrlllllllllrll : start.l.l.r.r.r.l.l.l.r.l.r.r.l.l.l.l.l.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1b8e34ecc76786c1db31b40f930d9b173353661b36362d9b361ad9b01b4b69b4366cc5ad9c36cc06b62d64da5b236d8786c6d9b0ec399d1ce3981b8dc2db31b661ad601b2d99b3670399d6c6d80d69734d86ccd8b6ce1b980d65cb686ccb66c6d1b363c81ad8bc71c3666cd85b38d93671a00f297638d9d86cd983ad8dac0db1d86e37076c760366c6c6ccd16ccd9b0e66cd81b5a3a35a7586cd3b3406ccd9a2da6c6cd9b0366b1b35a1b3a359d80396cd6366b07b1d074e371b83d381b6339ccd9b0d9b36035ad399cc35a74ce60366c6b45b366c366cd81d68e8d67586ceb000
  decide +kernel

theorem part_llrrrlllrlrrlllllllllrlr : start.l.l.r.r.r.l.l.l.r.l.r.r.l.l.l.l.l.l.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x76cd8db0766c761b381b2d6c71b4d9b0365d8ecc3b1d9806d9d1b30e9b3b60d9b80d9a5ad6c1b32d9b1b986cd8f3006d3b30dcd8db0766761ae03726d1b671cc39b3d8366c00ececd8367436c7435b366c366cd81d9ad1b5a03d8ec367607666ce986cd81ad8ce9b36366c35a6cd80d6cd8e6730d9b1d8ce600d719b3b0d7074e1d998f63b0d9d80d7619ccf4c367400
  decide +kernel

theorem part_llrrrlllrlrrlllllllllrl : start.l.l.r.r.r.l.l.l.r.l.r.r.l.l.l.l.l.l.l.l.l.r.l.ok :=
  Work.join start.l.l.r.r.r.l.l.l.r.l.r.r.l.l.l.l.l.l.l.l.l.r.l (by decide +kernel) part_llrrrlllrlrrlllllllllrll part_llrrrlllrlrrlllllllllrlr
