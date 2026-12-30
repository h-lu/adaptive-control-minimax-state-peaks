module

public import PeakReview.Proofs.MixM4.Part0039

/-! Mixed root 4, leaves 785148 through 804676 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrrrllrrrrrrlllll : start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x74e3a70e99d30d369b16b64d9686d362da6c46cd8db0366c6cd866b4da3569b6710d9c5ad3683b1c0ba747664e874ce9c1d8c6b67631366c5b48d9b17366b426cd8b66c435ac9ad1ad9d8c4d996d20d9ad1b3981cce98d9b0e4d99726b66c46ccb66c4d6cd886b4d68d9726b66c41b366c04
  decide +kernel

theorem part_llrlrrrllrrrrrrllllr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1ad3b236cd89d90da746d3a83b18d6cd26cd8b646cd8ba71366c5c86d98da2d6ce49b362d906cd6366c0e99d31cce9869b38b535a369b169ad9b10d69ad1b38b4d6cd8835b02d5b3626d9b11ab66c4dad621ad3cc8d6cd89da641b36c16cd8b64dc6c5a369b169b92d9b10da5b53626cd8b646cd8b64d9b16cd8836c276713a2dad89d13a9c5e64e88b66c5a72d6c474b5b13a1b362d365b362366c5b36272d6c4190
  decide +kernel

theorem part_llrlrrrllrrrrrrllll : start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.l.l.l.l (by decide +kernel) part_llrlrrrllrrrrrrlllll part_llrlrrrllrrrrrrllllr

theorem part_llrlrrrllrrrrrrlllr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x6ccb66c6cd85356ad4d88da65b2e64d96c89ab6731ad84365acd29ad51ab5a6535b3620
  decide +kernel

theorem part_llrlrrrllrrrrrrlll : start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.l.l.l (by decide +kernel) part_llrlrrrllrrrrrrllll part_llrlrrrllrrrrrrlllr

theorem part_llrlrrrllrrrrrrllrlll : start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1ad4d68d996d26ae435a6d1ad368366c6d83669cd8e174e8e9d0e9c74c366cd86cd826ce62e99cc73361b3670d9b046b4d8d9ce1cd82e9d1d31d3a3a741b36366c39c6cd81366cd85d334e99d30d9b1b361ce8d9b021b34e66c6b61b363b0366cd3568db1c0cd9d8973398e66c367386cd826e4b66c6cd86ce70d9b041b4da8d5a6ad0e71b4da035a6d1ad3b3621b4e8da741b363b06d2d9b1b361b3636c1396cd8d6c7608d6b63a174ccd9a39c6cd86ce7026cd8b6a6cd8d9cc10dad358ec61b6685b4b66c6b46cd8db04e5ccd9b1d820e71b361b39c02
  decide +kernel

theorem part_llrlrrrllrrrrrrllrllr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x6b4d68d5a6b66c435a6d1b4da0d9a732e98e65b236c706cd9a6cb473066cec63a6731d3361b3636c0da6cd3668d9b1d80d1b65b26b43b350da6d0b66cd8d68ec61b59ac7210db274764c74e8ea706b5a64d6c8e5b3b189b362dc90db26d16b66935b2035b26c6cb64d96c86d936365b26ad902
  decide +kernel

theorem part_llrlrrrllrrrrrrllrll : start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.l.l.r.l.l (by decide +kernel) part_llrlrrrllrrrrrrllrlll part_llrlrrrllrrrrrrllrllr

theorem part_llrlrrrllrrrrrrllrlrll : start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_llrlrrrllrrrrrrllrlrlrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd8b749365b36235b1b45b3626cdcc6c435a9ad1b32dc935b3620d9b1b360da9b36366c16ae99a366c6cd6826ce62e9b846ce98ba6b6136d1b1721b35b1d0ba71a74ce986cd9a36738137316ad9a366c6cd82369b34d9b05aba668d69ad1ab535a09b362e6cd9841ad35a356a6b40
  decide +kernel

theorem part_llrlrrrllrrrrrrllrlrlrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x72d69b1b363b04d9b16cdb1c2366c5ab58e71ce1b39c09b362e99d3a10d6ce49ad91ae66cd8ec1366c5aec620e71b361b39c0e99a74ce986cd8d9b0e71b3605ad368da635a6b46b4da0d9b1b361b4d8d9b026b63b1ad86ec0ba669ad3a3a61b34d9b0d66b1b36046ae998d9b1b386b4d68d9b02e999ad3a391b36366c366c6cd81399e8e16d4d66c6ad4d9821b36366c367386cd82d69b46b4da1ad368d69d06d4da8da9b0e71b54da81366c6e8d85d3a3a63a7474e8366c6cd86cd9b023a669b361b36366c371b3605ad3a3a635a6b46b4e0d9b1b361b36366c09ad8ec6d1bb02e999b4e346cd8d9b0d69ad1b36041b36366c359ac6b3580
  decide +kernel

theorem part_llrlrrrllrrrrrrllrlrlr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r (by decide +kernel) part_llrlrrrllrrrrrrllrlrlrl part_llrlrrrllrrrrrrllrlrlrr

theorem part_llrlrrrllrrrrrrllrlrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.l.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.l.l.r.l.r.l (by decide +kernel) part_llrlrrrllrrrrrrllrlrll part_llrlrrrllrrrrrrllrlrlr

theorem part_llrlrrrllrrrrrrllrlrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6b66935b235b3b189b362da436c9b45ad939968367386cd83669b346cd8ec1ad3a35a7436716b4e8366cd86cd81b3670e9c74c74e3a61b36366c05b36366c366ce1b360b5a746b4f21ad3a35a741b536366c39c6d4d81366c6e8d85d3a393a71d38366c6cd86cd9b021ad35a3b18d9c5b4e86ce2e711b3636c0d9a74ce6399730db1d80d35a6b1b3636c1b4e8e9d0da7474e8366d361b39c06cd9c3a674c74ce986ce70d9b0186cd8d5a6ac3671b4da035a6b46b2e4d6cd886b4d68d69ad06cd8db06cd2e99cc74ce61b63b04d96b4d68ec62366cd8ec174cd3a674c366b46cd826cd8b5ac6d8d9b04366cd8d96c391b66b1a16b92d9b1b361b363b04e5acd636c70839c6cd86cd9c02
  decide +kernel

theorem part_llrlrrrllrrrrrrllrlr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.l.l.r.l.r (by decide +kernel) part_llrlrrrllrrrrrrllrlrl part_llrlrrrllrrrrrrllrlrr

theorem part_llrlrrrllrrrrrrllrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.l.l.r.l (by decide +kernel) part_llrlrrrllrrrrrrllrll part_llrlrrrllrrrrrrllrlr

theorem part_llrlrrrllrrrrrrllrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6cd358ada746d3a1d3a3a706936574ce98d9b0c8d9a6c56d3a8db3627643a7474e836c626d362e9c7531cce987624365cce6365b0c6ad9b1b36116ab99cc6cd864d65b36366c320
  decide +kernel

theorem part_llrlrrrllrrrrrrllr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.l.l.r (by decide +kernel) part_llrlrrrllrrrrrrllrl part_llrlrrrllrrrrrrllrr

theorem part_llrlrrrllrrrrrrll : start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.l.l (by decide +kernel) part_llrlrrrllrrrrrrlll part_llrlrrrllrrrrrrllr

theorem part_llrlrrrllrrrrrrlrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6cb66c6cb6135acd622d56cd8d9b0a6cb6650d96cb6365a89ad6916b5a6b136c88d69d1b4e86ce2da7066d9368b5b29ad0db26d16d93623987336365b0cd69b46b4da1b38b5a6d061ad3a369d0da746d3a0d35b29ad46b653671686b6535a35a9ad06d8ec0e674c6cd866b4d68d969ae6435a6d1ad3683981b4ce98e65cc36c9b46d361d33369b04d9a6cd1b32da70d997320d9b1b360e9c74e1ccba619b4d8b5a9ad0da6c5ad4d683b186cd8d9b0b5a746b4e86ce2da741a06d3a0
  decide +kernel

theorem part_llrlrrrllrrrrrrlrrll : start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6ce98db0
  decide +kernel

theorem part_llrlrrrllrrrrrrlrrlrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6d9368da6c36c9b46d360e9359ac6b64d686d969b2d41b361b399cc6d836b358366c1acd8d9b136cb535a0d8d9ad8d686d66b06e06d8e0d69b46d3a1b38b69d06b59ad136c8dad49b436b361e1b1ad693683a4369b1b4d86d36369b035a9ad1ad35a1b362d69b41b39974c6b6436b3560da6c34d99d3363a66c3986b59ac61a366b64d686d66ac1ce19b2d9a6b4635acd630d06d3a3b270da7474e836b526d16b664e65a86d6a4da2db26d106d4d8d6c9b64369b1ad93680
  decide +kernel

theorem part_llrlrrrllrrrrrrlrrlrrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6b5365a366c5b26b66c435a9ad1ad4d9683669b34696ce2da7436716ce23b1c46ccba66c74ce61a46b358ec62da7474e1b38ba706cd8db08d9a5ccd8e99b0db1d086b536717389ae710db34d968356a6ad4359ac69738ba639c5d30db1c46ccb669ccd87240d6cd89d91d69386b4ea36ce2741ab59ad1935b28e5acd63b189b362d9a4356b35a29ad946b5a99366c5b20365b26d91b2d935b21ab64da365b26b640
  decide +kernel

theorem part_llrlrrrllrrrrrrlrrlrrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6da4da2d6a6cb436d26d16d362359b34732da70d6cc873669b2d81b361a6b3668cda7474c6ce2da741b0d99b36399b0c361b34d968d6cc9ad0d9b2d8d96c8366c335ac6ce2e9c35ce21b669b2d06d361a0d69b51ad9c4ea1ad368d69d06b59ab44db22d5acd6326b94396ad356a26d916b59ab44db220d6c9b46d93686d93636c9b40
  decide +kernel

theorem part_llrlrrrllrrrrrrlrrlrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.l.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.l.r.r.l.r.r (by decide +kernel) part_llrlrrrllrrrrrrlrrlrrl part_llrlrrrllrrrrrrlrrlrrr

theorem part_llrlrrrllrrrrrrlrrlr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.l.r.r.l.r (by decide +kernel) part_llrlrrrllrrrrrrlrrlrl part_llrlrrrllrrrrrrlrrlrr

theorem part_llrlrrrllrrrrrrlrrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.l.r.r.l (by decide +kernel) part_llrlrrrllrrrrrrlrrll part_llrlrrrllrrrrrrlrrlr

theorem part_llrlrrrllrrrrrrlrrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1b36366c2d69b46b4da1ad368da741a359ac5b4e3a63a71d30c3669b345b3a3670d9d1ce0c6cb99cc733610d96c6cb45b38b9c4d9c5ce231acd2e65cc732d9186b34ba71d31d38d86365b36366c20ec4
  decide +kernel

theorem part_llrlrrrllrrrrrrlrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.l.r.r (by decide +kernel) part_llrlrrrllrrrrrrlrrl part_llrlrrrllrrrrrrlrrr

theorem part_llrlrrrllrrrrrrlr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.l.r (by decide +kernel) part_llrlrrrllrrrrrrlrl part_llrlrrrllrrrrrrlrr

theorem part_llrlrrrllrrrrrrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.l (by decide +kernel) part_llrlrrrllrrrrrrll part_llrlrrrllrrrrrrlr

theorem part_llrlrrrllrrrrrrrlll : start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1ab68b66c4d6d235b626369b169ad9b11ad62d9b136d20cb66c5a72e474b6c4dc86b4d9b168d9b169d2d6c414dd265ca6b66c4e8b749916b4ce4d6c5a6b46b93828db499729d4b66c4f22db499172db13a3a6366c5a6b6c472d6c4e0a6cd8d9b0e56cd82e56a6e4cb944365a6b66c46cb66c4dab621ab4db362365b3626d9b106d85cb5366c5a366c5a6b98b66c4365b58c9b362d46cd8b5371b1683689b66c4ea2d6b62744dcc9d16d9b13a22d9b169cb6c474b66c4f21b362d365a366c5a72d6c4191ab68b66c4d6b622e96b62744da716cd89ad9b116ada2d9b135ad888b66c5a74b66c474b66c4f21b362d366c5a366c5a74b5b1064dd265a9ad6c4e8b749916b5b138e4d6c5a6b691ad6930a0
  decide +kernel

theorem part_llrlrrrllrrrrrrrllr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1cce6366c2ec9c5d9327532ec9c44d9b1ad85b38d9b0e71b38239c5b389ccb9c46d4d8d9b0db29b46d3609b2e64d96c8d9b1b31b36366c10d9b1b45d32e99365cc89ccb57386ad446cd8d9b0bb2716d936874cba99135b1d16ce366c39c73820
  decide +kernel

theorem part_llrlrrrllrrrrrrrll : start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.l.l (by decide +kernel) part_llrlrrrllrrrrrrrlll part_llrlrrrllrrrrrrrllr

theorem part_llrlrrrllrrrrrrrlrlll : start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1d33a742d6a6b4d6366b4136b61b16d6c236ce1b16db09b4cdb1b42d9b10d76316ccd9a399b361b39c09b362da9b36366c11d33a70b6a6b36366b04db61bb05b3a620d69ac6b4d682da9acd8d5a9ac172cda668d6c6cd6826da2ea6c46ce98ba9b61366c5c874ccda71c8d9b1b361b36366c0b5a74726b4d68da61ad35a35a6cd813726b36359a6b05ab699a366c6b35a08da9acd8d66a6b05aba668d69ad1ab535a09b398ba6b6106b3635a6b413731b1726cd8b66c46ae668b66c4e9ab6886cd8b9b1366c5b3623731b16cd89ad8b66c41b6172d9366c5a366c5a6b62d9b10e6d85ad4d89b362d91b362d9371b1683688
  decide +kernel

theorem part_llrlrrrllrrrrrrrlrllrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_llrlrrrllrrrrrrrlrllrrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b362d7493596cd88db1b616cd89b2dcc6c435b26cb46cd8b749365b3620d9b1b360dac7636c16ada668e26d8b991b68ba9c4d9b1721acd63b1c2e9c74c74e8e9c1d8d9b04d9c96ad9a36236a6cd8d9b05aba668d9b426cd8ba7106b3635a6b40
  decide +kernel

theorem part_llrlrrrllrrrrrrrlrllrrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6d2d69ad1b3636c1366c5b35b1d82366c5ab668e71b386ce70274e8dd0ba674e8435acd63b189ad9a46d2d69ad1b3636c1366c5b35b1d0839c6cd86ce703a71cc74e3a61b36366c366cd816b4da3698d69ad1ad36835a6b46b4d6826b636b1b82e99a6b4e8e98736b411aba668d9b1b361b36366c0b699a6b4e8e986b4d68d69ad04e66d8e16e998e9ad821d33a63a674c366ce1b360d69ad1ad35a1b362d69ad06cd8d66c366cd80d9b1b8d86b4e8da635a746d3a0d9b346ce700ba669d33a61b36366c366cd816b4da3698d69ad1ad368366c6cd86cd8d9b026b636c6b61bb02e99a6b4e8e986b4d68d5a9ad041ad366c366c6cd80
  decide +kernel

theorem part_llrlrrrllrrrrrrrlrllrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.l.r.l.l.r.r (by decide +kernel) part_llrlrrrllrrrrrrrlrllrrl part_llrlrrrllrrrrrrrlrllrrr

theorem part_llrlrrrllrrrrrrrlrllr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.l.r.l.l.r (by decide +kernel) part_llrlrrrllrrrrrrrlrllrl part_llrlrrrllrrrrrrrlrllrr

theorem part_llrlrrrllrrrrrrrlrll : start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.l.r.l.l (by decide +kernel) part_llrlrrrllrrrrrrrlrlll part_llrlrrrllrrrrrrrlrllr

theorem part_llrlrrrllrrrrrrrlrlrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd8b93699ba16cd88e666e45b3627535b443673174d89b5b0d8b91b66362e4e5ad385b3620da2e5a9b362d1b362d35b16cd8874db0b72c71396c8e5b26cd8b41c4d5b45b362735b11cd6c4e1b362d35d316cd88d72c5b3626da4196cd8b4da5b3623696cd89ba435a6cd8b46cd8b4e96cd8828
  decide +kernel

theorem part_llrlrrrllrrrrrrrlrlrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x7359b342dcb1b4d9ad04d9b16e2366c5cdb09ad8e35b1b42d9b10d9b6385d334e99cc366cd86cd826cd8b6b1b36366c11d33a742d72c6b4d6366b4136b61b16da20d66c6b35a0b6a6c5ae99a326cb946d8b99366c5a1cccd69c74c359ad1ad35a0b699a6b4da36986c4da6e85aba668c8da9acd8d69ac16ada668d89b68ba641b59ac1366c5c9b362d9b11cccdc8b66c4e9ada21b362e6c4d9b1723731b1726b62d9b106d16b4d9b168d9b169ad8b66c43996d4a72d472d4d9b168388
  decide +kernel

theorem part_llrlrrrllrrrrrrrlrlr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.l.r.l.r (by decide +kernel) part_llrlrrrllrrrrrrrlrlrl part_llrlrrrllrrrrrrrlrlrr

theorem part_llrlrrrllrrrrrrrlrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.l.r.l (by decide +kernel) part_llrlrrrllrrrrrrrlrll part_llrlrrrllrrrrrrrlrlr

theorem part_llrlrrrllrrrrrrrlrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1d4e8bb2713a65d322da6c5b49b2d9b11ad35a2d9b13673398dcc21b38b4d5b362366c5b3626b66c41b36366c1365b386cb645ab66c4db4d88b65b3626d5ad1135b3627645ad9b13b32223ad389d16b65a9ab5136b887538bb31c6173398dcc2d9b1356b46e4d88b96738d16cd89d356d1136c6c5b3626cb66c4673398db0b66c4d5b46ccd36cc2226d36369b0e71b4e0b65b4d89ba45b5ac326ad9b136ad688b66cda279110d9b1b36196ad35b362356cd89b69b10d69b46b4db320db1c26ad4d5a8b732747664e874e8ea741d8c474cba64d96c8b65b3626b66c46d336ce1b137334d9b086ad36cd88d5b3626db1b106cd8d9b04e67386ae616b66c4ec8b5b98d89d5b1136cc9d45b66c4ec8c20
  decide +kernel

theorem part_llrlrrrllrrrrrrrlr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.l.r (by decide +kernel) part_llrlrrrllrrrrrrrlrl part_llrlrrrllrrrrrrrlrr

theorem part_llrlrrrllrrrrrrrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.l (by decide +kernel) part_llrlrrrllrrrrrrrll part_llrlrrrllrrrrrrrlr

theorem part_llrlrrrllrrrrrrrrll : start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6b4d68d96cd89b6435a6b46ad36c839c35ca6b46b4d9b1686d9368b5ca738b418da674c6d3369c19ad35a365a6b4366c5b2d35a08b66c5a6b66c46cb66c4d6d88738b4d6cd88d969ad9b10716b4d9b168d9b169d2d90d5ca6cd8b46b4d9b168326e713a37498dcc9d1b66c4e832da5a6b472d386b4d968d6c5a6b41435a6d1ad36a1b38b5a6d06c6d9368b5b29ce2d435b26d16d93688e7074ce98e6730cd9b16ad35a1b362d9b1185ab4dcc8d6cd89d90d69b46b4ec83b18d5b629b362d46cb94d9b1686dac4da2d6b6326cd8b506db03a9c764c74e3a9869ce2d3568d9b169adb10d6a6b46ce2d4d5a0e08
  decide +kernel

theorem part_llrlrrrllrrrrrrrrlr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1ab535a2e99d31d33a61935a6d16cb64d96c88d5b1ac5d4cbb264e9974c89ad368b65b386ad443595ccd8e66c29b362d69ad146cd8b99b1b3614e65ab5356a20
  decide +kernel

theorem part_llrlrrrllrrrrrrrrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.r.l (by decide +kernel) part_llrlrrrllrrrrrrrrll part_llrlrrrllrrrrrrrrlr

theorem part_llrlrrrllrrrrrrrrrll : start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x738
  decide +kernel

theorem part_llrlrrrllrrrrrrrrrlrll : start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6ad66b1a4d6cc8e5b358ec709b362dc90d5ab58c9ad46b69a4d6c8367386cd8399b1d3398763b05ad368d69d0d69b46b4da0d9b1b609b36398ba674c6d38e9874ec11ccd8e99b0d9ce1b360b5a6d1ad386b4da35a6d06cd68d9b341366c6cd85d334da7474c3b1b360873363a66c398d69b46b4e86cd8b5a6d06d8ec0d9b1a74ce98da7474c3b1836366c73361b363b05ad368d69d0d69b46b4e8366cd86cd826cd8e62e9c74c74e8e986cd8db041ad359ac366cd80d6a6cb46cd8b64d96cd886b535a35a6cb41b3636c1b4cb99b1d339871365ab5a323676385ace99c8e26cd8b6a643695d3363a6730d26ad69ad191b34ba6731d339876384d96b35a348366b46cd80
  decide +kernel

theorem part_llrlrrrllrrrrrrrrrlrlr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6b694d9b16a366c5b326cd8b436b589b45ad94d9b16a0d9a6cb619b32da70d996ce231b62d9b1b2d861ad3668d8d9d1ce1ace8d9d0730d99b363a66c341ad3668d99b386d9c1366cd8d96c0d9b0d9a73361a6b4e8da7436716b4e83986d33a66c74ce98606cd8db0365a6d91ad9b13b21b2d35b2396cd89b641ad66ad136c8b65acd68c9b362d990e5ab4d5a89b645ad69b34636c88365b26b646b64db21ad936c8d6c9b640
  decide +kernel

theorem part_llrlrrrllrrrrrrrrrlrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.l (by decide +kernel) part_llrlrrrllrrrrrrrrrlrll part_llrlrrrllrrrrrrrrrlrlr

theorem part_llrlrrrllrrrrrrrrrlrrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b92d69b34763a1366c5b362366c5ad98dac6cd826e8d8b66c4365ad3668e626b6691b4b5a6cd1b363b04d9b16cdb1c20d9b361b39c0e6674ce986c5b4cd366c5ad30d1b4cb56d33451b96370b56d33468d974a1d33a63a674c36c760b66c5ad3a1b362d69ad06c8d9b1ce16d334da746d38323a669d38e986cd68d9b05ad38e98d69ad1ad3a0dc46d8e9b0b56d334641cd6b40d9b17326cd8b66c46e6362e4d9b16cd886b664d9b168d9b16cd26cd8b66c41b36366c1cada94d6a35a6cd8b435ac65ccce99d30a732da947532dcb14d9b16a0e0
  decide +kernel

theorem part_llrlrrrllrrrrrrrrrlrrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6ad9ac64d728d96cd6349b362e6435acd5a26d916ad66b464d6cc8366c6cd83669b3619ad3a369c36716d3a0c6d8cd9b1cce6116cd366c370b69d1d31ad3a35a741936c65ace99a286cd8d96c336716d3a1b38b67118d6c66ce6365cc30cd9a73361cc6b4e8da7435a6d1ad3a0dc1b634e99cc74ce9861a1b6366c0d6a6cb46cd8b5365b3621ad4d68d6a732d06cd8db06cad9a6cd85356d8a3996d98a6b50d96cd8d96c26b5ac45b32d9a733614d5ad628360
  decide +kernel

theorem part_llrlrrrllrrrrrrrrrlrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.r (by decide +kernel) part_llrlrrrllrrrrrrrrrlrrl part_llrlrrrllrrrrrrrrrlrrr

theorem part_llrlrrrllrrrrrrrrrlr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.r.r.l.r (by decide +kernel) part_llrlrrrllrrrrrrrrrlrl part_llrlrrrllrrrrrrrrrlrr

theorem part_llrlrrrllrrrrrrrrrl : start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.r.r.l (by decide +kernel) part_llrlrrrllrrrrrrrrrll part_llrlrrrllrrrrrrrrrlr

theorem part_llrlrrrllrrrrrrrrrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1d38e98e9c74c335a6cb46cd8b4d6cd886b535a35a6b41d8c366c6cd85ad36a35b36276435a6d1b4e8342e9c74c74ce6196cd8b4d968d9b1726b66c435a6b4732d35b3620d9b1d826cb64d96c8b5a7646d9b13b21ad3a8d6cd89d41d310e99b1ccd866b4d68d69ad0d9b16b4da0d86cd3668b69d1b4e86ce2e9c185b36366c2b5a6b46ad36ce21ad368d69b41cc4d9a6b456d3a3b2743a71d38320
  decide +kernel

theorem part_llrlrrrllrrrrrrrrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.r.r (by decide +kernel) part_llrlrrrllrrrrrrrrrl part_llrlrrrllrrrrrrrrrr

theorem part_llrlrrrllrrrrrrrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.r (by decide +kernel) part_llrlrrrllrrrrrrrrl part_llrlrrrllrrrrrrrrr

theorem part_llrlrrrllrrrrrrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.r (by decide +kernel) part_llrlrrrllrrrrrrrl part_llrlrrrllrrrrrrrr

theorem part_llrlrrrllrrrrrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.r (by decide +kernel) part_llrlrrrllrrrrrrl part_llrlrrrllrrrrrrr

theorem part_llrlrrrllrrrrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r.r (by decide +kernel) part_llrlrrrllrrrrrl part_llrlrrrllrrrrrr

theorem part_llrlrrrllrrrr : start.l.l.r.l.r.r.r.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r.r (by decide +kernel) part_llrlrrrllrrrrl part_llrlrrrllrrrrr

theorem part_llrlrrrllrrr : start.l.l.r.l.r.r.r.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r.r (by decide +kernel) part_llrlrrrllrrrl part_llrlrrrllrrrr

theorem part_llrlrrrllrr : start.l.l.r.l.r.r.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.r (by decide +kernel) part_llrlrrrllrrl part_llrlrrrllrrr

theorem part_llrlrrrllr : start.l.l.r.l.r.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r (by decide +kernel) part_llrlrrrllrl part_llrlrrrllrr

theorem part_llrlrrrll : start.l.l.r.l.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l (by decide +kernel) part_llrlrrrlll part_llrlrrrllr
