module

public import PeakReview.Proofs.MixM5.Part0003

/-! Mixed root 5, leaves 87205 through 109005 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M5

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrlrlrlllrlrrr : start.l.r.l.r.l.r.l.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x79c3c39b363644f31ec781ce366b61b361b68d9b036c6cd8d9b0d9b00d56cb926b651a6d372a370366c9cdb1b06cd8d8d935b1ccd86cd81ce364d9b51b21db18db226da6b60db6c0db1b361b361b36c366c0dd8738d8d86e8d9b1e3c36078e363b1d86c36730d9b1d8f0d86cd80d9b1b1b36361b6b18dc8766c6cd86d839b363663601ae33c62da5d24d9c65b398c8d93965aa736363662d9cc71b63846cd6a037d3b0781c6b6526d4da8d1b6c3766c0d6d3b036731b83a7474e1b3634db1b0ecc79c0763b0f1b80de4575a3b3428db29b651367196ce39d0d89aad951d20dc6e86d26a7939c8ea9b50d5a939984
  decide +kernel

theorem part_lrlrlrlllrlrr : start.l.r.l.r.l.r.l.l.l.r.l.r.r.ok :=
  Work.join start.l.r.l.r.l.r.l.l.l.r.l.r.r (by decide +kernel) part_lrlrlrlllrlrrl part_lrlrlrlllrlrrr

theorem part_lrlrlrlllrlr : start.l.r.l.r.l.r.l.l.l.r.l.r.ok :=
  Work.join start.l.r.l.r.l.r.l.l.l.r.l.r (by decide +kernel) part_lrlrlrlllrlrl part_lrlrlrlllrlrr

theorem part_lrlrlrlllrl : start.l.r.l.r.l.r.l.l.l.r.l.ok :=
  Work.join start.l.r.l.r.l.r.l.l.l.r.l (by decide +kernel) part_lrlrlrlllrll part_lrlrlrlllrlr

theorem part_lrlrlrlllrrll : start.l.r.l.r.l.r.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1b36366c366c6cd83a4d9b1ad361b36366c18d9b1b361b36366c16cd8d9b0d9a6cd82369b1e637239b0736368db63876c3a7074f1a06ccd9b0dac1b4f18d9a39ad9a36c1b66b0da741ce9c36d1cc0e56a6b46b635b30e98d6cc6d863a719d38c0d6cd1c1b36369b0d9b1b4da0db31c35a6c6d3c635a1b36356a6b41d20d9b1b361b366c16cd366c35b309b366c368b5b31d11ad363a65b4c9ab94366c6b4d683935a6c6d32e993996a1b36359ac1366c6b4d86ccd9b05b3635a6c359b36082
  decide +kernel

theorem part_lrlrlrlllrrlr : start.l.r.l.r.l.r.l.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1d6c35cc74366cd86cd8d9b06d8c3c726b6366c6cd8390db38db5ac1bc0733670d6c1bd0dc3c74d9b3606dad80d9b1ce360d9b1b361ad981d9b3835a70d9b1bd0dc1b36366c1ae63a0399b361ccd9c19b36366c359b3609ae636c2d9b361b611b36366c366c6cd8369369b1ce63686cd8d66b0748d9c6cd86ce366c16cd8da6c3669b360d02
  decide +kernel

theorem part_lrlrlrlllrrl : start.l.r.l.r.l.r.l.l.l.r.r.l.ok :=
  Work.join start.l.r.l.r.l.r.l.l.l.r.r.l (by decide +kernel) part_lrlrlrlllrrll part_lrlrlrlllrrlr

theorem part_lrlrlrlllrrrl : start.l.r.l.r.l.r.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1cd363669b6361b3439b27360d9a6c6369b1b346b65cc39c6b41b2d4d5a86b62366c734d86d3639cc6d06b66386b4d8dc9e31b34366c732d4d683a4366c69b36361b3634db1b06cd8d9366c6874e689b63636c6c3668d9b1b361b3636c1b363636c6c0dcb1ce3586d66c63b1b36301acd5a34d9ab46b606cd9b19b638366d86d33a60e6cd8d1b535a60d9a73313674e391e3c3998738d9b1b361ad8db036d346d9b06b4d8d9c073398d4e669a366d1b61acc6ccd8d8c0d9b19b358e80d9ad1b26cd68d9b066cd635366b1ad826ad4d5a8d934d5a9ab51b242
  decide +kernel

theorem part_lrlrlrlllrrrr : start.l.r.l.r.l.r.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b6c6c366c6b1ad836c6f06cd9b606cf0d8d86cd8d8d83ccdc706ccd9b0d6cc1b3637a1b8366c6cd8359b361b603c6d89e8de386d66cd806ab54d5ca39366b9691ce073c366c9cd9b03a6cd8d90e71399cdb0db60770f0d6d86cd86da366c06d8d8e6c363c9b40d5a6ad46c9b3965aa366c036c6c6c9b635b0d9b06b46cda364d9b46cd8351b36364d4da7346c9c82
  decide +kernel

theorem part_lrlrlrlllrrr : start.l.r.l.r.l.r.l.l.l.r.r.r.ok :=
  Work.join start.l.r.l.r.l.r.l.l.l.r.r.r (by decide +kernel) part_lrlrlrlllrrrl part_lrlrlrlllrrrr

theorem part_lrlrlrlllrr : start.l.r.l.r.l.r.l.l.l.r.r.ok :=
  Work.join start.l.r.l.r.l.r.l.l.l.r.r (by decide +kernel) part_lrlrlrlllrrl part_lrlrlrlllrrr

theorem part_lrlrlrlllr : start.l.r.l.r.l.r.l.l.l.r.ok :=
  Work.join start.l.r.l.r.l.r.l.l.l.r (by decide +kernel) part_lrlrlrlllrl part_lrlrlrlllrr

theorem part_lrlrlrlll : start.l.r.l.r.l.r.l.l.l.ok :=
  Work.join start.l.r.l.r.l.r.l.l.l (by decide +kernel) part_lrlrlrllll part_lrlrlrlllr

theorem part_lrlrlrllrl : start.l.r.l.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x7738d3746c1ce71a1b337226d9b1cd835d36c370dd86e0399a6e586cce39b38c03786c6f9837b806d9b1b26cd8d9b0369b6c1b3634d9b1b603b363646d9366c6c836669b3344ecd8db0db1c1db0f0d6c71b4e06d9ce1b361b36366c0db361b66c1b366b0d9b0d9b1ad806cce4e53667268d99b1b1ad8c6ccd8d8d6403e371bc1b9d81cec0db68a356d446d2e5cd8dc39c6d360d9b1ad0738ee0d9cc738366c6cd86b4d8d66c1acd635b01f31cd985395b336636670a1b2b653656a20
  decide +kernel

theorem part_lrlrlrllrr : start.l.r.l.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x738e36b651d8e71b61b336636c6d8701dc70db16d8c83cf0ed1e81cf0dd836cd86cd9b0d9cc1b66c366c6cd81cd9b1b68d83786e1cdb0e7681d8e3b1d80d9b3986cd8de1b0e6763800f8c5bc76d070e9ad1c9b33636c35a43947cc783d8f380f4f381f20f61e1ec760738d9b1b0e71b360d9b1b361cce71cc1ce366c39c6d83a6d360366c738dc6c6c1cd8d8d6cc371b1b8d8738db1b1ce007a33763b036cc6b46d9b0d99ce06dc639721ce38d8e9ad0d9ce1b1d98d99b039c71b31cd96800
  decide +kernel

theorem part_lrlrlrllr : start.l.r.l.r.l.r.l.l.r.ok :=
  Work.join start.l.r.l.r.l.r.l.l.r (by decide +kernel) part_lrlrlrllrl part_lrlrlrllrr

theorem part_lrlrlrll : start.l.r.l.r.l.r.l.l.ok :=
  Work.join start.l.r.l.r.l.r.l.l (by decide +kernel) part_lrlrlrlll part_lrlrlrllr

theorem part_lrlrlrlr : start.l.r.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6ccd8e671a6d8d46b4cf44733366367269ce9c21e9c696ec388f38e484d9b1b361e4e8e5d6c2790ed8e2751e71ce1cce84eb63a208d9a6cd86cb9367269ce708d96ce4c3ce3924b5d8b91b2d39cc5d887a761d385b3623ce3b0e6210d5b31d63a8e4bb1d58763846baa751c90
  decide +kernel

theorem part_lrlrlrl : start.l.r.l.r.l.r.l.ok :=
  Work.join start.l.r.l.r.l.r.l (by decide +kernel) part_lrlrlrll part_lrlrlrlr

theorem part_lrlrlrrllll : start.l.r.l.r.l.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6cd366c35ad0b6b14d66cd1c5a8d66c72b5356a1b34d85b34d5a6b0d89b36366c359b342d5b34710
  decide +kernel

theorem part_lrlrlrrlllr : start.l.r.l.r.l.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x6b4da35b5b09af10d9b1ab5360b95a6b1ad98db0b6c713a65ca1b34d59b04d9b1ad361b36366c16cd35a6c35ad08e674d66cd826b6cd8475b0d6cc70d9b346cd8d9b0748f1c9ad8d9b1b360d06d8e8b5b31d1395d28e66cd8733616cd8d9b0d9b09ae635b0b59b361b6105b36366c3666cd82d9a6cd86cd9a1359b361ad985b3668db08d9b1b361b36366c1c9b36366c366c6cd826cd8d9b0d9b1b360b66c6cd86cd366c10d6b1c5b4a74ad46cd8d9b0d9b0b666cd86c4d9b361b616b6638826b744d68d9d366cd826b6b610d69b1d38b5b1c4d5ca0b5b1d16d389cad46cd8d9b0d9b360b666cd86cd9a1366cc6d85ad636886b3636c65d29cad410
  decide +kernel

theorem part_lrlrlrrlll : start.l.r.l.r.l.r.r.l.l.l.ok :=
  Work.join start.l.r.l.r.l.r.r.l.l.l (by decide +kernel) part_lrlrlrrllll part_lrlrlrrlllr

theorem part_lrlrlrrllr : start.l.r.l.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x7366cd8f1cd86c0db4d9cc0ee46b63ad86b636c1da369b0766cd8366cd86cc3b361b3636c01e35e3c1ce363ad86b6361ce00f8e3d87c0e71ce07c4d9b1d36361acd9b01e5ce1b3983acd9b0ea077361db06d9b1cd81ab635d0371e1bc1d6cc70f1ad630f49b90eb4d8d876b470763669b1c3b1b668e03569ab472d3940fc38dcd876c0e71ace07b87839a6c75b1c3c74c3c9b06cd35729b400
  decide +kernel

theorem part_lrlrlrrll : start.l.r.l.r.l.r.r.l.l.ok :=
  Work.join start.l.r.l.r.l.r.r.l.l (by decide +kernel) part_lrlrlrrlll part_lrlrlrrllr

theorem part_lrlrlrrlr : start.l.r.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6cd8d9b0e71b4e1ce39c1366c6cd8738e70e71ce08d9b1b361b2d3a35a669b43a71db193a826cd8d9b0e71d3a1ce39c10d9b1b4738e70d9cc26cd8d8d9cc6d11b334e71d876384d9b1b1ce39c3673820
  decide +kernel

theorem part_lrlrlrrl : start.l.r.l.r.l.r.r.l.ok :=
  Work.join start.l.r.l.r.l.r.r.l (by decide +kernel) part_lrlrlrrll part_lrlrlrrlr

theorem part_lrlrlrrrlll : start.l.r.l.r.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6cd8d635a2d69b19356956ca8
  decide +kernel

theorem part_lrlrlrrrllr : start.l.r.l.r.l.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6d35ad135cd9b308e6c9acdb1b0d0d996b29aad50b66c6c6cd85b363635a26cd366c359b360b59b361ad611b36366c366c2d9b1b1b3611b2b5355a84d6d6c26bd11cd369b3366c135b66b086ae94d68d6716cd9a3274cb6c6416cd98d6c2d6b1d136c7174c8d9b1b361b36366c16cd8d9b0d66cd826ccd9b0d9b342d9b361ad610d59b1ad632d94e95ca08ec6cd8c6b368d6c6c3647a3a4d6c6cd8d9b0721d3b8366c66b63836c6c6c9b4db0d9b1b06b6336c60738d3746c2d9b1a6cd8d84d9b1c99b363485b36366c366c34d9b1b1b361366c6cd86cd8d9b05b36366c366c6cd8239c6c6c6c9ccd8db1e1b0d9b41b2e46d368d9366cd46cd60d4366c66b6385ad336c626cd8d2d9b1908
  decide +kernel

theorem part_lrlrlrrrll : start.l.r.l.r.l.r.r.r.l.l.ok :=
  Work.join start.l.r.l.r.l.r.r.r.l.l (by decide +kernel) part_lrlrlrrrlll part_lrlrlrrrllr

theorem part_lrlrlrrrlr : start.l.r.l.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1bb339c7075a0e6cf1b61cdb0758da6c3b46cd8035d68f38e3671b303b1ccd9a03bb0f6836d3b039c1e2f0f26d1cc765c8d9cb906b4d681db453d98e6c8a0
  decide +kernel

theorem part_lrlrlrrrl : start.l.r.l.r.l.r.r.r.l.ok :=
  Work.join start.l.r.l.r.l.r.r.r.l (by decide +kernel) part_lrlrlrrrll part_lrlrlrrrlr

theorem part_lrlrlrrrr : start.l.r.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6b4d3636719a762d1cce38d874e84d9b1b361ad38d731c69d2d0e71d4e08d666c738e36368e6731b46c39c69ce361cd4e68356ad47664236669ce3b0e709ab950
  decide +kernel

theorem part_lrlrlrrr : start.l.r.l.r.l.r.r.r.ok :=
  Work.join start.l.r.l.r.l.r.r.r (by decide +kernel) part_lrlrlrrrl part_lrlrlrrrr

theorem part_lrlrlrr : start.l.r.l.r.l.r.r.ok :=
  Work.join start.l.r.l.r.l.r.r (by decide +kernel) part_lrlrlrrl part_lrlrlrrr

theorem part_lrlrlr : start.l.r.l.r.l.r.ok :=
  Work.join start.l.r.l.r.l.r (by decide +kernel) part_lrlrlrl part_lrlrlrr

theorem part_lrlrl : start.l.r.l.r.l.ok :=
  Work.join start.l.r.l.r.l (by decide +kernel) part_lrlrll part_lrlrlr

theorem part_lrlrr : start.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1d99a35b36366c0d6ce343a98
  decide +kernel

theorem part_lrlr : start.l.r.l.r.ok :=
  Work.join start.l.r.l.r (by decide +kernel) part_lrlrl part_lrlrr

theorem part_lrl : start.l.r.l.ok :=
  Work.join start.l.r.l (by decide +kernel) part_lrll part_lrlr

theorem part_lrrllll : start.l.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x72d35a2b54
  decide +kernel

theorem part_lrrlllrlll : start.l.r.r.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1d35a8cd692d6a6b5466ab5524
  decide +kernel

theorem part_lrrlllrllrll : start.l.r.r.l.l.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1ad363b31d8763b05d33b1d82366c6bb1d0b7490d6a6c763b0d6c62ec761b11ab63b1d1b174cd883666ae993686b35a6d06cd3a66c5b0d66d2d9035b3358766c1b3366c35b360764eb0ecc766c06d36376471a366c6e9d0ce983d3a361b3987a71ce1b98366c0d99b1ab1acd5817668eb0d6cd8760e99d98ec0d9b1ccd1b35a1da6c366c3b3186cd8d5a8d9ac366ad4758826ccd9b0d9b360d69b1ad360ecc766c1ad8d6c0eb1c75a31cce61d38e50b5b1d86cd8d9b0763b0ec7607633b18e668d6ad174a72b9411ba3743636669b361b34d1d30ba6b61d9a31ad86ad4d5d28d842
  decide +kernel

theorem part_lrrlllrllrlr : start.l.r.r.l.l.l.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x6cba744da35b25b2d24d6a6b46b66c3b360d99b1ad82e96b620e9d174ec26b46cb4d9a29aba744d6a3666c6b61b36366c16b6320d96b49b2d94356cd8d86cd8cd9b06c6cada5496cd8d8d6366c6c6b0da8dc6c492
  decide +kernel

theorem part_lrrlllrllrl : start.l.r.r.l.l.l.r.l.l.r.l.ok :=
  Work.join start.l.r.r.l.l.l.r.l.l.r.l (by decide +kernel) part_lrrlllrllrll part_lrrlllrllrlr

theorem part_lrrlllrllrr : start.l.r.r.l.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6b4d68d8d749366b1b46aec9d135a0d5b26d1d92d6c926b4d68eb31d985ad9b0ecd8274bb240d6c9b2d690e9db186c6ad9496ad9b1b0d9a66cd8363656ca492da6c6b535a1b335a6d06d363a57663b09aba64366c6b535a06b698ecc359ad361ada6c0763a366cd8766c0b65d93b08e9c6ce1b39c1b36366c366c6cd816b98d6c66cd8235d8e85b49b63c366c6cd86ccd9b02f38761b3366c35b36043b4d87587666b0ecd81d33b27581b36369b0d9b1b360da6c6f23346cd8e9720d9b1b1b361b33635b0174bb34760dd30d9b1b361b36366c1b3635a366c6b41acd8d9b0d99b360d9b1ad1b36360235a6b46b46cd6c9d982d91d35b22e9d684da4d96c9ad9b06ccd3669b05b5a204
  decide +kernel

theorem part_lrrlllrllr : start.l.r.r.l.l.l.r.l.l.r.ok :=
  Work.join start.l.r.r.l.l.l.r.l.l.r (by decide +kernel) part_lrrlllrllrl part_lrrlllrllrr

theorem part_lrrlllrll : start.l.r.r.l.l.l.r.l.l.ok :=
  Work.join start.l.r.r.l.l.l.r.l.l (by decide +kernel) part_lrrlllrlll part_lrrlllrllr

theorem part_lrrlllrlr : start.l.r.r.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1ad4d6a2eb1d6135a4d96b49b335a6c1ad33653669b2d05d3a235a9d45d63a26c9ad2d94d99ae98b50d95b29ab3a746c5b20b643a745b26ad1acd9b1b30d9a6b4d9a0b5b346b359b04ec9ad66174eb0874e8b53568d9a6cb4d686b365b26ad416b35a6b0d9ab4d426b598ea8bac761035a5aa6b6359686ad5356cb40
  decide +kernel

theorem part_lrrlllrl : start.l.r.r.l.l.l.r.l.ok :=
  Work.join start.l.r.r.l.l.l.r.l (by decide +kernel) part_lrrlllrll part_lrrlllrlr

theorem part_lrrlllrr : start.l.r.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1cb4d3ad3b05c8dd16e89b26b64ecc365b26b69b02d90d69ad1ed0b939686cb4d68eb1ad99a16eb09ba8b640da71a9ad8d61ad34d4d6c6cb40eb45c9a9d2e4d686b4f3835b19ad26d335a6d037439c726b4da3944bb1c6b69b0ecd81aec9d0738e70d9b836a6b4762e46d368e97620e667386d36363a5a046b34d96d490
  decide +kernel

theorem part_lrrlllr : start.l.r.r.l.l.l.r.ok :=
  Work.join start.l.r.r.l.l.l.r (by decide +kernel) part_lrrlllrl part_lrrlllrr

theorem part_lrrlll : start.l.r.r.l.l.l.ok :=
  Work.join start.l.r.r.l.l.l (by decide +kernel) part_lrrllll part_lrrlllr

theorem part_lrrllr : start.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6b4b64d5b235a66cd8d686b366c6835a635a6b46c6b4d86b4d68d8d69b06ac35a99ad6269acd8d3569a35ac8d0d69a6cd8d6c1acd9b1b06cd8da366c6cd83666cd8d81b36368d9b4c6cd81b36366c369b46d360d9b1b361ad35a35a6c0d9b1b361b4d8d9b06cd8d9b0d69ad1b36035a69b3631b3366c46cd8d8d9b1cd83699b3636806b58cd9ac635b4c35a6c6b4d68d9b06b5a61ad36359ac6cd835ac1ad64cd9b4c74035a6b635b06cd1b66c8db43661ae934d99a0
  decide +kernel

theorem part_lrrll : start.l.r.r.l.l.ok :=
  Work.join start.l.r.r.l.l (by decide +kernel) part_lrrlll part_lrrllr

theorem part_lrrlr : start.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6af38ce61e71b1ce3981d6879c71c8c366c6e71b1ce360d738e70e66c0ecd986b671b380ecd8d98766c6cc1d98ecd80356b537339c0db0db661d40d5d963b3360ec3b18750
  decide +kernel

theorem part_lrrl : start.l.r.r.l.ok :=
  Work.join start.l.r.r.l (by decide +kernel) part_lrrll part_lrrlr

theorem part_lrrrlllllllllll : start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrllllllllllrlll : start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6b4d9b1b360d9ad3668366b3586da0d69b36366c1b3669b341b359ac36b40d6cd86b3586cd6c1cce46cd8d8d668d9b1b361b360e69cc0d59ac6ad0d9b361b5a1b63b06b66b0dad0dad1d81cd8e6358db361ad1b3686b06c8
  decide +kernel

theorem part_lrrrllllllllllrllr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1b4e366c6b61b1d8ec360d9b363b1d1b0399b1ad86cd8d9b06b368d9b1b36035d8ec363a5d8ec075b1b41b4d366c6cd8359b36366c0399b1b3986e6366c39e1cc733981b36366c366cd1b4d9b01b36366c37319ae638366cd86ccda606cd8d9b0dce1ce387360d9b1b361ccd9b0e66cd0366c731ad8e3661b36366c3699b6300d66c6cd0d6b635b0769b06b4d9b1b360d9b36366c0769a3b0d6cd8d6c1d6c6d01b36366c36a6d60d9b1b361b360ec6d361d8e70366c6cd87358d9b06cd8d9b0d9a1b36366c3666cc36cd86cd806cd0
  decide +kernel

theorem part_lrrrllllllllllrll : start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.r.l.l (by decide +kernel) part_lrrrllllllllllrlll part_lrrrllllllllllrllr

theorem part_lrrrllllllllllrlr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x73635b1ccd8366d35b0366c6cd8d9b06b4d9b1b36039c6d8f0d8ec761b06ce66c763b0d81b36366c6cd835a6cd8d9b00d9b1b361b1b36366c361e36a743c7306cd8d9b0d9b1cce60d9b1b361cd9b0366c6cd8735366a1b36366c366c0367169b1b362ce6586cd8d9c59a0e6cda1cdb06cd69ad0d9b3606b5a6b60ecd8366b4d686cd9b01ad8d9b0d8da6b61b0da6c366c6cd86e1b36366c361ce6c3981b3635a0d9acd61b5a1b636c1b359ac36b436b47681d8e70e98e5a366c6cd86b61b66c35a1ccd06cd359a365b306d68ec3b1d836b4761d8ec0d69b1b34d8356a6b40
  decide +kernel

theorem part_lrrrllllllllllrl : start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.r.l (by decide +kernel) part_lrrrllllllllllrll part_lrrrllllllllllrlr

theorem part_lrrrllllllllllrr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1da68bb13b36175a23b169d98bb10da6c6cd8d9b06b366c6cd81b358d9b1b360d69b36366c05b3366c6cd835b3635b035a6d1b36366c1b36366c6cd808d69d8b46b35a1ad69b43ad0d9acd61b682ed361d61b3669ad0d6d810ec71cc5d68bad13b1721b35a6b4366d835b1b60b5a6cd36686cd66b06cd8db046cd2e5a4ed1d876385b5a3b0ec760835a74b46b3586b366c6cd82d6cd8d6c1369a6cd8d9b05acd9b1b3608d6cd8d6c1769b09ad9b1b360b5ad8da106cd8d9b0eb1d1d6c6d0ed34174bb31d821d98ba4ec5e23a5a74ba435a6cd8d9b06b3669b341ad36366c16cd9b1b360d6cd8da0d69b1acd82359ac6cd86b5a3b436c760bb34761b63b040
  decide +kernel

theorem part_lrrrllllllllllr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.r (by decide +kernel) part_lrrrllllllllllrl part_lrrrllllllllllrr

theorem part_lrrrllllllllll : start.l.r.r.r.l.l.l.l.l.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l.l (by decide +kernel) part_lrrrlllllllllll part_lrrrllllllllllr

theorem part_lrrrlllllllllrl : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlllllllllrrll : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1bb30dd9b038d9b1b1b1b3361ab50d6c6d1b66c3b0753686cd8376687a1cc6cd8d99b1b3361ab6c366c6c075a3b0ec70eb1d874e0d9b1b360365d3b0d69d83741b8dd0d366c6c0f1c738738e706bb0e71d0dc73073398e635ce1b1b341b2b994366c6c6c96cd26b4d68b66c46aad51aab54c366c6c6cd86b4d366c1b34d9a366c6cd835a6b46cd9b01b3635a366c35a69b360763669b1b0da9ac36a9b06ab3535350
  decide +kernel

theorem part_lrrrlllllllllrrlrl : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd8d8d9b0d9b1b361b36366c0d9a69b361acd636cd80d9b1b1b361ad34d9b03b1b363636686d63586d5360d997326c6ccb1b3435a6b46cd8d9b06cd8d9b1b3606b4d8d69b06b4d6366c6cd835a6cd8d9b035a6cd8d9b06b4db340769b0d5b26c3ad1b4d83ad1b361d8c366c6cd3586b4d99b3074d63b1c06cd39969b0d99b340
  decide +kernel

theorem part_lrrrlllllllllrrlrrl : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1e38e6c6d83d36c1dd06b4d8db0366c6cd8366c78f0ec7606cd8d9b0366c6cd86cd8d9b06cd8d9b0d9b1b3603b636c1da6d06cd8db076c70f30d6cd8d9b06dad01d33636c6c6cd8730770ec36c760ec74763b0366c6cd81b3636c36366c6d86c366c6cd8366c763b0d86cd8d9b00d9b1b3986ce9b341b36366c35b606db1b9c0d9b1b361ad366c0f4dcc1acd9a360738d9c3cc6c36c6c6ce60e6731ce39876366c37386cd80d99ac7346ce9d836371b06d4d9b0d76386c6ce9d8368036717389cac738dc2d9b1366c5ca1ab363665b326ac0
  decide +kernel

theorem part_lrrrlllllllllrrlrrr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6e70f4db039c71b1d36360db361b3360e67383ba1dc1b3636366c1b6c6b60db636c0d9b1b1b3606cd8e6730366c6cd86c6c73361b36366c6cd86c366c6cd80db361b3366c1d9b1b360d9a6cd9b01d98d5b36075a638ea61b363666c6ad8399b0399b1ce1b4e6c1cd8e68e6c371b1b3607362b994399b1cc6cd85b36399b0d6cd826cd2d9b11cce639c399b0b666c472b5355a0
  decide +kernel

theorem part_lrrrlllllllllrrlrr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.l.r.r (by decide +kernel) part_lrrrlllllllllrrlrrl part_lrrrlllllllllrrlrrr

theorem part_lrrrlllllllllrrlr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.l.r (by decide +kernel) part_lrrrlllllllllrrlrl part_lrrrlllllllllrrlrr

theorem part_lrrrlllllllllrrl : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.l (by decide +kernel) part_lrrrlllllllllrrll part_lrrrlllllllllrrlr

theorem part_lrrrlllllllllrrrl : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6ad9b0b5b3635b04d96cd85b366c6cd823a5d92366c6c6cd85b3636369b09aab6543b4d85d6275b1b42ed344758ba4ecc5d21b3635b0d9b1b360b69b1b36366c1366c6cd86cd8d9b05b36368d9b1b3608da66cd85b3366c6cd826b636366c2da6c6cd8d9b040da66cd85b3366c6cd826b3668b5a6cd36684764b5b311b3636366c3669b1b42d956aa1ad9b1ad82eb4d84d6b516d688ed3617662759b0bad10d9b1b361b36366c1b34d68d9b1b3606b358da8d69b416b636366c369b1b36366c0d99a6b1ab635820
  decide +kernel

theorem part_lrrrlllllllllrrrrl : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6b358d9b1b360b5a6cd8d9b04d69b336616cd5a88d9a6b46cd8d9b05acd8d9b1b3609ad3669b342da6b3584366c6cd86cd8d9b06cd8d9b0d9b1b3606cd3668d8d66b1b06a9b3636366c366c6cd86cd8d9b0366c6c6d86ccd98d834369ad35a16cd9b09b5a2ec46b3669b360b66b3584dad16d6886b358d9b1b360d69b36366c0d69b1ad360cd9a6cd1b36366c1acd6366c6cd81ad3635a6c10
  decide +kernel

theorem part_lrrrlllllllllrrrrr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x763a3b1d835d8c366c6cd82db1b1b36366c13b1d86c763a361b36366c16cd35b0d9b1b3608dd26c6cd8d9b05b3366c6cd8274b6368d9b1b360b69b1b36366c10d9b1b361b38d98d9b1b3416cd8d9b0d9b1ccd826cd8d9b0d9b1b360b66c6cd86cd8d9b046cd8d8e6c6c2d9b1b361b358d9b04d9b1b1b4d85b36366c366c6cd820d66cd8d9b05ad6c6b609ad8d9b1b360b59b36366c11ad6c6d0bb4d84d9b36366c16b5b1b421ad8ec363b1d86c366c6cd8366c74b61b36366c0d9b1b361b36366c1b36366c366c6cd80cd9b1b361b36366c16cd8d6c366c6cd826cd8d9b0d9b1b360b66c6cd86cd8d9b040
  decide +kernel

theorem part_lrrrlllllllllrrrr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.r (by decide +kernel) part_lrrrlllllllllrrrrl part_lrrrlllllllllrrrrr

theorem part_lrrrlllllllllrrr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.r (by decide +kernel) part_lrrrlllllllllrrrl part_lrrrlllllllllrrrr

theorem part_lrrrlllllllllrr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.r (by decide +kernel) part_lrrrlllllllllrrl part_lrrrlllllllllrrr

theorem part_lrrrlllllllllr : start.l.r.r.r.l.l.l.l.l.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l.r (by decide +kernel) part_lrrrlllllllllrl part_lrrrlllllllllrr

theorem part_lrrrlllllllll : start.l.r.r.r.l.l.l.l.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.l.l.l (by decide +kernel) part_lrrrllllllllll part_lrrrlllllllllr

theorem part_lrrrllllllllrll : start.l.r.r.r.l.l.l.l.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel
