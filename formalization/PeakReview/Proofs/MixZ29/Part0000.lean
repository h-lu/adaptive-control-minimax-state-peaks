module

public import PeakReview.Proofs.MixM0Base

/-! Mixed root zero, proposed leaf ranks 26581433 through 26603687. Every instruction is checked by kernel reduction. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M0

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrllllrrlrrllrrr : start.l.r.r.r.l.l.l.l.r.r.l.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1b36c3666c36731b367035b1b3661b636c0e9b361b6366c1cd9b0e9b3606d8e6c3671b61b3636036b1b395a873618db1cd87336c3671b06cdb0d99b0d9cc6cd9b01b6335b18e9b361b6366c0e6cd86d8e1b66c3a6cd806cdac370c366ce1b366c1ae6366ce06d8d730db1b606cd8d9a366c35b361b360d66c6cd8d9b06cd8d8d9b360366c6cd8d9b06b3635b3606ce366c6b4366c6cd8d9b006b395ca2e56a6ce2d9c44da5ad5a21ccd99b0d9c6d98366ce1b366c0d9b386cd9b06b6367303b1b361b6366c1d366c3b1b36074d9b0ec6cd8366c6cd8d9b06cd36366cd8036a5b395a89cb640
  decide +kernel

theorem part_lrrrllllrrlrrlrl : start.l.r.r.r.l.l.l.l.r.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1a
  decide +kernel

theorem part_lrrrllllrrlrrlrrl : start.l.r.r.r.l.l.l.l.r.r.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x7358db1b360e6cd1d8d9b0369b583669c6b4e13969a36c6cd86b63876366c36c6cd81d366c369b360e6cd874d9b01b362d9b136399b3871ce366c38359b3616c6b4d9cc36701ae4d8366c6a6cd8d9b06cd8e364d9b1b361b3606ccd93666c86b939c68e9b3636426b4d5728cd6ca4d91d8d9b0db1b360d9b1b361b361b366c399b0366c6cc6cd8d9b06b4d8d9b0d9b1b1b360366ccd8738e7073366c6c399ce06b670d9b61ce0d9b36361b3639c06b4d9b30d9a6ce60e9e61b36364d9b1ce00dab45acd95ca31cce980da7361b334d9b1b06cd35a1b336709d2d346ccd93671b360e66c9b38d9b035a6b4369b347366684d65b2d9899ab6649ca0
  decide +kernel

theorem part_lrrrllllrrlrrlrrrl : start.l.r.r.r.l.l.l.l.r.r.l.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6cdb0d9b60d8d9a73344e5c9a35b1b3986d8d6c1b4db0e6d06d8e68d9c6c6cd8d8399a6cd86b9399b601cb64d683666c9b36366c15b3364d9b1b3636c0d86ccd92b6c66c946cd8d366c6c8e26cd8d9b0d9b1ad82d9c6cd8d9b06cd8db1b3604e3671b361b36366c16ce366c6c366c6d8d9b0270d9b1ad1b36366a1b36366c366c366c6cd86cd81a6ce34d9b1ab0db1c6c9b36c366c0ce80
  decide +kernel

theorem part_lrrrllllrrlrrlrrrr : start.l.r.r.r.l.l.l.l.r.r.l.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1ae6366ce0db1ae60da6d8736c0db1d361b38db0d9a6c6b06b4e66c35a6cd9c036b16b5689cb90d9b61b3361b3670d9b3606b98d9b30db1ad81cd9b0db1b360e6cd874d9b036c7361b38db360d9b1b01b2db135c8366ce1b366c1b39c366ce06d35cc369b606cd8d8d9b0d9b1b361b360d9b1b1b36361b36366c366c6cd80d99b26ce366c1ccd93671b3601ab4dc715b328e55aa738d2b71b14366ab51ad5a41ccd9b0e71b36360d9b361ccd9b0367386cd9c1ae6367380d9b1b361b361ad366c1b36366c366c6cd8366c6cd86cd9b01b3636366cd8366c6cd86cd835a6c6cd8d9b06cd8d8d9b1b3600d9cab51ab4d9c572a1cb6a40
  decide +kernel

theorem part_lrrrllllrrlrrlrrr : start.l.r.r.r.l.l.l.l.r.r.l.r.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.l.r.r.l.r.r.r (by decide +kernel) part_lrrrllllrrlrrlrrrl part_lrrrllllrrlrrlrrrr

theorem part_lrrrllllrrlrrlrr : start.l.r.r.r.l.l.l.l.r.r.l.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.l.r.r.l.r.r (by decide +kernel) part_lrrrllllrrlrrlrrl part_lrrrllllrrlrrlrrr

theorem part_lrrrllllrrlrrlr : start.l.r.r.r.l.l.l.l.r.r.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.l.r.r.l.r (by decide +kernel) part_lrrrllllrrlrrlrl part_lrrrllllrrlrrlrr

theorem part_lrrrllllrrlrrrll : start.l.r.r.r.l.l.l.l.r.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrllllrrlrrrlrl : start.l.r.r.r.l.l.l.l.r.r.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6ce5a8d69b2d4366b1b35c0b8d9b346b4d66a1b36366c168d9b16b1b363366c61ad8b58d6c69b363072d8d96c8e5ac6cd8b6419b61acd6366c5b2359ac6cd8cd9b18399cb91b36365b20b60d6a6cb51ab535a86cd6366b05c6b4d5a8d6a6ad436731b35a0b86ccd58da6cc6d8c399ac6d98e60d696b1b362d9b11ab5359ad20d39b0d66b1b363366c61ab3563699b6306b358d9b16c8d66b1b362d9b1069b80
  decide +kernel

theorem part_lrrrllllrrlrrrlrr : start.l.r.r.r.l.l.l.l.r.r.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1ab5399b30d5a9b398356a6d2d6c46ad4d96c834cd5a9ad8cd51aad5399b286ad4e5ac356a6d2d41a636c731d8db073639c1acad994db19ad8c399b2c7366c3a606e389b4cd6c58e6cd874c3674c7639b0366c66ac6cd8e4d9b186b63399636c6cc6b6303663839a9cd46b4e686ad4d9cc356a73506cc71ab54d9ca356a7350d5a9b3351ab5366a0d931ad8d9b0db1ad8369b61cda0d9cc7636c1cd6366c6c0d9b61b8639ac73986cd8d36c6b60733658e6ce1d30d9cb1d8e581b8d86c0
  decide +kernel

theorem part_lrrrllllrrlrrrlr : start.l.r.r.r.l.l.l.l.r.r.l.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.l.r.r.r.l.r (by decide +kernel) part_lrrrllllrrlrrrlrl part_lrrrllllrrlrrrlrr

theorem part_lrrrllllrrlrrrl : start.l.r.r.r.l.l.l.l.r.r.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.l.r.r.r.l (by decide +kernel) part_lrrrllllrrlrrrll part_lrrrllllrrlrrrlr

theorem part_lrrrllllrrlrrrr : start.l.r.r.r.l.l.l.l.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1cd8e70d9ce0d5a9b3986cad9b0365366a6d361cd8e7072d4d96c8d6a6ce60698d6c6cd86d8d7306cdb0e6d06d39a36c6d839b1ad366c072da4d68736366e1ccd835b1b361b635b0399b4c7366c3a6cd81b4e63b1b6039b1b18366e1b1ae269b4db1a399ce0d699cd872bb0391ac6e8dc3636713969a36c6b61b4db0738dc1b3639b0d69b4d6c0738d8c0d69ad91ad1b496cd9723666b90e6b4736426b1acd53666d8c366c356ab1358d5a99ad8cd9c586ad4ce99b6306b4d5a8db0d966b98b60686ad98d68da4b3659b8d86ce86ad526b02
  decide +kernel

theorem part_lrrrllllrrlrrr : start.l.r.r.r.l.l.l.l.r.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.l.r.r.r (by decide +kernel) part_lrrrllllrrlrrrl part_lrrrllllrrlrrrr

theorem part_lrrrllllrrrll : start.l.r.r.r.l.l.l.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1e7137331b3639b0d9c359ac6c1b9c73b06c6b358e701b2b51b8ad4e53995b358a23e32ec7586c3d330d8d6b368a769d4510
  decide +kernel

theorem part_lrrrllllrrrlrlllll : start.l.r.r.r.l.l.l.l.r.r.r.l.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x74f30e33a6ce61d9b074e0d999ad1b363366c1ccd8d6b43666cd86b673806b335a35a6b5a07332d9a6366b4d98356a6b603e6334798db1b1ce0d6d8d86cdb0ec780e9b3636366c1d96366c6cd873639b00e9b638e61b66c6c6ce0366c6c6c69ad8e3586ccd8d68d9a6cd81ab6a357280
  decide +kernel

theorem part_lrrrllllrrrlrllllrl : start.l.r.r.r.l.l.l.l.r.r.r.l.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6aecdb071b4c37166d9b1b360ee0ed8766c1b80d69ad86b635b073639c39c7381d8ec35b1ad86cd8d681ad366cd8366c727363b1c0e746cd8d9366c6cd806b34d69b0d68da6c3666cd86cb4e66836669ad46cd3666c06b635b0d9b1b360d99b361ccd9c0db1b361b3635b0d6c6d80d99b361b36366c1ce3b1e0d99b39c07636b4366c6cd86cd8d9b00d69b1ad8da1b1ad1b36366c39726b06cd8d8d9b1cd83639c9ce435a6b1ad35a1b3398d9c73800
  decide +kernel

theorem part_lrrrllllrrrlrllllrr : start.l.r.r.r.l.l.l.l.r.r.r.l.r.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x6d6c6cd83d3b03a7986c35a6cd987339366cd81cec359a6b636681d367236cd03746cd98d9cc1dac6b581ec6b60f4e81b366c36738366cd86cd9b036c6b61b363670d9b1b380db1ad87339c35ad81d3b0d99b31b339b00366c6cd8674d3986cd8d9b0d9b1cd8366cd8d9c06ccd9b0cd69b360d9a733661ad68db3601b339c6c33666cd863666cd8d68355b326cd9a06cd8d9b0ce69cc366c6cd86c6e368d9b0366c6cd86734e61b36366c36399b38733580d9b1b3616cd8d9b0c6cb671a86cd366c33669b3618e71b1b636c3667200
  decide +kernel

theorem part_lrrrllllrrrlrllllr : start.l.r.r.r.l.l.l.l.r.r.r.l.r.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.r.l.r.l.l.l.l.r (by decide +kernel) part_lrrrllllrrrlrllllrl part_lrrrllllrrrlrllllrr

theorem part_lrrrllllrrrlrllll : start.l.r.r.r.l.l.l.l.r.r.r.l.r.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.r.l.r.l.l.l.l (by decide +kernel) part_lrrrllllrrrlrlllll part_lrrrllllrrrlrllllr

theorem part_lrrrllllrrrlrlllrl : start.l.r.r.r.l.l.l.l.r.r.r.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1b635b0e9d0dc63746cd366c1d9a6cd981d3ac0ec761d8db074db0dd074ec36731ba0db3639b0d9b1cc0e6cd366c1d9b1b3600d6b64d9b360e9d983a61ba33399cd86ce39c1ad9b0d6cd81ad98d6ce0e9e600
  decide +kernel

theorem part_lrrrllllrrrlrlllrr : start.l.r.r.r.l.l.l.l.r.r.r.l.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1e9d8668e9b361d366c1d9b0ecd81da3b60dcc6b660732d9935b1ad835b1b3986cd8d9ce036c6cd86b2db076366c3b1b3600d7b0f60e7439d1876366c36c6cd836cd874d9b036b61cd6c1b39b0d9cc0d96cc9b3635b06cd8cd6c366c66b981ab9936c6d836c6ce706b63673800db31ad9c1d3a1d3a31d3b0d9b1b361b36366c0eb4d6c35b1ad80db39874d9b06b66c399b3601b366c367360ec7583b1b661ba0e9d61b3639b0d9b1ce06d9b1b361b36366c073a39c6cd8738d9b03b3366c366c6cd800
  decide +kernel

theorem part_lrrrllllrrrlrlllr : start.l.r.r.r.l.l.l.l.r.r.r.l.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.r.l.r.l.l.l.r (by decide +kernel) part_lrrrllllrrrlrlllrl part_lrrrllllrrrlrlllrr

theorem part_lrrrllllrrrlrlll : start.l.r.r.r.l.l.l.l.r.r.r.l.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.r.l.r.l.l.l (by decide +kernel) part_lrrrllllrrrlrllll part_lrrrllllrrrlrlllr

theorem part_lrrrllllrrrlrllr : start.l.r.r.r.l.l.l.l.r.r.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1ad366c3a6e60e9c3a6cd1d99c84db36366c1d6c6cd81ad8d9b0e9d81d3b0e399cc6b6c1ce3663671b3603a6ccd876c66cc037459b33935a274f30e3939ccd9874e66ce06cd9a359b3606cce70d6cc03a6673a26d90f471a6d4ea26cd3399b0d99b31ad9b03571ab50d569aad11b5359b1b63639c1cd99b1ac1b94ea86ada35a884
  decide +kernel

theorem part_lrrrllllrrrlrll : start.l.r.r.r.l.l.l.l.r.r.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.r.l.r.l.l (by decide +kernel) part_lrrrllllrrrlrlll part_lrrrllllrrrlrllr

theorem part_lrrrllllrrrlrlr : start.l.r.r.r.l.l.l.l.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1abe4b3e871a198
  decide +kernel

theorem part_lrrrllllrrrlrl : start.l.r.r.r.l.l.l.l.r.r.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.r.l.r.l (by decide +kernel) part_lrrrllllrrrlrll part_lrrrllllrrrlrlr

theorem part_lrrrllllrrrlrrllll : start.l.r.r.r.l.l.l.l.r.r.r.l.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1d8db0e6a6d8d9b039b583b1d351ce60da6b46b468d99b346b46cce43ad1d367307a3ad81d8f06b3368d69b5a0d66d06ab69355b3623696b2396a9ad0d9ad36c1b46b63680
  decide +kernel

theorem part_lrrrllllrrrlrrlllr : start.l.r.r.r.l.l.l.l.r.r.r.l.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1ad9b0d9b1ba1b3366c0d6cd87368d5b340dad361cd6c35ac1d8e6839738d86cda6d0d9b1b06b66c35b1e1b363606d9b1b0e6b3586cd8e0db361b66c366700d69ad1b31b2e4d972369b40d9b1b61acd9b0d86d4d6c8e61b636c366cd1b360da6d47380ec6b61ba36d074e8d9cc6ce701ba35a6cd83ad366c06b366c36371ab60d66cd86c7358e9b360359b1ad36c06cd366c3639b47360ec6b61b39c36d80ec6b61b8dc1ba366c6ce60366c6cd86c6cd366c361ce35b1b43b1b61b36366c06cd366c3639c6cd83669b361b1d35a3a6cd801b3638b66c6cd8635719ab668c35c5ad989cb50d66cd1b366d06b598da0e716cd8d9b09ce3366c6cd861b2d6cc4e716cd9886ad98d9ad0da9ab6600
  decide +kernel

theorem part_lrrrllllrrrlrrlll : start.l.r.r.r.l.l.l.l.r.r.r.l.r.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.r.l.r.r.l.l.l (by decide +kernel) part_lrrrllllrrrlrrllll part_lrrrllllrrrlrrlllr

theorem part_lrrrllllrrrlrrllrl : start.l.r.r.r.l.l.l.l.r.r.r.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1aee1e1b0d999b9c3ce83b1e0365b1b2d872d8ee06cb64d9ad0d69b06cb64d9ce0d96c72d8365b26b661b2d9366b403a7a74661cda6d0ed35b03b1d83696e1b68d9b06b36839c7386d6c6cd81b66d0ecda06b4b9c366b19b63683699cc73a366c00
  decide +kernel

theorem part_lrrrllllrrrlrrllrr : start.l.r.r.r.l.l.l.l.r.r.r.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x79b43b83c63699b4da1ba35b1b36078da70f3680f46b6361e9ad81e6d0f81ad98cd9b0dac71b635b03974e1e35b1ad80365b26b366c1b2d8d96c1b4b64d6cc365b26b6606cce2d6cc4d9c66b58c35c5b26e2d90d9cc6b61ad98d6cc03576c6b60f4e8371c1d3b0ccf46cd8d9b07b1ad81e9ad83ba01ad63369c3b1b61b36366c0e746b63878d9b1b360366cc5ad1b3366c335b1ad81ad8b670d66cc66d8db00d9b319b4e1ad8d9b0dc6c1ad8ce70e9d86cd8d81b3662d73136673360d6c5ad1b33670cd6c6d800
  decide +kernel

theorem part_lrrrllllrrrlrrllr : start.l.r.r.r.l.l.l.l.r.r.r.l.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.r.l.r.r.l.l.r (by decide +kernel) part_lrrrllllrrrlrrllrl part_lrrrllllrrrlrrllrr

theorem part_lrrrllllrrrlrrll : start.l.r.r.r.l.l.l.l.r.r.r.l.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.r.l.r.r.l.l (by decide +kernel) part_lrrrllllrrrlrrlll part_lrrrllllrrrlrrllr

theorem part_lrrrllllrrrlrrlr : start.l.r.r.r.l.l.l.l.r.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1ba2b9c4ec669b8da6c3b4db03b1c0d96c6e39c1acd86b4da26cb6369730d96c6e39c0d96c9ad986b4da03ca6f1e1b8686e359ad0dacd9b039d0d59acd84e9b46cd8d86e8d9b1b36078da6b60eb4d9b01ad8b69b43669b361b8dc0d569ad3600f326b368dc35b11ba746c6b3620d6c6b4d9a1e361d3989ad3346cce4e99a1d366c36cd0e70d6c6ad84d56a9ada1ad3686b4d884
  decide +kernel

theorem part_lrrrllllrrrlrrl : start.l.r.r.r.l.l.l.l.r.r.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.r.l.r.r.l (by decide +kernel) part_lrrrllllrrrlrrll part_lrrrllllrrrlrrlr

theorem part_lrrrllllrrrlrrr : start.l.r.r.r.l.l.l.l.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1d2b738cf1d11d73884eb1aee871a1c69e4d6e30f4f07a760731b6b60d6b635b40e781bc7836b635cc0ee1dd0366d69ad0e9d1b36366c06ec7369ad800e9d61ba2cdd1ad367307a76078c3d3a19c9d8f30e67386b6c0f1ad8d73039ae4d7307a76003738b9e1877a3300
  decide +kernel

theorem part_lrrrllllrrrlrr : start.l.r.r.r.l.l.l.l.r.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.r.l.r.r (by decide +kernel) part_lrrrllllrrrlrrl part_lrrrllllrrrlrrr

theorem part_lrrrllllrrrlr : start.l.r.r.r.l.l.l.l.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.r.l.r (by decide +kernel) part_lrrrllllrrrlrl part_lrrrllllrrrlrr

theorem part_lrrrllllrrrl : start.l.r.r.r.l.l.l.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.r.l (by decide +kernel) part_lrrrllllrrrll part_lrrrllllrrrlr

theorem part_lrrrllllrrrr : start.l.r.r.r.l.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1ba3337199ce2738e743718e5ad38d9b1b360763b806e64d5ce3a760dd1c06b993a0dcec38d1e8ccf1d874d6c1d36c381cf2c1ba8c753c761cf0738e741acd639b4735b0371ac78ec035cf43743c46b35c3b46d6c0f1da1e3b03566ae1ab8d9706b35639b61ae00e9d871a766c3b360ed1d6c0e7874db01d8ed0e9b60e9b61c37466cd8dc366c6cd81d9b0ecd83b61d6c00dc6673b0e70e71b81ce39d837463d16cd8d9b1b078f0e7806e7471a359cf0e9b60e747003bb1626dd3b0e3986b35b1b39874db3074db0dc06f286bb2603d327b331ae71b8721ce86870
  decide +kernel

theorem part_lrrrllllrrr : start.l.r.r.r.l.l.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.r (by decide +kernel) part_lrrrllllrrrl part_lrrrllllrrrr

theorem part_lrrrlllrllllll : start.l.r.r.r.l.l.l.r.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1b3366359b30e4d99b31ad984db1c9b36390d99b361b36366c1b4d9b0db06ccd9b0d9b1b360db4706cda35b31d0d9b46d8e035ac6d16d8d89b362d9b11b36366c359b360cd99b361b36684d6c6b58726b4da20b56cc6b6616b6635a26cd8b66c46cd8d9b0d9b1b360e4d9b1b361b3366c1a366d1b4c6cda3906d362da71366c5b388d99b361ad985b3668d6b09b4da2d9b104
  decide +kernel

theorem part_lrrrlllrlllllrl : start.l.r.r.r.l.l.l.r.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1b32d9b1356b22d9b361b614d66c6d361b34d66c16cd8d66c35a88d5a9b1c6ce2d9c4e65ca3686cd8b569b1c16cd8b95ca6ad1c3665b36226b4d8d99a9cc35a6d1ab4da0e4d69b1ab5361acb66c4436c715b2a6b4da2da711b3366c36c2b66cd1b45365b3626b645ab5935a882
  decide +kernel

theorem part_lrrrlllrlllllrr : start.l.r.r.r.l.l.l.r.l.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1ad368e55ca9ad0d69ad1ad35a0b5a6b46ab4d5a1b2d9b11366c6cd86d36366c1a6cd8d9b0d9b1ad3608d9b15b38a738ce7186b6636c2cd6cc6d16369b19b4d8c1cab54d5a8da715b4e29b38ae6506cc6ce2b953956a8d6c6d15b63629b4d8cd9c50d9b19ccb94e56a3a0e46d36398d9b361b31d360d69b1acd8e7035c9c3669b1b3366366c1ad3635a9cc1b48365b349ad45ad63629b335a6c35b30b59b361b446cd8cd5a9ac743596cd88b66c6b361b366864d69b1ad361acd8d69ad05ad35a35a6b4365b34882
  decide +kernel

theorem part_lrrrlllrlllllr : start.l.r.r.r.l.l.l.r.l.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.l.l.l.l.r (by decide +kernel) part_lrrrlllrlllllrl part_lrrrlllrlllllrr

theorem part_lrrrlllrlllll : start.l.r.r.r.l.l.l.r.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.l.l.l.l (by decide +kernel) part_lrrrlllrllllll part_lrrrlllrlllllr

theorem part_lrrrlllrllllr : start.l.r.r.r.l.l.l.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1b366c368b5a7135b1b16d362359b1ad3686b645ab59ac35a89b3366c366cc2d99b361ad98435672b51ad38b95369c5b4c82da65a6d38b651ad935a2da714d66cd1b616cd63621b4d5672b504d9b16cd89b8b711ad368b69b136c5b621b2b94e716a366c5b389b362d9b105b38b65365a8da6c5b4d89b362e710d9ac6cae53665ca08
  decide +kernel

theorem part_lrrrlllrllll : start.l.r.r.r.l.l.l.r.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.l.l.l (by decide +kernel) part_lrrrlllrlllll part_lrrrlllrllllr

theorem part_lrrrlllrlllrll : start.l.r.r.r.l.l.l.r.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1ad36396c9b0d99738cc3665ce326ccb7190d99b346cd8d9b06ccd9a366c6cd80d9b16cd89ad1b35a8cda6b5135a1cd8d9b0d8e369ad985ad35b309cb906d8b9b135a366b45b35a26b439b1cd86c66d35a369b0d8d81b36366c366c6cd8366c6cd86cd8d9b00d69b2d986cd9b0db06b58d99b30db4706d8e936c721b339b18d99cd8e6c360d9ac6b4d686cd9b03719b8dc346cd366c1b4d66b0db40d9b1b361ab6586ad4d5aa02d69ad986d68e1ad63666cc391b33668d68db346b41b336639b19b636c30d69b361cd683719b8c6ccd9b1b361a1b368ec0d9b1b361b36366c1b34d9b0d681ad4d99b30da63666cc6ccd9872371c9b623666cc6ccd9a1ab5a4da1b339b18d99b360d6c9c1cda36a70d9b47204
  decide +kernel

theorem part_lrrrlllrlllrlrll : start.l.r.r.r.l.l.l.r.l.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlllrlllrlrlrl : start.l.r.r.r.l.l.l.r.l.l.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1cab9535a366c56ce29ccce660d69ad1cab54d5a834d5a6b46ccae54e65aa1b34b66c44d9b1b34d86cd8d9b0749b36366c359b1b4d83435b1ad866e3629b363366c61b36366c3366c6cd86366b46cd86cd68c1b38ad9c536719cca366c6c56e3629b4da3369b460729b362b66c5366c66ce28dc6c56cd8a6b35a336c6d18395ca6ad1c6cd8b66c4d9c5b32368346e6368d8e6d3873986cd8da6c0d9a6c6e33718e9b035c9b43669b1cd9c3718e61ad363999ccc6cd06d380
  decide +kernel

theorem part_lrrrlllrlllrlrlrr : start.l.r.r.r.l.l.l.r.l.l.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6d8d9c366c63a6c3b1b361b6366c1e639a0d9b19b3631b346cda3366c639b386e3980d99366c66cd8c6cd1b363366c639cc7341ccae54d68d9b15b38a738ce7181ca36c6cd86c736366c361b36367381ad935a1b36366c366c734d835a6d03a6cd876366c1b38dac366c6b06e70e9b0d9b361ccd66c06cd9c366c3673618e6cd86d8d9c0ec6cd86b6631d366c3b1b3601b636276366c35b18db361d360e9b361d8e6c1e70e6c0d9b19b3629ad8d9c366c61b370cd9b18ec6cd86b63036711b35a366b60dc367386cd9c1ce0e9b1b8e6c1b336363666b1b0e6c6cd80d96d49ad90d9b1b8d86cdc1b366c366d836c6d81b4e63639cc78e46cda369b01ae4d680
  decide +kernel

theorem part_lrrrlllrlllrlrlr : start.l.r.r.r.l.l.l.r.l.l.l.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.l.l.r.l.r.l.r (by decide +kernel) part_lrrrlllrlllrlrlrl part_lrrrlllrlllrlrlrr

theorem part_lrrrlllrlllrlrl : start.l.r.r.r.l.l.l.r.l.l.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.l.l.r.l.r.l (by decide +kernel) part_lrrrlllrlllrlrll part_lrrrlllrlllrlrlr

theorem part_lrrrlllrlllrlrrl : start.l.r.r.r.l.l.l.r.l.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlllrlllrlrrrll : start.l.r.r.r.l.l.l.r.l.l.l.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6cd68d9b0d66b661b360e6b63686e369b035b386d36c361b366c366c1d8d9b61ad836c6cd8d6c035b1ad19ad8da31b6366c367186ccd98d99b360d8d99b346ccd9b068d9b1b4d86cda366c0396c9ad0d9b1ad866cd8d6c31b8db1b0db1b3606cd9b0d9b0d99b3618db1b368d86b636c6c06b6368cda6c536719b38c3666cd86ccd9b066cda36c2c6cda35369b4606b4da0d69b1b6361b3706cd98d99b30d99b31b0db1cd81b98dcc3636cd8736706cd8da6c06b62e569cac4d96d8879368db1cd836ce1ce61b36366c0dcc6d1b1cda6c39b3839c0d96d89ae40
  decide +kernel

theorem part_lrrrlllrlllrlrrrlr : start.l.r.r.r.l.l.l.r.l.l.l.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1b38e636718dc9b0d9b1b361b3631b670e6ce03996a9ad1b363366c635cc6b035a70d9c66ce26cd1b4d8cda6c636731b3906ab535a36715b329acd41b4c366c733706cd8e71b06b64da1b3639c6c366c6cd8369c0
  decide +kernel

theorem part_lrrrlllrlllrlrrrl : start.l.r.r.r.l.l.l.r.l.l.l.r.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.l.l.r.l.r.r.r.l (by decide +kernel) part_lrrrlllrlllrlrrrll part_lrrrlllrlllrlrrrlr

theorem part_lrrrlllrlllrlrrrrl : start.l.r.r.r.l.l.l.r.l.l.l.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b38d9a6b0d9b1ad9a0d9b361b366c0d9b361b366c1ae6367380ec6e3706b6366c1b33668db360d9b1b361b41b36366c366c35b361b360d66c6cd8d9b06cd36366c6cd8036b16b3665ca26cb6a4366c6b46cd6873359b0d9c6ccd606ce3669b0d9b1ac366ce1b366c06d8dc6c366cc6cd839b8d87636703b1b361ad8d9b06cd8d98d9b0d6cd1b3601b2da4d720d9ad86cd6b07361b366c366cd839d81acd98db30d99b31b0e6c7360d99b346cd8d9b06ccd9b0d9b1b3606cda366d01ab355a3956a6d8e2b6650d9ac6b355a06b8d66b0d9b1b33660d9b8399b361ccd66c1b639b0372731b36366d06cd8d9b0da366c6cd86d0d9ad1b4d6c0366c6cd5a1ae40
  decide +kernel

theorem part_lrrrlllrlllrlrrrrr : start.l.r.r.r.l.l.l.r.l.l.l.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1cd9c3c730d9b46cda0d9b1ad9b06b3635a1b35a366cd80e6d8d86d8d9c1e4e1d8e71b835b1b360f386e40d96d49ae439b386d8d9c1ce1d366c3b1b3835c6ccd61b363606cd8d9c366c63c9b0d6c6cd86cda366c1b670e7301ae4d68366e19b8e6c361b36366c36366d1b361b06cd6359ad0d69b3581b6366c36366c6cda1b0d9b87339b035b1b3586b40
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
  apply Work.checked _ 0x1b634e6c4d9ac6c6d6360d9b46d8c6cd68e46ccd98db360d99b31b0366c5b3626b91b368db1366b472399c82db19b3626b46cda39366b4635a1b362d9b135c8d69b45ad3689cb904
  decide +kernel
