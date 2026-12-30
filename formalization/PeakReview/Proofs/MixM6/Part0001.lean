module

public import PeakReview.Proofs.MixM6.Part0000

/-! Mixed root 6, leaves 17829 through 35576 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M6

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lllllrlrrrr : start.l.l.l.l.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x7d3cc1f06eb09f13e3b03a71d9a6cd81ceb00e9e1d9b1b26cd8d9b03c5cf074d68db0da4d9cd686d36603b38d1e4db1b61b320da73346cd8d3599b213ce366c366e078b66c6d3661b36366c81d9b1b4e1cd8e6d03c6e1e3c1b639cd0da66cc369b46ccd9806e63b0da6d1ac738d68366e1ac6d8d86b636366c366720d69b34d46b4d99a35b1c69b200f8e3c46e9d176c71ac378e1b4d8d98d6b1b51a0ea6e5728369ab5103d635ab50cd1b33a9d199ab54d6a3304
  decide +kernel

theorem part_lllllrlrrr : start.l.l.l.l.l.r.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.l.r.r.r (by decide +kernel) part_lllllrlrrrl part_lllllrlrrrr

theorem part_lllllrlrr : start.l.l.l.l.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.l.r.r (by decide +kernel) part_lllllrlrrl part_lllllrlrrr

theorem part_lllllrlr : start.l.l.l.l.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.l.r (by decide +kernel) part_lllllrlrl part_lllllrlrr

theorem part_lllllrl : start.l.l.l.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.l (by decide +kernel) part_lllllrll part_lllllrlr

theorem part_lllllrrlllll : start.l.l.l.l.l.r.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1adad1b6836c366b51b0ec6a6a70d74d686b91b635a1ab534d9a1ad35a8d6a359a3660d56aa8ea65aa6d1aa6a8
  decide +kernel

theorem part_lllllrrllllrl : start.l.l.l.l.l.r.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6ab54d5395ca6ad44c
  decide +kernel

theorem part_lllllrrllllrrl : start.l.l.l.l.l.r.r.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x7ac5935aa35a5e98e8d35ab6a4f224d69aed538761e493d2835346ad542
  decide +kernel

theorem part_lllllrrllllrrrll : start.l.l.l.l.l.r.r.l.l.l.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x738ecd85d88d728e71d8b46cd439c7631e8f506b4e706cd8f16cec31ab51cce635d23568359b4cd981abc63a3669ec33634d7627468755a81b34d96a369ab435a6b13964738d8e71ce0d9b1ba35a8e61b3366730399b1ad1b363a746a6a366ad40d5a9ab1a6a0
  decide +kernel

theorem part_lllllrrllllrrrlr : start.l.l.l.l.l.r.r.l.l.l.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1b58ec366b96374b436a6d606a766c2399f29c7530bb3443746b64cdb311b8da97520d9d86e70f4f01e8f41b398d69d8399cc6cb653b2d0366c3c9b2e66c86ccd365a729ab41365d31b2ec61ad35a1e3c39e0d6c6c733a66874d8ec0da6731a6b4e968d9ad0d690ec6ba1aad501d4eb8363c6399cc6cb653b2d06ad6a9d606ce1b2d99b32356ccd943569a9aa6aa26ec4cdd263a747386c6ce9d1d3a19b21ae63ad06b33674e3933439d681ad3563668cda51ad6b0dd4355601ab4d365359b2738b435669b25a9aa9acb64d5968355ad3546aab0738b719b8d88d5ccce714355aa60
  decide +kernel

theorem part_lllllrrllllrrrl : start.l.l.l.l.l.r.r.l.l.l.l.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.l.l.l.l.r.r.r.l (by decide +kernel) part_lllllrrllllrrrll part_lllllrrllllrrrlr

theorem part_lllllrrllllrrrr : start.l.l.l.l.l.r.r.l.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x72d96a3b871cf0cf2e61ae40
  decide +kernel

theorem part_lllllrrllllrrr : start.l.l.l.l.l.r.r.l.l.l.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.l.l.l.l.r.r.r (by decide +kernel) part_lllllrrllllrrrl part_lllllrrllllrrrr

theorem part_lllllrrllllrr : start.l.l.l.l.l.r.r.l.l.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.l.l.l.l.r.r (by decide +kernel) part_lllllrrllllrrl part_lllllrrllllrrr

theorem part_lllllrrllllr : start.l.l.l.l.l.r.r.l.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.l.l.l.l.r (by decide +kernel) part_lllllrrllllrl part_lllllrrllllrr

theorem part_lllllrrllll : start.l.l.l.l.l.r.r.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.l.l.l.l (by decide +kernel) part_lllllrrlllll part_lllllrrllllr

theorem part_lllllrrlllr : start.l.l.l.l.l.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x6ae5a3572d0d5b8c9b32e6c710d66b46ce99368d9a9b41b34d66ad04d69ad14dce1c6ad4cd5a9ab4d6439c1d38ec666c86da33369ad45a369b46ce1ac6d353335b1b26635a96069b2d3596a369a74d1ab50d66ab54d56a826ad94d99aa28
  decide +kernel

theorem part_lllllrrlll : start.l.l.l.l.l.r.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.l.l.l (by decide +kernel) part_lllllrrllll part_lllllrrlllr

theorem part_lllllrrllr : start.l.l.l.l.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1d8e363ad927a44d6cc73361cb675a31ce705ba4ec235ad2d0335729ad3a69a135a6b4d1a69b532359a9ad64d9b1b1b4da361aa366b4d37274688da743d4ea29ea714732ad654d847ca4e8d3cca7146aa4
  decide +kernel

theorem part_lllllrrll : start.l.l.l.l.l.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.l.l (by decide +kernel) part_lllllrrlll part_lllllrrllr

theorem part_lllllrrlrllll : start.l.l.l.l.l.r.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6b4d68d9cc6cd8d9b036a7360da6cd6136725c9b368d9b1b0da6366cc436a6b99866a6a72a6b72668dd330b556aa4d65a36560
  decide +kernel

theorem part_lllllrrlrlllr : start.l.l.l.l.l.r.r.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x6cf0e636761d8f0366cd8e6c1b39c1db34386ce668d9a3b661d80e71ce1b6370735b0ecdb40e9b50738e70d9b361b8e6c0d9b361b8db46da06cd9b0db1b363601adc36c3b86730dacd686d61b366d1b30ceb36183746b46e8d69748399ce1cb6e3706e1e88ec6e1e636c3d61ba01aad698d5b0e76169a9b8b64e5a1b52d353969ad01b35cb4359ab036c71ac7638ec5a1ce3639c6b0738e6ec1d8e8dc7a06dc35ce03699cc6b1cb4d68d69ad0d66c60e9d1d8cd6cc399d81ab4d3569a680397326cb646d31ccda6c3399b4c63696c872d3539726b41d2e4e5a35a4d9b1cd85ad38e989cce62d9b10d969aa6cb535680
  decide +kernel

theorem part_lllllrrlrlll : start.l.l.l.l.l.r.r.l.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.l.r.l.l.l (by decide +kernel) part_lllllrrlrllll part_lllllrrlrlllr

theorem part_lllllrrlrllrll : start.l.l.l.l.l.r.r.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6d38dcc75a1b63b0399ad635a835ac66bc2da399b17388e9749b621b2d9356a335a6b46ad4d41ad35356a33559ccb4c72d35a3665a80f31b986d686cd8d9a3ac674c6c0d69b35a1b3661b366c31da8f0db186ad355a8d978c9ab48cd9b34636a6ab96466d68c1ab968da3666d3836c9b1b3583ad1d1ab35686d93a36b40d7266b4d36931ad3346d335a68d99335a6366c6b499a0359a9ab3560d716c9accb5991ad34d69a356a1b33965aa6ab9504
  decide +kernel

theorem part_lllllrrlrllrlr : start.l.l.l.l.l.r.r.l.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x73371c399cce0e66ce9c36d0763366d1b680d99ccd1cccd9a1ccccdb2749cc359a66b4d60369b46e636c1d8e8366c69b31b358d9ad8399cc366e186acb4d699ce19b6307333663671c6b473360ead31d035ac9b1ac6cc6ad35a35a6d03596b89ab646ccda68d1b3356a9a18
  decide +kernel

theorem part_lllllrrlrllrl : start.l.l.l.l.l.r.r.l.r.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.l.r.l.l.r.l (by decide +kernel) part_lllllrrlrllrll part_lllllrrlrllrlr

theorem part_lllllrrlrllrr : start.l.l.l.l.l.r.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x768b673613731b3986738e67308e6c5d89b4da3a6d834367386ce17636709b68db4366d83998eb1d61b636b0738e0c6b6358db1cc34d9cc6cd87336d1c366c1b03666cc6cb661b34e71a8d99b341ad368d96cc6ad981b236c5c9b366c2db11b70b71366d86d847362e6e139c6e8738e1cd8d139b1d85b3b1c366c36c6cd8306cd8d99b30e674c9b3b191b35366c8359ac6cd35a3666cc0d0
  decide +kernel

theorem part_lllllrrlrllr : start.l.l.l.l.l.r.r.l.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.l.r.l.l.r (by decide +kernel) part_lllllrrlrllrl part_lllllrrlrllrr

theorem part_lllllrrlrll : start.l.l.l.l.l.r.r.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.l.r.l.l (by decide +kernel) part_lllllrrlrlll part_lllllrrlrllr

theorem part_lllllrrlrlr : start.l.l.l.l.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6ad39746d8ba46cb9396836c6d86c74da26d36c399cc3669b3991b3681d0d6e8dd0761b65c96cbc489b398e71b0e6731b361bb23760cdad6986ecc18d96c81d90d696a9ad68c66b4d68d31ad35a335a6b468e60d9cd743c3c46cce64d69e6351ad936c66cd8d86cb41b4da1be28d69e2ae5421cad5359684
  decide +kernel

theorem part_lllllrrlrl : start.l.l.l.l.l.r.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.l.r.l (by decide +kernel) part_lllllrrlrll part_lllllrrlrlr

theorem part_lllllrrlrr : start.l.l.l.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1b71b66879b641cceb1ce340
  decide +kernel

theorem part_lllllrrlr : start.l.l.l.l.l.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.l.r (by decide +kernel) part_lllllrrlrl part_lllllrrlrr

theorem part_lllllrrl : start.l.l.l.l.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.l (by decide +kernel) part_lllllrrll part_lllllrrlr

theorem part_lllllrrrlllll : start.l.l.l.l.l.r.r.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1d32b95355aa3665acc9b2b9468c
  decide +kernel

theorem part_lllllrrrllllrll : start.l.l.l.l.l.r.r.r.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1ab53a6e56a15a9ab53b1e16a7a6ad0ec3c4d42b50
  decide +kernel

theorem part_lllllrrrllllrlrll : start.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x734d363a70da674b13669b1d8f0ce95369d869a83569a6d836cb651e83a761a74c7339a689b46b54e9d86a6a69d2c9aaa39b304d9af151d87627ad2d50cf4478aec7139978cd31d3b0d3a761a9a839d3572a0ec783aad51d86aae9593556aa369b072d43a761a6c74ba66a26ad4f15d8cb1d8b9981b4ec1ce34d55a6a6b346035726a9d36ac0dd1aaa98
  decide +kernel

theorem part_lllllrrrllllrlrlr : start.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1b34e66c369cce4e5a683a9ba0ec7839c99b1ce4da361b4ec398d9e1a72c8da71b4b5906cb668f15aa763c34ec65a81ab5358ec0eb46e1dc1cd8ec1ce35ad26c3c73839b31b07336398d6b135763c346d8d9b340da760d69a7536a1b33534e69a6a35357334cd1ad41ce3667300ec65d4db0ec3c478ce4d998ea6d5ab41d87631b68daa6d0f1cc3503a9cab54760eb1e369c334b69aacd19a4d6665a878d66868
  decide +kernel

theorem part_lllllrrrllllrlrl : start.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l (by decide +kernel) part_lllllrrrllllrlrll part_lllllrrrllllrlrlr

theorem part_lllllrrrllllrlrr : start.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1bb5199a7669b3433b135833ab513d163b3e66c6c27ad11ea4c7a5c8e827ab511ea930
  decide +kernel

theorem part_lllllrrrllllrlr : start.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r (by decide +kernel) part_lllllrrrllllrlrl part_lllllrrrllllrlrr

theorem part_lllllrrrllllrl : start.l.l.l.l.l.r.r.r.l.l.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.l.l.r.l (by decide +kernel) part_lllllrrrllllrll part_lllllrrrllllrlr

theorem part_lllllrrrllllrrl : start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1e6b43c4f18ead4663b4766c6cd8273ad446ead44c39af1878f26ad6073706b4ec676236b478cf18e5a78b03b607368d7274371a3b46b4e1e21d8e39b1e0e719cec30dd8f072d3c69c878b9d3d21dc0ec71cdd0ec1cad6a74720366b46da3e26bc6303b1d87627b0cd8739ba0ec3cd5ab41d836d1d31e2768b0d9d3724e5d89e33b13079d06cec5e278b2762ec4ec590ec1b5d643b0ee13569ad16cd206ce59a9d8b4d5036c6d369874d9b3075a8f06b4cb6699356ca356a6b50d5a6b440
  decide +kernel

theorem part_lllllrrrllllrrrlll : start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6cd936b1b4d9b1836a6d6a0d9b8738d4dc6b41ad33a63a5729a6b53a069b3396a3599ab3426d329cce6c70d5d28ce66c6cd68e87333669136a65b35a3a21aad4dad436365a6a996a6a9ab4d686ab348b56aa4d56a53b16696ad26ab2d640
  decide +kernel

theorem part_lllllrrrllllrrrllrllll : start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.l.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1b4ec3d27a60d8e6d1ce68ec84f19d8c6cd8733b1e0e67363c1e50f1d86d8eb0d6a03d2761e4ec1b1da4f235b2746acd35509d8bb135a3b4e8761e70ec1d9a3b0ec760d9a51d8ec3b1d180d9a69b8c9ad4d7319e7106b54f2aea06d3c369d8356a8d3a7193a65399d895d2e929d4ad543a761d3199aa6aaa6ab535680
  decide +kernel

theorem part_lllllrrrllllrrrllrlllr : start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.l.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1aec63b1c73743b035e31abc711b3a760e716d3b0d40dbc46e8f8c6af1903b1e1d8f06cdc9b643ba0f4e876078cf18f1c729e38e50e69cdc1b4ec1b8d39b835c99b4c39a7361b53369c01acec5d88dab51e3c3c63b1e1ca78f0c039b361d335b1878d74c1ab99339978d8f0d470e5b548e5b526d06ad4e67319b3c3a760d0f2e5a43b1c678e26735a3b0bb1d131cab95335a5c96aa46b2d935a80
  decide +kernel

theorem part_lllllrrrllllrrrllrlll : start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.l.l.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.l.l.r.l.l.l (by decide +kernel) part_lllllrrrllllrrrllrllll part_lllllrrrllllrrrllrlllr

theorem part_lllllrrrllllrrrllrllr : start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1b363635e31b49d8e3b1d83c676260d69b4d6835a6c763c3b1354ec761d8c6a875a0ecc764761ad35a3659b19b3621b8eab59072cd69b362d9a43d680
  decide +kernel

theorem part_lllllrrrllllrrrllrll : start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.l.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.l.l.r.l.l (by decide +kernel) part_lllllrrrllllrrrllrlll part_lllllrrrllllrrrllrllr

theorem part_lllllrrrllllrrrllrlr : start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1d3668f1e23b27927a6c3b610e9d273a4369ce3a46cd9a35ab5304da71e331d8bb16374a1d8f0dd1d368760f19cd8f07a50d9a6d86ccdc93d3a06d3b0da760e56aa03b275275a6c3b11d934ec61ba4e86cd8e6c9366c6b52356a746aad3535426cd8e9d0d5a9d369356cd21e741b369b543b81d63b0ec78366946b6a4f4e0d72760e9d874e1aa80e9d19acd4d8d66c691cccd9a732839e1b4ec1d36686e35b3426e34f46e8369a74dc0d99ce49ab690e71b398d9c846b6368e64e71734db0d471b2dc69c8e1d28e71a69ce326e34f46c35c99b4c369a7361b4ce70355a3666a6a9ad4d46395cb1904
  decide +kernel

theorem part_lllllrrrllllrrrllrl : start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.l.l.r.l (by decide +kernel) part_lllllrrrllllrrrllrll part_lllllrrrllllrrrllrlr

theorem part_lllllrrrllllrrrllrr : start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6b6363a4e9c74e83a66d3686ce721b8d989b398da6cd60dcc6d26ce9e0d9ce180e6738d1b8cea6b51b1b63a20e9d38f446d35a6371a9b53369341366e1b61b636369d3a4371b681ce3746c366d83798761b3635a35ac66cd8c1b38d9d2d6901cf0f0dd1e8ed41b9e036c786d33478db0e6c396d49b46d303c678f0798e3724e761e936e301b4db0e9c6a6e8d79035699b4c6b6334d99a35395b6331ad400
  decide +kernel

theorem part_lllllrrrllllrrrllr : start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.l.l.r (by decide +kernel) part_lllllrrrllllrrrllrl part_lllllrrrllllrrrllrr

theorem part_lllllrrrllllrrrll : start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.l.l (by decide +kernel) part_lllllrrrllllrrrlll part_lllllrrrllllrrrllr

theorem part_lllllrrrllllrrrlrl : start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1b5b0d69b48dc5a738e4d16e34e4e71366d1ad1ae4c6e3a390c6b52d6a436c6cd91ad2d59ab44d6c836a6b4d9a47368da70e636c6d1ad6936878e42d69ab646b46d4b5aa4d686d68da369c1accd63696a3a659aa96aac9cb439ad1b3604d59ad316ad359a8874d9b23569732cd26b5a40
  decide +kernel

theorem part_lllllrrrllllrrrlrrll : start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1cd8f0e6c78369b361b4f2748736c1b34d9a369e33c4e5a43b03c678c78e4e4f1c9a1bc8e74d5ac0e6e0f2d1cd69acd606dc0f1b91ada9368763a475a36b4c35acd4c6d90e71b4e00
  decide +kernel

theorem part_lllllrrrllllrrrlrrlrl : start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1b668e6d0e6e0dad1cd8737036b61b46b59ac6361cda369c1d68da35acd4c6c39c6d380e71ce1cda1b35a26b4e6763c0dab46cd7340738e70da6d0d9ad135a6d8f0ec781b6366d3601b6363536b61ae60d9733519ad9a31a9b52d5b3898d720d9b1ad1a9ab59b0d6cc1b353668d6399c9b391ad43535699ce3c39639c71ca36a86b5a600
  decide +kernel

theorem part_lllllrrrllllrrrlrrlrr : start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1b36399b4e0d66b478cf18e59e2d036b61b740d9b1b4cda61b5a3c678c7334e5a06d9b0db5a039c9c75c3ac63c721ce4e72372734d91dc3b841b4ec3669cd8399b4f0750da738e47368ec81b398da67a3c4e0e5e31ae4c7638e9ba1d8399b63c1e501cd66c39b61ba30f61e23ad876c3a9878f10d6e26b64d6668766c6c3b4d846d93a9a8ecb61d5a20e9a7361cd36c1cd36c39a78366731b33906cd8e4d9b1a39c69acd1ab94d35a9a03699cc79ad0ec4ced19878cf18f19e31b0dad86da1cd875a36d0ec1e368ec39b1d836a719b4e200
  decide +kernel

theorem part_lllllrrrllllrrrlrrlr : start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.l.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.l.r.r.l.r (by decide +kernel) part_lllllrrrllllrrrlrrlrl part_lllllrrrllllrrrlrrlrr

theorem part_lllllrrrllllrrrlrrl : start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.l.r.r.l (by decide +kernel) part_lllllrrrllllrrrlrrll part_lllllrrrllllrrrlrrlr

theorem part_lllllrrrllllrrrlrrr : start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6e370db0da6b61b8e9ad41b8dc0db1ad874e86e8dd06ce98e99b4e835cc6d31b8d9835b1b361b4f27480e667a39e0ee06d8d98f18e6c72e9361b636981ccf0e9c7a27a3c7a0369d86b2e46cd39b436a5d269ae4d803c6763c1b63c3746d86d81bc70d678b435b9e0ec1e34e4db1b4c7880
  decide +kernel

theorem part_lllllrrrllllrrrlrr : start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.l.r.r (by decide +kernel) part_lllllrrrllllrrrlrrl part_lllllrrrllllrrrlrrr

theorem part_lllllrrrllllrrrlr : start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.l.r (by decide +kernel) part_lllllrrrllllrrrlrl part_lllllrrrllllrrrlrr

theorem part_lllllrrrllllrrrl : start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.l (by decide +kernel) part_lllllrrrllllrrrll part_lllllrrrllllrrrlr

theorem part_lllllrrrllllrrrrl : start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b59b0f4d68761d9b1b360ec1d98ec3b31d81d8ed8e1b30f1e7430eb98d86cd99b64da1b36a0d69b474c1e9ad0ecd8d9cc1a83a761e4d4f361874e8ec9a9d9b081ab363668d59a683b3586ad639e26d1d8f4d684e1cf31368e75a6d09d03569ab40ec7669b3433ad13b31c748ecd346ce9cc9cd91b99386d38359a6a1d68ecd8d9b04736d4cea6361a8f5a6cd086cec99d9b08dd92ecd1035a6a1e3eb513398f56a2674c10
  decide +kernel

theorem part_lllllrrrllllrrrrr : start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x72ee18ee1c75b1b360ec0f1b871dd0dc6d0e61e743c68f1c8e6b63674c1e6b60dd1c1db43c40db367306ad4d5a6a39ad40da6cd8da678d3076b0da703d35a176275a6b42ed11cd6c6ce60e9ad86ba43ba1ce0eb4e666c1acd68d6a87ad0c3674cdd1e270dc789cd1e63a3ccd1381d6c74ce60d66a6d075b1b360ed4479d61d899ba331d68e3a4ce9c660eb513ad35a181d6b0d69ac1d99b1d8ccd8390
  decide +kernel

theorem part_lllllrrrllllrrrr : start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.r (by decide +kernel) part_lllllrrrllllrrrrl part_lllllrrrllllrrrrr

theorem part_lllllrrrllllrrr : start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.r (by decide +kernel) part_lllllrrrllllrrrl part_lllllrrrllllrrrr

theorem part_lllllrrrllllrr : start.l.l.l.l.l.r.r.r.l.l.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.l.l.r.r (by decide +kernel) part_lllllrrrllllrrl part_lllllrrrllllrrr

theorem part_lllllrrrllllr : start.l.l.l.l.l.r.r.r.l.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.l.l.r (by decide +kernel) part_lllllrrrllllrl part_lllllrrrllllrr

theorem part_lllllrrrllll : start.l.l.l.l.l.r.r.r.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.l.l (by decide +kernel) part_lllllrrrlllll part_lllllrrrllllr

theorem part_lllllrrrlllr : start.l.l.l.l.l.r.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x76b43670f18f5873868dd1b36399ccc1ad366c35b21b9ad0da741bc5e2366c78e70d8e731c0d66cc6b643ad9b0780eb473ac1b61cdc3b06da369c3c68f1cc6878cf18db1d878dc3b03a72cd686ec783c669d8e63c40daf11ce6b503c672758dc3b0e6c781ad359a3b1c78c78e63c4f1c9a06e5a39ab5680e6b646b4b56b135c86da35a70736c8d65ab35989b6436c6d380366c78d33c5878ce4d5a39b8786d8e1e34d3c580d669d5acd0f0f51361d8e34d5357363c3c61acf19e31b4cd07536c1da8f078daa70f1341ab5378ad40d9a5b329ab546e4da898
  decide +kernel

theorem part_lllllrrrlll : start.l.l.l.l.l.r.r.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l.l (by decide +kernel) part_lllllrrrllll part_lllllrrrlllr

theorem part_lllllrrrllr : start.l.l.l.l.l.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1d8f0f1366c761d8c3b5a1789dad0b1b4d9b1b360d3b5a18ecd36685a0d35ca6cd396686d383a6ccd985e88e66c7a36361b5a74ce63a67304dd9a6cd08f669b3427d10e66cd8e99cc756a0b6cd384ecd3a175881a74d748d99b34793363699b046ad93a6674cc2e9ab10
  decide +kernel

theorem part_lllllrrrll : start.l.l.l.l.l.r.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.l.l (by decide +kernel) part_lllllrrrlll part_lllllrrrllr

theorem part_lllllrrrlrlll : start.l.l.l.l.l.r.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6b2d352
  decide +kernel

theorem part_lllllrrrlrllrl : start.l.l.l.l.l.r.r.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1ccb3664d9b363583a9e83d327435a6d32734cda635a475344daaa3b3366c1d6a19e66c6c3ab50e46e53999b1b3630da66d4c6cb535a0ecce6686b4d6a0eb4668d5a6cd38d8d661cd659a1d53068da99d5a23d4cba7449d48da6c6c733668e86cd35639c6d341ad34d5a1ce632b546ad35aa6d4272d3546d4d69ac6c6acd55361b45ab55326d2a3a84
  decide +kernel
