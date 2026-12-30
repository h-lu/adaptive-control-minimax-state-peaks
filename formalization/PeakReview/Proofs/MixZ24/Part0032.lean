module

public import PeakReview.Proofs.MixZ24.Part0031

/-! Mixed root zero, proposed leaf ranks 22706300 through 22728433. Every instruction is checked by kernel reduction. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M0

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrrrllllllrlrlrl : start.l.l.r.r.r.l.l.l.l.l.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1ad362d9b1395b32395ad35c26e710d69b173339989b2b651b362d6c7384e56cd882d359b386cd9c174e26b4d68aec711b38d98d9c6cc2b5a6cd86b4d9b04d69ad15b36366c286cd98dac2cd69b4568d9c6cc6ce36615b3668d6b426b4d68ad9b1b36104da6c74c6d368da615b2b2d9598d695a9b1b2b2235ce27474c6b66b44dca35a7416e89d3363699d30b566ac6b3561366c5ad35a2366367316acd3566ac26d2d5ad11ae744e0da674c6cce985acd8d66c26cd8b5a6b44731d38e9d0b566ac6acd584d9b16b4d688d974e2609b34e99b0b936566c6cacd9586d3a10
  decide +kernel

theorem part_llrrrllllllrlrlrr : start.l.l.r.r.r.l.l.l.l.l.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1ad9b1368d69d0d996b63626d991ae713682d3671b1b38e615b35a366b426b35a2b66c6cd846cd399b0b666cd84d6c5ab588e46ce3663666cc2b6b476135a6cd15b63b08e71d31b38e9856cd8d9b0d9a6cd826b35a2b66c6cd8504d9b1b4cd856caccd98d9596cacd08e999d3361726b52d6cc4f48e4d93669d3345b34d59b09ad2d5ad11d931d2d6cc4e8f2426b58ad5b34710
  decide +kernel

theorem part_llrrrllllllrlrlr : start.l.l.r.r.r.l.l.l.l.l.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.r.r.l.l.l.l.l.l.r.l.r.l.r (by decide +kernel) part_llrrrllllllrlrlrl part_llrrrllllllrlrlrr

theorem part_llrrrllllllrlrl : start.l.l.r.r.r.l.l.l.l.l.l.r.l.r.l.ok :=
  Work.join start.l.l.r.r.r.l.l.l.l.l.l.r.l.r.l (by decide +kernel) part_llrrrllllllrlrll part_llrrrllllllrlrlr

theorem part_llrrrllllllrlrr : start.l.l.r.r.r.l.l.l.l.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6b35a2d9a6cd84d95b3588d696b626ba4359a6cd3585e4cd8d6b49b6474c26b638b669b3611acd62d66cd13656b5883b499c9cb9672e44f23b4982
  decide +kernel

theorem part_llrrrllllllrlr : start.l.l.r.r.r.l.l.l.l.l.l.r.l.r.ok :=
  Work.join start.l.l.r.r.r.l.l.l.l.l.l.r.l.r (by decide +kernel) part_llrrrllllllrlrl part_llrrrllllllrlrr

theorem part_llrrrllllllrl : start.l.l.r.r.r.l.l.l.l.l.l.r.l.ok :=
  Work.join start.l.l.r.r.r.l.l.l.l.l.l.r.l (by decide +kernel) part_llrrrllllllrll part_llrrrllllllrlr

theorem part_llrrrllllllrrl : start.l.l.r.r.r.l.l.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b358b66b135b36235b16b626b6435a6cd16cd366c26cad9b11b35a2d9ac4e56b620e97274bc90b66c6cd85ad35a26cd8b66c466b4d68b5a6b44d9b16d2391acd8d99b0b69b44d9ac5b3622d9a6cd85ad35a26cd8b66c4684
  decide +kernel

theorem part_llrrrllllllrrrl : start.l.l.r.r.r.l.l.l.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x72b39c58d9b1b616a6b62b990d9ab1b638b366c560ad9cccd86b56a136566c6b64d86cacd8d95a9b056cd9b0d6b42366cc5b3636c26cad69ad11b32e66733136cd886ccd98b6c76135a56d3688d9b1733367309b2b66b105732ce658d9b31b3585a6cd8d6c2e50d9ab1b63b0b35b1b45826d9363698db26c6d360ad966c6cad9361ab3636566c10e666c732ce6561acd8d59aac15d8e89acd63659b0d9b1ab360adb1d846cd8d6c2e535b15ce2366c5b398d9b09b2b59ac436c7459b362b1b33662db1d84da56d36882b9c66c7638b3a7161b2d93959cac1395b26d1b64da1b2b64da35b26d056cd8e7166c35a6cb36082
  decide +kernel

theorem part_llrrrllllllrrrr : start.l.l.r.r.r.l.l.l.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6cf263668d9b64e1b3c982e56b4da26b66c46b66c4d6b621acd62da7135b388e65acd626b66c41359ad1ab585b4d8e98db26c6d342359a6cd3585ad693c8d8d6cd89ad691b693826b638b669d33610e56c6d4e1b35b2706cae5a366359ab64e816d362d366c5cc8d95ad3689ad9b10e7166ce2c6cd8ba7135b38826cd366c3969cb42db26d1b4da1ad4da36c9b411b3c98d9a366d931b3982ec5b3626b5b11ad6c4d6c8734b59ac4d6cd88f16cd89ada41359b346b585b4ce6369b46d3083b25b9d13a1d8b974e2702
  decide +kernel

theorem part_llrrrllllllrrr : start.l.l.r.r.r.l.l.l.l.l.l.r.r.r.ok :=
  Work.join start.l.l.r.r.r.l.l.l.l.l.l.r.r.r (by decide +kernel) part_llrrrllllllrrrl part_llrrrllllllrrrr

theorem part_llrrrllllllrr : start.l.l.r.r.r.l.l.l.l.l.l.r.r.ok :=
  Work.join start.l.l.r.r.r.l.l.l.l.l.l.r.r (by decide +kernel) part_llrrrllllllrrl part_llrrrllllllrrr

theorem part_llrrrllllllr : start.l.l.r.r.r.l.l.l.l.l.l.r.ok :=
  Work.join start.l.l.r.r.r.l.l.l.l.l.l.r (by decide +kernel) part_llrrrllllllrl part_llrrrllllllrr

theorem part_llrrrllllll : start.l.l.r.r.r.l.l.l.l.l.l.ok :=
  Work.join start.l.l.r.r.r.l.l.l.l.l.l (by decide +kernel) part_llrrrlllllll part_llrrrllllllr

theorem part_llrrrlllllrlllllll : start.l.l.r.r.r.l.l.l.l.l.r.l.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x72bc99d9b1b66c383d6c3a03e4c366c6d86b4d86c78e26cda70b6c7611d8ec36c760e366c6cd84d9b3585b36366c21ace8d8cd9cc71ca39c6c6c6cc9b359ad0b66c6cd841cce9c36c3a7466b670dcc3646cba710d9cc71cce3b19b0d5b203b38d8cec63ad87686cd8766c6d81b358eb42d8ecd80ec716ce274b66c3d383b1c71e7003ba3b0674b674e0f21cb66c7336367303cd8db039b1ad1b1e638d9ac1e2e746ce8078af3863ccec61e9872d8d71b983b8e01b362d4d723656a366c59cb51ad2e4d681ab99363a716b663730c6cb9c435aa71ccba746356c81dca2e66ab1b362cd9b14d9ce1873363b1d8566ce2b00
  decide +kernel

theorem part_llrrrlllllrllllllr : start.l.l.r.r.r.l.l.l.l.l.r.l.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1b38cd63c5cd1d9d0768e398e0e57389b4f23959d80f51378ad61f286b363566ce630d66c6d35b181f32d1da80
  decide +kernel

theorem part_llrrrlllllrllllll : start.l.l.r.r.r.l.l.l.l.l.r.l.l.l.l.l.l.ok :=
  Work.join start.l.l.r.r.r.l.l.l.l.l.r.l.l.l.l.l.l (by decide +kernel) part_llrrrlllllrlllllll part_llrrrlllllrllllllr

theorem part_llrrrlllllrlllllrll : start.l.l.r.r.r.l.l.l.l.l.r.l.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6d35b0eb4366c6cd8d7303cd63ad0366c7361c74e8d9b072e7473a0366c6cd874cdc70d9b381b4d66cd06d36730dad8366c6cd81b3366c2e6731b3986b60d69cd9c1ad36b074e3a7403a5b363731d07b186d8f0d8d6b1b43b8f01ace36cd870d6c7336399cc0ec96b3635a6c0d9b1b361c6b98dcc359ad06d68eb43b1d1d3a00da5b26b91acc6b62d935b2365b26b40d974e26d91b38e67331ad98366d3a0e61b2e64da39d1ad98dcc1b39c1cc0e9cee0ec3396cdb0dd8187b196e38c1cd368acd9b158d66b456cd8a6cba71383b1c666ce2b1b362cd9b14d972980
  decide +kernel

theorem part_llrrrlllllrlllllrlrl : start.l.l.r.r.r.l.l.l.l.l.r.l.l.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x793ce370c33ad1c6cd876c741b5a3b0e3b381b363659cc366c6acd8363a9d0eb471b8d9835a6b46cd35a1b1cc75a3b43072d9b0f23c59e60d69b361cd9b06b4e61d99b306b4d68d66b42d8e580
  decide +kernel

theorem part_llrrrlllllrlllllrlrr : start.l.l.r.r.r.l.l.l.l.l.r.l.l.l.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x75a73361cb66c0f23a5b6366ce0d6c736701eb4780e96cd8d69b0d731d86e3686d6371b01d9cc7b0ec3731e06ad3c71b63a01ae636730d6c3666cd0d9c6e63a361b38dac6c0ec99b36366cd8366c6cd9b003d1c679d61b5a0c76b46b674c1b36c0ee9e18e83a5b34d9b06ce371b43699b8d81d69d8cec61b4e66c00dcc761b98dcc1c6b36366c26cd66b0b66c6cd8474e3a70b66c6cd84ed16cd366c21b63730da6e60d8d9b1b584d9ad3685b36366c23cc746e63b071b36366c27366c2d9b1b36106cba746c36c8da6d17336c9c3a66d4e0e46cb69b610e66d3a1d874e8cd6ce1ae61b2365d3880
  decide +kernel

theorem part_llrrrlllllrlllllrlr : start.l.l.r.r.r.l.l.l.l.l.r.l.l.l.l.l.r.l.r.ok :=
  Work.join start.l.l.r.r.r.l.l.l.l.l.r.l.l.l.l.l.r.l.r (by decide +kernel) part_llrrrlllllrlllllrlrl part_llrrrlllllrlllllrlrr

theorem part_llrrrlllllrlllllrl : start.l.l.r.r.r.l.l.l.l.l.r.l.l.l.l.l.r.l.ok :=
  Work.join start.l.l.r.r.r.l.l.l.l.l.r.l.l.l.l.l.r.l (by decide +kernel) part_llrrrlllllrlllllrll part_llrrrlllllrlllllrlr

theorem part_llrrrlllllrlllllrr : start.l.l.r.r.r.l.l.l.l.l.r.l.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1bad1c5b4ec370c3bb1439c5b1e706ce2cec1b362b66c58d9c6b4da1b39c0798e8d74366c6d85b1d9b06cd8b639503b67619d8c3ccb9c40dcc9dd1d83396ce9c1e41bb1979c306cd8ad635b15ac39c56b1b362b5a0e96ad9386b6a701e65a733586d4d9b00
  decide +kernel

theorem part_llrrrlllllrlllllr : start.l.l.r.r.r.l.l.l.l.l.r.l.l.l.l.l.r.ok :=
  Work.join start.l.l.r.r.r.l.l.l.l.l.r.l.l.l.l.l.r (by decide +kernel) part_llrrrlllllrlllllrl part_llrrrlllllrlllllrr

theorem part_llrrrlllllrlllll : start.l.l.r.r.r.l.l.l.l.l.r.l.l.l.l.l.ok :=
  Work.join start.l.l.r.r.r.l.l.l.l.l.r.l.l.l.l.l (by decide +kernel) part_llrrrlllllrllllll part_llrrrlllllrlllllr

theorem part_llrrrlllllrllllr : start.l.l.r.r.r.l.l.l.l.l.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1f29794ed8d8e71ce1b80f23e6302
  decide +kernel

theorem part_llrrrlllllrllll : start.l.l.r.r.r.l.l.l.l.l.r.l.l.l.l.ok :=
  Work.join start.l.l.r.r.r.l.l.l.l.l.r.l.l.l.l (by decide +kernel) part_llrrrlllllrlllll part_llrrrlllllrllllr

theorem part_llrrrlllllrlllrlll : start.l.l.r.r.r.l.l.l.l.l.r.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1ce3cda0f3839c768f41d99b398e6c06b639730e71e3b4039e475c9cbc41e61d723b360eb91d6c7380ecd8d9c35b1ce0d9b1cf0f06b4d8dc6e00e5b3872d9c1da3b3983ae47667630036b46cd9b078e6b606b1b39b437835874d6cc39ac6cd9b03670e6d878db41ac1b64e3b1c68daa71ad4e81b3399b0db1b1b835a6d361ad8d9a6b03998d9b361b38e707356c366b4d81b0d726ce1b34d66c3666d8e06cd8d86b6366c366cd86cd9b0360e6674e31ab646ce399c6d6c0d9b3a0db2706ab994d6a8e66763391b2e9c601bc38d399a3c7361bc1b1bc38d836a6d0d9ad86cd69b41e36d06c78dad60de0d86cd9b0da6cd83b1b35c0d8e6d1b35a6c1e3b06c1b5339ce1d18e66ad93a00
  decide +kernel

theorem part_llrrrlllllrlllrllr : start.l.l.r.r.r.l.l.l.l.l.r.l.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x7336635cd1b4e9c83b0db27589cec86cec4dc1b53a4ea6d90da9d273c80d9b1d1ab6536a1b4cd5aa6c0e5793a78c35e3a0761b362b66c58d6c56cb643956ce2c6ccad6c5b20738d9c36730e715b4e29b2b99436731b46ab95355b280e71b386ce61b371b0d56ac1acd68d5ad1b2d906ce398dc6c6ce06d36874e339c7235b1cc7c872cd3966c0d7334e63999ca0e6c9b46d9387535368e6c9b40e96b54e1ad980
  decide +kernel

theorem part_llrrrlllllrlllrll : start.l.l.r.r.r.l.l.l.l.l.r.l.l.l.r.l.l.ok :=
  Work.join start.l.l.r.r.r.l.l.l.l.l.r.l.l.l.r.l.l (by decide +kernel) part_llrrrlllllrlllrlll part_llrrrlllllrlllrllr

theorem part_llrrrlllllrlllrlrll : start.l.l.r.r.r.l.l.l.l.l.r.l.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1b6366b36837683635b361b1b0d9ad86b4d9b078d9b3606cc6ce366b60db60d983a6763274cec64356b1ab53686da38dd318d9d1e8e06d35a6b4359ad1b2d4d99b2078c6cd5ad0ec5d278ce439b46cd66ad0361b36399ce0dd86e87c3780d5ad1ad39a1ad35a399ccc7336036c7835a6cd8738e6371b81b356ad0d5ac6cb53a5c81b06cb6c6d18d7323671b358d9b06cd9b0730d96d8e8c6b991b3a366c6ce70366d3683a6039c69ccc6ec38d399a1ce1da36a6b4d5a0dcda0d8dda86c6c369b361acd68d5a9ad41d8d9b3606c768da6b3568376a0d83a6763274cec640
  decide +kernel

theorem part_llrrrlllllrlllrlrlr : start.l.l.r.r.r.l.l.l.l.l.r.l.l.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x73b439d720ed3672366c6cd8d9c039c76d039d99e30793b33b181d99e272ec46cd8e71e0e71b1b8f30db801cf23ae4e5e2039d9b06d7074d6d361e6073b43783b36730dcc0766b1b4e83b3366c367386e60396d361e3359b31b4da0399e31ad36366c3669b361ccda399d035a9ce1ab4d96a35a6b403ae475e30769b0ecd8da701d9b1b38733639d87606b639c35a6cd1ae35b000
  decide +kernel

theorem part_llrrrlllllrlllrlrl : start.l.l.r.r.r.l.l.l.l.l.r.l.l.l.r.l.r.l.ok :=
  Work.join start.l.l.r.r.r.l.l.l.l.l.r.l.l.l.r.l.r.l (by decide +kernel) part_llrrrlllllrlllrlrll part_llrrrlllllrlllrlrlr

theorem part_llrrrlllllrlllrlrrl : start.l.l.r.r.r.l.l.l.l.l.r.l.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1ad8d6d836b60d672e6c1ae660e71b4e1b39878dcd8359ae035a71cc6bc4da369c1d3a0e5b8d879c1cb63b381e335b1ce0e96cd8d6c760369d1cd86d8ec35b1d3806e63b0e4e9c7630d6b639c1d74e074cd9b0e5b3980762ec4d68d789b43b17626bb11e2ec4d68399b64e1cb6a700
  decide +kernel

theorem part_llrrrlllllrlllrlrrr : start.l.l.r.r.r.l.l.l.l.l.r.l.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x7663b383b1dc6b80ece61d99d8c1e6c3b4e700e5cc78b71c1cf43b4767300f1735ac26bb11af1368735c2d9b3684f173708f175a26bc41d336c9c36c66d9380d787467746e0e8766c6da383ad9b0e83b36635b1b60766e1b98ec01d2ec62ecc676678c3b5a3a01b35a6d0b66c736139b361738dc23ad85b3366c2762e67384366d385d8f09b3670b71b11b359ad0b66c6cd84eb61738e708365ccd86d473336c6d18d5cc87339c36c3999d38c6ad900
  decide +kernel

theorem part_llrrrlllllrlllrlrr : start.l.l.r.r.r.l.l.l.l.l.r.l.l.l.r.l.r.r.ok :=
  Work.join start.l.l.r.r.r.l.l.l.l.l.r.l.l.l.r.l.r.r (by decide +kernel) part_llrrrlllllrlllrlrrl part_llrrrlllllrlllrlrrr

theorem part_llrrrlllllrlllrlr : start.l.l.r.r.r.l.l.l.l.l.r.l.l.l.r.l.r.ok :=
  Work.join start.l.l.r.r.r.l.l.l.l.l.r.l.l.l.r.l.r (by decide +kernel) part_llrrrlllllrlllrlrl part_llrrrlllllrlllrlrr

theorem part_llrrrlllllrlllrl : start.l.l.r.r.r.l.l.l.l.l.r.l.l.l.r.l.ok :=
  Work.join start.l.l.r.r.r.l.l.l.l.l.r.l.l.l.r.l (by decide +kernel) part_llrrrlllllrlllrll part_llrrrlllllrlllrlr

theorem part_llrrrlllllrlllrr : start.l.l.r.r.r.l.l.l.l.l.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x792ecc771b366e076075ba31d03b361d9ac7474e3a743ae1d1f0e8366c7339806f3760e8e9bc1d8366cc03674ecd8c3ad20db1cd86e36c1ce8d87339c1b4d96b626b690da9ae4d83a9ab5365b3886d4d6a6d90366c6cd836b8a6b946e6536b62861cd8d9b30db1cd839d1ce0dc8ea6b4d874d69b06d94d69b0dca72d93606cd366c1ad35a35ca6b421ce363939c6e0e9e3b0d5a86d4d9ab5074e99bc0e9b3606b4d68d69ad06d36a8e5b2239b86c6cc738e706d5366d0db29cd35a0e9ccd86d4e66c0d9b1ad35836ca6d46d368700
  decide +kernel

theorem part_llrrrlllllrlllr : start.l.l.r.r.r.l.l.l.l.l.r.l.l.l.r.ok :=
  Work.join start.l.l.r.r.r.l.l.l.l.l.r.l.l.l.r (by decide +kernel) part_llrrrlllllrlllrl part_llrrrlllllrlllrr

theorem part_llrrrlllllrlll : start.l.l.r.r.r.l.l.l.l.l.r.l.l.l.ok :=
  Work.join start.l.l.r.r.r.l.l.l.l.l.r.l.l.l (by decide +kernel) part_llrrrlllllrllll part_llrrrlllllrlllr

theorem part_llrrrlllllrllrlll : start.l.l.r.r.r.l.l.l.l.l.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x76c71a3337326ce366c3b1c396cd879c06ec666b38e41c8eb2771b3075b31d07726cd8e6c78366c7638072ce759072b99d986b9874c3a87c92d96c6e63a1d6746cd981acd8d68d8e9c3b19b3581accd8d4ec787386c6cd8d88d9c71cce1b363a6c366c741ad4d8e66b4cc6ce406e63b4e0e5731d66d03b1b631d3c61b33636743666c74e00f68f0b6b4761396cd37630d69b36076b47581d68e8e746ce0ed63b00dc96bb0db0e4d9b1e1b38763800
  decide +kernel

theorem part_llrrrlllllrllrllrlll : start.l.l.r.r.r.l.l.l.l.l.r.l.l.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x766c6d4d986b4dac1d8e1da38d9d1b383d8e81cae713b8d87986bcc3cc0d74cf318366c6cd874cd5b26d435b4e03b363a66c35a6cccd80d9b1ce3b0ec365cc7606ad3d1d1e306b4d9a35cc7981cb5a6d1ad366c01b366c36cd83369d1b3a1c8f4e8c751b36366ce0d9b1ad981d69b361b36681cec6730eb60d9b1e63a0eb4d9a366b400
  decide +kernel

theorem part_llrrrlllllrllrllrllr : start.l.l.r.r.r.l.l.l.l.l.r.l.l.r.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1ba3a33d27a761ae75c06cdb01d5d3d0e87903e9239c731b39a873398e67306cd873364d6ce073b19cc3ad83669b361b98dcc06cd8e69b4366c734da0d68d6a6d0d6c733986d366c1b363a740734e7239a6d0e67347336835a366cb1b36586cd8d9ac1b0dd931d86da9e43764c1c74b4e5a8d726b0d59cb1ad4f16c8360d9ce1ce706b586ce70dcc366d9b06ad6c0d66a73cc376039c6b46ce35a074e8e3b19b64e86cda9c1acd601b3636c366c35b386e60ea5b4db0d9b1b40d9b1cce61b36366c1b46d3a1d6c3b4366c74e0371c6ce61b361b361b363a361b3670dce839b361b670368d9ab1acd6a1b36366b06c1b5b0f0d66b0d674ce9d81d721ccd68e66b40da746c6cd9b0d6b98e8366c00
  decide +kernel

theorem part_llrrrlllllrllrllrll : start.l.l.r.r.r.l.l.l.l.l.r.l.l.r.l.l.r.l.l.ok :=
  Work.join start.l.l.r.r.r.l.l.l.l.l.r.l.l.r.l.l.r.l.l (by decide +kernel) part_llrrrlllllrllrllrlll part_llrrrlllllrllrllrllr

theorem part_llrrrlllllrllrllrlrl : start.l.l.r.r.r.l.l.l.l.l.r.l.l.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x756a7633986d9a19ad8e6730d9b360e46b7631e706f1c36c1b999c36d9b0f0365a9ab59b98074e8f31d83726e46d9c3763803ce339c63b8e1e46ae70c35b1798cf3860399798ee383cc1e98763b0ec74359ccb99b0d96c83b1c74c6cd5ad86ad40766c6cba70cf318732d35d19d30074cdb31d98339d1e9d06bb07a631ae99b1b39c6ce1b39c06cd8e99d3a03ab5399b0d6b400
  decide +kernel

theorem part_llrrrlllllrllrllrlrr : start.l.l.r.r.r.l.l.l.l.l.r.l.l.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1d2d6cd8d61b38d9b0da9b3607a6731b98dcc3b1d81ccd8e99d8e806e3636730d9b0d9b30e66d4e1ccd9c0f3b0c751b36366ce0d9b1b36731d006b4b669b360d9c746ce3a0e96cd68d8d6b1ad8366b386e706e36a1ab66c3674c0399ce1b370738dc1b35874e36b18e71cc1ce8dcc798399e3b039c73a0d9b1b360db2746af1936c86ce36a6e6401e6d86cc3b3635b035b361ccd9b0db381d9b1b5b186cd8d9b00ecd86cdc36c1dae61ad86cc1b3633666cd83671b46ce366c0e96cd8d9b06ce366d436a6cd800
  decide +kernel

theorem part_llrrrlllllrllrllrlr : start.l.l.r.r.r.l.l.l.l.l.r.l.l.r.l.l.r.l.r.ok :=
  Work.join start.l.l.r.r.r.l.l.l.l.l.r.l.l.r.l.l.r.l.r (by decide +kernel) part_llrrrlllllrllrllrlrl part_llrrrlllllrllrllrlrr

theorem part_llrrrlllllrllrllrl : start.l.l.r.r.r.l.l.l.l.l.r.l.l.r.l.l.r.l.ok :=
  Work.join start.l.l.r.r.r.l.l.l.l.l.r.l.l.r.l.l.r.l (by decide +kernel) part_llrrrlllllrllrllrll part_llrrrlllllrllrllrlr

theorem part_llrrrlllllrllrllrr : start.l.l.r.r.r.l.l.l.l.l.r.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x768e2db361da18e9c7d1c1b363b381cd9b0ead81d98cd9b46ccda0ed366c39b3600dca6ba3b0e4d9d86d3b075b0ec03bc5136747366c1c9cb66c3ce075b0f2366c74e0eb4d9b0d9b36036cd875a1b3639c1d9b1b1ad340763c2d9c6d863a5b38d9c1dac76075a38d9b0ecd8db00795d8e88e0
  decide +kernel

theorem part_llrrrlllllrllrllr : start.l.l.r.r.r.l.l.l.l.l.r.l.l.r.l.l.r.ok :=
  Work.join start.l.l.r.r.r.l.l.l.l.l.r.l.l.r.l.l.r (by decide +kernel) part_llrrrlllllrllrllrl part_llrrrlllllrllrllrr

theorem part_llrrrlllllrllrll : start.l.l.r.r.r.l.l.l.l.l.r.l.l.r.l.l.ok :=
  Work.join start.l.l.r.r.r.l.l.l.l.l.r.l.l.r.l.l (by decide +kernel) part_llrrrlllllrllrlll part_llrrrlllllrllrllr

theorem part_llrrrlllllrllrlr : start.l.l.r.r.r.l.l.l.l.l.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_llrrrlllllrllrl : start.l.l.r.r.r.l.l.l.l.l.r.l.l.r.l.ok :=
  Work.join start.l.l.r.r.r.l.l.l.l.l.r.l.l.r.l (by decide +kernel) part_llrrrlllllrllrll part_llrrrlllllrllrlr

theorem part_llrrrlllllrllrrll : start.l.l.r.r.r.l.l.l.l.l.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x7761c6cc6cd8733c635a6b9a0eb903b2d99a3cc39e474ed18ecd80e56d3c80e96cd996a366cb50d9ab1b3606b4d6c6c355cac3c6c768e61aae66c6c0d5ccd1b2e64734e9a35acd01dce1d99d81d32e63b341e3366c71cc8d9a6b46ccd36686ce35a9b407334f236c7670366b8c6cce670e71b4e800ecd8d68746ccd9ad646cd686cd6a366b035b54da8da6d01d6d1b37306b635b06b639d03b4cec6e31d36c7036761d3c3cc76700da66ce5c80ee85ad5b0db28ea71cc35b46b586ce8ec701e9e42d671d386ccd8dcc6d81b362d8d9a6ce19ce06b2d9b1b0da5ccd88dad86b9981d398e9e30d5b1b38e60e746cb6661cce670d9ce000
  decide +kernel

theorem part_llrrrlllllrllrrlrll : start.l.l.r.r.r.l.l.l.l.l.r.l.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1dd0b66ae7072b5a5b06d4ec8d9c1b4e730d6ad8366d46ce03d3a16cb68d99b30d65acd98738e39c6ce0399a73871b361b370d9c366c35a399c9ccd036666ccda1b362f1c731c1d8eb3660d5e33680eb1b3876639b1e06ada366d0d65b361cce366ce01d8ec3599b33683b1e66c1b8d6b5800d66cd874f30dd81b5cc1b653a399a356b2c6d94764e341e3371c39b866d8dc36c0f338766c7075c730ece35cc35b1b00d69b8e3671e0359b316c78e363671ce0d8da6d06d2b669ccd16c1ad2e9c6d384e5ae6235ce27641b34e6336366c6ce1b361ad1ad3730359ac5c73363671cc38e70366c5b8e398d86d2e66d3846ae670db200
  decide +kernel

theorem part_llrrrlllllrllrrlrlr : start.l.l.r.r.r.l.l.l.l.l.r.l.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6b4b66b46cd61b36366c0f38d8399d70eb35b01b8ce674ec06ba7435ba06b9358d66b0d6c9b346b4d9a074f3360ece0e9d9b07660ec9758c35cb1ad1ad696c8d7280
  decide +kernel

theorem part_llrrrlllllrllrrlrl : start.l.l.r.r.r.l.l.l.l.l.r.l.l.r.r.l.r.l.ok :=
  Work.join start.l.l.r.r.r.l.l.l.l.l.r.l.l.r.r.l.r.l (by decide +kernel) part_llrrrlllllrllrrlrll part_llrrrlllllrllrrlrlr

theorem part_llrrrlllllrllrrlrrl : start.l.l.r.r.r.l.l.l.l.l.r.l.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6cdcc7670366ec3b360366e83696b49cb5b11b93721acb53b16cd88d5a6b6903999ae63c39b06ccda6c61b38e71e0e71acd6c0db361b06ace66c6c36574e28d678cda6c1cccd6c71b00e95e4eb90f4c1d1b3636c35b1c368ed1935b1ad8da1b1b4d68eb423b1d1e385b3635a27359b30b66c6b4d8436c71ad866b8da366363b1706e36363664d66cd39c1c6b4d8d69ad08369d1ad9c37306ce9c1b4e3367386e9c1b360d96d3a3073369c36730d9a6b1b38da98e66c1b38d69b400
  decide +kernel

theorem part_llrrrlllllrllrrlrrr : start.l.l.r.r.r.l.l.l.l.l.r.l.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1ad9b34b591b365a86cd58d9ac0f361d69ce06b399cd81e6c3ad8e70359cb66c06d3635a6cc35a6b46b4e6683b4766c1e3b4d803d99b386d8f03b36366c35a6cd80d6c746b46b98dcc1d9b1b46cd8d80eb46738d8da35a66c1b38e39c70dc6c7686cd8f303669b31b3636b18d9c73403b3361db1c1d9b1ce0eb4d9b0e6cd80758e6c70ed8d9835b361b335cc1d99b31b98e800
  decide +kernel

theorem part_llrrrlllllrllrrlrr : start.l.l.r.r.r.l.l.l.l.l.r.l.l.r.r.l.r.r.ok :=
  Work.join start.l.l.r.r.r.l.l.l.l.l.r.l.l.r.r.l.r.r (by decide +kernel) part_llrrrlllllrllrrlrrl part_llrrrlllllrllrrlrrr

theorem part_llrrrlllllrllrrlr : start.l.l.r.r.r.l.l.l.l.l.r.l.l.r.r.l.r.ok :=
  Work.join start.l.l.r.r.r.l.l.l.l.l.r.l.l.r.r.l.r (by decide +kernel) part_llrrrlllllrllrrlrl part_llrrrlllllrllrrlrr

theorem part_llrrrlllllrllrrl : start.l.l.r.r.r.l.l.l.l.l.r.l.l.r.r.l.ok :=
  Work.join start.l.l.r.r.r.l.l.l.l.l.r.l.l.r.r.l (by decide +kernel) part_llrrrlllllrllrrll part_llrrrlllllrllrrlr

theorem part_llrrrlllllrllrrr : start.l.l.r.r.r.l.l.l.l.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1d2
  decide +kernel

theorem part_llrrrlllllrllrr : start.l.l.r.r.r.l.l.l.l.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.r.r.l.l.l.l.l.r.l.l.r.r (by decide +kernel) part_llrrrlllllrllrrl part_llrrrlllllrllrrr

theorem part_llrrrlllllrllr : start.l.l.r.r.r.l.l.l.l.l.r.l.l.r.ok :=
  Work.join start.l.l.r.r.r.l.l.l.l.l.r.l.l.r (by decide +kernel) part_llrrrlllllrllrl part_llrrrlllllrllrr

theorem part_llrrrlllllrll : start.l.l.r.r.r.l.l.l.l.l.r.l.l.ok :=
  Work.join start.l.l.r.r.r.l.l.l.l.l.r.l.l (by decide +kernel) part_llrrrlllllrlll part_llrrrlllllrllr

theorem part_llrrrlllllrlrll : start.l.l.r.r.r.l.l.l.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1de29b536719cc3cae7183366b1b94dcc6c1ad359ac1a1f25b668ed0c0
  decide +kernel

theorem part_llrrrlllllrlrlrll : start.l.l.r.r.r.l.l.l.l.l.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1cda3d0e6ae6368756a0f18db61c74e3a706cd8d569ad0d5a6b360769b3586da0396731ce573343a763370366b5b1e40d9b1ad360f51472b4da3995ab0d9c7386ce369c1ac6ce63683666ad1ab399728d9b1d039c66b1b95399ce1b3606e53566ce80d56a9ad47339c35b0d346ad36365cc9ad4686b8d68e7173391b1b4c366b1aad58e600
  decide +kernel

theorem part_llrrrlllllrlrlrlr : start.l.l.r.r.r.l.l.l.l.l.r.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1d2bc6d9b074db50738e9c1a369e61aad1ce2ce71728d9cc6d06b358e569b472ad81b94d9ac372b606ad368d97326b51a35a6c6ab54d6a0d9ac6ab563a61ad8d66b00ea7691d3781ba39d9a078c738e7074d6d1d1ae3b0369b338e66c39c5b38e03a6ce398d9c6ce074ed1d61ae396c0366b1b4d68369b964736846d368d9d839c6ce0e635b1c35a6b46b6366c1b3635a9ad0736386ce70ec0da7169e2b61ccae651ad363669c3671b4d836c636731d037389c733670d6c1b8f0cdb1b1c8d723671b53687339c06ccd59d8395b38c71ce3670d9cc036731b4699ce366c36730d31aad94d6a399ce1ad8698738cd9c8d8e4da6d1b386ce369c1b1d8c39571aad1b38e4e6738363a600
  decide +kernel

theorem part_llrrrlllllrlrlrl : start.l.l.r.r.r.l.l.l.l.l.r.l.r.l.r.l.ok :=
  Work.join start.l.l.r.r.r.l.l.l.l.l.r.l.r.l.r.l (by decide +kernel) part_llrrrlllllrlrlrll part_llrrrlllllrlrlrlr

theorem part_llrrrlllllrlrlrr : start.l.l.r.r.r.l.l.l.l.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6dd6d687062
  decide +kernel

theorem part_llrrrlllllrlrlr : start.l.l.r.r.r.l.l.l.l.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.r.r.l.l.l.l.l.r.l.r.l.r (by decide +kernel) part_llrrrlllllrlrlrl part_llrrrlllllrlrlrr

theorem part_llrrrlllllrlrl : start.l.l.r.r.r.l.l.l.l.l.r.l.r.l.ok :=
  Work.join start.l.l.r.r.r.l.l.l.l.l.r.l.r.l (by decide +kernel) part_llrrrlllllrlrll part_llrrrlllllrlrlr
