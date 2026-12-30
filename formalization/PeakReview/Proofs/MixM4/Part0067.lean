module

public import PeakReview.Proofs.MixM4.Part0066

/-! Mixed root 4, leaves 1316355 through 1336312 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrrrrrllrlllr : start.l.l.r.r.r.r.r.l.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1bb1724e71ce1ce1b31b8db94366e839b1b83972720e6ccbb1d8731b3033791b86cd86c6b718cdb1a6e86c3ca672b5b1c8d83791c6ce072d9b1c39c74d6c0dc9d38e9c0d9b361b360dc6dce21b3741b637035b3626d1b635b13d06b638e9ad8363a66cdc273a41cb66c70dc74db03749d2d9b870366b1b601cb92e66e531ae61cb439b2d9c1bb21b638762e4738b66c7383636731c6d366c1b0d6ce319b38d8d9b1b8e0e0e72f2706ea1b63601b665e2e48f640
  decide +kernel

theorem part_llrrrrrllrlll : start.l.l.r.r.r.r.r.l.l.r.l.l.l.ok :=
  Work.join start.l.l.r.r.r.r.r.l.l.r.l.l.l (by decide +kernel) part_llrrrrrllrllll part_llrrrrrllrlllr

theorem part_llrrrrrllrllr : start.l.l.r.r.r.r.r.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1ce2e9b2d74c761b06f4a18e719754d56e8e34b50de550cd0
  decide +kernel

theorem part_llrrrrrllrll : start.l.l.r.r.r.r.r.l.l.r.l.l.ok :=
  Work.join start.l.l.r.r.r.r.r.l.l.r.l.l (by decide +kernel) part_llrrrrrllrlll part_llrrrrrllrllr

theorem part_llrrrrrllrlrll : start.l.l.r.r.r.r.r.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1b4e8b4e5b49ae45a8d9b51ad85ce26ad58d59ab43696b35682e6c6b610d56e38cb51b8d8cb54d9b473687385cd8a0e9c3d47135a96ad626d2d6b116e4d7226b358b59ac4d672c5acd9688b65b49b2da446ad3568d5a6ad4359ac5ab53656a0b69ad46cb5a84d5a6ad46ad4d6a1b2d3968b656a6ad416ad4d5ac35a5ab5821b368e6d0e4b9c5359ad1ace5a1ab568d59cad41ce16cda39b432356b1acd686b56359b2d06d8e17368e6d0c9b2d365a365a72d0e56a6d2b51cd8b4d9ac5a0da70b5a6b46b535ac1c907275355b8dc28ea9aadc5430
  decide +kernel

theorem part_llrrrrrllrlrlrl : start.l.l.r.r.r.r.r.l.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6b663671ce39c4ec1b3969b03e36873636c0d5b2e46b6369c35699cad80e9b35a1c76272d9b136d836c6b62781b362e634ec5ce26ce4396cd8c6c6cd8cda6b83606e5c9b64e36980db89cb7079396b8e06cd8db07d0f0f1c1b713c3726369b46d713837269e4e5ae306b636c06cb5b1c736c1e8c3a5a6ce46cd68dc7136cd681b4e99ca6ce3a700e5c9ad8e391f28ead6c606cd69b0e6c0f16736c4e3b58474b4dc8db6270d9b1c74dc1b1d8b67137200f27392f358db04764e65f43c7820
  decide +kernel

theorem part_llrrrrrllrlrlrr : start.l.l.r.r.r.r.r.l.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1dc70dc70e6366c78e5a1b356b439b079390d9b1e8e5b81ab5a36716a6d8e2da710e6ae56a076d91e0db51e06cce71ce1b0da74729ace8e711ad35c8d6c6d1366c6cdb086d35a35a747389acda371c40ef13963a9cad78606d39c572b439ab5803665cf43c371c3661d8e6e546e0e6d1b837272397387638dd81b728dab5b1a06cd5a74ce50d9b6078db951b836c6e00fa3a1e60
  decide +kernel

theorem part_llrrrrrllrlrlr : start.l.l.r.r.r.r.r.l.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.r.r.r.r.l.l.r.l.r.l.r (by decide +kernel) part_llrrrrrllrlrlrl part_llrrrrrllrlrlrr

theorem part_llrrrrrllrlrl : start.l.l.r.r.r.r.r.l.l.r.l.r.l.ok :=
  Work.join start.l.l.r.r.r.r.r.l.l.r.l.r.l (by decide +kernel) part_llrrrrrllrlrll part_llrrrrrllrlrlr

theorem part_llrrrrrllrlrr : start.l.l.r.r.r.r.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1ce65e3c39c237642e5c9735c366c361b36c39b1b60d8d99d89ae369c1d369b01bcc744dc71b385b335b0e99ae630f1c7380639aba7146ea865caae6d1ba196a396d26b9169ad62d6b13696b588b5c9ae44378e329b8e32b69b474da1c9738a0cd0
  decide +kernel

theorem part_llrrrrrllrlr : start.l.l.r.r.r.r.r.l.l.r.l.r.ok :=
  Work.join start.l.l.r.r.r.r.r.l.l.r.l.r (by decide +kernel) part_llrrrrrllrlrl part_llrrrrrllrlrr

theorem part_llrrrrrllrl : start.l.l.r.r.r.r.r.l.l.r.l.ok :=
  Work.join start.l.l.r.r.r.r.r.l.l.r.l (by decide +kernel) part_llrrrrrllrll part_llrrrrrllrlr

theorem part_llrrrrrllrr : start.l.l.r.r.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x7c94bcf30b99d8f418759b8e5867ae46c380
  decide +kernel

theorem part_llrrrrrllr : start.l.l.r.r.r.r.r.l.l.r.ok :=
  Work.join start.l.l.r.r.r.r.r.l.l.r (by decide +kernel) part_llrrrrrllrl part_llrrrrrllrr

theorem part_llrrrrrll : start.l.l.r.r.r.r.r.l.l.ok :=
  Work.join start.l.l.r.r.r.r.r.l.l (by decide +kernel) part_llrrrrrlll part_llrrrrrllr

theorem part_llrrrrrlr : start.l.l.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x7a3c93d1d9ace860f29b7323b0b69e39c398e69cf06e41cd9763b0d81874f1c5b68ec21e96935b51d91d8f096d92ec76169b372a6c367382ec50e5b2e71d3a1b0e0d6c9b643683b2793a3c712d6d931d987638903c9d3a0
  decide +kernel

theorem part_llrrrrrl : start.l.l.r.r.r.r.r.l.ok :=
  Work.join start.l.l.r.r.r.r.r.l (by decide +kernel) part_llrrrrrll part_llrrrrrlr

theorem part_llrrrrrr : start.l.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x739c37a1ab9b168d5ce4d9b22d03e4d748fe241d3a8d6f8a3709ab79546e190f94f2a04
  decide +kernel

theorem part_llrrrrr : start.l.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.r.r.r.r (by decide +kernel) part_llrrrrrl part_llrrrrrr

theorem part_llrrrr : start.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.r.r.r (by decide +kernel) part_llrrrrl part_llrrrrr

theorem part_llrrr : start.l.l.r.r.r.ok :=
  Work.join start.l.l.r.r.r (by decide +kernel) part_llrrrl part_llrrrr

theorem part_llrr : start.l.l.r.r.ok :=
  Work.join start.l.l.r.r (by decide +kernel) part_llrrl part_llrrr

theorem part_llr : start.l.l.r.ok :=
  Work.join start.l.l.r (by decide +kernel) part_llrl part_llrr

theorem part_ll : start.l.l.ok :=
  Work.join start.l.l (by decide +kernel) part_lll part_llr

theorem part_lrllll : start.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrlllrl : start.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrlllrrlll : start.l.r.l.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrlllrrllrl : start.l.r.l.l.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrlllrrllrrll : start.l.r.l.l.l.r.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrlllrrllrrlrl : start.l.r.l.l.l.r.r.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd8d9ad0d33671b386c98d9b196cd8d930ace66c6a66d4c6aad152
  decide +kernel

theorem part_lrlllrrllrrlrrl : start.l.r.l.l.l.r.r.l.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x74b358d6356b44ce71b1ace26365ad29b3635942b3666c99b46c54
  decide +kernel

theorem part_lrlllrrllrrlrrrl : start.l.r.l.l.l.r.r.l.l.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b3639d18d66c35a69ac6b583aa6ac366c6cd86cd8d9ac1ad63686d66b06d66c343719a6c9b3366359ac1acd366c1ad4dad073a359a0da66b1cc9b33663666cc1ab986ccd366c1ad3535a6b433986b358e64d4d9a35a6a58399a69a8
  decide +kernel

theorem part_lrlllrrllrrlrrrrl : start.l.r.l.l.l.r.r.l.l.r.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x73334
  decide +kernel

theorem part_lrlllrrllrrlrrrrrl : start.l.r.l.l.l.r.r.l.l.r.r.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b3371c2d9366c69b36361ac6b34d9b0d0e6696a6ccd4d35a60d59cad944d9c6ce16c9ad363670d39b1c61ce36371b0b64d9b1ad86b4db07331b3636c341ab4e5c973392359969b3363366690356cc35b274c6b4d1b4d26b64d8d6c9b436a6c6b53606ab668366c6c6c9ad26b66366c6b0e91acd935366cd8d860e71c725b326b4d366c3598d5b1a1ab4d59b06b4d59aa266ad3635a6c369c4c6cd364d4d6c9a0
  decide +kernel

theorem part_lrlllrrllrrlrrrrrrl : start.l.r.l.l.l.r.r.l.l.r.r.l.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b3353669b360b65a6b6c0e9d685b4dac0da97474b0e669a5b4c6ccb613669ad1b3985b49ad8ec35b1b606b58d6c2d93a74763b01ad358e71ce0b64db334675a31d3398366696a7533980d5a36738761b386b4cd26cb63b0da6c6c35b1b31ab68d81ab0d95aa6c74ca6ad363b1c7316b921ab4da354d69ad1aad640
  decide +kernel

theorem part_lrlllrrllrrlrrrrrrr : start.l.r.l.l.l.r.r.l.l.r.r.l.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6cd8d8e6730cd9b1b1ac35a69ac66ad83671b38733a399d066cd89b36366c366c359b1b360366c6c9cd8ec9d066b5b09b34d366c6d83569b36c0399c9a9d3a39c19b26b64db34366730e9d86b074e8e4b5369a9cc0da6c6d1d239c71d8e386cec3b0738e3718d9a66c1b34d6350d69ac6cb51d3b0d8ce646cd8d8d996a0d66b1ae35c16a734d1b3636730b4d9a1b336639746ce82d9c4d9a6cc6cd86b4d9b0366c738e705cc9acd8d9b0d9b3601acd70d66b0b4d9b34d9a1b3875a30d9b1b36169b66b0cec435c72e86b8e85a9b3669ac369b0eb1a1cce70d9cc2d36b35873876301ad361d8ce3663a71c6b38399c9b3473398d9a0d69ac1acd8d66c3b471732758e2e64366c6cd86ad35680
  decide +kernel

theorem part_lrlllrrllrrlrrrrrr : start.l.r.l.l.l.r.r.l.l.r.r.l.r.r.r.r.r.r.ok :=
  Work.join start.l.r.l.l.l.r.r.l.l.r.r.l.r.r.r.r.r.r (by decide +kernel) part_lrlllrrllrrlrrrrrrl part_lrlllrrllrrlrrrrrrr

theorem part_lrlllrrllrrlrrrrr : start.l.r.l.l.l.r.r.l.l.r.r.l.r.r.r.r.r.ok :=
  Work.join start.l.r.l.l.l.r.r.l.l.r.r.l.r.r.r.r.r (by decide +kernel) part_lrlllrrllrrlrrrrrl part_lrlllrrllrrlrrrrrr

theorem part_lrlllrrllrrlrrrr : start.l.r.l.l.l.r.r.l.l.r.r.l.r.r.r.r.ok :=
  Work.join start.l.r.l.l.l.r.r.l.l.r.r.l.r.r.r.r (by decide +kernel) part_lrlllrrllrrlrrrrl part_lrlllrrllrrlrrrrr

theorem part_lrlllrrllrrlrrr : start.l.r.l.l.l.r.r.l.l.r.r.l.r.r.r.ok :=
  Work.join start.l.r.l.l.l.r.r.l.l.r.r.l.r.r.r (by decide +kernel) part_lrlllrrllrrlrrrl part_lrlllrrllrrlrrrr

theorem part_lrlllrrllrrlrr : start.l.r.l.l.l.r.r.l.l.r.r.l.r.r.ok :=
  Work.join start.l.r.l.l.l.r.r.l.l.r.r.l.r.r (by decide +kernel) part_lrlllrrllrrlrrl part_lrlllrrllrrlrrr

theorem part_lrlllrrllrrlr : start.l.r.l.l.l.r.r.l.l.r.r.l.r.ok :=
  Work.join start.l.r.l.l.l.r.r.l.l.r.r.l.r (by decide +kernel) part_lrlllrrllrrlrl part_lrlllrrllrrlrr

theorem part_lrlllrrllrrl : start.l.r.l.l.l.r.r.l.l.r.r.l.ok :=
  Work.join start.l.r.l.l.l.r.r.l.l.r.r.l (by decide +kernel) part_lrlllrrllrrll part_lrlllrrllrrlr

theorem part_lrlllrrllrrrl : start.l.r.l.l.l.r.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrlllrrllrrrrl : start.l.r.l.l.l.r.r.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x74aea52ec9763b0d256ae9ad19292
  decide +kernel

theorem part_lrlllrrllrrrrrl : start.l.r.l.l.l.r.r.l.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6ad69b4748b56b936397244ad6d494ce5a99a6ad4d8d6919aad53a74356c35ad1315b4d972a298
  decide +kernel

theorem part_lrlllrrllrrrrrrll : start.l.r.l.l.l.r.r.l.l.r.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1b334
  decide +kernel

theorem part_lrlllrrllrrrrrrlrl : start.l.r.l.l.l.r.r.l.l.r.r.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6d68b784d96c8d9b3705b5a2356d86ada1766cc36cd609d3a2e9e446d8d36c6c36c69b6360cd969b33443969b4d86dc2e4db585e21d8ed0b7139749ad0e9b61ad366c16cdb4272d366359a6cc2eb46b66c1035aa71b29b38d6c5ca1b2b65368e9b45356a9b51d33b1d82dd140d6c6d87274d6cc39b41ac6cd8d9a7360d9a6b3435a4d9b8e1d8d8dc369b1cd81ad4d6839999cc86d68d8da4d8d999b1accd86c6b626c0
  decide +kernel

theorem part_lrlllrrllrrrrrrlrrl : start.l.r.l.l.l.r.r.l.l.r.r.r.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6cba716e4dc89d2d6ce311d23719aba64e9c5ae6d87836e8e08ea6ba40cd65b26ccda70cda66d8d86a1ad399b1a66cd358e4c1b56a26b64d9c7385b38d9c30d96c9ccd9ad0e6d835b1b6c0d3666cd1e36c1b36636d81a0e6ad6474d665b38c81b0e999ad62d5b38e39c18d96c8dd2466b4db1b86c6d8ec19b34d8da36c7430daad50dcab95130
  decide +kernel

theorem part_lrlllrrllrrrrrrlrrrl : start.l.r.l.l.l.r.r.l.l.r.r.r.r.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1d38b56cc4e5a39693c9c764c764e3ad8c706b61b38d3366c6988e65b2732d91b2d93968798ce93b319e4c35a7334366c6c736361a6cd8dc6366c730d1b32d8cd9c66d860358e669cce616ad9a274ce98f26764c1aad4d69ad06ab4d96c99b3364c26cd8d98b64e9727933a43666a5b26b636c35b1ad80d65b26cd8d8da6c3699b360d8d9b1ad1ab4d86cd8e366c1b06ab4d6cc66ad98c06b0
  decide +kernel

theorem part_lrlllrrllrrrrrrlrrrrl : start.l.r.l.l.l.r.r.l.l.r.r.r.r.r.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x72d9c4d6cc8e96cd89cb6643a746b54da0d9b1cce7066cd8d9b0d9b1b360e1b368b9c6c738d9c1c1acd9c6ce0e3999b36366c1c35b39871ad9b1b360e06b8b5cc71b686396cb88da674674e369c35c35ce3b03872e2d69b1d6c180d9c39c738733985b3636709cccd9b1b360d9b0d69b36366c1ad3606cd8d68b66c4d66cd8d9b066cd9a6cd0d981ce39c399cc2d9b1b135b363661a6b66c6cd83660d9b1ac5b3627671a336cd398607336368b66c4da6c6b4d686cd9686cc6b3635a6b0d66cb50d9c0d9c5b326cd8d9b0d9ac3366c6b361b35860d9b1ac5b349ad36366c35a9ad1ab3598366366c6cd86b4d68d96c86cd06cd8b664d9b1b361cb4d9b066cd8d9b0d5a6b4d8301b360
  decide +kernel

theorem part_lrlllrrllrrrrrrlrrrrr : start.l.r.l.l.l.r.r.l.l.r.r.r.r.r.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6b8cb6731b13c9738e70d7308e66766173339c6c235ac9ad439c71b361d1b4da366c356a9b43733306cd8d9c6ce0e366c6cd86d3636c6d0759c072e4d6ce0e70d696c9cb69b074e06e34db1b0ce66c69ada8d6c1cc3671a5b58d8e4e03598f49d1ec5d21d9687596c8eb416ae4e639626e370da366c6c39c6723669a9b36361d38e3981d68eb43ad1d683ad1da1d68ed02d69ad1b361366c731b36359b06b4d686b358d9b1b360e66c6cd80758e393ac761d68f02d666b4d6135b26a6b66c6c31b2d93535b36361b2078e34f1e86e0b56cd135a6d86a6b4d9b0e5ad06ad986ad36394d69b31b2d683666cc0e665aa6b63635a4d366c6b49a81b330
  decide +kernel

theorem part_lrlllrrllrrrrrrlrrrr : start.l.r.l.l.l.r.r.l.l.r.r.r.r.r.r.l.r.r.r.r.ok :=
  Work.join start.l.r.l.l.l.r.r.l.l.r.r.r.r.r.r.l.r.r.r.r (by decide +kernel) part_lrlllrrllrrrrrrlrrrrl part_lrlllrrllrrrrrrlrrrrr

theorem part_lrlllrrllrrrrrrlrrr : start.l.r.l.l.l.r.r.l.l.r.r.r.r.r.r.l.r.r.r.ok :=
  Work.join start.l.r.l.l.l.r.r.l.l.r.r.r.r.r.r.l.r.r.r (by decide +kernel) part_lrlllrrllrrrrrrlrrrl part_lrlllrrllrrrrrrlrrrr

theorem part_lrlllrrllrrrrrrlrr : start.l.r.l.l.l.r.r.l.l.r.r.r.r.r.r.l.r.r.ok :=
  Work.join start.l.r.l.l.l.r.r.l.l.r.r.r.r.r.r.l.r.r (by decide +kernel) part_lrlllrrllrrrrrrlrrl part_lrlllrrllrrrrrrlrrr

theorem part_lrlllrrllrrrrrrlr : start.l.r.l.l.l.r.r.l.l.r.r.r.r.r.r.l.r.ok :=
  Work.join start.l.r.l.l.l.r.r.l.l.r.r.r.r.r.r.l.r (by decide +kernel) part_lrlllrrllrrrrrrlrl part_lrlllrrllrrrrrrlrr

theorem part_lrlllrrllrrrrrrl : start.l.r.l.l.l.r.r.l.l.r.r.r.r.r.r.l.ok :=
  Work.join start.l.r.l.l.l.r.r.l.l.r.r.r.r.r.r.l (by decide +kernel) part_lrlllrrllrrrrrrll part_lrlllrrllrrrrrrlr

theorem part_lrlllrrllrrrrrrr : start.l.r.l.l.l.r.r.l.l.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1abc9d1ad91b0b674672d71396e235b1738d39c6c30d74e26b906396ba70da16b63635c9b472d7135b21d335d279030d726b64da34da9ad91ce819ad33359b16ccd399b0c72e91cb923a6b46c6b2e66c6cd8639c5b4ec30d5ce272dc40d83ac5b64db309d2d74e8c4365ce3b0eb474361ad7272e9861ab93b17499cbb1d0c1b2ea7466e38635d38d20d8
  decide +kernel

theorem part_lrlllrrllrrrrrr : start.l.r.l.l.l.r.r.l.l.r.r.r.r.r.r.ok :=
  Work.join start.l.r.l.l.l.r.r.l.l.r.r.r.r.r.r (by decide +kernel) part_lrlllrrllrrrrrrl part_lrlllrrllrrrrrrr

theorem part_lrlllrrllrrrrr : start.l.r.l.l.l.r.r.l.l.r.r.r.r.r.ok :=
  Work.join start.l.r.l.l.l.r.r.l.l.r.r.r.r.r (by decide +kernel) part_lrlllrrllrrrrrl part_lrlllrrllrrrrrr

theorem part_lrlllrrllrrrr : start.l.r.l.l.l.r.r.l.l.r.r.r.r.ok :=
  Work.join start.l.r.l.l.l.r.r.l.l.r.r.r.r (by decide +kernel) part_lrlllrrllrrrrl part_lrlllrrllrrrrr

theorem part_lrlllrrllrrr : start.l.r.l.l.l.r.r.l.l.r.r.r.ok :=
  Work.join start.l.r.l.l.l.r.r.l.l.r.r.r (by decide +kernel) part_lrlllrrllrrrl part_lrlllrrllrrrr

theorem part_lrlllrrllrr : start.l.r.l.l.l.r.r.l.l.r.r.ok :=
  Work.join start.l.r.l.l.l.r.r.l.l.r.r (by decide +kernel) part_lrlllrrllrrl part_lrlllrrllrrr

theorem part_lrlllrrllr : start.l.r.l.l.l.r.r.l.l.r.ok :=
  Work.join start.l.r.l.l.l.r.r.l.l.r (by decide +kernel) part_lrlllrrllrl part_lrlllrrllrr

theorem part_lrlllrrll : start.l.r.l.l.l.r.r.l.l.ok :=
  Work.join start.l.r.l.l.l.r.r.l.l (by decide +kernel) part_lrlllrrlll part_lrlllrrllr

theorem part_lrlllrrlrl : start.l.r.l.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrlllrrlrrl : start.l.r.l.l.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrlllrrlrrrlll : start.l.r.l.l.l.r.r.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6e64cad5ad986d669b06ad3aa1b4e689d4d99a36a6ad0d91b4da3656ca366c4768cd36713a69a9ccd1b2733636414f5399b1ad23ab50a2
  decide +kernel

theorem part_lrlllrrlrrrllr : start.l.r.l.l.l.r.r.l.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6e4b669d26cd3d4741d3ac1ab64c38e976626e4735a6b474e3a703d83a6b4d68e71ce07b3035a6c74e8ec87661ad8d68f1e1d3c0eb4d807690ed93275ccd86ae9b06e1d98c18dab4e26accd69b463669a6c9acd366c0d6d1aeb035a66b364759a0d699a6cd8d1b32d5a11abcd68766d81d63ad06d33a6c3a0da716b4e89acd366c366cd81aeb0d7606cd8cd9b46359a6cd86b366c0dd61aec06b98d8cdc718d68d9b1b1b36361b3636366c6c0e6747647386cc6a9b3636366c3669a6cc01e3d8370e98e78784f61f074e86d8d6c361d3a8d9d3a0f30e9ba1e01d63666ccd9b1b03ad34e60dd1d0d566aad94d5a13b19a6e3883d93b33a60cea439558
  decide +kernel

theorem part_lrlllrrlrrrll : start.l.r.l.l.l.r.r.l.r.r.r.l.l.ok :=
  Work.join start.l.r.l.l.l.r.r.l.r.r.r.l.l (by decide +kernel) part_lrlllrrlrrrlll part_lrlllrrlrrrllr

theorem part_lrlllrrlrrrlr : start.l.r.l.l.l.r.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrlllrrlrrrl : start.l.r.l.l.l.r.r.l.r.r.r.l.ok :=
  Work.join start.l.r.l.l.l.r.r.l.r.r.r.l (by decide +kernel) part_lrlllrrlrrrll part_lrlllrrlrrrlr

theorem part_lrlllrrlrrrrll : start.l.r.l.l.l.r.r.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1cda39b0d364d9b86d86ce2399d87387349ab535a8d1b4da35a8d9c42b6c99b5a8dd434d14d9a6ce39397185395b389b334d8d6c359a6d4366e11bad8786b1acd8856ad4d69ad0d5a9b4d6836c4dc6e1a395b391ab9b21aada8d5b286ce274e4e9d30d0a6b635b0e5371b3586d8d6b06cd88a2
  decide +kernel

theorem part_lrlllrrlrrrrlrl : start.l.r.l.l.l.r.r.l.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1ae71356a9ac68dad1b1b588ea5ae8dd0e70d569ab510ad6c7469acf09d5914
  decide +kernel

theorem part_lrlllrrlrrrrlrrllll : start.l.r.l.l.l.r.r.l.r.r.r.r.l.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1d98d3599b398d836cd8d98f387707380d95a355b4a6caee144f4e36b0d869d68eb43b360ed6a1d68351d94cec561cb952369b1b474e361b8da70d9d8e0d9c6ce8366cdc1b5b06d8f01b2b651ab68d95ab508d763361c69b4d94ea89d68e3ad9b0783ba1c3ae4761d383539c738738e706cd366c1b38db0d9b61b60e71d380d9b1b31d8ce61a9b3398e9d86e0d9b46cc6ce03655b29aab650eb456a74cac6ad94d5aca10
  decide +kernel

theorem part_lrlllrrlrrrrlrrlllrll : start.l.r.l.l.l.r.r.l.r.r.r.r.l.r.r.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x75a6cd83ad39cc0ecd1b66c0d6733986ccd3cc7381d4ecb40d9ad1e3ad837072b9b61b607366c6b439cd8dc072d8d371b86cd86cd839b3636c3b31d803b4766c1ced81b8e1e3b360de0d9c1ad8da34d731b46876c6d8763b03b636c3a7603b361d983a75987383b361db1b61d8ec0766c3acd81e3ac370399cd8733986cc763398ec6763836701b8ccd9c6395cc8ec71d9b06c6b31ad3b18da340d9b361b61cd6c36c1b366c36e0d9b361b606cd8d9cc366c6cd8366c6cd86cd9b0366c6cd86cd6366c1b36366c39c6b3601b638e5c6c37386dc1e2e3960d9ce1adb0cd86b8d9b1b0e66cd866d00
  decide +kernel

theorem part_lrlllrrlrrrrlrrlllrlr : start.l.r.l.l.l.r.r.l.r.r.r.r.l.r.r.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x6ae4d69d3a0e75836c9c365ae46d69a13b19cc6a727663b360e743661b4cb5b1c46cd8d366c6cdb0371b1b26ce6c366cd80738e70e64d4d9b1b361cd88e669a9a9ccd8dc41b334d69939b1b36608
  decide +kernel

theorem part_lrlllrrlrrrrlrrlllrl : start.l.r.l.l.l.r.r.l.r.r.r.r.l.r.r.l.l.l.r.l.ok :=
  Work.join start.l.r.l.l.l.r.r.l.r.r.r.r.l.r.r.l.l.l.r.l (by decide +kernel) part_lrlllrrlrrrrlrrlllrll part_lrlllrrlrrrrlrrlllrlr

theorem part_lrlllrrlrrrrlrrlllrrl : start.l.r.l.l.l.r.r.l.r.r.r.r.l.r.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6cdc6371b8e0d69ad8d1ce70db46c0d9b1a9b370d6e0e710d9b1b3584e7386d1b8db1b0e78e06cd8e66c39b1b60d9ac6ce399d06b638d9e06e35b30e66b63806ce35b0db1b872ce60d6c6b61ae3670d719b00
  decide +kernel

theorem part_lrlllrrlrrrrlrrlllrrr : start.l.r.l.l.l.r.r.l.r.r.r.r.l.r.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1ad33699b2359ad19cdb0d9b039b6363c474e66d8768ec03a66ccd91d9b1d88356cd1b34d39c6139c65d989cce634b9d9b06e11e9c633ad1d61c9a1ad48d69b45ad3689ce8d9b0dc6cd81d68d9cc78eb603d16ce6b601b66c336c6c6cd8d835ad8674e366cd80e73639b0ece7079c075399cd876730f38e7001cae53672734366c6e1bc361ab9c8366c6c5ad399b186cd933371b1b3a1ccd01e4ba39db06e19bc3623cec319dc711d66c3ad360f61da8393b61d66b41e3b581c835cad4753671980
  decide +kernel

theorem part_lrlllrrlrrrrlrrlllrr : start.l.r.l.l.l.r.r.l.r.r.r.r.l.r.r.l.l.l.r.r.ok :=
  Work.join start.l.r.l.l.l.r.r.l.r.r.r.r.l.r.r.l.l.l.r.r (by decide +kernel) part_lrlllrrlrrrrlrrlllrrl part_lrlllrrlrrrrlrrlllrrr

theorem part_lrlllrrlrrrrlrrlllr : start.l.r.l.l.l.r.r.l.r.r.r.r.l.r.r.l.l.l.r.ok :=
  Work.join start.l.r.l.l.l.r.r.l.r.r.r.r.l.r.r.l.l.l.r (by decide +kernel) part_lrlllrrlrrrrlrrlllrl part_lrlllrrlrrrrlrrlllrr

theorem part_lrlllrrlrrrrlrrlll : start.l.r.l.l.l.r.r.l.r.r.r.r.l.r.r.l.l.l.ok :=
  Work.join start.l.r.l.l.l.r.r.l.r.r.r.r.l.r.r.l.l.l (by decide +kernel) part_lrlllrrlrrrrlrrllll part_lrlllrrlrrrrlrrlllr

theorem part_lrlllrrlrrrrlrrllrl : start.l.r.l.l.l.r.r.l.r.r.r.r.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6d99d88ea5ad9b1b035749b33b31c0d5a76435b26ccda71b4875356e3366c413a5d49ad9b360d6cd681d5d6383766c606ec8dd90ed1b6c06b9c6c366798d83b327666835a9ac6b535a1b36366c35b386d435b1ad86d8daa06b4d4d5a6b4366c6b61b3a3a71d8356a1b36363671b386ad500d733619b3636356a9b075356cb66c6c00ea766865d4dab710eccec42766c36d839d0e744ecc9b599b363c70e9d01d99a36d335a731b3601d9a7a761ce0ec0ea6cd3d8e8e707a66c01d2d6cd8e0ecbb31a00
  decide +kernel

theorem part_lrlllrrlrrrrlrrllrrll : start.l.r.l.l.l.r.r.l.r.r.r.r.l.r.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1ba4cf26ce635a3d8e1dc7607b31c3d98e807666b4d681d9b0b666cd8ecd1d98758ecc03b363671ad01ad8d8f31e61b360ecd8da0d9b1b47cc3d83a741ad9b1ad806cd8d9b0d69b360d9c366c735b0db360db1b681b8d8d9b1cd80d6cd687273363968d9b1ccd80d69b361b4d6c1a9b36366c366c738d81ccdad0cd99ac6cd8d9b00d6c71b36366c19ad9b0db360d6cd86d9b03a9d1d3a839c6e1ce370738e70dc6e01d69a335a6c738e635a6d874ec01b3635a36731b398335b361ad9b0758ecd074ea3741cce70d9b0e71b8738dc03ad35a19ad36399b1ccd800
  decide +kernel

theorem part_lrlllrrlrrrrlrrllrrlrl : start.l.r.l.l.l.r.r.l.r.r.r.r.l.r.r.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1b36366c2e71ce1b36366c0e5b366c19b8dc35a371b86f0dc0366c736173398d9c6ce06ccd9b0b71c6ce1b8d8dc6c0365b361738d8d9b1b3607698b65cf0dc3ac7474e806ccd9b0b9c6c6cd8d9b03b3616ccd9b1b3600e71ccf06cdc19b4d9b0d9b09b38d9b0d99ccd8366c6e1b39c35b06ce398e787386e3601b39c368b66b46cd84e71ce1b3586cd8db1b83671b38e601b3636730d9cc3369b1b4d8738e635b340d9cc6cd87339c39c6c1a6cdc35b836c6b61d8ecd039c6d3c1b8dc706e363a71d8e00e71b3c1b37066d35a366c26ce3670d9a6d360d9ce1b61b3635a1cdb43b0dc7839c799b0f06cec7000
  decide +kernel

theorem part_lrlllrrlrrrrlrrllrrlrr : start.l.r.l.l.l.r.r.l.r.r.r.r.l.r.r.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6e92d9b1b1d8ec3a7606d9b1ad81d359b1ce36780f2d69ad806b66c6cc3b4c36674f0d9b0766c6d00
  decide +kernel

theorem part_lrlllrrlrrrrlrrllrrlr : start.l.r.l.l.l.r.r.l.r.r.r.r.l.r.r.l.l.r.r.l.r.ok :=
  Work.join start.l.r.l.l.l.r.r.l.r.r.r.r.l.r.r.l.l.r.r.l.r (by decide +kernel) part_lrlllrrlrrrrlrrllrrlrl part_lrlllrrlrrrrlrrllrrlrr

theorem part_lrlllrrlrrrrlrrllrrl : start.l.r.l.l.l.r.r.l.r.r.r.r.l.r.r.l.l.r.r.l.ok :=
  Work.join start.l.r.l.l.l.r.r.l.r.r.r.r.l.r.r.l.l.r.r.l (by decide +kernel) part_lrlllrrlrrrrlrrllrrll part_lrlllrrlrrrrlrrllrrlr

theorem part_lrlllrrlrrrrlrrllrrr : start.l.r.l.l.l.r.r.l.r.r.r.r.l.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x7666356ce38d9b1b039ce3c70e63b4db0da6d81e74036cd8db06cce71ce1b36366c074e66c6cd8d8e786e1b6635b30db1ad9b000e9b96c87998dccd9b1b8076679c23a6cd3d3a3a741e600d999d89b363d387981d936cd81ab4d365ce26b436b1b1ce26d366c3a71b6039c5b26a76362ec6c4d5cc873398d70e6c4d9b1b39c1b36366c01b2e4ec8d699b4d8da4732d4d4da733361b1b37080d9b1b31ee1c3c706d9a1b398d9b0fb0e1f6381f470fa380e5b398d9b01ae64d5e38d83a76581d936cd8366a69b8e70e70d91b358d8e67386ce3a70736366c03c770ce63b135a746cb4d9b1b4e803b26adb2751a6ce21e66c75880
  decide +kernel

theorem part_lrlllrrlrrrrlrrllrr : start.l.r.l.l.l.r.r.l.r.r.r.r.l.r.r.l.l.r.r.ok :=
  Work.join start.l.r.l.l.l.r.r.l.r.r.r.r.l.r.r.l.l.r.r (by decide +kernel) part_lrlllrrlrrrrlrrllrrl part_lrlllrrlrrrrlrrllrrr

theorem part_lrlllrrlrrrrlrrllr : start.l.r.l.l.l.r.r.l.r.r.r.r.l.r.r.l.l.r.ok :=
  Work.join start.l.r.l.l.l.r.r.l.r.r.r.r.l.r.r.l.l.r (by decide +kernel) part_lrlllrrlrrrrlrrllrl part_lrlllrrlrrrrlrrllrr

theorem part_lrlllrrlrrrrlrrll : start.l.r.l.l.l.r.r.l.r.r.r.r.l.r.r.l.l.ok :=
  Work.join start.l.r.l.l.l.r.r.l.r.r.r.r.l.r.r.l.l (by decide +kernel) part_lrlllrrlrrrrlrrlll part_lrlllrrlrrrrlrrllr
