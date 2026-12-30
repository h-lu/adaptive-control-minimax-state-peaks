module

public import PeakReview.Proofs.MixM4.Part0068

/-! Mixed root 4, leaves 1355977 through 1375339 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrlrlrllrlrr : start.l.r.l.r.l.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1f42bd1724e6699ec631b34da3670cec6b36c183b61ae3685d4e66a2e711ccd3c4d9c6d1ae3a1b8833f614766b582fa13b3645ea23c975b342f443b19e70c7a35c707cc63e81acd9b0d66761b366c0e71acd83ad86cb8d9b079c013c5666ad4cdb198d5a874da2d34d69ad1a7389b2867c5663ad917a2729a9ab4d99cb30db0e6cd91e0e5c8d6608
  decide +kernel

theorem part_lrlrlrllrlr : start.l.r.l.r.l.r.l.l.r.l.r.ok :=
  Work.join start.l.r.l.r.l.r.l.l.r.l.r (by decide +kernel) part_lrlrlrllrlrl part_lrlrlrllrlrr

theorem part_lrlrlrllrl : start.l.r.l.r.l.r.l.l.r.l.ok :=
  Work.join start.l.r.l.r.l.r.l.l.r.l (by decide +kernel) part_lrlrlrllrll part_lrlrlrllrlr

theorem part_lrlrlrllrrlllllll : start.l.r.l.r.l.r.l.l.r.r.l.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1cea2ceccd1b3635a6c36c6d81d9a6c9b4d0766c6b60d9b1acd61b335b1b80eb4d68d9a6cd01d9366c6c6cc6b623b33986d363669b0d5b361ab60365a749ad93a7406cd8d9366c6cd8365b1cce70359a9ad4d9b073634e99e0399ce1b26cd8cd9b1a1ab535a69c80
  decide +kernel

theorem part_lrlrlrllrrllllllr : start.l.r.l.r.l.r.l.l.r.r.l.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x7658bb3635a18d769313a75a1b3639367386cdc07656c9ad9366c074b9c731b23b640d9c6ce1b63b06b66c366c1b363568da366c6cd86cd81b36366399cc366c6ad1ad1b36366c073363671b38366c6b4e68359b361b60d9b1b361b3660d9b1ccd86cd8e71cc1b34d9b0d6cc369b3366c01ce70ecd83c760d66c4d9cc7661b3c783b636c06b366c3656c6b80d96b274ba46c9b36363646cb53999ccc366b4366c6cd86cd80e74669ce26cce9d8636c761e3b01acb5a4e66b2364d9b1b1b2365a9ce3359b861b35a86b4d9cc366c01b8dc34e6d86c35c8d9b1a6cd636c1ae439c6b1cf0e6c6763035b1ad87273631ad35a364da61b371369b36300
  decide +kernel

theorem part_lrlrlrllrrllllll : start.l.r.l.r.l.r.l.l.r.r.l.l.l.l.l.l.ok :=
  Work.join start.l.r.l.r.l.r.l.l.r.r.l.l.l.l.l.l (by decide +kernel) part_lrlrlrllrrlllllll part_lrlrlrllrrllllllr

theorem part_lrlrlrllrrlllllrl : start.l.r.l.r.l.r.l.l.r.r.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x768b93b362759ad08ed1d86b63636c6c1db1b47381d63ad90d9b1b1b3636c0ecd8d9b0d9b1b3601b3639c398d9b1cce703666c6b46b46cd8d9b01b8d8e71ce0f3343ad86db06cd8d8d6c6c1d69b61b4db00e71b19b361ad8db0db1b0d9c366d1ce1b300
  decide +kernel

theorem part_lrlrlrllrrlllllrr : start.l.r.l.r.l.r.l.l.r.r.l.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x76c36c33ad1d9b218e9d86b63636c6c1d9b1b3681d366c6c6d83ab4d603b8761b86d9b0db60c78e366c7383ce39c0ed1d86cd8db0db1b81d69ad86d36c00d9b1b61b6386c6b1ad8d6c35b1b60d66c1b398d9b0d9cc6cd6d036c66e386d8e371e0366c6cd86cd8d9b06d8cdb0db1c6f006cce4cd4d99c99ac366c669a6ccd8cd3606ce39336369b46cd8730d9b1b61b3636c1cb91b346cd8d9b0d9b1b360e67872c0d65a9b46d8e3663369c7318d9733500
  decide +kernel

theorem part_lrlrlrllrrlllllr : start.l.r.l.r.l.r.l.l.r.r.l.l.l.l.l.r.ok :=
  Work.join start.l.r.l.r.l.r.l.l.r.r.l.l.l.l.l.r (by decide +kernel) part_lrlrlrllrrlllllrl part_lrlrlrllrrlllllrr

theorem part_lrlrlrllrrlllll : start.l.r.l.r.l.r.l.l.r.r.l.l.l.l.l.ok :=
  Work.join start.l.r.l.r.l.r.l.l.r.r.l.l.l.l.l (by decide +kernel) part_lrlrlrllrrllllll part_lrlrlrllrrlllllr

theorem part_lrlrlrllrrllllrll : start.l.r.l.r.l.r.l.l.r.r.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1d969ce398738b64e9c76381ce86ae66c30db2d939c7630d99b2733a60e9d0d5d8ce66c1b2ce99b36060
  decide +kernel

theorem part_lrlrlrllrrllllrlrll : start.l.r.l.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1b66c738c35738e71b035b1b1ad2e639c706cd9b0d969b3606b35a369673398366c6b366c0374e3b1e60d9b1ad8db039c6d8ec1ad35a6c0378f0dc369b61c1cae536d87835a73836745b4e89b6366c39b36078f683c7c0395ca6c6cd86b4cb71c4d5ca369b1b4d806af87873b078f839c0d5a9e386ce61b4e2da7139b61b6c0d69da3c06b4d8d9b0d9c5b389ad1b3366c01da6c70f30ed876c1d8ec0e7466e639c1cec2d9cf07380dcc761e70ec1ce8cdb1d0e9d85b3c70e600
  decide +kernel

theorem part_lrlrlrllrrllllrlrlr : start.l.r.l.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1ce39d0db1b361ce0e6c761ce70ed36369c03b1d878f0e9d81b2db0d9d1d80db363b1d861ab66c738c0db346db071d63ad0c6cf1e0ecda366c0ecd39d07369ce81b98d7301ad8d66c370eb46da18dc73875a6c6d3606e3e1f03b68db007a745b23d8ec339c40
  decide +kernel

theorem part_lrlrlrllrrllllrlrl : start.l.r.l.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l.ok :=
  Work.join start.l.r.l.r.l.r.l.l.r.r.l.l.l.l.r.l.r.l (by decide +kernel) part_lrlrlrllrrllllrlrll part_lrlrlrllrrllllrlrlr

theorem part_lrlrlrllrrllllrlrr : start.l.r.l.r.l.r.l.l.r.r.l.l.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x768db0d8eb1d6863731dc6e075a6c3b4d83c7c039c6e1b68db0d86d8f38e60dce1e6d1cd803d3b0ce711ec7619d8ec303a7585c9b5a69b0ed60d95875a3b3433a744ecd8dc1db1b06b9c359ce075a7360e6b4f1d40ecd1b680753ce2d0373361b398d9b0d5b1b8366c6b3606e71b8738d8366c6cd1ad4f1c367306ccd9b0d69b1b3601d98ec3b31e0e5cc6b983b1d879c63e381b8b9b0dc5b639806ec71ac356d1cadb606b635e06b2e66cd835b41ab36c3569ab40dd63b360e9d83b470dc6c6ce00
  decide +kernel

theorem part_lrlrlrllrrllllrlr : start.l.r.l.r.l.r.l.l.r.r.l.l.l.l.r.l.r.ok :=
  Work.join start.l.r.l.r.l.r.l.l.r.r.l.l.l.l.r.l.r (by decide +kernel) part_lrlrlrllrrllllrlrl part_lrlrlrllrrllllrlrr

theorem part_lrlrlrllrrllllrl : start.l.r.l.r.l.r.l.l.r.r.l.l.l.l.r.l.ok :=
  Work.join start.l.r.l.r.l.r.l.l.r.r.l.l.l.l.r.l (by decide +kernel) part_lrlrlrllrrllllrll part_lrlrlrllrrllllrlr

theorem part_lrlrlrllrrllllrr : start.l.r.l.r.l.r.l.l.r.r.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x73669b361b36c0ea6cd9b0d6d035b361acd9b0366e1ce361ad9b0db1d9a0738e673835b61ad9b01b666cc35b36366c03b361b66c1ab58d9b3835b1c781d9b1b361b3636c0766cc36cd9c0d6c6b4d9b06cd68d9b3606b359b0d6c6cd9b00db3b1d0d66ce0d9ce1acd600e6cd9b0d9b076366d86d81ad36c35a6c1cd9b1b361b636c0eb46cd8d9b0d9b60359b366c1ab4d9b01b66c36d83369b1c6ce386cd6366d036cd986ad9b06cd5a366c37360d9ac6d86dc06d9ce1ab586cd8d6a00dc5a6cd98d8d9b1b0ec760d99b8c6ce61b336639b075a3ad01ce2e713cc7478f06cd98dc366c6e0ed1da00
  decide +kernel

theorem part_lrlrlrllrrllllr : start.l.r.l.r.l.r.l.l.r.r.l.l.l.l.r.ok :=
  Work.join start.l.r.l.r.l.r.l.l.r.r.l.l.l.l.r (by decide +kernel) part_lrlrlrllrrllllrl part_lrlrlrllrrllllrr

theorem part_lrlrlrllrrllll : start.l.r.l.r.l.r.l.l.r.r.l.l.l.l.ok :=
  Work.join start.l.r.l.r.l.r.l.l.r.r.l.l.l.l (by decide +kernel) part_lrlrlrllrrlllll part_lrlrlrllrrllllr

theorem part_lrlrlrllrrlllr : start.l.r.l.r.l.r.l.l.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1b3398d9366c74ec31ce39c0ea7667303a669ce2750ec9b3634766c6c84d9b1b361d8ec741b366c3b1d9a06d99b30db3660763b0ce7618eb1d874e0d9b1d8ec361d8ec3b1d9a03ce33476673a301d9a36cd8359ad86cd61b358d9ad80ecd8d9b0d9b1b3580dccd86cd8d68d6c7360d6b61ad81d9b1d8e86b358036b364e26ad5b26cd86b64db0763b06b9364d9b0ea03a6769b0c73a31d98ed3839e0ecc781dc6686ab1b66c53ce289d5643b345a6d4e89b363639b0d96cc366c6c6cd86cb60d95ab46ab943569ab11abb1b3636361d66c6c1b653b286b8d6884
  decide +kernel

theorem part_lrlrlrllrrlll : start.l.r.l.r.l.r.l.l.r.r.l.l.l.ok :=
  Work.join start.l.r.l.r.l.r.l.l.r.r.l.l.l (by decide +kernel) part_lrlrlrllrrllll part_lrlrlrllrrlllr

theorem part_lrlrlrllrrllr : start.l.r.l.r.l.r.l.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x72
  decide +kernel

theorem part_lrlrlrllrrll : start.l.r.l.r.l.r.l.l.r.r.l.l.ok :=
  Work.join start.l.r.l.r.l.r.l.l.r.r.l.l (by decide +kernel) part_lrlrlrllrrlll part_lrlrlrllrrllr

theorem part_lrlrlrllrrlrllllll : start.l.r.l.r.l.r.l.l.r.r.l.r.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1b3636c369b60dc6e0e66c6366c6cd86b6366c1cd39a1b38d68d8366cc6d873366c35cc1ad8da1cd8dc366c6cd8366738dc0d9b361b60356a6cd686ad4e6c1b626b4d6672d30d9b0dc7336706cda06d8db0d366d86e06b4b6365b383656c738366c4d59b361cce4cdb1e0d6c5b6381b368d66b60366c9b3469cd369cc366d00d99b469b363371c3586b64d371b869a0d9a6d8e66b6186cf1e4c1b3634e6c6c36c6d86a6cdb0d73806ad5a6a8d5acd40
  decide +kernel

theorem part_lrlrlrllrrlrlllllr : start.l.r.l.r.l.r.l.l.r.r.l.r.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x7668e71ae1d8ec1b35b0d9a0eb637139c7380db36366c1acd8e71ae0dc6c6cd8d6c06d9b1b361b3639c6b00ea76686e63b0e9c366c4da761b9c3cd81b366c3566b01dc57389b339c4ec761e380366c69b3636c1b2d986b66367381ad364d9b1b360d9b19ad1b638e6e01ae36364d9b18d9b1a356c9b3634d9c80
  decide +kernel

theorem part_lrlrlrllrrlrlllll : start.l.r.l.r.l.r.l.l.r.r.l.r.l.l.l.l.l.ok :=
  Work.join start.l.r.l.r.l.r.l.l.r.r.l.r.l.l.l.l.l (by decide +kernel) part_lrlrlrllrrlrllllll part_lrlrlrllrrlrlllllr

theorem part_lrlrlrllrrlrllllr : start.l.r.l.r.l.r.l.l.r.r.l.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1acd63670db1b60d9b1b1b363639c0d9b1b31acd86cd8d9b0d69b360db1b603671b3986cd9c1b36361b5b0e66cd86b981b36366c366c6b360d9b361b61b38d9c366ce00ec787386c9b4e36c760e69cd81ccce6d1b073366c6d1c8f1b1ad8d9ac366c06cae64d99b89b38f1c0d69b361ab3706cd89ad3599b30d9ad0d6c6b61b3700365b31b1cccdc635721b336636c71b360d99ae41ce334e66738c366c66b46cb9c6036786c66cd8e70d8d1ba62d9b386d861ae718dba383639b46da1a6d8e6b50e781ad06cb5a4e5b2835b31b875a36c1ad6c36c1aad746698d72a3596a9b636339339ad871c983a9d40
  decide +kernel

theorem part_lrlrlrllrrlrllll : start.l.r.l.r.l.r.l.l.r.r.l.r.l.l.l.l.ok :=
  Work.join start.l.r.l.r.l.r.l.l.r.r.l.r.l.l.l.l (by decide +kernel) part_lrlrlrllrrlrlllll part_lrlrlrllrrlrllllr

theorem part_lrlrlrllrrlrlllrl : start.l.r.l.r.l.r.l.l.r.r.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1b6c36d0d9b1b86d8d8371b36366c35b1b603ad1b66c1b36366c366b1b36c06d9a6cd86cd8d9b00d99b386c6d361b36366c35c6b06cd8d34d68d69b1b3360366c6cd872cd8738db1b46cd81b66c356b60d9b1cdc1b38f0371b36366c366c6cd8072e4cd68d9b1ce1b3836c6c6d8e1ac6b9361ad35b0da6d8399b872e00dc6c6c69cd8d8db1c361b8db0d8e66d8e0d972399b361b361b366c366c1b8ce606b2d64d96ca1b35a35a734d8369b506cce672639726d1ac6cd8db0db1b0e5835a6cb9690db1b35a1cda80
  decide +kernel

theorem part_lrlrlrllrrlrlllrr : start.l.r.l.r.l.r.l.l.r.r.l.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x6ccdc399b0dc9b0d9b1b61ad8dc1b8d8d9c0d9b1b386d8d8db81b339b18e66d8e06cd8d9b0d9b1b360db1ad86c6cdb0db00d9ac6c6cd368d686b64d8d5b31b3039666cd1b636358d9c61b636371c358f1c6e38e4366c7361b3636c1cdc370e5c81ad3671b0d6672cd1cb98d72366603596b26ccd98cd99b3186cd686b5365cb930d9ad03a761b6361b63672b43741b39d839b61c0
  decide +kernel

theorem part_lrlrlrllrrlrlllr : start.l.r.l.r.l.r.l.l.r.r.l.r.l.l.l.r.ok :=
  Work.join start.l.r.l.r.l.r.l.l.r.r.l.r.l.l.l.r (by decide +kernel) part_lrlrlrllrrlrlllrl part_lrlrlrllrrlrlllrr

theorem part_lrlrlrllrrlrlll : start.l.r.l.r.l.r.l.l.r.r.l.r.l.l.l.ok :=
  Work.join start.l.r.l.r.l.r.l.l.r.r.l.r.l.l.l (by decide +kernel) part_lrlrlrllrrlrllll part_lrlrlrllrrlrlllr

theorem part_lrlrlrllrrlrllrlllllll : start.l.r.l.r.l.r.l.l.r.r.l.r.l.l.r.l.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1b636c370eb47668639c78e1d9b1b3606e36c69e0eb5369b600ee1d873b06db0d6c39c1b2e63ce0e761e3c1d69b1ad3600ec7472d1b36366c361b66cd836cdb0371b1b8e0d9b1ce86d8e741b4e369c06cce5c93c9e46b46e3371b0d81b8e36c7839b361b706cd9b0db36035a6cd86e36371cc074ccd9c6ce18ecf079c1b38c6cdc371b83a6730356c9d38cdc71b3860e66e386dc38e6d86dc06da3671b3600
  decide +kernel

theorem part_lrlrlrllrrlrllrllllllr : start.l.r.l.r.l.r.l.l.r.r.l.r.l.l.r.l.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x763c371b0eb4d8da6c0e751cb6c396e075a6d86cd8dc039c6c6e39c39986cd34db1b0da790da6b687333cc036699cc78e70768ed0e5c72e0db3636366c6c06b4d99b0e67266cd1b36c366c3a740365cce4c7718f2339d86e1cec361b06b4d96b921b2d64e9c5b8e3670c366ad640d69b361cd8d8dc72c73606ce6370dc6d1b38d66c06da3666cd8369b1b3399b00
  decide +kernel

theorem part_lrlrlrllrrlrllrllllll : start.l.r.l.r.l.r.l.l.r.r.l.r.l.l.r.l.l.l.l.l.l.ok :=
  Work.join start.l.r.l.r.l.r.l.l.r.r.l.r.l.l.r.l.l.l.l.l.l (by decide +kernel) part_lrlrlrllrrlrllrlllllll part_lrlrlrllrrlrllrllllllr

theorem part_lrlrlrllrrlrllrlllllr : start.l.r.l.r.l.r.l.l.r.r.l.r.l.l.r.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x6b4da3596c7398366a6b4d9a0d9b1ab6366c1b4d9b30366b51b61b368dc0d9b61b3a706cd8db03b1d878e39d06b3b0d6c766074e8eb1d835b1ad36c06b4d99cce4c366b436c6ce61b360d9b2d646d8735b0d9b00
  decide +kernel

theorem part_lrlrlrllrrlrllrlllll : start.l.r.l.r.l.r.l.l.r.r.l.r.l.l.r.l.l.l.l.l.ok :=
  Work.join start.l.r.l.r.l.r.l.l.r.r.l.r.l.l.r.l.l.l.l.l (by decide +kernel) part_lrlrlrllrrlrllrllllll part_lrlrlrllrrlrllrlllllr

theorem part_lrlrlrllrrlrllrllllrll : start.l.r.l.r.l.r.l.l.r.r.l.r.l.l.r.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1bb24e761db0ee075b1b86b63607399cc75b0f339c03a74e63ad1d9cc0366c9d8e61b34ec7406b4e8d69b43371b61cdb0366e16e6c36c0d6c9ad86cd8d6c1ad1b36366c366c369ad86cd81d68dad0e5cd69b3606b9b35b001e370cdcd86e0db36363c0e9d61ae6d35b03739b407669ce86cd39d00da71b4e19cd8dc1ad8b6e1e06cd8d6c366c6b60d8d9ad86d86e8db03746b6866d8d9b0e6cd800
  decide +kernel

theorem part_lrlrlrllrrlrllrllllrlr : start.l.r.l.r.l.r.l.l.r.r.l.r.l.l.r.l.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x6aecda1d9b0758ecd06b66c359cd839d03a7619a6da6c6ce0eda3703b39b0766e075a3b340366c6d86cd8dc19ce8db0d9b81b368d69ad0ce6c6cd86ce6c06cd366c366c6cd8336c6d86cda1ce8d9b036b661ad9b066cd8d9ce0d9b360d6c6b986cd9b006e38d9c3369c6d386366c7398da0f476c1cf078f60de066b635a366c6b60c6cd8db0d9b1b0d9cd86cda61b3636c01cd8d8d9c2e99b4e139b1b873636371b0366c6d87363706738db0d9b81acd6c359ad8336c6b986cd873a366c039725cce49b367073c370dc70cd6c6d1ad8d8636c6c7371c39cc00
  decide +kernel

theorem part_lrlrlrllrrlrllrllllrl : start.l.r.l.r.l.r.l.l.r.r.l.r.l.l.r.l.l.l.l.r.l.ok :=
  Work.join start.l.r.l.r.l.r.l.l.r.r.l.r.l.l.r.l.l.l.l.r.l (by decide +kernel) part_lrlrlrllrrlrllrllllrll part_lrlrlrllrrlrllrllllrlr

theorem part_lrlrlrllrrlrllrllllrr : start.l.r.l.r.l.r.l.l.r.r.l.r.l.l.r.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x73c33713b1d879c3cc3b1b60399c74ec31b4ec36cc76680e599cce49b63638d8d9b61b4d86c1ad3965cce486b636730d9b1b3981ab593999b4e39c30d9ab643a6b61b366c03b8b1e719b886cb98db0e71e3c1da6c7035966cd86d38da70b6c70d697380e5a7361b62e637381acd6c396969ccdb1c00
  decide +kernel

theorem part_lrlrlrllrrlrllrllllr : start.l.r.l.r.l.r.l.l.r.r.l.r.l.l.r.l.l.l.l.r.ok :=
  Work.join start.l.r.l.r.l.r.l.l.r.r.l.r.l.l.r.l.l.l.l.r (by decide +kernel) part_lrlrlrllrrlrllrllllrl part_lrlrlrllrrlrllrllllrr

theorem part_lrlrlrllrrlrllrllll : start.l.r.l.r.l.r.l.l.r.r.l.r.l.l.r.l.l.l.l.ok :=
  Work.join start.l.r.l.r.l.r.l.l.r.r.l.r.l.l.r.l.l.l.l (by decide +kernel) part_lrlrlrllrrlrllrlllll part_lrlrlrllrrlrllrllllr

theorem part_lrlrlrllrrlrllrlllrl : start.l.r.l.r.l.r.l.l.r.r.l.r.l.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x7339c3cce60e6c7666c0e66b46b368365b1b61ce39c3b4d8d9c06cd98d5b1b36360356a74cd991b361ad365cb930d9ad0366b46cd86cd8e706cd9b30e71b636039c6c6d8c6e3b0f1c1ce39c3c786c366c761b39c3b3700733339724e9a6b34d8d0d66b436731cd86cd8365ac9d38d3671b3861b365b21b36399ce0d9b3600e6b61d8dc1d6c3ad360736c6c6c3acd9a06cb36365b0d569b81d933c98f1e1b1a7c6390db4d8c71ad6c6c6c3660d69ae43671b4d8733635b1b1b06cd8d9b01d3b433a4dc75b07538399b1b279e0e61b34da34db1b8721ad6cc39c70d9b1b1b1ad3074b653a5aa1b4db836c6db036c6b660d9b1b3600
  decide +kernel

theorem part_lrlrlrllrrlrllrlllrrll : start.l.r.l.r.l.r.l.l.r.r.l.r.l.l.r.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1d9b61d8e60e6cdb0f1d60366cd86b4e9cc0d9cc731ec70f3072d9b036cd1cd3359b3606d96b981b56a3d2839b3639da0739b1cec06cd93a74366c74e81cdb1b61d9b0f387039b36c3b361e71b00d6733986cb4e9cc07668db60e3671b386e366c39b3607336d8396dc03b346d9b06b638d69b1b360d6c6d1b35b0d9b01b699b366c1b4e366cd8d9b000
  decide +kernel

theorem part_lrlrlrllrrlrllrlllrrlr : start.l.r.l.r.l.r.l.l.r.r.l.r.l.l.r.l.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6d69a74e1d46b0d96c6c5b3635b09b3636738366c35b1b61b360768b66b1b36360db45cd8d9b3601b33663371b86d86d8d83b2c78e3e1c3b1c3b361d9b006ce3ac3634e699366c6c6c6cd8d8d839956ca6cacd940dc575a6d83ad36c0ecd1b6c0d5d361b34ec741d3ad01ad8d8b66c6d136c6b61b361ce8d9b035b45b6366cd81b3a2dc6cd9b00d99b45b34db09b3635b0db1b60db1b61b3681d6cc3366c6cc6cd8d9cc0dad985b36366c366c6cd803786c5b8e274cb6991b363639b1b0d9b1b86cd8d81d38e70d8bc75b073c135a65ad8da2366c6ce1b3636e06e3670e66e0d9cd86cd9b000
  decide +kernel

theorem part_lrlrlrllrrlrllrlllrrl : start.l.r.l.r.l.r.l.l.r.r.l.r.l.l.r.l.l.l.r.r.l.ok :=
  Work.join start.l.r.l.r.l.r.l.l.r.r.l.r.l.l.r.l.l.l.r.r.l (by decide +kernel) part_lrlrlrllrrlrllrlllrrll part_lrlrlrllrrlrllrlllrrlr

theorem part_lrlrlrllrrlrllrlllrrr : start.l.r.l.r.l.r.l.l.r.r.l.r.l.l.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6bb8761cec1b68d6c37039c5a799a3ce0ee1dc1d3b00d69c6d8e19cd8dc1b370b6c781ad35b0d9b1ad83366b46d86e36c0eb46d686db60db70072e4cd724d9b30e71b1b8e1b1b4cda709b4d8e6c6d01cce4cdc70d7316e3835b1b46cd8db066e36c39b81b8d9b4339cd86dc0356c9b361b38e63399b4c4d99b4d803749b8e70ecd8da6c0ecd8dc1cdb1b81dad0eda039725e386cb986ce369d0ce6d86db039e1e3c039c738769c61ce3c783ad3635a6c06b92e70d6c369c6d385b636c1b2f1c00
  decide +kernel

theorem part_lrlrlrllrrlrllrlllrr : start.l.r.l.r.l.r.l.l.r.r.l.r.l.l.r.l.l.l.r.r.ok :=
  Work.join start.l.r.l.r.l.r.l.l.r.r.l.r.l.l.r.l.l.l.r.r (by decide +kernel) part_lrlrlrllrrlrllrlllrrl part_lrlrlrllrrlrllrlllrrr

theorem part_lrlrlrllrrlrllrlllr : start.l.r.l.r.l.r.l.l.r.r.l.r.l.l.r.l.l.l.r.ok :=
  Work.join start.l.r.l.r.l.r.l.l.r.r.l.r.l.l.r.l.l.l.r (by decide +kernel) part_lrlrlrllrrlrllrlllrl part_lrlrlrllrrlrllrlllrr

theorem part_lrlrlrllrrlrllrlll : start.l.r.l.r.l.r.l.l.r.r.l.r.l.l.r.l.l.l.ok :=
  Work.join start.l.r.l.r.l.r.l.l.r.r.l.r.l.l.r.l.l.l (by decide +kernel) part_lrlrlrllrrlrllrllll part_lrlrlrllrrlrllrlllr

theorem part_lrlrlrllrrlrllrllr : start.l.r.l.r.l.r.l.l.r.r.l.r.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x7963ce339c433536e63b30d731b98361e76168f638ce761830
  decide +kernel

theorem part_lrlrlrllrrlrllrll : start.l.r.l.r.l.r.l.l.r.r.l.r.l.l.r.l.l.ok :=
  Work.join start.l.r.l.r.l.r.l.l.r.r.l.r.l.l.r.l.l (by decide +kernel) part_lrlrlrllrrlrllrlll part_lrlrlrllrrlrllrllr

theorem part_lrlrlrllrrlrllrlrlll : start.l.r.l.r.l.r.l.l.r.r.l.r.l.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6e36d0e7839b86e0d8e6a6b4d99a1b39a8734e6cc366d072e4371c9cc739b60e6d1d0db86e380dad91d35b306e8dad906da8db643c6ea072d1b38d8d9b1ce1cce4366c7874e1ab66c359b60e786e1b8d80e5ccc6d63359ac6b035a9cccd86cb5a371b86e361e4e81cd98ec9b36340dd1c6ce06e36c6b60e71b0e73a1b8c36c6ce61b363671b3701b5a369cad398399d36c07368d6c6ce60d9b5a1adc00
  decide +kernel

theorem part_lrlrlrllrrlrllrlrllr : start.l.r.l.r.l.r.l.l.r.r.l.r.l.l.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x7366359cd839b274d90db1cd686e39d03972366c6ce9c1cd8da0db1d9a1b668ed8dc06ccd98d9b1b1ce399c81acec3731e71cc0da6b1ab6366c074d6b237439d46c1b8d9b30e71b3660d9b361b36c0369d8763b341d3598d6c738d81acdb0d9d839b274d981ba38d9c1b6366b0db1c6b670366b61ccdb01d8e3b1e60ec761e0f1b85ce1e39b1b1c1d3a3c783b339b0e6c6e00e9c6dc35b06d8d6c3a7606b4b98e787383c71731e39c6c78039c5b370d9c278e2d9b1ce1b6370686b59365b8ce486cdb1d8366e70db0359b361b34e71ce01ab9724e716cd8d9c30e9ad64367386cf1c1ad68d9b8d800
  decide +kernel

theorem part_lrlrlrllrrlrllrlrll : start.l.r.l.r.l.r.l.l.r.r.l.r.l.l.r.l.r.l.l.ok :=
  Work.join start.l.r.l.r.l.r.l.l.r.r.l.r.l.l.r.l.r.l.l (by decide +kernel) part_lrlrlrllrrlrllrlrlll part_lrlrlrllrrlrllrlrllr

theorem part_lrlrlrllrrlrllrlrlrl : start.l.r.l.r.l.r.l.l.r.r.l.r.l.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1b68e9ad83c7836c735ac1e36d03968d9a6cd346b3a3666cc1ad35a1b366365ac738d8e5839a6d366073a33747036731ce31bc3c4738d9b0da6b586c366d35b06cda8da0369acd9a1d35b06e8f41b27334e8d9d0d69b31b4db0dc70399b1d46d98f1c6c0e66cd1cb9a0dac751a1d339c3b1c6366c6c6cd873359b0d66ac366e00
  decide +kernel
