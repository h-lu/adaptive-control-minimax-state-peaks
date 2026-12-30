module

public import PeakReview.Proofs.MixM4.Part0093

/-! Mixed root 4, leaves 1846948 through 1866393 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrllllrrlrrrrl : start.l.r.r.r.l.l.l.l.r.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrllllrrlrrrrrl : start.l.r.r.r.l.l.l.l.r.r.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1ad355b3235aa3a4b5b32d1ad996cc86d68db21358e6699ce3629ae4cd99b636186b335a61aae66589ac6ce2d9933671b4da19b4d8dc2c366c5b36266cd9c3399b36183569b32d991b61ad2ce66738d85b034356ad98c6b46d259b35b0b39b986c366d4355ccca4d60
  decide +kernel

theorem part_lrrrllllrrlrrrrrr : start.l.r.r.r.l.l.l.l.r.r.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6ce98e730da7383556ca9b4cd6c61b2b71b036536c66b8a74e4db18733a639cd0732d4d9b16cd88d65ca9b6335b181a63666c6cd8d86cd9b0d99b363606b9366ce0da6b981d353731c8e6cc76366c0d9cc6ccd366c6c072da4d68734ec68d9b1b66c1b36363583666c6cd8d86cd9c3666cd8d80d6cc67339c31d8d9b0d6ce1b36074d98dcc63a6cd87636700e6c6c60d9a6cdb06c6b89a6d4d9b1a369a6d36c0d6a6733a61b2b6c0e46b1b3730d9b60d8d9d13969a366e1ccd86b98d9b381b4db0d9b41cce98e69cd0d6a72d3666c0738d8c0
  decide +kernel

theorem part_lrrrllllrrlrrrrr : start.l.r.r.r.l.l.l.l.r.r.l.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.l.r.r.r.r.r (by decide +kernel) part_lrrrllllrrlrrrrrl part_lrrrllllrrlrrrrrr

theorem part_lrrrllllrrlrrrr : start.l.r.r.r.l.l.l.l.r.r.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.l.r.r.r.r (by decide +kernel) part_lrrrllllrrlrrrrl part_lrrrllllrrlrrrrr

theorem part_lrrrllllrrlrrr : start.l.r.r.r.l.l.l.l.r.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.l.r.r.r (by decide +kernel) part_lrrrllllrrlrrrl part_lrrrllllrrlrrrr

theorem part_lrrrllllrrlrr : start.l.r.r.r.l.l.l.l.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.l.r.r (by decide +kernel) part_lrrrllllrrlrrl part_lrrrllllrrlrrr

theorem part_lrrrllllrrlr : start.l.r.r.r.l.l.l.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.l.r (by decide +kernel) part_lrrrllllrrlrl part_lrrrllllrrlrr

theorem part_lrrrllllrrl : start.l.r.r.r.l.l.l.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.l (by decide +kernel) part_lrrrllllrrll part_lrrrllllrrlr

theorem part_lrrrllllrrrll : start.l.r.r.r.l.l.l.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1e7137331ad39b0d9c36b1b073a761b4d6ce06d386ace58d701b2b51b2b4d4e656d8a23cf30e339ccd1da67306ad0dad9c3a8d0d8d5ab35a8a7729d94510
  decide +kernel

theorem part_lrrrllllrrrlrlllll : start.l.r.r.r.l.l.l.l.r.r.r.l.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1d937360dd0d3731b638e61cd9b1b1b381d4ea0d9c696b1cd8d8b66c1b36363670d5ad0d9b1b361b6366c1cb66e01b334b58d999b386ad681aae664d6cd0d6a9ad80dae6c38d1ccb71b0e6ce1b46e383671b1b36366c1b6c39b0db61b6c03b31b3639c371d0e6c6d06d9b1cd8c359b361b363b1b06d35a36c6b3600d6e386cd8da3c7074d9b1d3b073a1b35636c0366c6c73869ad8e361b3639c366c36c719cce606cada8d95b6280
  decide +kernel

theorem part_lrrrllllrrrlrllllrl : start.l.r.r.r.l.l.l.l.r.r.r.l.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1ab6ad369b079d06b4e0e7519a78d9b1b361b3635b03d9a36d80eb3661d69ad81d4ecd00d9b1b361b36366c1b368e6e0d9b1b81b66c356cd8359ac6cda1b358e6c06cccd9366cc6cd839b1b1c9b8e6b0dc6e03a9d9a1b363670da4d6c6ccdb06b4d6806cd8cd9b1b0d8d9a366c6c9b36366c1ad3968366c69ad1b36364d96c06cd8d9b0d9b1b360e5b1cb0d9a6cd86cd8d9b06cda36c36c6c0d9b1b361b36366c1b8dd0f1b60d99cdc06d9b30d5b360d66b35a1b8d9b06d35b0d9ce00db1c6d8e19ac6cd8db0d9b1b0d66b06cd8d8d9b1b60d8d9a366c6cd86cd8d9b06d8ce63666c00
  decide +kernel

theorem part_lrrrllllrrrlrllllrr : start.l.r.r.r.l.l.l.l.r.r.r.l.r.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1e3669b361b34d9b03d9a36cd80dc9ae7073a8359a6cd39b06e34e5b074eb0d9b1a6cd8db01ad399a36ce340e9d86cd8d9b0d9b1b60756cd86b366c06d7386ce703d98ecd01cd8e70dc70d69b436b46ad6c1b3636366c6c0d66cc6cce6c1cd8e635b81d4eb4366c6cd86cd8e6c00dc6c6ce16b46cd8d9b0d9b1b60d9ccd0733371b0cd66d0d9b1b26cd8d9b06b58d6cd806b92d96cc4d6cc356ca6d81b3364b58e6c6c7363619b8d8d83671b385b346cd8e70d9b1b834e71b1b360365cb926d472d2d99b31356cd00
  decide +kernel

theorem part_lrrrllllrrrlrllllr : start.l.r.r.r.l.l.l.l.r.r.r.l.r.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.r.l.r.l.l.l.l.r (by decide +kernel) part_lrrrllllrrrlrllllrl part_lrrrllllrrrlrllllrr

theorem part_lrrrllllrrrlrllll : start.l.r.r.r.l.l.l.l.r.r.r.l.r.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.r.l.r.l.l.l.l (by decide +kernel) part_lrrrllllrrrlrlllll part_lrrrllllrrrlrllllr

theorem part_lrrrllllrrrlrlllrl : start.l.r.r.r.l.l.l.l.r.r.r.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1ccd9b0e67360ecc6b66c0e9b661ba0e9d986ce34d9b1cc1b66c6c9b36366c06d98eccd03b361d9b06b66c399b3606b670d9b360f31d981d98db30d9ce1cb83c6cd8d9b0d9b1b3603a747363639c6c1b66c6cd86cd8d9b0037456cd8d8dc4dc6cd86cec37036d389ab9c74db06d380d5b27507598ece34334dc6cd86cdb0e7606e370d99b1b6c06e333b1d86ce9d80e71b1b2763b30e9d806ccd371b0d9b1b31ba3703ce8d8d1b673a1ce3800
  decide +kernel

theorem part_lrrrllllrrrlrlllrrl : start.l.r.r.r.l.l.l.l.r.r.r.l.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b33371b360d9c69b8dc0eca766720ece346d9b1b306e0eccd1b66cc1b35c366d0d9b86cd81d9b361b361b398d9b01e5366c6ce741b636c0eccd1b36366c366d80e7619b2763a3b1d81b3639d18ec761d8ec00d9ac6e3706cd9b0dc6e06d9b1b30d5b366c06b71b360d99b360f29d9981d9c8db360d9b1b361b3635b036ce70d9b0d9b86cd80eccc76686cdc366c366c6cd81e71d368d86e369c1ce36738359b3800
  decide +kernel

theorem part_lrrrllllrrrlrlllrrr : start.l.r.r.r.l.l.l.l.r.r.r.l.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x7b31b9b06e1e8c3cc6cd86d8d9b0736c6d1d36c0e9ce8e701dc6c3a6cd83666cd86cd8d9b01b38b671366c6d836c6c6d8db073639c1b63636c6d839c6e0399b1b361b362db06b6c6b0d9b61b360d5b636c1cd8e70035d6c3ad83a9d983a9d98706b6366c366c6ce0ea738e70798dc6c0e9b361d8d9b06cd8e6c366c6ce0365729b31cda362d9cc371b16d81b38b664db1b0d99b4db0738e707339c371b800
  decide +kernel

theorem part_lrrrllllrrrlrlllrr : start.l.r.r.r.l.l.l.l.r.r.r.l.r.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.r.l.r.l.l.l.r.r (by decide +kernel) part_lrrrllllrrrlrlllrrl part_lrrrllllrrrlrlllrrr

theorem part_lrrrllllrrrlrlllr : start.l.r.r.r.l.l.l.l.r.r.r.l.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.r.l.r.l.l.l.r (by decide +kernel) part_lrrrllllrrrlrlllrl part_lrrrllllrrrlrlllrr

theorem part_lrrrllllrrrlrlll : start.l.r.r.r.l.l.l.l.r.r.r.l.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.r.l.r.l.l.l (by decide +kernel) part_lrrrllllrrrlrllll part_lrrrllllrrrlrlllr

theorem part_lrrrllllrrrlrllr : start.l.r.r.r.l.l.l.l.r.r.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1b38e4d9b1b38356c9accdc6c0e5b2790db26ce347369b1b2139d1ce39c39c7381d9b1b1b361b36366c06cce6c3671ce0d6ce1ab66cd806d98d7360e750d9b1ce1ad336c1b8e35c3a71b0e71ce1ae35d00db31b6363987366c6c6cd803a9dc66866738d8dc4d66c89b66c6cc35b8d9b0370e9d9463b29b36366c36c6c1d99b2366c6cd86cdb01ce3371399b0d9b1ce31ce39c06cd8d8d6d1b837199ccd8035b31d1a6d4f289b9590ead8786c6b53a89b38d2d6366c6c6cd86ad60d5c6cae50d66ab11b59366c6c6cd86d8da3986d98d9b1b1b3606ad94db2872b4d95a884
  decide +kernel

theorem part_lrrrllllrrrlrll : start.l.r.r.r.l.l.l.l.r.r.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.r.l.r.l.l (by decide +kernel) part_lrrrllllrrrlrlll part_lrrrllllrrrlrllr

theorem part_lrrrllllrrrlrlr : start.l.r.r.r.l.l.l.l.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6bd3336198
  decide +kernel

theorem part_lrrrllllrrrlrl : start.l.r.r.r.l.l.l.l.r.r.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.r.l.r.l (by decide +kernel) part_lrrrllllrrrlrll part_lrrrllllrrrlrlr

theorem part_lrrrllllrrrlrrlll : start.l.r.r.r.l.l.l.l.r.r.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1d68d6b1ab4d6836375a1b0d9a6cd839c6c6e346cd8d9c0d6c6c9b8e1d8f30e71ce1b39c074ec359b360f1b34d9b01b2d9a3666cc66d360d5b1b33681b33670d6c786ce70dc0f19b3874ec366c6cd80f2c9d9cb06ad68d9a6c99cd3601b2e5c93596ad988d69c36c6d8738356c9b2e5c91d35a1cec39c03a5b53721b36a1b1b331b4e3586d68e9b360eb4767303ac7a0d5b1b363686b36835726cad991cb6646d31ad8e3a700
  decide +kernel

theorem part_lrrrllllrrrlrrllr : start.l.r.r.r.l.l.l.l.r.r.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1d9a3d3b03c635a7671c875c3b4d680e9f18763e81e68da75980d6c9b61b2cd696c1ad38d69d06ad9365ad23a6b439c7380d5d6c6cd83d8ec0f1e1ba074ec333b38e475b1b36075b1ad83d3b006ccd98b636c6b61b36366c0ec6b61b33874e8d9b1b3603596c6ce3662d9872e4b6366c6cd85b380e5c96c6cd8d9b0e706ccd98b63b1ad86cd8e06cb5a4db30d96c6ccd98b98035d8ee0d86ccceb879b0763e01b2cda5b0e59b5835b26d8738365b26d86cb396c1ad3a35b27601d4f4ec330dd1b363661d9b1b36075b0eb36681ab64b635a6cd86ce0d59cd41d8db0e70f46cd8d9b03c6cce61d9b1b36035a5b1b363670b661b2d92d8e9ad873800
  decide +kernel

theorem part_lrrrllllrrrlrrll : start.l.r.r.r.l.l.l.l.r.r.r.l.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.r.l.r.r.l.l (by decide +kernel) part_lrrrllllrrrlrrlll part_lrrrllllrrrlrrllr

theorem part_lrrrllllrrrlrrlr : start.l.r.r.r.l.l.l.l.r.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6e8cce744ee1c7a31ccd9c36b4d9b03a780d969ab5a3986ad87389b2cd696c3659b36360d69d1b4e03d326bd1ec1d3a874c1d3b0d66cd0dd1ccd39c730369d983566cd384d6c6cd86cce1d3cc39c6c6cd81d3b0d9a6ce0dce398e71b01cb92d8e71cc738d87383559ccd3600dcc9acda370d91ba9e6686b46b368835a6ad46d869b26b351ad3668e9b3360e9d4359ab84d6a9b46d3a1b884
  decide +kernel

theorem part_lrrrllllrrrlrrl : start.l.r.r.r.l.l.l.l.r.r.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.r.l.r.r.l (by decide +kernel) part_lrrrllllrrrlrrll part_lrrrllllrrrlrrlr

theorem part_lrrrllllrrrlrrr : start.l.r.r.r.l.l.l.l.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6bad1d73884d9d9b1b366c0ecec79c18de3903d87b00
  decide +kernel

theorem part_lrrrllllrrrlrr : start.l.r.r.r.l.l.l.l.r.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.r.l.r.r (by decide +kernel) part_lrrrllllrrrlrrl part_lrrrllllrrrlrrr

theorem part_lrrrllllrrrlr : start.l.r.r.r.l.l.l.l.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.r.l.r (by decide +kernel) part_lrrrllllrrrlrl part_lrrrllllrrrlrr

theorem part_lrrrllllrrrl : start.l.r.r.r.l.l.l.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.r.l (by decide +kernel) part_lrrrllllrrrll part_lrrrllllrrrlr

theorem part_lrrrllllrrrrl : start.l.r.r.r.l.l.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x7a64db71e18d738e7437183a7643438
  decide +kernel

theorem part_lrrrllllrrrrrl : start.l.r.r.r.l.l.l.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1d75d8b0cc4dadb361ad9b1b074ecc1d3b30c374666cce6cd8359b1ce0dad361ab66c6c0db386b5a6c1d3b300e79d61983575d4c70c0
  decide +kernel

theorem part_lrrrllllrrrrrr : start.l.r.r.r.l.l.l.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6ea3339b61ba19d3ac2738ec6d839d1c37466cccd9b1b36075a3ab66806b5a744f4667663b0db31ad9b03a6b986e806b9c4ea0d74d6c374361ba333b1d1b635b07635b0dd01d3e8cc1cec8c7d14ec74763b0738ec6b606acd58e9b1ad8d0e66b1d8e6c035e38d361acd58f31d360e9d1d8ec0d5a9b2b39586acd4e9b1acb00f31ad9c1ba1e8c766c3a6cd83ccd8766c0ecd87661b6635b3601d9b0ecc3731ad9c0ec6b61ba0e76619b363636c6c6cd81d9b0e9b360ecd8766c00e761e1a763b0ec760e71cdb01ce3b1ad839b61e0f4673366c6c1d8e3b1d806bb1ad9873a1e30f466758ec36cc6b66c0ec6b661ce800
  decide +kernel

theorem part_lrrrllllrrrrr : start.l.r.r.r.l.l.l.l.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.r.r.r (by decide +kernel) part_lrrrllllrrrrrl part_lrrrllllrrrrrr

theorem part_lrrrllllrrrr : start.l.r.r.r.l.l.l.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.r.r (by decide +kernel) part_lrrrllllrrrrl part_lrrrllllrrrrr

theorem part_lrrrllllrrr : start.l.r.r.r.l.l.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.r (by decide +kernel) part_lrrrllllrrrl part_lrrrllllrrrr

theorem part_lrrrllllrr : start.l.r.r.r.l.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r (by decide +kernel) part_lrrrllllrrl part_lrrrllllrrr

theorem part_lrrrllllr : start.l.r.r.r.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r (by decide +kernel) part_lrrrllllrl part_lrrrllllrr

theorem part_lrrrllll : start.l.r.r.r.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l (by decide +kernel) part_lrrrlllll part_lrrrllllr

theorem part_lrrrlllrllllll : start.l.r.r.r.l.l.l.r.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360e4d9b1b361b36366c1359b31b33668789acd63666cd0e435a73639b06ce6366b3661b3606b4d8db1c9b8c6cd06d366c36c1ad363669b0d66c6cb535a0db470738cdc6e1b0d9cc6cf1e0369b361d83999e3c346cd8d9ce06da380d9b1b361ad8d9b05b36366c39ad826cd8d9b0d9b1b360b66c6cd86b366c11acd8e65a9cb4366c6b4d60cd9b1ad3586cd8d69b04d9b1ad361b36359b0726cd8d9b0d9b1b36082d9b1b361b36366c16cd8d9b0d9ad826cd63666cc2d66b1ad9846b3635a6c366c6b4d839366c6b361b36366c1a3666cc6cd366c1b631b33663669b360e41cd6c3c2f14d9b346d85b6388d9b1b4d86b6366c16b6366c36b426cd8d9b0d9b1b360b669b361b366c104
  decide +kernel

theorem part_lrrrlllrlllllrl : start.l.r.r.r.l.l.l.r.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1ad935a2d9c5366c6cd86d366c16d35b0da235b16b3958e86cb5b1172da4d7226ad35a371c672a6ce33990d66d1ab4d5a0e4d66c6b4d5a1b2d6910e559b4cb946d8e2b654d96b626b645ae4e882
  decide +kernel

theorem part_lrrrlllrlllllrrl : start.l.r.r.r.l.l.l.r.l.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlllrlllllrrrl : start.l.r.r.r.l.l.l.r.l.l.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6b64e8b665366c6b4d8735b05b4d9b0e88d9b19acd63a1b2d6c45b4d9b0db0c9ad35a3956a9b38b990d66b46b4d682d69ad1ad35a1b2d6910
  decide +kernel

theorem part_lrrrlllrlllllrrrr : start.l.r.r.r.l.l.l.r.l.l.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6b4d5a3956a6ce2e64359ac6b4d682d66b1ad35a1ad9135a6b1ce2e64d686d363569ac1a6cd8d5a6b0d9b1ad3608db1c56cca6cd9b0d6b0ce6c6e186cd8d9b0d9ad82cd9b361b616366c6cd86cd8d9b066cd8d9b0d69b360c1aad3956a8db1c572a6cd9a362b6c7141b31cab4e55aa36c715ca9b4d9b0e6d0cdb1c50d9b19ace568e8391ad8db0e4db1b18f1a6e30d9b1b336686cd86b358d9b3431d8db1c36c7303671732732d46cd9b0d6b0cd6b1b618d6c6d866d8d8c0d7270da719cc9b2d46cd98d6b0cd6b1b618db1cc6d8d06b4d68db1b172a6ce339906d20
  decide +kernel

theorem part_lrrrlllrlllllrrr : start.l.r.r.r.l.l.l.r.l.l.l.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.l.l.l.l.r.r.r (by decide +kernel) part_lrrrlllrlllllrrrl part_lrrrlllrlllllrrrr

theorem part_lrrrlllrlllllrr : start.l.r.r.r.l.l.l.r.l.l.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.l.l.l.l.r.r (by decide +kernel) part_lrrrlllrlllllrrl part_lrrrlllrlllllrrr

theorem part_lrrrlllrlllllr : start.l.r.r.r.l.l.l.r.l.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.l.l.l.l.r (by decide +kernel) part_lrrrlllrlllllrl part_lrrrlllrlllllrr

theorem part_lrrrlllrlllll : start.l.r.r.r.l.l.l.r.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.l.l.l.l (by decide +kernel) part_lrrrlllrllllll part_lrrrlllrlllllr

theorem part_lrrrlllrllllr : start.l.r.r.r.l.l.l.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1b632e5369ad8785b8a35b1acda1ae45adb0e89b36366c35b1b360b5b1b361cda10da72b36d197282d6ac6d2b4e6b4717286da135a6cd8735a16d68e26cdb0b66c46cd8d9b0d9b1b360b66c6cd86d366c135b1b336616b4d9b30872b3671728da6cd86e16da326b366c36b0b6c7105cace65a366cd86da16d8e26b4da2da710d6c72b395a08
  decide +kernel

theorem part_lrrrlllrllll : start.l.r.r.r.l.l.l.r.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.l.l.l (by decide +kernel) part_lrrrlllrlllll part_lrrrlllrllllr

theorem part_lrrrlllrlllrlll : start.l.r.r.r.l.l.l.r.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6b358dc6738c36b470d66cc6ccd9872366c6cd86b51ad9b0d6a0d99ce31b639b0d8d9ad86cd9b06c1ad366c39ad0738ce786366c6cd8d9b0d8366d1d81b36366c359b1ad360d9b1b361aad50366738c6cd8d9b06d31b33668d9b1b360e46cd6c39366b611b8db0d36c6d86c367386ce70356b49b43669b639b0d86cd8d9b06b64e0d6a6cce661b5386b53666cc3902
  decide +kernel

theorem part_lrrrlllrlllrllrl : start.l.r.r.r.l.l.l.r.l.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlllrlllrllrrl : start.l.r.r.r.l.l.l.r.l.l.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x738ce71a366c6ce70366cd86d839c66cdc346cd8d9ce06da3836c6b3661d89b6359b30e439b61cd6c1b1b366b0d9b35839c1b4db1b60d99b346c6ccd9a361b366b0d9b3601b358d69ad0d9b3606cdb0d9b0d8d9b3586d359ac1ce0d69b636c1ad366d86cd80da6b3586da06e2dc4d6366cd45ad689ac39b1b61b16d8db30db1b0e70c39c65b63b0c9b8f0d2e6c7361a40
  decide +kernel

theorem part_lrrrlllrlllrllrrr : start.l.r.r.r.l.l.l.r.l.l.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6cb7135a39b45cda272e436c6d86c5b36c366c3630e7196d8db0d89b8db0d2e6c7361b10d9b1acd86cd8d69b06cd8d9b0d9b1b36036c6b36616d8d66cc26d8b711b3358d9a6cd0cd66b1b34d9a136c5b621b358d99b34366b1b660dc6e0e3666cd1b36366c16ccd9a366c6cd826b4d66cc2d66b366106cd9b0b66cd84e5c8d69b336616b4d99b309d2e90db1b661b6361ce19acd98d9a6cd8359b31b0db1b60d81acd8d66c39726c72e4d8366c6cd86b4d8d69b00
  decide +kernel

theorem part_lrrrlllrlllrllrr : start.l.r.r.r.l.l.l.r.l.l.l.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.l.l.r.l.l.r.r (by decide +kernel) part_lrrrlllrlllrllrrl part_lrrrlllrlllrllrrr

theorem part_lrrrlllrlllrllr : start.l.r.r.r.l.l.l.r.l.l.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.l.l.r.l.l.r (by decide +kernel) part_lrrrlllrlllrllrl part_lrrrlllrlllrllrr

theorem part_lrrrlllrlllrll : start.l.r.r.r.l.l.l.r.l.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.l.l.r.l.l (by decide +kernel) part_lrrrlllrlllrlll part_lrrrlllrlllrllr

theorem part_lrrrlllrlllrlrll : start.l.r.r.r.l.l.l.r.l.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlllrlllrlrlrl : start.l.r.r.r.l.l.l.r.l.l.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1ad358e55a733350d9ac6b4d6834d9ac6b35a1ad91359b1ccd361b36359ac1d26cd8d66c366c6cd83436c6c672a6cdb0cd9c61ad35a366b60ce6c6e18d9b361b361b8e6c3072ad36716a36c715ca9b35a36c336c6c60729aad39968d9c572a6d8d8cd9c60da5acd58e0d1ce6371a363b1b4e1b63986b358d8db31b036719ca6b46cdb0cd9b18e7273035c9b436669b46e398dc639a1ad358e719a9ccd06d380
  decide +kernel

theorem part_lrrrlllrlllrlrlrr : start.l.r.r.r.l.l.l.r.l.l.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1b8d364e68ec6ce1b631e6398395a72d1b36339c639c9b303664d66b1b8cd4e686b363569ab41a366c6cd86c6cd6c366d8361b4d8da6d8db01ad935a1b398d9ce0d9b1b4d835a6d03b1b386d8d1ad358db360d69ad1b41d366c36c730d66c6cd8d9b06b358d9b1b3601b366c3670dc6e18ec6e386d8e60d6cd86cd86cd9b0c74e6d1ce0db1b8d806d8d89d8cdc63cc730ec731b631b670e60d9c672a6d8e4d986cdc3366c636c6cd86d8c0d9c46d359ac366c6b3660e70d9b33586ce3666cc1ce0da731b35b0d9b606cd366c36366c6cd86d0d9b361b366b00d96d49ad90d9b1b1b8d86cdb06cd8d66b439c6d6836c6d81b4d3639cc7346b4db30d9b1b01ae4d680
  decide +kernel

theorem part_lrrrlllrlllrlrlr : start.l.r.r.r.l.l.l.r.l.l.l.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.l.l.r.l.r.l.r (by decide +kernel) part_lrrrlllrlllrlrlrl part_lrrrlllrlllrlrlrr

theorem part_lrrrlllrlllrlrl : start.l.r.r.r.l.l.l.r.l.l.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.l.l.r.l.r.l (by decide +kernel) part_lrrrlllrlllrlrll part_lrrrlllrlllrlrlr

theorem part_lrrrlllrlllrlrrl : start.l.r.r.r.l.l.l.r.l.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlllrlllrlrrrlll : start.l.r.r.r.l.l.l.r.l.l.l.r.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d8db361b0d9b3586cd66cc0d9b1b361b36366c1b36366c35a1b63666cc366c6ccd980ec6d8e1b63986cd875a366b46d835b361b638366c6cd86c6d9b0d80d6c5cad39589b2db10e727346b636cc366c6c1cda70ec730d9b1b33661b358d99b301b68e6366c68d9a36b46d68d86cd9b0d9c1ce639a06cb6c4d720
  decide +kernel

theorem part_lrrrlllrlllrlrrrllr : start.l.r.r.r.l.l.l.r.l.l.l.r.l.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1b34d9a6cd0d9b0d66b1b36366c1b360ec6cd9b0db06d9b0db1b0359b3639c61b36366c361b336366c6cd8366c1d68d9b1b361b366c0dacd61b366c35ac0366c6cd86b4d9b066b4d9b0d9ad0c6cd8d99b30d9b0d99b31b366c186cd8d9b0d9b1b360d6366c6cd86cd8d9b068d69b33661b4d86ccd6366c6cd8369b00e5b26b43666cc6d366c19b36639b0c6b66c36b46c366cd86ce06ccd6366c6cd8366c3669ad1b36366c18db346cd8d9b0d86b359ac36b61b01b368db0cd994d9ac6d866d8d8c366c6cd86b4d9b066cd9b0db0a6ccd98d9b1b360d4d66cd1b35b0606b4da0
  decide +kernel

theorem part_lrrrlllrlllrlrrrll : start.l.r.r.r.l.l.l.r.l.l.l.r.l.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.l.l.r.l.r.r.r.l.l (by decide +kernel) part_lrrrlllrlllrlrrrlll part_lrrrlllrlllrlrrrllr

theorem part_lrrrlllrlllrlrrrlr : start.l.r.r.r.l.l.l.r.l.l.l.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6cd8db0e6371c636c726d8c359ac6b4d9a1b361b358d9b431b636c70dad1b380d9c5a9b38b991b35a36c336c6c6366c6d8731b6363035a70e65a9b38cd4736370cd9c6366d8731b36341ad35a3956a6ce33941b4c35a6c6ce4d9b361b36072d4d8db1a6e31b41ad93686b4d8d9cc6c35a6c6e2e64d68369c0
  decide +kernel

theorem part_lrrrlllrlllrlrrrl : start.l.r.r.r.l.l.l.r.l.l.l.r.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.l.l.r.l.r.r.r.l (by decide +kernel) part_lrrrlllrlllrlrrrll part_lrrrlllrlllrlrrrlr

theorem part_lrrrlllrlllrlrrrrll : start.l.r.r.r.l.l.l.r.l.l.l.r.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1b363666cc366c6ccd9839b835a6ccd9a1b363669b341cec0d9b1b361b66c1b36366c3686cd66b0db1acd981b36366c366c6cd8366c6cd86cd8d9b0366c6ccd986cd8d99b300d59aad1cab536c715b3286cd6359aad0366b1b336686b3663669b341b636c1acd8d9a6cd8359b1b36366c0db1cda07393c635b1b33661b3636cc0d9b1b361ad1b36366c35a1b358d99b30d9ac6ccd9a01b36366ad0d720
  decide +kernel
