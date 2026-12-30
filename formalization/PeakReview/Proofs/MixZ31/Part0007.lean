module

public import PeakReview.Proofs.MixZ31.Part0006

/-! Mixed root zero, proposed leaf ranks 28568744 through 28590819. Every instruction is checked by kernel reduction. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M0

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrrlrrrrrlrlrlllrrl : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1ec71ce0d9b1b36366c0f638e706cd8ec761cec03ad35a1d69ad0735a6b439ad35a03ccd366c1e6731ce39c075b0eb60ead68756b40356ccd8d9b06ae71b1cd8db01cd69ad0dad35a0d6c6b4d721ad8d69ad01d9c6cc3d8e39c0eb358766b06d69b2d0dad35a00da746cc738b586cd8cd9b21ad35a39c6366c5b30d9c6e19ad368d981ccd9365a366c5b3435a6c6c9b362d986cd8ba71b203d38e61b363b1d873b01e71b0d9b1ce8e701d8ec39d35a1cd81e6731ce39c0f33639c7380ed8761dad0ec06ae66c738e70356ccdc6e0374e866b635a6b4366c0f63b0e707a71ce0766c3b0dad35a1ba6b401ce39c4db0d69b33435a6b46cd89b369c1b334e9d19b30366a6c6ad686b36366936730d99a6ccd00
  decide +kernel

theorem part_lrrrrlrrrrrlrlrlllrrr : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x7b1d9b078ed80f68ec0f58ecd83a76701eb475a0369ce3646ccd4e999b306ce6368d9b19b31ad35a34e9d181b399a355b3350d69b333535a666cc03cec3c1f1c1e4f63a06ad9a5cc8ea366cb591b33366683aa5b4e8ea80
  decide +kernel

theorem part_lrrrrlrrrrrlrlrlllrr : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.r.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.r.l.l.l.r.r (by decide +kernel) part_lrrrrlrrrrrlrlrlllrrl part_lrrrrlrrrrrlrlrlllrrr

theorem part_lrrrrlrrrrrlrlrlllr : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.r.l.l.l.r (by decide +kernel) part_lrrrrlrrrrrlrlrlllrl part_lrrrrlrrrrrlrlrlllrr

theorem part_lrrrrlrrrrrlrlrlll : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.r.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.r.l.l.l (by decide +kernel) part_lrrrrlrrrrrlrlrllll part_lrrrrlrrrrrlrlrlllr

theorem part_lrrrrlrrrrrlrlrllrll : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1cbb13b471d66b0e0d9ad0e71d3875c8f0eccd98781b35cc0d9b1c6c6b4d68e6c1b4cd8d9b19b06b6335b0d66b1b60d971b4cd81b36363635a6b46d360d9b1c66cd8d8d0d9b1c6cc6b358d9cc1b4cd366c71b00d9cc6cd86cd5ad0db03b45d89d99b30e3b33661c1b3978874e3a70ecd8d9b078766c6cd83c0d9da33b4606b4d68d9b0da6b466cd0d69ad1cd86b4d68e6c0d69ad1cd706b6358ce6c1acd68db0d69ad1b6035a6b46d8d86d362d986b4d68d98d69ad1b306b4d636730d9a66cd835a6b47361ad35a366c01b3635b0d9b1ad80
  decide +kernel

theorem part_lrrrrlrrrrrlrlrllrlr : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1b36366c3669b39c1cda6c1acd8d9ce0d66b1b3981aecd83766c0d9b1b6c1b3639b3601ad69b0dad360d9b1b6361b3635b1b03b6686dce06cd39b30d9b1b4e700366c6cd86d8ec0d9b1b361cd9b0e730d666d361b34cd9839e61cec1b39b38366736036d31cd986cd9b1b0d66cc1b6c36d0e6b4e61cd9b006d8d9b0db1d80
  decide +kernel

theorem part_lrrrrlrrrrrlrlrllrl : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.r.l.l.r.l (by decide +kernel) part_lrrrrlrrrrrlrlrllrll part_lrrrrlrrrrrlrlrllrlr

theorem part_lrrrrlrrrrrlrlrllrrl : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1ae6366c6cd8366c73c0d9b346d8db0da5b506ce6366c6cd80
  decide +kernel

theorem part_lrrrrlrrrrrlrlrllrrrll : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.r.l.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1e67383cce60da6cd8d9b06d366c6cd80f1c78e0ecd87666cc1d9b0ecd3660738e703d8e3b1c1e71ce06b6369b46d3b035b1b3636780763c36c6d81d9cc3ce3c703b39879c74e03b1d8763c035a6b46cd89ccda706ccd37466cc1ad35a39c7384d9b1ad35a0d99b31b53636606d3a366c4d9b0d99a6ccd0d69ad1b8d89ce35a6d06e8cd98d69ad19b300
  decide +kernel

theorem part_lrrrrlrrrrrlrlrllrrrlr : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.r.l.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x799d383d8cec70369ad35a1b4d9b1b3603c7878f03b361e66ce0766c3b33981ce39c0f638ec707b1c763c06b635a6b435b1b4d8da74076b0ed60db5a1b6a0766730ece703b398766c6cd80ec761d8ec035a6b46cc6b4d68d98738e335a6d1b306b4d68e68d69ad1b34366c669ad35a3981ad368d98d69ad1b30e66c674e36435a6b46cc6b4d68d986cd8d8cd69ad1b300
  decide +kernel

theorem part_lrrrrlrrrrrlrlrllrrrl : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.r.l.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.r.l.l.r.r.r.l (by decide +kernel) part_lrrrrlrrrrrlrlrllrrrll part_lrrrrlrrrrrlrlrllrrrlr

theorem part_lrrrrlrrrrrlrlrllrrrr : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.r.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x7668ecd0ec760ec3a9d478ec39d81e703596cd26b4d68d69ad074e8cd98d69ad1a6cc1b366359ac6b4d6835ac6c6cc6ad68d8dd1a06b5366c6b4d683a666cc6b4e8cd98399b3635a6c1acd634dc635a6b46c6b4d68c03b347661d8f07474e8e71ce0f381b34b664dc6e16e36235a6ccd0d666cc738e70b9c73846ccd3666c0d5a6cd8b66c46ad686cd8e66c5ccd88d99a6ccd00
  decide +kernel

theorem part_lrrrrlrrrrrlrlrllrrr : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.r.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.r.l.l.r.r.r (by decide +kernel) part_lrrrrlrrrrrlrlrllrrrl part_lrrrrlrrrrrlrlrllrrrr

theorem part_lrrrrlrrrrrlrlrllrr : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.r.l.l.r.r (by decide +kernel) part_lrrrrlrrrrrlrlrllrrl part_lrrrrlrrrrrlrlrllrrr

theorem part_lrrrrlrrrrrlrlrllr : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.r.l.l.r (by decide +kernel) part_lrrrrlrrrrrlrlrllrl part_lrrrrlrrrrrlrlrllrr

theorem part_lrrrrlrrrrrlrlrll : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.r.l.l (by decide +kernel) part_lrrrrlrrrrrlrlrlll part_lrrrrlrrrrrlrlrllr

theorem part_lrrrrlrrrrrlrlrlr : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x7b2d8765b04
  decide +kernel

theorem part_lrrrrlrrrrrlrlrl : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.r.l (by decide +kernel) part_lrrrrlrrrrrlrlrll part_lrrrrlrrrrrlrlrlr

theorem part_lrrrrlrrrrrlrlrrlll : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1b3c635b46ad646b8d686ba35c8dc6b40d9dc31b58db30d9a69b363660d9b86b34d9a6c0e9b51ad3666a1ce369b40367339c1b8739e1cf037381b2d4d6c8d6a6d0d5a6b646b4d6c81e3cb439c73c0d9b839d1d8ed0ec7681ce703665ad358d986cd8b6646ab59b1b0da5b286cb668d9a5b2356cd1b2d900e6cce61cd9b1b381ad366c6cb90d6a6cd8d96c80
  decide +kernel

theorem part_lrrrrlrrrrrlrlrrllrl : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6b9366c6cd839731b36366c0d9b31b62d8d96c86cd9b0db16c6cb640
  decide +kernel

theorem part_lrrrrlrrrrrlrlrrllrrl : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x76363ccd1ad360ead4756b41b68dab5a039b5878ec39d80e69d3586d69ad0dad35a0e6b3586cd69ad01ba3b475a8763b500d9b16b49acb66c46b4b64d96cd886cb9356cc8d5c9ab5903b33986ce6366c1d9b1b30d9b1b36366c075a6b43ad35a0e6b4d68735a6b406d66c37334d9b03b475a1d8ed407998d69ac3b3361b39366c0dad35a1cd69ad06d35a6b435b1ad397203b34759cc1d6b0eb35836ad686d69ad006ccd8b5a6d1b30d6c5b3630d6696b4d68d986b2d99b18365b3351b2d691b2d99a8d96b480
  decide +kernel

theorem part_lrrrrlrrrrrlrlrrllrrr : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1ed1d6875a3b3603cf03d63ad0ecd8759b01ec76c03669b363646cb6691ad36668d96cc86d3668e5b239b46b640f5a3b43b358766c07b1da07ad1d68759b0eb3580f6c3cd806ad98d5b30d69ad1b26cd8b660d6cc6d9986b4d8d936696cc0da9ad46cd36696a1b4db23669ab500
  decide +kernel

theorem part_lrrrrlrrrrrlrlrrllrr : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.r.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.r.r.l.l.r.r (by decide +kernel) part_lrrrrlrrrrrlrlrrllrrl part_lrrrrlrrrrrlrlrrllrrr

theorem part_lrrrrlrrrrrlrlrrllr : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.r.r.l.l.r (by decide +kernel) part_lrrrrlrrrrrlrlrrllrl part_lrrrrlrrrrrlrlrrllrr

theorem part_lrrrrlrrrrrlrlrrll : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.r.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.r.r.l.l (by decide +kernel) part_lrrrrlrrrrrlrlrrlll part_lrrrrlrrrrrlrlrrllr

theorem part_lrrrrlrrrrrlrlrrlrl : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d6c66b46cb66c61ad8d6c86cd8b98da5b36235b1cb690366c6c763b0366c6cd86ccdac3669cd9b035a66c6cd8e366c0dd86bad81ad8e5b36036d1ada7306b38cd9a6d1cc1e3760d66cd806cd8e63b1d80d69b46cd86b4d6c366d06b64d8da70d6b49b46e4e06ce70db0db86d81ad36738366b4366c6e3c781b35a0d9b19ad8cd86cb66c61b2d96c35b486cd8b66c6c635a5b36235a5b4cc72d6c40d9ce1b61b6d0db00
  decide +kernel

theorem part_lrrrrlrrrrrlrlrrlrrl : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6b64d69ad1b1b8b60d96cc6d4da8da9b0366cc6b4d68d9b0d9b19d3681b36635a6b46d3686cd8cd69ad00
  decide +kernel

theorem part_lrrrrlrrrrrlrlrrlrrrl : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1ceb60d6c783c761e3b036731ce3703b1d9a1b3636d0768ead43b1d681ae639e1cf00d9b16cd8c6b5b11b2d9b18db21b362d9b1365b36235a5b3626b5a40ecd687669b3606db0da6cd81d8ec3c781d8ec3cb9875b039c7381d71b30ecd8d98369b361ad8d9b03ab58756b06d6b436d680eb4761e668ecd81d8ec3b1d806cd8e3366c6c6366c66cd8c36c669b3638d86cd8cd9b183671b466ce370c6cd8b66c61b34d8cd9b1b1a366c5b36300
  decide +kernel

theorem part_lrrrrlrrrrrlrlrrlrrrr : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x73b0ec760e371e3b0f1da0770366c6c66cd8da361b362d9b1b186b4ccd9a71b30d9b16b63341acd8b669b3468d9b16ccda23596b6346cd8b59c40eb1d9a1d8ec1d874e8f1da1e3b40f381ad35a36c6c35a6b46e30d9b1b1b1ad35a3660d9b1b3986cd8da6c1b3638d8d69ad1b360366c6cd8c6cd8d9c61b3635b0cd69ad1ce306cd8d69a366c6cd8d8366c6c69ad35a36c6c00
  decide +kernel

theorem part_lrrrrlrrrrrlrlrrlrrr : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.r.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.r.r.l.r.r.r (by decide +kernel) part_lrrrrlrrrrrlrlrrlrrrl part_lrrrrlrrrrrlrlrrlrrrr

theorem part_lrrrrlrrrrrlrlrrlrr : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.r.r.l.r.r (by decide +kernel) part_lrrrrlrrrrrlrlrrlrrl part_lrrrrlrrrrrlrlrrlrrr

theorem part_lrrrrlrrrrrlrlrrlr : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.r.r.l.r (by decide +kernel) part_lrrrrlrrrrrlrlrrlrl part_lrrrrlrrrrrlrlrrlrr

theorem part_lrrrrlrrrrrlrlrrl : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.r.r.l (by decide +kernel) part_lrrrrlrrrrrlrlrrll part_lrrrrlrrrrrlrlrrlr

theorem part_lrrrrlrrrrrlrlrrr : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x7b2d8765b04
  decide +kernel

theorem part_lrrrrlrrrrrlrlrr : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.r.r (by decide +kernel) part_lrrrrlrrrrrlrlrrl part_lrrrrlrrrrrlrlrrr

theorem part_lrrrrlrrrrrlrlr : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.r (by decide +kernel) part_lrrrrlrrrrrlrlrl part_lrrrrlrrrrrlrlrr

theorem part_lrrrrlrrrrrlrl : start.l.r.r.r.r.l.r.r.r.r.r.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.r.l.r.l (by decide +kernel) part_lrrrrlrrrrrlrll part_lrrrrlrrrrrlrlr

theorem part_lrrrrlrrrrrlrr : start.l.r.r.r.r.l.r.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1bb71c6e381c7ac30
  decide +kernel

theorem part_lrrrrlrrrrrlr : start.l.r.r.r.r.l.r.r.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.r.l.r (by decide +kernel) part_lrrrrlrrrrrlrl part_lrrrrlrrrrrlrr

theorem part_lrrrrlrrrrrl : start.l.r.r.r.r.l.r.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.r.l (by decide +kernel) part_lrrrrlrrrrrll part_lrrrrlrrrrrlr

theorem part_lrrrrlrrrrrrlllll : start.l.r.r.r.r.l.r.r.r.r.r.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x7939726d38e60d9b1acd61b366c1d3a3c760d69b360365b36386d393b0e69c366c6cc6da1b4d3b01cce4d6730d69b360f2791e63cc1cb9399cc03ccc6da35ad83b361b683d1b687a3c0d6a6d91b3636c36731b3606da36d836c6da01ab66639726cce43999b31d338da6986cd6366cc1b636c35b1b331ad36660d66b1cce3998035cc6cdc39e8369b46d81e59cce0d69b361b361cb93668d69ad01e9c6e869cdb0f46e0d9b680d7346cd8dcc3a6b46e8366c6e3706d8e6c00
  decide +kernel

theorem part_lrrrrlrrrrrrllllr : start.l.r.r.r.r.l.r.r.r.r.r.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1ed1d687a3d06e3741b38d69b1b36366c0e6c75b0ed00f2ce5c86cd8dc6e0e6c78f036731ad8d706cd36c6d803ba333c6e86e1d35b0e074f1b686f074cf06da35b60dc6b683c6da1e8dc00d99b36361b94dc7a19b370e7a01d4d5bc3743980
  decide +kernel

theorem part_lrrrrlrrrrrrllll : start.l.r.r.r.r.l.r.r.r.r.r.r.l.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.r.r.l.l.l.l (by decide +kernel) part_lrrrrlrrrrrrlllll part_lrrrrlrrrrrrllllr

theorem part_lrrrrlrrrrrrlllr : start.l.r.r.r.r.l.r.r.r.r.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x6
  decide +kernel

theorem part_lrrrrlrrrrrrlll : start.l.r.r.r.r.l.r.r.r.r.r.r.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.r.r.l.l.l (by decide +kernel) part_lrrrrlrrrrrrllll part_lrrrrlrrrrrrlllr

theorem part_lrrrrlrrrrrrllr : start.l.r.r.r.r.l.r.r.r.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1d74cf0d1d33c34ecd875a1e8eb606cdd01d36e8cc1ba31e71e3ad06cdd06d39b0d9b03ab961b6366c366c6b6366c0e71e3c1b3603ba3339b1b8735b0e074ed1b86f41d35b0e1b36c366b839b1ce00d738c6cd8d8e5b61ce075356cdd0d00
  decide +kernel

theorem part_lrrrrlrrrrrrll : start.l.r.r.r.r.l.r.r.r.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.r.r.l.l (by decide +kernel) part_lrrrrlrrrrrrlll part_lrrrrlrrrrrrllr

theorem part_lrrrrlrrrrrrlrlll : start.l.r.r.r.r.l.r.r.r.r.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1ecd8766c1b636cd81d8eb43c7681d9b0ece60db46d9b03b1d9b0763b3601ad35a363a7474e86d35a03d9cc3b5a0db361b66c0ecd878766c3b3603cce61ecd81b66c37339c0766c6cd83b36366c03969cb46cd6874e8e9d0e5c9cb900ecdb0e5b0e6d86d836c6d6c1b4cd6c1cdb0db036c6c6cd8d81dad86d9b06b8d6d06d8db360d9b606d9b0d6cd8366c6ccd9b036b61b66c1b8db406b4d68da3a674c6b4d6803cb91ce3366b47079c6c73c360d9b19b397236075c8e9b46c6b4d68d83b8e63670de1b386ce06b4d68d8e5c9cb91b3a00
  decide +kernel

theorem part_lrrrrlrrrrrrlrllr : start.l.r.r.r.r.l.r.r.r.r.r.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x771b1b386e36367035a6b46c72e4e5c8d9ad03d8ecd839b60e761b83b4766c1cdb073b0e7601ad35a36397272e46cd680f2cd9c741ad3668d9b0d726b46b4d681db1b1b386e63668dc6c0d69ad1ad872e4e5c8d69ad00e6cb66c61e6730d96cd68c1b719b4d8d83999cc6d8d8d69ad1b600
  decide +kernel

theorem part_lrrrrlrrrrrrlrll : start.l.r.r.r.r.l.r.r.r.r.r.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.r.r.l.r.l.l (by decide +kernel) part_lrrrrlrrrrrrlrlll part_lrrrrlrrrrrrlrllr

theorem part_lrrrrlrrrrrrlrlr : start.l.r.r.r.r.l.r.r.r.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrrlrrrrrrlrl : start.l.r.r.r.r.l.r.r.r.r.r.r.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.r.r.l.r.l (by decide +kernel) part_lrrrrlrrrrrrlrll part_lrrrrlrrrrrrlrlr

theorem part_lrrrrlrrrrrrlrr : start.l.r.r.r.r.l.r.r.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x75b1b3366c1e71c6cf0e0d9b1d3a360767a19b363983574e46cd6c6b436369b46d806b993790e9ae7181d9b1b361b36366c1b360f3b0db0dc6c39d686dc1b8d83666cd80eccd8da6c3671c73306da6d1b361ad8da366c1b638dc700dad1da35b21d96cd0e5731cb6600
  decide +kernel

theorem part_lrrrrlrrrrrrlr : start.l.r.r.r.r.l.r.r.r.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.r.r.l.r (by decide +kernel) part_lrrrrlrrrrrrlrl part_lrrrrlrrrrrrlrr

theorem part_lrrrrlrrrrrrl : start.l.r.r.r.r.l.r.r.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.r.r.l (by decide +kernel) part_lrrrrlrrrrrrll part_lrrrrlrrrrrrlr

theorem part_lrrrrlrrrrrrrlllll : start.l.r.r.r.r.l.r.r.r.r.r.r.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x6ce70bb3686e0e71ce1c766b690e7039979c3986e36398ecb5b13721ce3700e5b49b3361b6386b9366371c1b3366c636c6c8d9ad870e5b49b346d8e0738db1b435b1ad1ace6366c0e71b58da1ce36c7406b63366c6396d30da6cd86d8365b3626b646cd9b0db0366c66cd68e1b4cd9b186cd8d9b0d9b06b63366c6365ad8c35b1b361b6039c6d4da1ce369c1ce369d0e71ce01b363ac35b1b398369b0d6c71d35b06d38366c6d1b36399cc1ce1b3636366c6cd839c0d9b1b361cce70d9b06b6368d9b1b360734da366c73436c6d87366c36d8036c73473398db3606e368736366c760d9b41ccda6399b1b660db1c366cc6cd8db06e381b4da39b1b4366c6b61b398d9b039b26d1b36639b21b4da39b1b400
  decide +kernel

theorem part_lrrrrlrrrrrrrllllrll : start.l.r.r.r.r.l.r.r.r.r.r.r.r.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x7366c369ccd839c7386b66c0d99b361b9836b61cd9b06ce70dad81b3366c36cd80da6cc6cd8d98738e70e7336073636c1cd6369ac39c7386d9b036c6d0369b47363686d8db0e6cd86d81cd9368d9b31cd90e6c9b46cd98e6c80d9b1b361b363661b66c369ce3606cd9c366cd81b4d98d9b1ac36cd86cd9b0366cd86b66c06cd8d366b18d9b361b36366c0d9cc6d0d9b1a6cd8c7366c35b1b3606cd9b0db01b4da39b26d0da6d1cd36839b26d1b364e6c87364da366c9cd900
  decide +kernel

theorem part_lrrrrlrrrrrrrllllrlr : start.l.r.r.r.r.l.r.r.r.r.r.r.r.l.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1b363366b18d9a6cd8c366c6cd86d8366c5b3631ccd6c61ad8d9b0db0366b1c6b4d68d86cd8cd9b1c1b38d9b0d9b06cd8cd9ac70da66cd8c366c6cd873980da9b47364db21b4e39b26d06b66359b362d90e9c6d936a0359ad1b1ad35a361b363366b1c1b3635a6b4366cd81b36335a6b470d9b19b3630d9b1acd686e366c06b4d68db0d5a9ab51ad8366b1b1ad35a368366c6b4d686ce7035a6b46c6b4d5a3686cd8e366b46c1b3635a6b4366cd8074e39b26d439c6d4da836c6b395a1b6366ad00
  decide +kernel

theorem part_lrrrrlrrrrrrrllllrl : start.l.r.r.r.r.l.r.r.r.r.r.r.r.l.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.r.r.r.l.l.l.l.r.l (by decide +kernel) part_lrrrrlrrrrrrrllllrll part_lrrrrlrrrrrrrllllrlr

theorem part_lrrrrlrrrrrrrllllrr : start.l.r.r.r.r.l.r.r.r.r.r.r.r.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x74e8e9da4399ce0eb635b0d6c6cd8366c1d9ad03a791d693ad621ce39c1d731b39872e639c78e06cd83b365b480f1d1bd06cc7696cd89ce60ee4e07693b3623c79839d1b83b36366c369b360d9b075a5b3626b6900
  decide +kernel

theorem part_lrrrrlrrrrrrrllllr : start.l.r.r.r.r.l.r.r.r.r.r.r.r.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.r.r.r.l.l.l.l.r (by decide +kernel) part_lrrrrlrrrrrrrllllrl part_lrrrrlrrrrrrrllllrr

theorem part_lrrrrlrrrrrrrllll : start.l.r.r.r.r.l.r.r.r.r.r.r.r.l.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.r.r.r.l.l.l.l (by decide +kernel) part_lrrrrlrrrrrrrlllll part_lrrrrlrrrrrrrllllr

theorem part_lrrrrlrrrrrrrlllrl : start.l.r.r.r.r.l.r.r.r.r.r.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1ab71c70da9b1b358d9b0d9ac6cd60738d9b1b361b36366c06b64da8d9b1b361ace68d67340da6c6cd8d9b0d9ac6cd600d9c5ce8e74366c1b2d63596cd88d5ac6d6c43699b2e1ada46cb58d6c8366c6b61b35a366b06b636366c6b60738dac6d435a6cd335900e9d9b0dad83ad8766c0f474e1bc0e96cd8c74e91b36366c366c6cd81b6c35ad83ad86da01ab71b1a3a5b3631d3a46cd8d9b0d9b1b3606d6c3a5b360ecd86db01b362d9b18e99b4d8c366d1b361b39a367340e5b362763a46cd6366c366c6cd800
  decide +kernel

theorem part_lrrrrlrrrrrrrlllrrl : start.l.r.r.r.r.l.r.r.r.r.r.r.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6cb9c6c730d66d1a6da361b5ad1874e366c6c3706ce70cdb361b0d6c66cd8c366c675b0d874b59b4606cd8d6c36731b360d6c6c6b635b0369b473639a1b36366c367386cd803786c731d8ecc3ad87c0dc6e0738e70d8db361b360d9b19b39c360d9cc6c6d6c366c1d4cd9b1b039c73867366c346ce70ce71ce18738e70cdb361a369b19cce70d80d9b1ad87339c366c1b36368d9cc6cd81b4da39a6d0da6d1cd8da00
  decide +kernel

theorem part_lrrrrlrrrrrrrlllrrr : start.l.r.r.r.r.l.r.r.r.r.r.r.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1b8d8e63c9d691cf21ce3780d99b3386cd8cdad1872d98e99e3072cda5b0d9a5b4c359b2e1b32da606d8db0e6cd86d8366c6d86ce6366c0da9b47364db21b4da39b1b403a791cf21ce3781d9ac4eb36708ed2766c43a7473b206d336366c66ce0d9b19b34e0d99c6b62da1b36339a60d9b19b1b3633986cd8cdb19a1b4cd8d9b19b360d9b19b3380da6d1b4da1b4da369b41b4e8e6c9b643a71cd936a00
  decide +kernel

theorem part_lrrrrlrrrrrrrlllrr : start.l.r.r.r.r.l.r.r.r.r.r.r.r.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.r.r.r.l.l.l.r.r (by decide +kernel) part_lrrrrlrrrrrrrlllrrl part_lrrrrlrrrrrrrlllrrr

theorem part_lrrrrlrrrrrrrlllr : start.l.r.r.r.r.l.r.r.r.r.r.r.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.r.r.r.l.l.l.r (by decide +kernel) part_lrrrrlrrrrrrrlllrl part_lrrrrlrrrrrrrlllrr

theorem part_lrrrrlrrrrrrrlll : start.l.r.r.r.r.l.r.r.r.r.r.r.r.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.r.r.r.l.l.l (by decide +kernel) part_lrrrrlrrrrrrrllll part_lrrrrlrrrrrrrlllr

theorem part_lrrrrlrrrrrrrllrll : start.l.r.r.r.r.l.r.r.r.r.r.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1d993697670e0e76439e869b31ce8d36686b4db0d9b1b360e6c6cda0e71b361b3635a6b601b4d66cd0e639e1cc35c9b61cc6d36398366c6cd86ce6366c1ad368d9b1ad81ce36c6d439c7380766c3a6cc3ad8766c0f1d6c1bc0dad89b1ad8d9b0d9b1b36073366b1b3636036b631b1b39c366c399cc6ce701e8ce666cd8c6cd8d981b36366c35b1b360e70db46d87366c39b36036b626d1b36366c36731cce7000
  decide +kernel

theorem part_lrrrrlrrrrrrrllrlrl : start.l.r.r.r.r.l.r.r.r.r.r.r.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1b398d9b1d60f1c36c6b63873835b49b363686d8c6e4d99c3c60da6d1cd8da1b3635b0d9cc6cd81b536a366cc73660e746d39a03699b3631b639b06cd6c3872da4e6c39b1c1b363366c6366d30d9b361b60da5b3631b3661b366c381b4da39b31b64369b473636836a6d1b39b18e6c86d3a39b31b64035cc73398736c1b66c3873b0cdb36187339c36cd8366c738e7036cc70d9b1da1d8d7306d98e06cd8d9b0d9ce1b398366c6d86cd8d9b039a6d1cd8e6c1b636c36cd87366c01d6c36cd836738738e70366cd86c3d1da1d8d9b06cd9b0e836cd87366c1b38d9b0e71ce06d98d875a36cd0e66c738e7036c6c0db1b61cd9b0dad81b3635b0d9ce1b3607364da366cc73660da6d1cd8e6c00
  decide +kernel

theorem part_lrrrrlrrrrrrrllrlrr : start.l.r.r.r.r.l.r.r.r.r.r.r.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6ce33b4e1e0e71b86b61d7272d690ecd80d7331cccee4dd0740
  decide +kernel

theorem part_lrrrrlrrrrrrrllrlr : start.l.r.r.r.r.l.r.r.r.r.r.r.r.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.r.r.r.l.l.r.l.r (by decide +kernel) part_lrrrrlrrrrrrrllrlrl part_lrrrrlrrrrrrrllrlrr

theorem part_lrrrrlrrrrrrrllrl : start.l.r.r.r.r.l.r.r.r.r.r.r.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.r.r.r.l.l.r.l (by decide +kernel) part_lrrrrlrrrrrrrllrll part_lrrrrlrrrrrrrllrlr

theorem part_lrrrrlrrrrrrrllrr : start.l.r.r.r.r.l.r.r.r.r.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1d4dd31b1b398d9b0d9b1b3981d9b0ecc3ad8766c06b4b66c4dad8c366c6cd87339c367303726c6cd8d9b0d9cc6ce600e56e363986b633a63a66cd8d0d9b1ba60d996cc6cd8b66c61acb663a5b3630366c6b61b39c366c1ad8da35b1b3606d368e6c6d0d9b1b361cce70d9b00375b0ecd83783a6b61c3a6cd874cd6c1d9b0ecd81d9b0db360f475b006f4663a6cd874cd9b0766c3b360766c36cd83d1d6c06b63366c637630d9b1b361b398d9b03a66b61ad63366c1d9b0e9b3003ec370de0dd8636c6d875b0db075b0ec39e807536d1b6c1d6c36d075b0ed0e7b01b4d8d6c6d86cd8d9b036d1b686e8db401d5cf0dd0f4439d8e3743d13b1c74b87a3a707a3a70e6d800
  decide +kernel

theorem part_lrrrrlrrrrrrrllr : start.l.r.r.r.r.l.r.r.r.r.r.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.r.r.r.l.l.r (by decide +kernel) part_lrrrrlrrrrrrrllrl part_lrrrrlrrrrrrrllrr

theorem part_lrrrrlrrrrrrrll : start.l.r.r.r.r.l.r.r.r.r.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.r.r.r.l.l (by decide +kernel) part_lrrrrlrrrrrrrlll part_lrrrrlrrrrrrrllr

theorem part_lrrrrlrrrrrrrlrlllll : start.l.r.r.r.r.l.r.r.r.r.r.r.r.l.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x6b63366c63699b3630d9b1b361b35b035c9cb691b4d9b0e6c0d9b1c6cd8d86cd8cd9b1c1b36359ad0d9b3606b663699ad8c366c6cd86cd6c0367386b9c1d33a70d9ce0366c6c6ce6361b3638d9b1b06cd68e6738366c6cd81b335a635a66cd8c366c6cd86b6366c06cd8db0d9b1ad8366c6c6cd636835a6b4738e706cd8d69ad03666b386cd8e366c6c1acd68e71ce0d9b1b35806ce70d9cc366b4d6874ce980
  decide +kernel

theorem part_lrrrrlrrrrrrrlrllllr : start.l.r.r.r.r.l.r.r.r.r.r.r.r.l.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1b366cc399ce1b36366c1b3636730366cd8d99b38366c6cd80db1da1ce39c39b1ce0d66b4738e701b399ce1ce39c1b363673803a674c6cd86d69ad0e9d1d3a0366ccd661b36366c366c6cd839b1cd86cd8d9b01b3669b361b36366c1acd9a366c6b601da3b0d99b361b33670738e70e66ce0366b66c35b360d9b1b361b36366c01b36366c36ad474ce980
  decide +kernel

theorem part_lrrrrlrrrrrrrlrllll : start.l.r.r.r.r.l.r.r.r.r.r.r.r.l.r.l.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.r.r.r.l.r.l.l.l.l (by decide +kernel) part_lrrrrlrrrrrrrlrlllll part_lrrrrlrrrrrrrlrllllr

theorem part_lrrrrlrrrrrrrlrlllr : start.l.r.r.r.r.l.r.r.r.r.r.r.r.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x7b13d88
  decide +kernel

theorem part_lrrrrlrrrrrrrlrlll : start.l.r.r.r.r.l.r.r.r.r.r.r.r.l.r.l.l.l.ok :=
  Work.join start.l.r.r.r.r.l.r.r.r.r.r.r.r.l.r.l.l.l (by decide +kernel) part_lrrrrlrrrrrrrlrllll part_lrrrrlrrrrrrrlrlllr

theorem part_lrrrrlrrrrrrrlrllrll : start.l.r.r.r.r.l.r.r.r.r.r.r.r.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1b356a366c366b631b356b40d9b1b361b364d9b0366b4d68738e9c1b36731c366b4d681b36b0d9ce0d9b4c6cd5a80
  decide +kernel

theorem part_lrrrrlrrrrrrrlrllrlrl : start.l.r.r.r.r.l.r.r.r.r.r.r.r.l.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1b36368d66ce1ad8366c6c6b35a360d66b46b4d68738d9b0366c6c6cd8d86cd8cd9b1c1b3635a6b4366c6cd80d66b1b3986cd8d9c399ce06b35a35b0d69ab46cd81ad35a35a6b4366cd81b3636c399cc6b60d9b1b1b358da0d66b46b4d686cd8d9ac03671b361b38d9b06b4d68d9b1b3606b635b0d6c6b606cd9c36730d69ad1ce3701cce70e71ce0d9b1acd9c0da6c6d360d9b361b38d9b06b35a39c73806cd8d9c366c6ce0d5a9ab646cd8e5b03a674e86ce9d07339c399d380dcc6d1ad35a366c0e71cc738e706b358d9b1b3606ce98d9b0d9cc6cd81b366c3673835a6b4738dc00
  decide +kernel
