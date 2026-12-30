module

public import PeakReview.Proofs.MixZ26.Part0024

/-! Mixed root zero, proposed leaf ranks 24384724 through 24407058. Every instruction is checked by kernel reduction. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M0

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrrrrlrrrrlrlllrlll : start.l.l.r.r.r.r.l.r.r.r.r.l.r.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1d9b1b360ecd8d9b035b36366c1ad9b1b3603b1d873b03b36366c1d9c6cd81ad9a6cd835ce366c0763ba0e780ecd8d9b0766c6cd81d9b1b360ecd8d9b01d8ec39d0766c6cd83b36366b03b3636730766c6cd80ec7a61d8ec0366b4e1b3661ae63696c9cb64369b2e4d7203b3635b0766c1b66c6cd836b4d681d8ec3b1d81d9c6cd83b8dc0d6ce366c1ad9b3603b1e61d8ec0766c3b360eb635a1d69b40ec761ce0f38d8766c1d9b1b360eb635a0763b0ec7601ce3a70e6730e69b1cd939a1b4d8e726d00
  decide +kernel

theorem part_llrrrrlrrrrlrlllrllr : start.l.l.r.r.r.r.l.r.r.r.r.l.r.l.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x7663acd83a766c0e9c74e83b3361e66c1d6c3ad80e9d1ce1d3a39c0e69b47364e686d38dc9b41b34da35b1b26cd0d9b26d1b4d9367203b31c74e8758e8e9d06ccc6cd8d9b0d9a6a366c6d8734d4366c731b34d46cd8d9b0d9a6c80
  decide +kernel

theorem part_llrrrrlrrrrlrlllrll : start.l.l.r.r.r.r.l.r.r.r.r.l.r.l.l.l.r.l.l.ok :=
  Work.join start.l.l.r.r.r.r.l.r.r.r.r.l.r.l.l.l.r.l.l (by decide +kernel) part_llrrrrlrrrrlrlllrlll part_llrrrrlrrrrlrlllrllr

theorem part_llrrrrlrrrrlrlllrlr : start.l.l.r.r.r.r.l.r.r.r.r.l.r.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x7a2bc53b38d9b60e5b36c075a736876c07b3639c7381d6cd80f59b39c0ed9b00359ecd81d987ad0ecd07d838f58740
  decide +kernel

theorem part_llrrrrlrrrrlrlllrl : start.l.l.r.r.r.r.l.r.r.r.r.l.r.l.l.l.r.l.ok :=
  Work.join start.l.l.r.r.r.r.l.r.r.r.r.l.r.l.l.l.r.l (by decide +kernel) part_llrrrrlrrrrlrlllrll part_llrrrrlrrrrlrlllrlr

theorem part_llrrrrlrrrrlrlllrrl : start.l.l.r.r.r.r.l.r.r.r.r.l.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1d3b360e9d9b035a6b60ecc766c1d3b360738e703a746c74e8d83669b1ad8d936686cd368da6c9b341b34d8d9b1b26cd0d9a6c6cd8d936680e9c6b47938e9d06cb646cd8d8d9a6a366c731b34d4366c6c6d8d1b36363669a80ecd8d9b075b1ad81b66c6cd835b3635b01ce39c1d9b1b360ecd8d9b035b36366c1ad9b1b3603b1d87381d6c6b43ad3683ad8d6875a6b40d6c6d0ecd8d9b0766c6b60766c6cd83b36366c0738e701ae6365b272e4369cb935c8365ad8da1b38b64db16e21cb69c36c5b26cb6901d9b0ecd83ad368766c0e71ce0ed361d9b06d69ad0dad3681d3b0e703b361d9c1d9b0ecd81ad361d9b0ecd83ad368766c0e71ce039a6c73939a1b4e369b06cd36366c6c9b343669b1b6364d9a00
  decide +kernel

theorem part_llrrrrlrrrrlrlllrrr : start.l.l.r.r.r.r.l.r.r.r.r.l.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1cb4ceccd9b1ce3a740ecc6b5a6b407666cd8e71d381d98d6b35a01ecce9d1ce81bad35a03d99d3b0e9d0375a6b400d7d83d983ec1ecc0f867d8380
  decide +kernel

theorem part_llrrrrlrrrrlrlllrr : start.l.l.r.r.r.r.l.r.r.r.r.l.r.l.l.l.r.r.ok :=
  Work.join start.l.l.r.r.r.r.l.r.r.r.r.l.r.l.l.l.r.r (by decide +kernel) part_llrrrrlrrrrlrlllrrl part_llrrrrlrrrrlrlllrrr

theorem part_llrrrrlrrrrlrlllr : start.l.l.r.r.r.r.l.r.r.r.r.l.r.l.l.l.r.ok :=
  Work.join start.l.l.r.r.r.r.l.r.r.r.r.l.r.l.l.l.r (by decide +kernel) part_llrrrrlrrrrlrlllrl part_llrrrrlrrrrlrlllrr

theorem part_llrrrrlrrrrlrlll : start.l.l.r.r.r.r.l.r.r.r.r.l.r.l.l.l.ok :=
  Work.join start.l.l.r.r.r.r.l.r.r.r.r.l.r.l.l.l (by decide +kernel) part_llrrrrlrrrrlrllll part_llrrrrlrrrrlrlllr

theorem part_llrrrrlrrrrlrllrllll : start.l.l.r.r.r.r.l.r.r.r.r.l.r.l.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1b335b1b0d9b16d89b62d6c4396d8e1ad8b693696d88366c67339c366c1b362e64d9ac5b3621b2d9ce1b60d9b16cd89b362d9b1039a6cd86cd939a1b4d6c39c9b41b34d9b0d9b1b26cd0d9a6cd86d8d936680db1c78db0738dc1cce70d6c369ab5a1b39c0d9cc6d8736b4367301b63369c39722e6731ae44d9b1b1b36361b363366c7066cd8d8d6c6c36c66b630c1ccdb1c35b16b626cb690d731b4b6939720d6c71b39c35b06cd8b66c4d9ad16cd886d3366c6d8366c5b3626b62d9b100
  decide +kernel

theorem part_llrrrrlrrrrlrllrlllrl : start.l.l.r.r.r.r.l.r.r.r.r.l.r.l.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1e71ce1ce39c1ce39c39c7381b336639c39c7383666cc738738e700f3398e71ce0e6731ce39c0d99b31ce1ce39c1b3364e70e71ce00f3b0d8e74639d1b1ce30f1d873c1ce39c1ce39c39c7380799b1d38c733639c61d8e3b1d839c73839c73c1ce39c00ecd8c766c61d93b88766c66cd8c6d8cd9b181d63ac3b31d983ac75876718ece300ece39b0e71ce0d66738dc0d9b1ce1ce39c1ad39c39c7380759ac738e706ce67381ab4e70e71ce0d69cc7339c01d66738c7661ce39c39c73839c7386e3603b339c63b30e71ce1ce39c1ce39c39c73801d9b18ecd8c3ce31d9c60ecdc34d9b1b0d9b19b36303ac7587663b30758eb0ece31d9c600
  decide +kernel

theorem part_llrrrrlrrrrlrllrlllrr : start.l.l.r.r.r.r.l.r.r.r.r.l.r.l.l.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1e9b34e71b074d6cd80eb99b0f33603ad3a1e9d03a7476663b33075b3346b66681ce39c0ecd8ecd0dd981ecc766079c3cc1d38eccc76660eb6668d6ccd039c7380
  decide +kernel

theorem part_llrrrrlrrrrlrllrlllr : start.l.l.r.r.r.r.l.r.r.r.r.l.r.l.l.r.l.l.l.r.ok :=
  Work.join start.l.l.r.r.r.r.l.r.r.r.r.l.r.l.l.r.l.l.l.r (by decide +kernel) part_llrrrrlrrrrlrllrlllrl part_llrrrrlrrrrlrllrlllrr

theorem part_llrrrrlrrrrlrllrlll : start.l.l.r.r.r.r.l.r.r.r.r.l.r.l.l.r.l.l.l.ok :=
  Work.join start.l.l.r.r.r.r.l.r.r.r.r.l.r.l.l.r.l.l.l (by decide +kernel) part_llrrrrlrrrrlrllrllll part_llrrrrlrrrrlrllrlllr

theorem part_llrrrrlrrrrlrllrllrl : start.l.l.r.r.r.r.l.r.r.r.r.l.r.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6e3399ce1b360d9b16c9b362d9b10da66ce636c1b362d99366c5b3620d99ce39c366c1cce366366c71cce073339c7386cd836719b31b363366c6035a6cd86cd8d936686cd366c36c6c9b341b4d9b0e66c6b435a6cd86cd8d936680d9ce1ad8736b4367306cd8da371ad81ce39c366c366c6b4d68738e7039c7386cd86d8d69ad0e71ce01b3638d9b1b0d6c5ad8c335b1c6d8e1b4b6c618d9b1b1b36361b3638d9b1b06c6cd8d8d9b1b0d9b19b36383606b63367386b60d9b16cd89ad8b66c43699ad8da1b362d9b136c5ad88366c6738e70d9b06cd8cd998d69ad16cd886cd8d39c7386cd8366c5b3626b35a2d9b100
  decide +kernel

theorem part_llrrrrlrrrrlrllrllrrl : start.l.l.r.r.r.r.l.r.r.r.r.l.r.l.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1e71ce1ce39c1ce39c39c6e06ccd98e70e71ce0d9b1ce1ce39c03ce39c39c73839c738738e703666cc73c1ce39c1acd639c39c73803cd8d9b0d9a1d9b1b341d9b1cd86cd83cd8dc366c079c6c738d1ce36371b0738e70e71ce0e71ce1ce39c00e97631cb91d98ecc3b27641b2d9356a3a674c72e40ee36366c3666cd8366c7386e361ce370d9b01e71ce1ce3706ccd9b06cd8e70e71ce0d9b1ce1b8d807666cc3d983b36366c1d9b1b3603ad33668ecc39c7386e361ce370d9b007633b18e5d23b31d98764ec8365b26ad91d33a6397480
  decide +kernel

theorem part_llrrrrlrrrrlrllrllrrr : start.l.l.r.r.r.r.l.r.r.r.r.l.r.l.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x7a74738d8e71b0d6cd80f4e8e71b1ce361ae71b00eb47875a740d69d8cec61d3a3ccc79981ad35a0eccbb361d981d99771b0ecc078ec8f381ad3b19d30e71e663b3035a6b40
  decide +kernel

theorem part_llrrrrlrrrrlrllrllrr : start.l.l.r.r.r.r.l.r.r.r.r.l.r.l.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.r.r.r.l.r.r.r.r.l.r.l.l.r.l.l.r.r (by decide +kernel) part_llrrrrlrrrrlrllrllrrl part_llrrrrlrrrrlrllrllrrr

theorem part_llrrrrlrrrrlrllrllr : start.l.l.r.r.r.r.l.r.r.r.r.l.r.l.l.r.l.l.r.ok :=
  Work.join start.l.l.r.r.r.r.l.r.r.r.r.l.r.l.l.r.l.l.r (by decide +kernel) part_llrrrrlrrrrlrllrllrl part_llrrrrlrrrrlrllrllrr

theorem part_llrrrrlrrrrlrllrll : start.l.l.r.r.r.r.l.r.r.r.r.l.r.l.l.r.l.l.ok :=
  Work.join start.l.l.r.r.r.r.l.r.r.r.r.l.r.l.l.r.l.l (by decide +kernel) part_llrrrrlrrrrlrllrlll part_llrrrrlrrrrlrllrllr

theorem part_llrrrrlrrrrlrllrlrll : start.l.l.r.r.r.r.l.r.r.r.r.l.r.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6cd69d0d9acc35cc6d2d939721ae4d9726b90366c6b61b368da70e71d380d9acd86ab5a65b286e4da3672e4e86cd6980
  decide +kernel

theorem part_llrrrrlrrrrlrllrlrlrl : start.l.l.r.r.r.r.l.r.r.r.r.l.r.l.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1b6668dce33435a6cb46b4d686b4d5a35a6b41ab56a3a35a6b46d680e6b31ce66686cd8d5ad0d9b1ad35a0ea5b5a3a0366cb4e70d9b1ce0d5a731b34e70365b26ccd91acd9b06cb64d96c8d69b3601b36731b339c1b3635a7381b2d4d96c8d6b4365a6cb646b4d9a00d6d1b2db13a1ad8e5b261cd9b19b3631cb6439b363366c6396c80dce3346e719a1b3635a6b4366c6b4d6835a6b46b4d686b35a35a6b4073999a39cccd0d9b1ad35a1b4d69ad06d68dad0dad1ad35a01b39c6ce1ad39c1b368d9b06b4d7235a6cd835a6b46b4d680d9b398d69b0d69b360d69b2d46b4d686b4d68d69ad006d368d6c66cd8c72d90da6d1b62d6c639720d9b363366c636c5b36306cd9b19b36386d2d6c600
  decide +kernel

theorem part_llrrrrlrrrrlrllrlrlrr : start.l.l.r.r.r.r.l.r.r.r.r.l.r.l.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x7b361d9b06cd8d69b0d69ad3603d9b0d69b360eb46d9b00f99b0d9b1ce39c0ecd86b367380759b36366c1d9a6cd803b3638d9b1b0d9b19b3630766c71b36361ad8cd9b181e6669b3346cd8e366e1b03b334d99a366c71b39c3600f38e70d636b361d9b01e6731d9b06bad8079c6c6d9b06bb3603d69b360d766c01d9b1b1b36361b3638d9b1b03b3636366c6c366c71b363603b334d99a366c6c6cd8d81d99a6ccd1b3636366c6c00
  decide +kernel

theorem part_llrrrrlrrrrlrllrlrlr : start.l.l.r.r.r.r.l.r.r.r.r.l.r.l.l.r.l.r.l.r.ok :=
  Work.join start.l.l.r.r.r.r.l.r.r.r.r.l.r.l.l.r.l.r.l.r (by decide +kernel) part_llrrrrlrrrrlrllrlrlrl part_llrrrrlrrrrlrllrlrlrr

theorem part_llrrrrlrrrrlrllrlrl : start.l.l.r.r.r.r.l.r.r.r.r.l.r.l.l.r.l.r.l.ok :=
  Work.join start.l.l.r.r.r.r.l.r.r.r.r.l.r.l.l.r.l.r.l (by decide +kernel) part_llrrrrlrrrrlrllrlrll part_llrrrrlrrrrlrllrlrlr

theorem part_llrrrrlrrrrlrllrlrrl : start.l.l.r.r.r.r.l.r.r.r.r.l.r.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1ae6365b272e4369cb935a0d99b6361b362dc4da5b621cb69c36c5b26cb640e6d1d38738e61cd366c3672734369ad8734da03669b4e370e66c1b2b94da66cc6b9172e63886ce5c9d0d9ad30e5d386d8b6c4e5b21ae4da5b26b900
  decide +kernel

theorem part_llrrrrlrrrrlrllrlrrrll : start.l.l.r.r.r.r.l.r.r.r.r.l.r.l.l.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1b968dcb4367386b4d686cd8da6c1ad35a35a6d0d69ad1ad3680db8cd1b66686cd8d69ad0d9b1ad35a0d69ad1ad35a1ad35a35a6b4036738e70e71b8366c6cd83669b361cd8e706b4d9b0da6c06ce71cd87339c1b36366e06b4d9b0d69b360d69ad1ad3668036cd8c6d9b186b64d6c86cd8d9b19b3631b2da41d93b236c9b643b3631d9b186d936e300
  decide +kernel

theorem part_llrrrrlrrrrlrllrlrrrlr : start.l.l.r.r.r.r.l.r.r.r.r.l.r.l.l.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1b96372d0e5b26ce46cd366c1ad35a35a6cd81ab5356c8d9b0d69ad1b3680db3346dc6686cb4d96c8d69b360d69ae46b4d683569b2d91b61ad365b2366b40366ccd98e70e71ce0d9b1ce1ce39c0d9b31b361ce39c1b36366c39c73806cd99b31ce1cd8e706ad939c39b1ce06cb64d99b30d9a6cd835b26ce61b36366c00db26d91ad35c86b6365b626e41d93b23726d90ee2766c61b936c80
  decide +kernel

theorem part_llrrrrlrrrrlrllrlrrrl : start.l.l.r.r.r.r.l.r.r.r.r.l.r.l.l.r.l.r.r.r.l.ok :=
  Work.join start.l.l.r.r.r.r.l.r.r.r.r.l.r.l.l.r.l.r.r.r.l (by decide +kernel) part_llrrrrlrrrrlrllrlrrrll part_llrrrrlrrrrlrllrlrrrlr

theorem part_llrrrrlrrrrlrllrlrrrr : start.l.l.r.r.r.r.l.r.r.r.r.l.r.l.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1d69ce39c1b67381b2d4e63669ce0d9ce1ad39c03b67383b398359b1ad39c1b39a35a7300ee71b0ee360e71ce1ce39c1ce35a39c6e01f38d879c6c1cce70e71ce0e69ac738e7003b3631d9b18766c63b3630766c6c6cd8d86cd8cd9b181d998eccc3ccc79983b331d998766c63b36300f38e70d9ad0d9b1b3986b66c079c7386d3586b4d9b0d6cd8079c6c69adc6c3b3603ce3634d738e70766c01d9b18ecd8c3b3631d9b183b3636366c6c366c66cd8d80f331d987998ecc1d998eccd0ecd8c766c600
  decide +kernel

theorem part_llrrrrlrrrrlrllrlrrr : start.l.l.r.r.r.r.l.r.r.r.r.l.r.l.l.r.l.r.r.r.ok :=
  Work.join start.l.l.r.r.r.r.l.r.r.r.r.l.r.l.l.r.l.r.r.r (by decide +kernel) part_llrrrrlrrrrlrllrlrrrl part_llrrrrlrrrrlrllrlrrrr

theorem part_llrrrrlrrrrlrllrlrr : start.l.l.r.r.r.r.l.r.r.r.r.l.r.l.l.r.l.r.r.ok :=
  Work.join start.l.l.r.r.r.r.l.r.r.r.r.l.r.l.l.r.l.r.r (by decide +kernel) part_llrrrrlrrrrlrllrlrrl part_llrrrrlrrrrlrllrlrrr

theorem part_llrrrrlrrrrlrllrlr : start.l.l.r.r.r.r.l.r.r.r.r.l.r.l.l.r.l.r.ok :=
  Work.join start.l.l.r.r.r.r.l.r.r.r.r.l.r.l.l.r.l.r (by decide +kernel) part_llrrrrlrrrrlrllrlrl part_llrrrrlrrrrlrllrlrr

theorem part_llrrrrlrrrrlrllrl : start.l.l.r.r.r.r.l.r.r.r.r.l.r.l.l.r.l.ok :=
  Work.join start.l.l.r.r.r.r.l.r.r.r.r.l.r.l.l.r.l (by decide +kernel) part_llrrrrlrrrrlrllrll part_llrrrrlrrrrlrllrlr

theorem part_llrrrrlrrrrlrllrrl : start.l.l.r.r.r.r.l.r.r.r.r.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x7b3196a759a6cd8d9b0d66c9ce06b4d8e9d874e80ed9b1b346cb64e6c0d669d8ec3b1d803b5a6738e70373a39c07ad339c73a06e9d874e800ef63b0e9d03d9c07ba761d3a075a6c07d9b070f66c380f5a765a6ce06bb1d1d8ec03d99cc3a71d380f2d3ce3a703d1d874e81f339874e39807d8e8e9d075a0f9688f66c3a1ec40
  decide +kernel

theorem part_llrrrrlrrrrlrllrrr : start.l.l.r.r.r.r.l.r.r.r.r.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1f3391c3c8f5893ec7618f3a30e71d3874d69b2d06cd6399ce03d8e361e9c6c1b39c3b5a0d69b3980d9d8ec3b1d8366b1b2d9365b20d69ad1b63b0db1d806cec74763a1cd96c9b2d906b4e9c758ec003d1765b8d8dc6e06b9c73807a6ae71d8e81db35a01e8bdc6e1b8dc0f38e700f763b0ec7603b66b400f5a38f6c367380ecf03aceb4d9683738e9c07675b07339c01ed9cc1d9ac0f5a3c0fc7478e83acd41f2e61d00
  decide +kernel

theorem part_llrrrrlrrrrlrllrr : start.l.l.r.r.r.r.l.r.r.r.r.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.r.r.r.l.r.r.r.r.l.r.l.l.r.r (by decide +kernel) part_llrrrrlrrrrlrllrrl part_llrrrrlrrrrlrllrrr

theorem part_llrrrrlrrrrlrllr : start.l.l.r.r.r.r.l.r.r.r.r.l.r.l.l.r.ok :=
  Work.join start.l.l.r.r.r.r.l.r.r.r.r.l.r.l.l.r (by decide +kernel) part_llrrrrlrrrrlrllrl part_llrrrrlrrrrlrllrr

theorem part_llrrrrlrrrrlrll : start.l.l.r.r.r.r.l.r.r.r.r.l.r.l.l.ok :=
  Work.join start.l.l.r.r.r.r.l.r.r.r.r.l.r.l.l (by decide +kernel) part_llrrrrlrrrrlrlll part_llrrrrlrrrrlrllr

theorem part_llrrrrlrrrrlrlrl : start.l.l.r.r.r.r.l.r.r.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x754ea3634f66c6c6b6366c1b36398d69b3606cd8d3c6cd8366c678d9b00756cd8d83ad9b1b03d9b1a1ecd8d00ecc9d469ecd8d68d99b360d9b1b51b34d9b0366c71ad9b06cd8e36cd801b34ecd9b0e1d9b361d81ecd868f66c340365f66387b361d81b8e3d881f27b11ad07af1d9c1e3b36078d3c680ecc9d51cc0
  decide +kernel

theorem part_llrrrrlrrrrlrlrrl : start.l.l.r.r.r.r.l.r.r.r.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x7bc6cc3786cc399a0ece8c3af1e1b363670d9ac1e3c366d1ccc6ccd6078f0d6b61e83c786b6c3e007b36398d6c7670371b1b31b63b360366c678ec1b32f1e6003f471cc73341ea87e3c359a6ccc6ad60f1e1ad998da83d8786b6c3d81f0f0de1f003f1b361bc3c1e366371e0734f61e0e67b0f000
  decide +kernel

theorem part_llrrrrlrrrrlrlrrr : start.l.l.r.r.r.r.l.r.r.r.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1f8d9a3c783c6cc78f0399ec3c1ccf87803d5e366c1af0ecd81f0d3c680f2e4d8d9b0d9b1b26cd1b36366c4d9b1cc86b4d71366c8d9b1b3626d8db106cb58dc366c6ce31b363660d6b1b86cd8d9b1366c73201d9b16b4e71b0d9b1b26cd0d69ce39c1b36364d9a83c6cd86ccd9c35b078dc6c3666cc6b6003e673878e1dc3c3c701eb8d9b0e68e69cc0766c6cd86da4da8db1b626cda43b2751b36939b20da9b1b36366c4d9b1b3621d4e366cd89b366c403b362da7339c1b6371366c8736730d9b26d90739c730d99cc9ad0e738d86d536800
  decide +kernel

theorem part_llrrrrlrrrrlrlrr : start.l.l.r.r.r.r.l.r.r.r.r.l.r.l.r.r.ok :=
  Work.join start.l.l.r.r.r.r.l.r.r.r.r.l.r.l.r.r (by decide +kernel) part_llrrrrlrrrrlrlrrl part_llrrrrlrrrrlrlrrr

theorem part_llrrrrlrrrrlrlr : start.l.l.r.r.r.r.l.r.r.r.r.l.r.l.r.ok :=
  Work.join start.l.l.r.r.r.r.l.r.r.r.r.l.r.l.r (by decide +kernel) part_llrrrrlrrrrlrlrl part_llrrrrlrrrrlrlrr

theorem part_llrrrrlrrrrlrl : start.l.l.r.r.r.r.l.r.r.r.r.l.r.l.ok :=
  Work.join start.l.l.r.r.r.r.l.r.r.r.r.l.r.l (by decide +kernel) part_llrrrrlrrrrlrll part_llrrrrlrrrrlrlr

theorem part_llrrrrlrrrrlrr : start.l.l.r.r.r.r.l.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1f13d88
  decide +kernel

theorem part_llrrrrlrrrrlr : start.l.l.r.r.r.r.l.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.r.r.r.l.r.r.r.r.l.r (by decide +kernel) part_llrrrrlrrrrlrl part_llrrrrlrrrrlrr

theorem part_llrrrrlrrrrl : start.l.l.r.r.r.r.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.r.r.r.l.r.r.r.r.l (by decide +kernel) part_llrrrrlrrrrll part_llrrrrlrrrrlr

theorem part_llrrrrlrrrrrlllllll : start.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1caf34e6c875a1e6c7360f380eb919f19d8f03c1d334dcad991f280e57a6cc7636703b3983d3663a6e079d80799cc3b43d8dc39e07c780d6c6ae51ad8ea1b3699c9b63390d9b32d99c803669b3635b06cd366c1ce366d380
  decide +kernel

theorem part_llrrrrlrrrrrllllllr : start.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x7ad1d683ce0f5a3ac1e703ad38d69b0da66b630771b61b336981d66b1b3638d9b1b03b35a6366b4e00eb4d8747598e875a6c6b4d986cd8e35b1b03b636b0db1c6d3603acd6366c6c6cd8d81d9b36361cd69b00371b36c366d8397381b8f1da1c1b366cd86cd9b06cd8db0d9b1b3603675a3ad0da71b4db006d397263a79236cb6c635c86d96d8c7901ce3b476873637039d1d8f0f1e036766c3b360d6c6b4d86d8d9b01b3ad1d686d35b0db600d9b1b4b6c635c86cd8e5b31d06d9b19b36361b2db10dad8cd9b1c396d200d6c6b473398d9b06cd8d69b41b58dcad4369c6cd8db00
  decide +kernel

theorem part_llrrrrlrrrrrllllll : start.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.l.l.l.ok :=
  Work.join start.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.l.l.l (by decide +kernel) part_llrrrrlrrrrrlllllll part_llrrrrlrrrrrllllllr

theorem part_llrrrrlrrrrrlllllr : start.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1d9b0f0f38e7077035b1ae4c6b4e91cda66d386b90e6b63a03cc747c6c3a1b368e5b86b0d9b1ace0d9b4d8da6c3666cc1b371b61cb9803a699bb0de18dc86ab65a7287633b1b8366371a36b1b661ce361cec367035a99a6d29b35a35c98d9d1d20366cd1b36706db035c9d339b31e81cce4d9b31b91b39e1ad0dae601d6363a6a8e67398e1cab671a7281d36c3c0
  decide +kernel

theorem part_llrrrrlrrrrrlllll : start.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.l.l.ok :=
  Work.join start.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.l.l (by decide +kernel) part_llrrrrlrrrrrllllll part_llrrrrlrrrrrlllllr

theorem part_llrrrrlrrrrrllllr : start.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1d9cc3999ca3ac4f4cf89c1ca9d48
  decide +kernel

theorem part_llrrrrlrrrrrllll : start.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.l.ok :=
  Work.join start.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.l (by decide +kernel) part_llrrrrlrrrrrlllll part_llrrrrlrrrrrllllr

theorem part_llrrrrlrrrrrlllrll : start.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1de0e3da3ad0770374b69c31e475a6c6b4d874b5b183b8db0f480f5a3ad0761eb475a0f381b35a71b36361cb6c60d9b3670f20eb4d8d9a6d8366c71b3636076c6b61ad38d9b1c00f272e873c6ec1e43b21ada61b8de870ec8e71b5b0ecd83a5d3ac07d1d6c1b036669ca6ce96d8c6367a480db1e5474cd6b1b41cb9c0eceb91879b8c7a1ec69d8d9c0ee8076d9c1d0f59b360eb603aa7b3860d6a7546d36a39574e8cd41b69e540e7477431aba539a606b5d30e979260
  decide +kernel

theorem part_llrrrrlrrrrrlllrlr : start.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x6e8f18d6a9cd30ec679d0e1ad8d34d9cb698c73c903b38dc1e46b6691e71cc3b360ec66e9d0db01e4aecc746b674981b52d99729ccb991ab583b54e81ba5d0dc98f526a83746a3cc6749b3aa371b2e719a8356cd6cc81b34da9d30799a3b343b4761d9ac3b03e6c3b80e9d1d70ceb35a1dc07b366c1db00d996b26cd8b66c46ccd3a66686cb58e71b1738e708d69ad19b31ad35a34e9981ad3665b388d56ccd0d9b2d991ce33535a6b466cc03b1c6b987b1c1cce8f6306ab67168ea359a738dc2d9c46ad683ca96b665a8ea01ba4b5d1b2d9396c8740
  decide +kernel

theorem part_llrrrrlrrrrrlllrl : start.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.r.l.ok :=
  Work.join start.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.r.l (by decide +kernel) part_llrrrrlrrrrrlllrll part_llrrrrlrrrrrlllrlr

theorem part_llrrrrlrrrrrlllrr : start.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1d9b0ea2eb914
  decide +kernel

theorem part_llrrrrlrrrrrlllr : start.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.r.ok :=
  Work.join start.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.r (by decide +kernel) part_llrrrrlrrrrrlllrl part_llrrrrlrrrrrlllrr

theorem part_llrrrrlrrrrrlll : start.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l.ok :=
  Work.join start.l.l.r.r.r.r.l.r.r.r.r.r.l.l.l (by decide +kernel) part_llrrrrlrrrrrllll part_llrrrrlrrrrrlllr

theorem part_llrrrrlrrrrrllr : start.l.l.r.r.r.r.l.r.r.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x7e871ed8387ad83e0f66b07b01b3635c399ce1ce0da69ccd0d9b94ea1acd366c6cd803b8d397235b26b4734d6ccd00fad0f0d3d687c1a39c78738738e707334e6686b66c6c4ed388d6d35a366c31d66b860e9c74e8733a7074e3b2790e71e4e801f38ce64e99d938359a9ce363a71ce003b34d9a1d66a1f1e8738738e706b368d5b0e5a74d1b39a03ce39c39c46cd68d6a36c72d91ad6807656b4d99d38e603ad359a6cd807656cd353ae26b91d936875b18dd23ac6e403ab353a5b3646b61ad9a3580f5cd1cc6e33981d99a6cd00
  decide +kernel

theorem part_llrrrrlrrrrrll : start.l.l.r.r.r.r.l.r.r.r.r.r.l.l.ok :=
  Work.join start.l.l.r.r.r.r.l.r.r.r.r.r.l.l (by decide +kernel) part_llrrrrlrrrrrlll part_llrrrrlrrrrrllr

theorem part_llrrrrlrrrrrlr : start.l.l.r.r.r.r.l.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x73cf43e4ea0d90
  decide +kernel

theorem part_llrrrrlrrrrrl : start.l.l.r.r.r.r.l.r.r.r.r.r.l.ok :=
  Work.join start.l.l.r.r.r.r.l.r.r.r.r.r.l (by decide +kernel) part_llrrrrlrrrrrll part_llrrrrlrrrrrlr

theorem part_llrrrrlrrrrrrlllllll : start.l.l.r.r.r.r.l.r.r.r.r.r.r.l.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x6ce6366c369c6e4e874e3a7035a6d1b4e39b0e66e0359b361ab53665b321cd8db0d9ad361b3580
  decide +kernel

theorem part_llrrrrlrrrrrrllllllrl : start.l.l.r.r.r.r.l.r.r.r.r.r.r.l.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6b4d9b1b361b3635a6c1ab5a368d6b46b60356b1ad8d6c36c6b360dac71b58da0366cd8d9b0d9b1b360d69ad1b361ad368d9b01b366c6cd86cd8d9b06b4d68d9b0d66b1b3600d9b2da4d686ce5b2741b65ce31ad90ed2d9b18e5b2035a9ad8d9b0d9b360dac6cd86d366c06b358d9ad875b06cdb0e6d806cd9b1b361ad9b06b4d8da6c366c6cd80d9b366c3b360d66c6b4d86b6366c01b366c66cd8c72d90d9b62d9b18e5b20db363366c6365b306d9b19b3631b2d6c600
  decide +kernel

theorem part_llrrrrlrrrrrrllllllrr : start.l.l.r.r.r.r.l.r.r.r.r.r.r.l.l.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x7b361ad366c1ce398db3603d68dad835a76c03d98d66cd839c6c766c076ccd87666c03b3636366c6c366c66cd8c1d9b1b1b36361ad8cd9b181d66b1b363366c60eb358d9b1c6cd8d803ae71ce0ecd81d6ce61b36076738e7076703ce39c35a0766c6c6cd8d86cd8d8d9b1b03b3636366c730d9b1b1b363603acd6366c66ce341d66b1b3636366c6c00
  decide +kernel

theorem part_llrrrrlrrrrrrllllllr : start.l.l.r.r.r.r.l.r.r.r.r.r.r.l.l.l.l.l.l.r.ok :=
  Work.join start.l.l.r.r.r.r.l.r.r.r.r.r.r.l.l.l.l.l.l.r (by decide +kernel) part_llrrrrlrrrrrrllllllrl part_llrrrrlrrrrrrllllllrr

theorem part_llrrrrlrrrrrrllllll : start.l.l.r.r.r.r.l.r.r.r.r.r.r.l.l.l.l.l.l.ok :=
  Work.join start.l.l.r.r.r.r.l.r.r.r.r.r.r.l.l.l.l.l.l (by decide +kernel) part_llrrrrlrrrrrrlllllll part_llrrrrlrrrrrrllllllr

theorem part_llrrrrlrrrrrrlllllrl : start.l.l.r.r.r.r.l.r.r.r.r.r.r.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6d38dc9d0e9c74e0d9a6d1b4d939a1ce4da39b26d0369c7368733706cd8d8da6cd835b1b1b35b00d9b1cb70d686ccb99399ce1ad16b63621b35a6c366b0d726cb4e5c86ce5c9ad00
  decide +kernel

theorem part_llrrrrlrrrrrrlllllrrl : start.l.l.r.r.r.r.l.r.r.r.r.r.r.l.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b35a6c6cd86b4d8d9b06b4d68d9b0d69ad1b36035a6b4da369b0d69b1b4d835a6b46b61ad35a366c03cce70d9b0d9b1b360d69ce1b361ad36366c06d9cc6cd86cd8d9b06b4e6366c35a6c6cd803b27646e86cd96c9ad074e8e9d0ec9d91d3a0366cd8d9b0d9b360da6d1b361b36366c06b4d9b1b361ae366c1acd68d9b0d6c6cd80766c6cd86d9b06cd8d9b0d9b1b36036cd8d9b0d6cd835a6c6cd86cd8d9b00764ec8e9d90d9ce339c6365b20e9d1d3a1d93b30ec9d900
  decide +kernel

theorem part_llrrrrlrrrrrrlllllrrr : start.l.l.r.r.r.r.l.r.r.r.r.r.r.l.l.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x7b361ce39c1b36366c366c6cd80f66c39c738366c6cd86b366c03d366c366c6cd86b66c07c9b361b36366c35b3600f38c7661d93b21d9b19b3631b363366c6074e8ec9d90ea751d98f3300eccb9c7386cd81d99738e70d9b01d738e70d9b03ae71ce1b3601d98ecc3b31d983b3636399b0d9b19ce303a7474e874e8ecc76600
  decide +kernel

theorem part_llrrrrlrrrrrrlllllrr : start.l.l.r.r.r.r.l.r.r.r.r.r.r.l.l.l.l.l.r.r.ok :=
  Work.join start.l.l.r.r.r.r.l.r.r.r.r.r.r.l.l.l.l.l.r.r (by decide +kernel) part_llrrrrlrrrrrrlllllrrl part_llrrrrlrrrrrrlllllrrr

theorem part_llrrrrlrrrrrrlllllr : start.l.l.r.r.r.r.l.r.r.r.r.r.r.l.l.l.l.l.r.ok :=
  Work.join start.l.l.r.r.r.r.l.r.r.r.r.r.r.l.l.l.l.l.r (by decide +kernel) part_llrrrrlrrrrrrlllllrl part_llrrrrlrrrrrrlllllrr

theorem part_llrrrrlrrrrrrlllll : start.l.l.r.r.r.r.l.r.r.r.r.r.r.l.l.l.l.l.ok :=
  Work.join start.l.l.r.r.r.r.l.r.r.r.r.r.r.l.l.l.l.l (by decide +kernel) part_llrrrrlrrrrrrllllll part_llrrrrlrrrrrrlllllr

theorem part_llrrrrlrrrrrrllllrl : start.l.l.r.r.r.r.l.r.r.r.r.r.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x738ed1ad86d8dc0f8da3c7036766c399ce0da6b361b5b01ec6da1ad3b00d9b2db18d721b396cc741b66c66cd8d86cb6c60db63366c70e5b2039c6cb6c7075b306cd65b39c35b03b5b0f01b369c6d361b2d98367339b0e5c836cd8d8d9b1b0d9b19b363606d6c6c6b63706d8cda700369b361d2d731c1bc31cbb1c8e46b4d999cccd0da6d1b36c1cb9c0e7273670738e6c381d2d3a536746b931b33a41b366366cc36731b1b398d9b039c6c3ac6b4e1d98d69b606ce0d5a7338d399c7307368db439b1b81d35a6c3a6b4d98371e1e380d6a746b931ad4e8e46cd68d96d89ae4366b472d93a00d9b1ad8da1b3366c1ce366d380
  decide +kernel

theorem part_llrrrrlrrrrrrllllrrl : start.l.l.r.r.r.r.l.r.r.r.r.r.r.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6b6368d9b1b360d9b1ad8d836c6d5a86d38db1b40
  decide +kernel
