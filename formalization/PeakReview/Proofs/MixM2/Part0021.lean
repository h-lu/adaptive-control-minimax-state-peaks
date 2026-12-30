module

public import PeakReview.Proofs.MixM2.Part0020

/-! Mixed root 2, leaves 369999 through 387749 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M2

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lllrlrllrrlrr : start.l.l.l.r.l.r.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1b3636366c6b435b46b619ad8d6c360d9b1b19ad8db0d1b4d8e63366c6cd868399b1a733670d1ad358cd9b1b36186ccd9b0e4d69b361a0d66366c6cd8736366c1b8db0d8d9b861b6368d366d1b239b1b3869b39c341ce366c34d9b868d9b1b37066d8d6c30d9cc69b366c351b3635a3366c6d34606b4e0da6d19b4d89ccb646ccd98d63359b361ad86369a5b4d886cd8b69b13568d66c99ad216cd8b9c4d6366d86b619ad8d6c26ce2e6436717389b1b38ae714d5a08
  decide +kernel

theorem part_lllrlrllrrlr : start.l.l.l.r.l.r.l.l.r.r.l.r.ok :=
  Work.join start.l.l.l.r.l.r.l.l.r.r.l.r (by decide +kernel) part_lllrlrllrrlrl part_lllrlrllrrlrr

theorem part_lllrlrllrrl : start.l.l.l.r.l.r.l.l.r.r.l.ok :=
  Work.join start.l.l.l.r.l.r.l.l.r.r.l (by decide +kernel) part_lllrlrllrrll part_lllrlrllrrlr

theorem part_lllrlrllrrrll : start.l.l.l.r.l.r.l.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x79f113b31d9b06e3669ccd9c07668db341f1366d3648d6d3689ad9a4da08d9b69d81cdb41f1366cd688db4d926d9a4d9a09b34d9ce0d69ac6cd63660d9a9b8d686ccd366c683669acd46cd35a3666cc0d9b349b346b54d46cd4d3510
  decide +kernel

theorem part_lllrlrllrrrlrl : start.l.l.l.r.l.r.l.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6f1e0f839b64771367321369b346d8da6b606cd366366c6ce06cd3666a3669ac1b39a4d93666239c6f61f01ceb63a6d03e9ad80eb639ac1b3669ac87a6b60e6ccd9903c67c1b9b1374d6c3c73406e693d358e9b20d9b329b366973348078d9b60e6cd839b1ce1b639839b1b3635a1b636c6b41b368e64d9b46c8366cd9366687326cd9a7336439d11b2cd961ce36694db1b34d2e71c9836669b35a8c366a6cd5a1b1a80
  decide +kernel

theorem part_lllrlrllrrrlrr : start.l.l.l.r.l.r.l.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x793ad1b39c1cd9a39b366c07639b390793671cd362367389b3635a423ebcc0fa0d73b88fa3cec006dc3b0ecd879b03b4761d8d9b3839b39c03e63978f01b8e71b1ad1cd3c68d9a41e79e0366ce363c69ce1ab501b399b1b38d90db1b2d35a6c439b36399cc1b63599b362079e136732e648f8be1f03b1cec06ce9c5d8d1cce62738ba71036734d926cd35946ce71b86ad1e3939c4366c6cd362f19a400
  decide +kernel

theorem part_lllrlrllrrrlr : start.l.l.l.r.l.r.l.l.r.r.r.l.r.ok :=
  Work.join start.l.l.l.r.l.r.l.l.r.r.r.l.r (by decide +kernel) part_lllrlrllrrrlrl part_lllrlrllrrrlrr

theorem part_lllrlrllrrrl : start.l.l.l.r.l.r.l.l.r.r.r.l.ok :=
  Work.join start.l.l.l.r.l.r.l.l.r.r.r.l (by decide +kernel) part_lllrlrllrrrll part_lllrlrllrrrlr

theorem part_lllrlrllrrrr : start.l.l.l.r.l.r.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1ad798e780ec786ce3b3366c03d707c1ae5e6c39e00de3b0ed87703cd876c1d9b0f3603b361d9b07366c39b3606d9a6cd836786cd366c01f178e1f0f0ed87701e6c3b839cd87703b36c1d9b078d9b439b36800ecdc1e873b309cbce1dc0f1e1d9b0f36074ec3b34dc6c01bce347746b81b69a3b636c0766c68e6cdc3641b5c68da6cd08e766e0ed83b368766c0f4db0da6c1e74736078d9a6cd86cd8db039acd9b0d9a6cd4039ada366c1b71b3606d8db1ad0ec6d8d681cf0e669cd8d9a0d9a6cda1b34d98d9b1b36000
  decide +kernel

theorem part_lllrlrllrrr : start.l.l.l.r.l.r.l.l.r.r.r.ok :=
  Work.join start.l.l.l.r.l.r.l.l.r.r.r (by decide +kernel) part_lllrlrllrrrl part_lllrlrllrrrr

theorem part_lllrlrllrr : start.l.l.l.r.l.r.l.l.r.r.ok :=
  Work.join start.l.l.l.r.l.r.l.l.r.r (by decide +kernel) part_lllrlrllrrl part_lllrlrllrrr

theorem part_lllrlrllr : start.l.l.l.r.l.r.l.l.r.ok :=
  Work.join start.l.l.l.r.l.r.l.l.r (by decide +kernel) part_lllrlrllrl part_lllrlrllrr

theorem part_lllrlrll : start.l.l.l.r.l.r.l.l.ok :=
  Work.join start.l.l.l.r.l.r.l.l (by decide +kernel) part_lllrlrlll part_lllrlrllr

theorem part_lllrlrlrl : start.l.l.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1cf2365b346cb660e6d4d5b20d5b2668f386f1c1b3639c6c35a6c78ce4d6074f30d9a6cd86cb59a07334e71b0ea74356c98366c738d687633c635a36d61b1d8e1ad06cb5935b21b4d6c359a78cd8d60d6a741d3a2d1f0f0f19cc39b61ec1b6363b18366ccc6cd86d98e6c1ccd86cd366d43668d9ac60d699b32e64d86b4b50e66b1f0e399c8770dc3b1c35a39b5469b68d1acd81acb5a6365ad20d96b4c6cb519ad4d6a303596b64cba5361ad643b1c6c78da9ab643ce0ea586e356cd0d8ec63535a6cd61cccd63b19e386b41ab64d6b21ba3573343a741cb41ab593a0
  decide +kernel

theorem part_lllrlrlrrl : start.l.l.l.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x7ac2e79b36607ac0f2ec17a369ad86cd366c0f36a06be383c5e3c1ce9ad83e0f1b35b341dc03cbb6303ccdf0f01b363c71ac3666b1b639c39c3717207a369ad86cd8e66b00366c6cd86cd8d9b05b5a356cd09d4e8b46cd8e66b0d66c6d8ce4e5a0b66c6cd86cd8d9b04d96cd1b2d985ad93a886cd8d66c365acd82d5b346ad9135637169ac6cdb0ce713716873a2d9358d6b1b336516d35b309ab6416cd8d969b0d66c73a2d935826b64ea2ea640
  decide +kernel

theorem part_lllrlrlrrrll : start.l.l.l.r.l.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6e2e4d6366d173626ad0e65b26c6d35b22d9b44d682d66c6e2d3586b4d8e716c9b04d6c9974c8d6c6cd985b635b09b4e2e64738d8d99b0cd66cd86cd8d9b0635a6c5ad8d886b36358b66cc6cb51356a3669a6cd4d5a866b485b368b9b1365a366d1acd9b066d8d6b0c6d362e710d6c6ad985b4da89ab46ccd9b0d95b28b66cd86ab651356a09b2d698d6a2d96b31ad910
  decide +kernel

theorem part_lllrlrlrrrlr : start.l.l.l.r.l.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1acd8dc67272d0d969ac6cd8b9c4d9682d9b1b361b363969b04d99acd86cb6616cb64d6c88e6c6c6d8e61cd8b711b370d9c366c6cd8366c66cd8c1b36c34d9b18d9b17388dc6cd86c6e366c3986cd68b66b61069e34e358e6c6ce1e39c1cd8b6439b19b89b2d1b36c398d9b1b0d9b45ce20d1b2d36366c5ce26b0d69b1b38b99360b669cb4d86ccd5a6c10
  decide +kernel

theorem part_lllrlrlrrrl : start.l.l.l.r.l.r.l.r.r.r.l.ok :=
  Work.join start.l.l.l.r.l.r.l.r.r.r.l (by decide +kernel) part_lllrlrlrrrll part_lllrlrlrrrlr

theorem part_lllrlrlrrrrll : start.l.l.l.r.l.r.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x7e1c7a7980ec7876c3b81b39c39b839b361e6c07a70d9b36360fa1b3666cd80db361b35a1b6b0d9b580f26cda47b1c366cd636681b64d9a8e6cd8da1b366b00378f078e3cd87701b39d0db683e86cd66cd81e6d03d741f41b8e6cd1cb98f1e1ac0d9d39ccd039b1ad3669b306e366b400e67c387ce0f83ce1cd69b0770dcd6c035e4f360793cd8366c9cd9b007366c3ce0db19cc369b361e366c1cd8e636c730366cd361b31cd9b360e706cd8cd9b11b364d9b360d99b360d9a6cd86074d73b0f81eda0f0eda1cd69b36078db6803c71ac7366c3b8371a7306da398f1b0e7172366b4d9b06cd8736b4366c1b363366c600
  decide +kernel

theorem part_lllrlrlrrrrlr : start.l.l.l.r.l.r.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x770e5e3836c761e6d0f07c2d9cd873706cda366c03e472e63ba1e1dc380e9af870f8678ee0f601ccd8ee1c72d0f19b1ad1b6c363b1a3996c81e67c60d9b1ccd86cd8e671ad00
  decide +kernel

theorem part_lllrlrlrrrrl : start.l.l.l.r.l.r.l.r.r.r.r.l.ok :=
  Work.join start.l.l.l.r.l.r.l.r.r.r.r.l (by decide +kernel) part_lllrlrlrrrrll part_lllrlrlrrrrlr

theorem part_lllrlrlrrrrr : start.l.l.l.r.l.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1e8f339c366c6cd80f6b603e1c6ee1d81e47731e38f1c1d8f0f1c3cd8770739b0ee00f63b0d9b1e38e600
  decide +kernel

theorem part_lllrlrlrrrr : start.l.l.l.r.l.r.l.r.r.r.r.ok :=
  Work.join start.l.l.l.r.l.r.l.r.r.r.r (by decide +kernel) part_lllrlrlrrrrl part_lllrlrlrrrrr

theorem part_lllrlrlrrr : start.l.l.l.r.l.r.l.r.r.r.ok :=
  Work.join start.l.l.l.r.l.r.l.r.r.r (by decide +kernel) part_lllrlrlrrrl part_lllrlrlrrrr

theorem part_lllrlrlrr : start.l.l.l.r.l.r.l.r.r.ok :=
  Work.join start.l.l.l.r.l.r.l.r.r (by decide +kernel) part_lllrlrlrrl part_lllrlrlrrr

theorem part_lllrlrlr : start.l.l.l.r.l.r.l.r.ok :=
  Work.join start.l.l.l.r.l.r.l.r (by decide +kernel) part_lllrlrlrl part_lllrlrlrr

theorem part_lllrlrl : start.l.l.l.r.l.r.l.ok :=
  Work.join start.l.l.l.r.l.r.l (by decide +kernel) part_lllrlrll part_lllrlrlr

theorem part_lllrlrrlll : start.l.l.l.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1cd5b342f44d63578cd1b363c5a6b05b59b34398756cd0bd10d5b346b56a1b61d8e1b38e4c6cd8e69a6b0f19cc738d31d8ec3b1e0d9b1b361ce340d96cd86d3c669ce33035b346e66686d836a6d1b36860
  decide +kernel

theorem part_lllrlrrllrl : start.l.l.l.r.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6cd8e69b1ac39c731ce34c763c3b1e0d9b1b361ccd03669b361acd4e71cc738d30356cd1aae669a1d4daa0da9b1b3618db661ab668da8768ea7078e4f186b39c6c399b1b4e0d66c7538e9c1b34dc0eb46cd3667306cd8d9cc3666cd80da9ab61b339c730da1cdb3435b347501cd8e6e0db1d835a9b46d3686cd8d9c0d6c726d98e741b34e6e06ccb664d4d95ad3626ad435a69b4d8078d36358dab66c1ab668d6b076b439c1da8e98f183b1e1d8f06cd8d9b0e71a1b539d43a6e0e6e1b60d5ad3626ad991b54da86d36366c01ad3639c7531e346cd0e9e1cc72c9b4ec39c3666cc6b03669cb4d87334d3b1e1cc738d301b32d9a4d5a356cc9ad436a6720
  decide +kernel

theorem part_lllrlrrllrr : start.l.l.l.r.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1e334d9b1d86e38359b1ea2e4d60b578cd1b34d66c13a9ab6685ea2366b46b691b361ad68d8e6c1b36366c35c97633b1c2366cd86b64366c6cd86ccbb1e1b8e11b358dad2075a366c6cd8336ad9b04db6617a88ec71e387363b0dc6c7606b358ee1789e8ce41a6d3978c366c6b35831ccd3ad1b1b86e38366c72d35a0e4f8cd1b34d9b0605d8f0f18db1b1b61cd8ec0f51726b1cd9b1b360bad684e6ad9a17a88275363c34d5a9b54761d8e0e5a6c764d5b360b6d984d682d5d8a6cd3c5a6c10
  decide +kernel

theorem part_lllrlrrllr : start.l.l.l.r.l.r.r.l.l.r.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l.r (by decide +kernel) part_lllrlrrllrl part_lllrlrrllrr

theorem part_lllrlrrll : start.l.l.l.r.l.r.r.l.l.ok :=
  Work.join start.l.l.l.r.l.r.r.l.l (by decide +kernel) part_lllrlrrlll part_lllrlrrllr

theorem part_lllrlrrlrll : start.l.l.l.r.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1f18db63c0ec6731ce63b0f361c0f1f135bc0366c6cd879b1b1a3b36366c3671b01ab668e9e719a036665b363626cccb5a691ab659356b21b5368d9b03c5cd8ec1d8e371b1cd81ccd8e730ecd8d9b41e6c0ecd8e66c366c6cd807c4d763c0ec678c73636c3cd878073398ee1c78dc360e5b36366c366c6cd81ecd83e8369ad1b361b4d72366d00d9b1b361d9b1b8738c36cd8d9b0d9b1cd801ad35a3366c6c8d6c9ad16cd8b50d69a5b36351b2e4d2e71b1a6a0d9973346ab6586ad998d6a80
  decide +kernel

theorem part_lllrlrrlrlr : start.l.l.l.r.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1ccd3b1c78c366c6cd8359b31ad9836b1b36366c1ad98daa0d6b1b36366c1d386d99b34343b1c763c1d8ec36c760733639c6cc1b3639935a6c6ce21b34e6730d9b1ccd8366c6cd89ad36366c41e33936c787638359ac72d3c5a0d9a6b50d72d1b36366c1ad4d6c80
  decide +kernel

theorem part_lllrlrrlrl : start.l.l.l.r.l.r.r.l.r.l.ok :=
  Work.join start.l.l.l.r.l.r.r.l.r.l (by decide +kernel) part_lllrlrrlrll part_lllrlrrlrlr

theorem part_lllrlrrlrrlll : start.l.l.l.r.l.r.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1ad368b69b44e716c8d69ad1733646b4da2d96a0d9b16d3626cb646cd2d69b13665b3620
  decide +kernel

theorem part_lllrlrrlrrllrl : start.l.l.l.r.l.r.r.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1f4366c6cd86cd8d9b036cd68da6b40dacf1e1b06cd8d9b0d9a6cd81d6cd835a6cd86b5a03d8e1b36366c366c6c1dd0d6c6cd86b6366c0798f3c0da761ce1ce8366b1b3986cd8d83d1d8e3639b1d87381b36366c366c6cd8035b5b0eda06b63366c6366723666d31ccd98355acd8c6ad46ad9a6356cc81bc371cc9ec399ce0366c66c9ca6d8b5b18da5b21ad36730cd6c4d94d9b316b4d9a31b2d900ecdc1dc1db0dc6d0e7381b66d1b360ecd83b363c66c1b4d6c366d0766d8371b01ed83e835cc6b91b4da1b535a8d9b40e5e366c6ce703b4d6c06d33698d96d88d69ae435a5acd631ad8b66c46ad69365ad200
  decide +kernel

theorem part_lllrlrrlrrllrr : start.l.l.l.r.l.r.r.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6e35b1b60e6d8db0366c6cd878f06d8d6c39c0d9b386cdb1b606cd8d8f1c366c6cd873c03b36366c399cc6b46b635a07669b361ad3535a6b40374ec1dc1b636c370db1b06ec743ce0db1b61ce1b4db0dc0766c6cd86cd68d9b03b36366c369ad1b35a00
  decide +kernel

theorem part_lllrlrrlrrllr : start.l.l.l.r.l.r.r.l.r.r.l.l.r.ok :=
  Work.join start.l.l.l.r.l.r.r.l.r.r.l.l.r (by decide +kernel) part_lllrlrrlrrllrl part_lllrlrrlrrllrr

theorem part_lllrlrrlrrll : start.l.l.l.r.l.r.r.l.r.r.l.l.ok :=
  Work.join start.l.l.l.r.l.r.r.l.r.r.l.l (by decide +kernel) part_lllrlrrlrrlll part_lllrlrrlrrllr

theorem part_lllrlrrlrrlr : start.l.l.l.r.l.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1ba760ee0db1b61b87368d8366d8db06e9d81ad8d9b0e70db1b61ce03b361e6c1d9b1b361b36366c0ecd68da6d01d9b1b361cd8d9b0d9ad00f16cd8db0770e39b46c6cd81b8d8d9b0ecdc1e703b61ce8d875a6cd86cd9b03b636c00f38761b3875a6b61b35a0ee36c0ec6d63a878e606cd9b1b361b36366c0fa1e1ad98d68db1b4369b46cda01ccd8f3871ce0db36366c366c7381ad9b1b361b36366c00d9b1b16b635a26cd8b66c46cd8d8b66c6c4d9b1a5ad3621b32d9a4d5b2356b26ad40
  decide +kernel

theorem part_lllrlrrlrrl : start.l.l.l.r.l.r.r.l.r.r.l.ok :=
  Work.join start.l.l.l.r.l.r.r.l.r.r.l (by decide +kernel) part_lllrlrrlrrll part_lllrlrrlrrlr

theorem part_lllrlrrlrrrl : start.l.l.l.r.l.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1ce36366c35a6d86c6cd8d8399b1b361b636c35a366c6c0da71e6d0cec61b3639b636c1a79d0d035a6c366c6d86cd8db06cd8db0d9b1b360738e668e71d8ce606ce39c399cc0d69b361b46d8d86cd68d68da6c1b36366c35b48d69ad86d0d9b1b361b4b5e311ad366c35a06e366c6cd8336b6366c18e6d1b36366c19cd9b1b3608da6b986cd8d9b069b366c6cd8346bc63c6763c0d678b1cb3b1720d36d1b36366c181b27363b0e6c760db1b1b361b63639b03b61789dad0bc46d69ad833b8639ad8d9b0676d0835a6c0
  decide +kernel

theorem part_lllrlrrlrrrr : start.l.l.l.r.l.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6d8d8d9b0da6c7360d9c6c6cd86cd636369b039c78b4738ee19c8366c6b436c761d8f073636c39b1d81b358e66b06cd98d6c0d9b1d87363b06b63639b0da6c6d81dac2f13c5a39b36366c1766b426d66cd82f5106c9d8ce4ec787638359b1e2d3968369c0
  decide +kernel

theorem part_lllrlrrlrrr : start.l.l.l.r.l.r.r.l.r.r.r.ok :=
  Work.join start.l.l.l.r.l.r.r.l.r.r.r (by decide +kernel) part_lllrlrrlrrrl part_lllrlrrlrrrr

theorem part_lllrlrrlrr : start.l.l.l.r.l.r.r.l.r.r.ok :=
  Work.join start.l.l.l.r.l.r.r.l.r.r (by decide +kernel) part_lllrlrrlrrl part_lllrlrrlrrr

theorem part_lllrlrrlr : start.l.l.l.r.l.r.r.l.r.ok :=
  Work.join start.l.l.l.r.l.r.r.l.r (by decide +kernel) part_lllrlrrlrl part_lllrlrrlrr

theorem part_lllrlrrl : start.l.l.l.r.l.r.r.l.ok :=
  Work.join start.l.l.l.r.l.r.r.l (by decide +kernel) part_lllrlrrll part_lllrlrrlr

theorem part_lllrlrrrl : start.l.l.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x7a8b4d8ea6cb66c17b226b0ea6d1d878c69b2d9a356b4d43a9b43b1e0d9c7243669acd87632bb1d869a0
  decide +kernel

theorem part_lllrlrrrr : start.l.l.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x763c363b1d87638366c6cd8393578cd1b36366c13a9b34d9b05d5b34239b1d86d8ec1b3636c366c7606cd8e66b41ad361d8e3c63b1e1d8e0d9b1b360d69d078e34db1d878c366c6b4d8393573346cd8d9b043a7c7072d8db1c73073a6d81b34d9b0ea79c660da9ba06ab66c64d5aca36a6d4366c6ce072e6c760ec786d8d8e6c0d9b1cd879c3873370d9b0eb636c1d9b00f89b6c781e33639b1e1d8e0366c73361d9b1cd86b0db36366c366c73806cd366c3b32766c7386a0366c6c5b363626cd8cb69b11cb2d9c69355b34c86d536a366c039ad366c17627a8b46b58d9b1b360e98db4d6c139b2d9a17a8878b6c760d9b1b361ca3d1e4d6f01e1ab668e750e6c1ab54d6a366c366c6ce00
  decide +kernel

theorem part_lllrlrrr : start.l.l.l.r.l.r.r.r.ok :=
  Work.join start.l.l.l.r.l.r.r.r (by decide +kernel) part_lllrlrrrl part_lllrlrrrr

theorem part_lllrlrr : start.l.l.l.r.l.r.r.ok :=
  Work.join start.l.l.l.r.l.r.r (by decide +kernel) part_lllrlrrl part_lllrlrrr

theorem part_lllrlr : start.l.l.l.r.l.r.ok :=
  Work.join start.l.l.l.r.l.r (by decide +kernel) part_lllrlrl part_lllrlrr

theorem part_lllrl : start.l.l.l.r.l.ok :=
  Work.join start.l.l.l.r.l (by decide +kernel) part_lllrll part_lllrlr

theorem part_lllrrlllll : start.l.l.l.r.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1ad35a6d0d69ad36839c366d1ce0d69ad1b626b4d95a36475399356a6a1b568d9b2b7143aa754369b5035a6b4d686b4d9ab41ce1b4d6c8d86cd95a3366b4635a99ad30e56a6ce6c349aadc539691d386d4d680
  decide +kernel

theorem part_lllrrllllrl : start.l.l.l.r.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1ad358e6c366d173623569b362db1b310d5a6d4d6a2db1b11b369a5b34835ad31d43656e296cb4d9b16c89b2ce7162d9b362d910e9b471b91b368b69ad0da6a1b368b9b43c6728dad1b16cd89b69ad839b44ee1906d4e86b539c59ac395a9b362d9395b208da6b46c6cd86cd68cd9b186cd96c8d8d9b18d9a66ccc1b6336371b4c36c6cd89b3688d9cd99b24db10d9b99cc366b4d84dad1b611b39b26d883995b29ad1b2d9365b226ab54d68d5a90d969cadc46ad369cd85b3621ab4e6d1b1736236a6c6cd846b4b59b135680
  decide +kernel

theorem part_lllrrllllrr : start.l.l.l.r.r.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1cb9c4e9c7370b740da6d1e1cd8b706b358e6c366c5cdb083596b4d61ad698365ab94d1ab94b65a738b183726e2e6c706e2e6c6369ad1b86e7106ad69a35ad306da39caf14360d6d6386b5a1b4e35a5b2366c1ab5356a369b44d69ab51ad21b9635b2d0d9b362d91b35a0d69ad1b3626b4d68d9072e6e870ec71b370db40d9d3a1e1b370e6b41b36366c3b626cd883656ca6b46d8b6c4d96c89b2b6535a36c6c5b4d89b2d910e5ca72ce6c5a1e2cdb168d97272e7106b4d3969b135a66cb4d880
  decide +kernel

theorem part_lllrrllllr : start.l.l.l.r.r.l.l.l.l.r.ok :=
  Work.join start.l.l.l.r.r.l.l.l.l.r (by decide +kernel) part_lllrrllllrl part_lllrrllllrr

theorem part_lllrrllll : start.l.l.l.r.r.l.l.l.l.ok :=
  Work.join start.l.l.l.r.r.l.l.l.l (by decide +kernel) part_lllrrlllll part_lllrrllllr

theorem part_lllrrlllr : start.l.l.l.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1b36366c366b46c35ac6b61d8d835d2e46c6d635a86e366b16c8d4d6b1ad606d35635a6b435a6cad46cd5a03b19a6b3535a66cc1b33536699b3303669b1ad26d6936c8cd9b1b0d9b16cd81ce34d936c96d46cb1b2da3581aad99b236666b20dc6c6c6ad4d6b4356b46b5a0d9b06cccd699b30d6b3581ccb64da69b1b34d835674e83666c9b2d40
  decide +kernel

theorem part_lllrrlll : start.l.l.l.r.r.l.l.l.ok :=
  Work.join start.l.l.l.r.r.l.l.l (by decide +kernel) part_lllrrllll part_lllrrlllr
