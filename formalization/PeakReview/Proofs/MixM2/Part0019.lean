module

public import PeakReview.Proofs.MixM2.Part0018

/-! Mixed root 2, leaves 334478 through 352261 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M2

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lllllrrrrrlrrl : start.l.l.l.l.l.r.r.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1e4d9b1b1b23d3b06cd8d9b0d69b40f3c1e1ce89b398dc36474f8c36c761d8e1ad36c3ac760366c6cd86b4d680f26cd8d479e0f0e76139b61ba1b20e9b9e0f439d11ad4dac5c9a366a6cb98d68b65a4e504f86d35b0d9b06db1cd81cf1c6c763b0e60d9b1b361b35a0eb6399b06cd68db01e9d8366c6c6b43ba1b63635a0e9ec707363b0ec70d69b61d63b01b3639b43666cc1e8ec71b1d8ec39c0d9b1b1ad98073b0cf8c7b1e0763b30ec759cc07cc39d8763b300d9ae472e4d68735a35a6c1b35b23966b16ccd35a26d2e439ad91b4b6935a03c71e8f06e9d83743a76613d8f06f31dc0763b3639c0ecc79b201b4dac5c9a39ad1cb9358366a6b4d68b5a9394735b2366b45acd9689d2e400
  decide +kernel

theorem part_lllllrrrrrlrrr : start.l.l.l.l.l.r.r.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6b4dcc366c726cd8f1e039d9a0ecd359a84dce1d86cd8e70e71ce06d8ec366c738738e701d9b1b361ad366c369ad80eb3668e6b31d366c00
  decide +kernel

theorem part_lllllrrrrrlrr : start.l.l.l.l.l.r.r.r.r.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.r.l.r.r (by decide +kernel) part_lllllrrrrrlrrl part_lllllrrrrrlrrr

theorem part_lllllrrrrrlr : start.l.l.l.l.l.r.r.r.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.r.l.r (by decide +kernel) part_lllllrrrrrlrl part_lllllrrrrrlrr

theorem part_lllllrrrrrl : start.l.l.l.l.l.r.r.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.r.l (by decide +kernel) part_lllllrrrrrll part_lllllrrrrrlr

theorem part_lllllrrrrrrl : start.l.l.l.l.l.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x74ec3ccd1d9ad03a796a0e9da44d4e6c78e3cda1b6c0ec6e1d6b437603a746db13721d3a36c9b640d43ad9363651da6d1b62d6c41d96a69ce28eb36399cc5b3620765b28ead941b6c71b898db3c3669cd839c3a7a44c25e69d2db10eb5c83acd9b16cd887b2d9039b3366c5b235b2d906d6b4b6475680d9d36c36731ba0cdd1b3637061b8e66d8ec1cce61d3a3d89f10ec9ba76105ae6366c399d3a1d63e2d021b335b1b1b899b6363747a09b36363a7a44b66c6c75a3d8b90eb410350
  decide +kernel

theorem part_lllllrrrrrrrl : start.l.l.l.l.l.r.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6cd8d9cc36c5ad88d9b1b361cb90d9ac74e3c9d078cec782ec71b3636c11b3636730da5b3c620ed61db21d6c4ec878ed0ed276c41d69d8b90ecb9d10ecf0d9a73609d9b3443ad61d66a1e66d8f04f638d9b1b6080d9cc6cd86cd636869b4db0d9b1b360d1d8f0e6c760da761b34e6c0d69d2ec46ba434d78c78cec781b396359d8b90686b638da4ec6d86d3683663a761b34e6c1cd686ba49ccdb1d83a71cd8db03999d8f0c6cec606cd40d4da6d86d1b6361ad366c35b2366b46c1ce3a790d9ce839d1d6c4ecf1886ce9da406cd9b1b360d36d35b068db46cd8d9b069cd6c6cd83439d1b36366c1a6cd6c6cd8346cf18e6763c0d9cb1ad3b86720e4e6b61b36366b0681ad360
  decide +kernel

theorem part_lllllrrrrrrrr : start.l.l.l.l.l.r.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6cd8d9b0db1b61ad1b36360d9b1b361ce3a70dc74e80d9b1aec70d374e8686b369b986c0d9a366c6d8738d8d9b06cd8d9b0d9ce1b3606ce3b1a78d0d9b1dc34ec681ccd8d9a0
  decide +kernel

theorem part_lllllrrrrrrr : start.l.l.l.l.l.r.r.r.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.r.r.r (by decide +kernel) part_lllllrrrrrrrl part_lllllrrrrrrrr

theorem part_lllllrrrrrr : start.l.l.l.l.l.r.r.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.r.r (by decide +kernel) part_lllllrrrrrrl part_lllllrrrrrrr

theorem part_lllllrrrrr : start.l.l.l.l.l.r.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r.r (by decide +kernel) part_lllllrrrrrl part_lllllrrrrrr

theorem part_lllllrrrr : start.l.l.l.l.l.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r.r (by decide +kernel) part_lllllrrrrl part_lllllrrrrr

theorem part_lllllrrr : start.l.l.l.l.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r.r (by decide +kernel) part_lllllrrrl part_lllllrrrr

theorem part_lllllrr : start.l.l.l.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.r.r (by decide +kernel) part_lllllrrl part_lllllrrr

theorem part_lllllr : start.l.l.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.r (by decide +kernel) part_lllllrl part_lllllrr

theorem part_lllll : start.l.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l (by decide +kernel) part_llllll part_lllllr

theorem part_llllrll : start.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1b5355e1eb41ea733078ed09cb4d8d98e7361739c2763b0d1b367360d9b39b033b1d8730369b47386c9b2d93669ccd0d5a9ab6606c8d66c6cc79c2e6d84ec76139b39b06d36e05d8ec21d339c364d5a6cd4d9a1ab4d99ac0e43e29e71e9d046dc4cd9a6359a6d2d36583673266cb1acd3596a6ac035b4b535c9b46d3606cd8b1ad66ad358366c51d9a6b1b34d680399d51cc9ad35a3966cc9cdc34b990d9cc6c9acd99a366cd04d69a9ba37413ce3d309d646b34d59ac70f40d66b629b29d69a9ad00fa72b474e71587387381aeca5aa69cc0
  decide +kernel

theorem part_llllrlrlll : start.l.l.l.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x754ea3b0ec4b9a69cc93956364db34d689b9475475a5ac8eb06cb4d4d663569ad38b51b35066d334e99a3566b309ad569ad0b7446e5c9b2d91ad1cb4d68335a9d1b13ab45aa0
  decide +kernel

theorem part_llllrlrllrl : start.l.l.l.l.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1fb3630f66c60f661eb030fd99871e8e183fe1720bad635a1d95b2863fc56a1726b05d66a3a8c0
  decide +kernel

theorem part_llllrlrllrrlll : start.l.l.l.l.r.l.r.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1d658e8f31d0dd56a8d9d42d2eab646c726a0
  decide +kernel

theorem part_llllrlrllrrllrll : start.l.l.l.l.r.l.r.l.l.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1fec4bd244cfa58984ecd8d68ec0fa66275583eb45d689cb9365474ba4e5c833aad518eab519b355ad28c6a3e5c899d31d56b343390755a8755ca8e0
  decide +kernel

theorem part_llllrlrllrrllrlrl : start.l.l.l.l.r.l.r.l.l.r.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1f62e4d693a867631d8cdd12738eab19a0eab50ec63ca674b5969ad2a6a9d8bc4d65a355aa0d364f19c99a7633354752aad695752a469a8d563d8bb135a9a366b419d6a31b353a397516c9ad8a9aa9d68bb44d9c7516ea2355ca8364dd511b5aa8ae541b3aa86ea88
  decide +kernel

theorem part_llllrlrllrrllrlrr : start.l.l.l.l.r.l.r.l.l.r.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1f6267b131f317989d9c2eb6613b385d6b087b385d9c20cf62d35a4f2861e707674ba475a1ad3b3985d9cc2367a2f440e9743b3a5c8eb0d69d6c2d1b3d17206a36763391d86b6c746cda0b5b4e366c1366b1b61ad316ce923d8e17b1c2762d99b1ad90b5ab635a10e71b386b635a1738d70d6c6b426cd98d68ad51ccd9b61b360b99b3b0d9b04db1d86ccd987496b3a8e9206b4c9b3acc55d8b4d46aab7254343d6899eb44c7ccdb1d81799b63827666c2eccd84db1d86cb66685acd96ccd08792f24ecd8d9a1766c6b0834f66b0b4e56a3c97278a180ecd8d9a39c6b41adab26b46d26d29b68da3669a80f4cd394f23ace8d5a8669a9e93393b190756a37540
  decide +kernel

theorem part_llllrlrllrrllrlr : start.l.l.l.l.r.l.r.l.l.r.r.l.l.r.l.r.ok :=
  Work.join start.l.l.l.l.r.l.r.l.l.r.r.l.l.r.l.r (by decide +kernel) part_llllrlrllrrllrlrl part_llllrlrllrrllrlrr

theorem part_llllrlrllrrllrl : start.l.l.l.l.r.l.r.l.l.r.r.l.l.r.l.ok :=
  Work.join start.l.l.l.l.r.l.r.l.l.r.r.l.l.r.l (by decide +kernel) part_llllrlrllrrllrll part_llllrlrllrrllrlr

theorem part_llllrlrllrrllrr : start.l.l.l.l.r.l.r.l.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_llllrlrllrrllr : start.l.l.l.l.r.l.r.l.l.r.r.l.l.r.ok :=
  Work.join start.l.l.l.l.r.l.r.l.l.r.r.l.l.r (by decide +kernel) part_llllrlrllrrllrl part_llllrlrllrrllrr

theorem part_llllrlrllrrll : start.l.l.l.l.r.l.r.l.l.r.r.l.l.ok :=
  Work.join start.l.l.l.l.r.l.r.l.l.r.r.l.l (by decide +kernel) part_llllrlrllrrlll part_llllrlrllrrllr

theorem part_llllrlrllrrlrl : start.l.l.l.l.r.l.r.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1f8e31d99a1d9a6c63b07533a47a3c3987a3c3a71d30bccd1b36346d691b6361cb4d9a6366c6cb4d961a8db3588d6b386ccd9b0c6d0359a6b1ad30e66a66cd35366c6c3566ad915aa6a6acad4d41cd0eb19c9cb1d61cb4d96869b3623cd58db0e706b598769a6cd86b4d0da1d68cd80
  decide +kernel

theorem part_llllrlrllrrlrrll : start.l.l.l.l.r.l.r.l.l.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1d3fc4c279b1acd87603f43c387e27b389d536b621cece20c7a2e71b0f4ce19ccd4e8da669b5a360d907e263a7b274738303ab4d6c36680
  decide +kernel

theorem part_llllrlrllrrlrrlrll : start.l.l.l.l.r.l.r.l.l.r.r.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x7e43f1739b439c03fc40f96cd0dd398e70d9b01b4da36b26d96981dacd66b03b5b203dcce4799c83b53a83b387067c2e6c7383d33a616e4d6b36236a6c372d9b11b4dd206b4c8eb61d98db3078db3606cd8d9c39b1b360798cee18f319dc30eb467626ccd3643cc679c31d6336d18ec66e8835aad49b1b1cb56b135d523660d9a6a6cd6843acc74da1e3a1cd8d8e6c1ccd354e669a8d96c8e46da636363b31b646cc365b334355aa5b34d95347460f89f29b5ad21ea0c7c2e738738399d633ac61e706d9b1365ab588dd26c3ca6da6c46d6937481ad321e2e71e0ea5b4cd369b06a36cd874d876368736363b1cc1ccd58e5a356399c9ad2356c8d901d38e4e53a35a5a6cd8cd1ab51ab4d6968d680
  decide +kernel

theorem part_llllrlrllrrlrrlrlr : start.l.l.l.l.r.l.r.l.l.r.r.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1fa1e18ef9368f418f17338799c335d33a61a0f1f4ce181d969b346cd80
  decide +kernel

theorem part_llllrlrllrrlrrlrl : start.l.l.l.l.r.l.r.l.l.r.r.l.r.r.l.r.l.ok :=
  Work.join start.l.l.l.l.r.l.r.l.l.r.r.l.r.r.l.r.l (by decide +kernel) part_llllrlrllrrlrrlrll part_llllrlrllrrlrrlrlr

theorem part_llllrlrllrrlrrlrr : start.l.l.l.l.r.l.r.l.l.r.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6ed6d8d81e9d9b0e71e1ad3601f90fb3803e3a79ece11e0c3e0f38f079d4786cdce39c239e640ec5d078b9c7873639c0d9d8cec61d86dd86e135734e635a73423ca6e747384356e370e66d09b38b5a6b46ad6846dc6c6e3704e65b34e68d69ad9081b358ec21f898f89ee389f14dd8d39d0873ce3c20d01e6c6cccd878e6c0d6ce369b0d5b34d8d9a236cd8e89ab669b24366c6b361b51ab564d83671b51b6a1b363636a6c00
  decide +kernel

theorem part_llllrlrllrrlrrlr : start.l.l.l.l.r.l.r.l.l.r.r.l.r.r.l.r.ok :=
  Work.join start.l.l.l.l.r.l.r.l.l.r.r.l.r.r.l.r (by decide +kernel) part_llllrlrllrrlrrlrl part_llllrlrllrrlrrlrr

theorem part_llllrlrllrrlrrl : start.l.l.l.l.r.l.r.l.l.r.r.l.r.r.l.ok :=
  Work.join start.l.l.l.l.r.l.r.l.l.r.r.l.r.r.l (by decide +kernel) part_llllrlrllrrlrrll part_llllrlrllrrlrrlr

theorem part_llllrlrllrrlrrr : start.l.l.l.l.r.l.r.l.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_llllrlrllrrlrr : start.l.l.l.l.r.l.r.l.l.r.r.l.r.r.ok :=
  Work.join start.l.l.l.l.r.l.r.l.l.r.r.l.r.r (by decide +kernel) part_llllrlrllrrlrrl part_llllrlrllrrlrrr

theorem part_llllrlrllrrlr : start.l.l.l.l.r.l.r.l.l.r.r.l.r.ok :=
  Work.join start.l.l.l.l.r.l.r.l.l.r.r.l.r (by decide +kernel) part_llllrlrllrrlrl part_llllrlrllrrlrr

theorem part_llllrlrllrrl : start.l.l.l.l.r.l.r.l.l.r.r.l.ok :=
  Work.join start.l.l.l.l.r.l.r.l.l.r.r.l (by decide +kernel) part_llllrlrllrrll part_llllrlrllrrlr

theorem part_llllrlrllrrrl : start.l.l.l.l.r.l.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x7c71ce0ea79c6c3b363606f38d1e907d43c1ec6b46d43b3366c366c6ce0d6b86cd883ad8d9b30ec6cd00f38e61ba98dc3c783b347691da9a03f8f087e71035b2d3a39c741ad5b30799b13ab43aa61e8f43d1e06cd99c3673836738e70d939b186ce71a738c0d959a6cce1b4d6683b1e61ad4d9b306d6383b634d68e71b341d2d5ab5266a6aa6d34da5a81ce91d5a8dd50c399acd619d669b30d6ab36681b398ceac6879c6c738d86ad35a0f334e668d00
  decide +kernel

theorem part_llllrlrllrrrrlll : start.l.l.l.l.r.l.r.l.l.r.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1e3c33b4da366c1ad9b16d26b2d91ab4d680ec761acd619d69ac6cd835b2d4d535a6c03bd0e70f1c366c6cd1acd8d9b01ea751cc738d86cd358d99b300
  decide +kernel

theorem part_llllrlrllrrrrllr : start.l.l.l.l.r.l.r.l.l.r.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x73a70e7839f1e1e3c0e71b62b9b1b61078f8c6d40d9b1b4d866ccd98d9b0c6cd9a6d16b4c86cdcc8eb2d641ce8d8b7193996c9a35a6b946b4e5680e673339986ce7078e39c74e86b58da2738e70d9c43b361f0738e539c6a06cd8db0b66c71366a8db26d1d5a0d59ac9ad36603e71396c3cce1b336a0f1e07a742d738e70e6730733639a6e26c3669c5acd621b3399b1ad0d9b1b52d9365c86cd2e90799b0d9e1b6643b31b36356a01acd58d9b0d5a6b46b4d686ab3356981db51b6a1b6a36c1ce366c0f4e16ae71b361ccd84d9a5ad2356cd6366c26a8d9b196b4d635a6c26a6acb55a9236d46da1ba534da980d69b1accd698d680
  decide +kernel

theorem part_llllrlrllrrrrll : start.l.l.l.l.r.l.r.l.l.r.r.r.r.l.l.ok :=
  Work.join start.l.l.l.l.r.l.r.l.l.r.r.r.r.l.l (by decide +kernel) part_llllrlrllrrrrlll part_llllrlrllrrrrllr

theorem part_llllrlrllrrrrlr : start.l.l.l.l.r.l.r.l.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6b59b331d95b321ce3b035b3336663acb439c7603e3c275a6b46cd81e71ce13ad358d980f47a1e8f40
  decide +kernel

theorem part_llllrlrllrrrrl : start.l.l.l.l.r.l.r.l.l.r.r.r.r.l.ok :=
  Work.join start.l.l.l.l.r.l.r.l.l.r.r.r.r.l (by decide +kernel) part_llllrlrllrrrrll part_llllrlrllrrrrlr

theorem part_llllrlrllrrrrr : start.l.l.l.l.r.l.r.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1fe27e63c030fb383d6b03d1e81f31dc4f38e03f903e70f383b1ad81dce8e7074e39c7381b336a6c36c9b1b3601ec6d86b6366cc00ff47840
  decide +kernel

theorem part_llllrlrllrrrr : start.l.l.l.l.r.l.r.l.l.r.r.r.r.ok :=
  Work.join start.l.l.l.l.r.l.r.l.l.r.r.r.r (by decide +kernel) part_llllrlrllrrrrl part_llllrlrllrrrrr

theorem part_llllrlrllrrr : start.l.l.l.l.r.l.r.l.l.r.r.r.ok :=
  Work.join start.l.l.l.l.r.l.r.l.l.r.r.r (by decide +kernel) part_llllrlrllrrrl part_llllrlrllrrrr

theorem part_llllrlrllrr : start.l.l.l.l.r.l.r.l.l.r.r.ok :=
  Work.join start.l.l.l.l.r.l.r.l.l.r.r (by decide +kernel) part_llllrlrllrrl part_llllrlrllrrr

theorem part_llllrlrllr : start.l.l.l.l.r.l.r.l.l.r.ok :=
  Work.join start.l.l.l.l.r.l.r.l.l.r (by decide +kernel) part_llllrlrllrl part_llllrlrllrr

theorem part_llllrlrll : start.l.l.l.l.r.l.r.l.l.ok :=
  Work.join start.l.l.l.l.r.l.r.l.l (by decide +kernel) part_llllrlrlll part_llllrlrllr

theorem part_llllrlrlrl : start.l.l.l.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1ce3b0ec4d5acd83cca7651d5a876270eca676523c64e9ac9cd9c71cc4756cd21daa3b506cdb0e6c399b360d5ac36cc6b61ce1cce6366c2366c6b46cd9b06b4d8dc1accb66c6cd8435b1ad86b362d99a6cce611d3a3665b3366c206ad359b1ad35831b666c6ccd984db336366c23b3366c2d66b443b34b6691d65aa0db1b466b3635b09ce335a646cd8e364d699686b6358d66c6b4d616cd8d5ac2366cd3668b5a640d69ab5886b59b349ad51b361b36398d9b1b360cd9b1ab4d613599b33616b4d688e6696cd89ab540d6a4d6b4d4d6635695a9a9ab4d41c1cb9c6cd6cc8766a1d8f06ccd5a6b06cd56a9b362d9a43acb50ead51d8359ad03d8e39353a67240
  decide +kernel

theorem part_llllrlrlrr : start.l.l.l.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x7e233d3d38e70f1e03a7b8d8e700ce7cc19b766c0e7b301bb386d1b36874e39c1d38da732c3a6d1b3580771b867638e70e71e03f187d9b01f81b36335b349b6646d4da1ab66c6b44da8dacd626d401e718f39c3b60e71e03e7187b9a36c366c003f3c30fe38c0c7e82f4f666c0e9ba0cde3c33c7878f01de71b03b5b3366c03f21f503969ad19b4cd98d66b01b9c6738e703ba9ac1ec1e3c1ab3341e718d799a0f331f0ba003fe710fb2087fb21f040
  decide +kernel

theorem part_llllrlrlr : start.l.l.l.l.r.l.r.l.r.ok :=
  Work.join start.l.l.l.l.r.l.r.l.r (by decide +kernel) part_llllrlrlrl part_llllrlrlrr

theorem part_llllrlrl : start.l.l.l.l.r.l.r.l.ok :=
  Work.join start.l.l.l.l.r.l.r.l (by decide +kernel) part_llllrlrll part_llllrlrlr

theorem part_llllrlrrlll : start.l.l.l.l.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1e633639ec6473a83ac71d83635a73361ad84e73a1b363d68e89d1d930d9b1b538db2609b668d69d423d471ecd1d9a07389b3b361d84dd63a2399b1d866cd3b0c733569b1ad3568366b3635680dac751eccd8d980733b0e64e99e8ce635873381ad35a2dc65a9ab46b51ad40
  decide +kernel

theorem part_llllrlrrllrl : start.l.l.l.l.r.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x766c3ad0ecd8761b35a1d9b0ec36c0f5a17ad09d9b0d6ad3583b361ad5ac035b33586b661ecd876680e99d68e8b51eb0b93ad1ba1d4c1accf58c0ecc766c1c74ecc273a2e46d8ecd8d9b0d9b1cd80d9b1d836766c731b306cd8ec0e719d9c61b8dc393b2d3506ba3666756039c6ad58738c738bc41d9b0ec366b0ecd1d86e0eb1d9a1b1d3ac239c738761ad3b0738d8dc63ad35839c738733707581ccd8ec35a760e5c9d61b38d9c3b01b365a6b0d9acd60e71ab54738e8074ea2cd3d9986bb078f0735d0e7072b43a99669b33a35d0dc6aba0e71ce0d67280d9a5ac9aad16cda6a330
  decide +kernel

theorem part_llllrlrrllrr : start.l.l.l.l.r.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1cd8e70e718ecd1d867663b09d3ac2e744366c738738dc1ec53d28f668ec27a9c40cdccb3472b99b04dcad966c39c5c9d3ac2ce582753ad08
  decide +kernel

theorem part_llllrlrrllr : start.l.l.l.l.r.l.r.r.l.l.r.ok :=
  Work.join start.l.l.l.l.r.l.r.r.l.l.r (by decide +kernel) part_llllrlrrllrl part_llllrlrrllrr

theorem part_llllrlrrll : start.l.l.l.l.r.l.r.r.l.l.ok :=
  Work.join start.l.l.l.l.r.l.r.r.l.l (by decide +kernel) part_llllrlrrlll part_llllrlrrllr

theorem part_llllrlrrlrl : start.l.l.l.l.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1f0bb1e61b636c1ce39b506d9b0ece703b81b62d936c5c87670f30dce1e60f1b991cdd8c83cce61d9b0760e5a6b41b36c3639a73991cce6c839b1ce70738e6c1b8e6e0d6a6b9c40d9b16d89b358b6c43b1c6c6cf31d84e766c3b08e74ec273b1d9841ce636c399a366e1ce1e32ec64f31c5d98e206b4b64d696c80e6b471b399cc39c6ce3660ed63b31b366c039b661ed603d87ac1ecd1d9a078f426cdcc371d66c3b0e43f09ccd66c72d358399b2d36365a6cb4035d6c1ad6b3607b36359b0035c9b46d361ab64d8da6c1ad8d9b43364e6d168d9b619b272d0d9b46d3685a9ccb46b68d6b0b5365a00
  decide +kernel

theorem part_llllrlrrlrrll : start.l.l.l.l.r.l.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1ad8d9b0d69ab45b3626cda2da43a69ad8c6cb53596c835b1b3586cd68dc6e1c1ab4d58b59ac4da6d16cd88735a35b1b3235a5a9b34b640
  decide +kernel

theorem part_llllrlrrlrrlr : start.l.l.l.l.r.l.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1e33c783671b386d8e36c703ce36371a73639c0399b38e61d5d980eb4d8d987666c1b66c6cd60ed8761ad366c074ecd872e969ac1d9b0e5ab4b4d6807699cc35ad33660f66c3b3600ec761ce38e6741ce3666cc1d9b1ad83b36366c6366c6cd0399c7338766c6b26ce35a407638e671cce0e71b336703b3635b360d9b1db0e366c01b66b43b361d9b06d83b874ec3837b98ec0fb01bcc7e1c074d8d96c9ccb439c6cb4d96a0e9b51ab4d5a1ce8d6a036cd36687671b0ec35a6cc1b69b50ecc766c1cda06eec781dd80e672d3587335a5a6b41b36365a9b2d439b1ab4d96800
  decide +kernel

theorem part_llllrlrrlrrl : start.l.l.l.l.r.l.r.r.l.r.r.l.ok :=
  Work.join start.l.l.l.l.r.l.r.r.l.r.r.l (by decide +kernel) part_llllrlrrlrrll part_llllrlrrlrrlr

theorem part_llllrlrrlrrr : start.l.l.l.l.r.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x7370e6c6cd8738e706d3c71a3a74e8d06cd8d9b0e6c6cd839ad1b4e67206cd0e6b366359b3839b1cd835b361b61a6d9b0db0c7663b3833b1d9860dc6e1ba3706cd8d9b078b4ec5a3b38761c9b66c36c390360e6d86b636730738e70d9b83a6cd1cd839c7361ce39c1d3668e9cd035a1ce6d0e71ce1b8e1d3b0cdd1365c873639c39c7383b1d872763b30d1ce34dd1810
  decide +kernel

theorem part_llllrlrrlrr : start.l.l.l.l.r.l.r.r.l.r.r.ok :=
  Work.join start.l.l.l.l.r.l.r.r.l.r.r (by decide +kernel) part_llllrlrrlrrl part_llllrlrrlrrr

theorem part_llllrlrrlr : start.l.l.l.l.r.l.r.r.l.r.ok :=
  Work.join start.l.l.l.l.r.l.r.r.l.r (by decide +kernel) part_llllrlrrlrl part_llllrlrrlrr

theorem part_llllrlrrl : start.l.l.l.l.r.l.r.r.l.ok :=
  Work.join start.l.l.l.l.r.l.r.r.l (by decide +kernel) part_llllrlrrll part_llllrlrrlr

theorem part_llllrlrrr : start.l.l.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6b52b99a356ca56b0eb363666c366c6ccd9c0e71cd60e67361b34d9b073835a1b38cd9c366c66ce0d99cce1accd9b1c0e6d8b1cec58371a6e3706e34dc6e0738399b035d3a29acd356ce2d358359a6cb64e5a03a9e9d15ac1ba7456b07ad1b340d95a55aaa6cd8cd9c359c3666b3873839d8b1ce94371a6e361cce707382e65b89b5361ae2e611d3a2b994d669b4b5356861ba654daa8ecd20
  decide +kernel

theorem part_llllrlrr : start.l.l.l.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.r.l.r.r (by decide +kernel) part_llllrlrrl part_llllrlrrr

theorem part_llllrlr : start.l.l.l.l.r.l.r.ok :=
  Work.join start.l.l.l.l.r.l.r (by decide +kernel) part_llllrlrl part_llllrlrr

theorem part_llllrl : start.l.l.l.l.r.l.ok :=
  Work.join start.l.l.l.l.r.l (by decide +kernel) part_llllrll part_llllrlr
