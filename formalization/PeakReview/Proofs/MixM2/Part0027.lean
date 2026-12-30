module

public import PeakReview.Proofs.MixM2.Part0026

/-! Mixed root 2, leaves 475743 through 493616 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M2

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrlllllrlllrrlllr : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1f88fc2e71ce03f20f1d9c3ac61d38e5b361ad0763c9c0f617c27b0b91cb63b64da1acb64d876c8f306cd835ad1b46cd1cce2d9cc6c36716ce62358d699c9d29399c69cce26b46cccd69359748d0d6c0766cc3ad3583cd875a0e99d30ea675318d9a6c6aab5589ab64e355aca41fa8f0f83661cb63678b46ce34d64d1e9788d69ac1b3603da17272c6ae9a731b0d69a6b2ad65a301b3334d68d953d1aa0
  decide +kernel

theorem part_llrlrlllllrlllrrlll : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.r.l.l.l (by decide +kernel) part_llrlrlllllrlllrrllll part_llrlrlllllrlllrrlllr

theorem part_llrlrlllllrlllrrllr : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x7fac11fc5a3ac17ac7082fce1748f4b04fcc5c8ea17a48
  decide +kernel

theorem part_llrlrlllllrlllrrll : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.r.l.l (by decide +kernel) part_llrlrlllllrlllrrlll part_llrlrlllllrlllrrllr

theorem part_llrlrlllllrlllrrlrlll : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1ada635b0ece1d687630fa38367387616cd8d9a3669a8d9b1b34d6826ce3669ad0e71b30b565aa46cd8d9b0e6731b360d35a6a6ac6cd35a35684e66c6ac6cd8e635a685d486cd8d98d9b0b55ad24d696b45366c6ccd85d2754a1b9c6cc7613b15ab388e71ce1b3616cd8d9a3669a8db1b61b336682736398d99ad0e71b30b565ad334435a65ab526b4d4b46cd8d8d9ac2d56b4935a5b34d140
  decide +kernel

theorem part_llrlrlllllrlllrrlrllrll : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.r.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x79c63ce9ba439d0760e5ce39c39c1d8e369b646ec4db37087368dd26d9b10366cd86d86c0f85ce6c39c1e6748b7b1c26b99cb684732d9c7513716cd36c287a4ddb1d82375b09b2d9c7510366c7611e3c70e7a0d9c6ce1ce3670366c7633b18ec5d8c1b3a67631d8cec606cb9c751396cd88e5ad4a6c35cce5b426cb69d3446cb669b614e5ab5481acd8d668d66cd820
  decide +kernel

theorem part_llrlrlllllrlllrrlrllrlr : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.r.l.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1cbc7361ce0e5b4da37989b5ce10e6d1ba4de6206ce70ec35a0db1e1ce39c39c6ce06e636b4369b646e71373886d36c8dadc26d9b103666cd86cd8d9b06b40f1e3873c1b363670e6c6cd81ce3b19d8c7633b18367633b18365ce356a26cb7146cb56c94da86b99cb684d9738ea235d16cd36c29cb56c940d9b1acd1acda6c11cce639c73839c738738e70366c6f1361b363b19d8c6f106d94da36365b29b5a46d4c1b34d6366c6b4340
  decide +kernel

theorem part_llrlrlllllrlllrrlrllrl : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.r.l.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.r.l.r.l.l.r.l (by decide +kernel) part_llrlrlllllrlllrrlrllrll part_llrlrlllllrlllrrlrllrlr

theorem part_llrlrlllllrlllrrlrllrr : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x75e61af380c
  decide +kernel

theorem part_llrlrlllllrlllrrlrllr : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.r.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.r.l.r.l.l.r (by decide +kernel) part_llrlrlllllrlllrrlrllrl part_llrlrlllllrlllrrlrllrr

theorem part_llrlrlllllrlllrrlrll : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.r.l.r.l.l (by decide +kernel) part_llrlrlllllrlllrrlrlll part_llrlrlllllrlllrrlrllr

theorem part_llrlrlllllrlllrrlrlr : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1e8eece366c03f6603e4f2179e18e71e1e70b996c83e38f1c3c7981ce39c3c73839c7386cd8e61ce36c6d06cb640f8e8e70734d8e66c6cc46e669ccd839c731ce39c1b34d8d9b1b083bac1e78639c738738e70ee0d9681d39c786a3738d8738e70e760d9b1b3100
  decide +kernel

theorem part_llrlrlllllrlllrrlrl : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.r.l.r.l (by decide +kernel) part_llrlrlllllrlllrrlrll part_llrlrlllllrlllrrlrlr

theorem part_llrlrlllllrlllrrlrr : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x7f583a738cd83c780fc4f3a6e90e741d3b03c9f49ba5d6887d20c7c2e7361ce0ec5bd8e135cce66d08e572ea26ce2da6c50dd2f63846eb44e56ce3a881b36320fc4e87c4fa4dd2eb4439e9060766c6e71b345356ac86cd8e56ad49accb41b36366d46cda00
  decide +kernel

theorem part_llrlrlllllrlllrrlr : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.r.l.r (by decide +kernel) part_llrlrlllllrlllrrlrl part_llrlrlllllrlllrrlrr

theorem part_llrlrlllllrlllrrl : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.r.l (by decide +kernel) part_llrlrlllllrlllrrll part_llrlrlllllrlllrrlr

theorem part_llrlrlllllrlllrrrlll : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1ad9c3c6cd83ec99d23d9c4c361d91eb51e96a1b0ec839d874ec1f66c4c7b261f3263d9c4c1ce3703b36303666c9a72d1d8cd3a90dcc6b46b98d686b4d9a35a86cd3666c3a356c91d33a6369356c9686b54d5ac8d3535ad146e70d9b0db9386d98366c6cd86cb66839c6c6b1e4ec8e70f26686ad646cb5a6688db1a6b635a1ab668ea1b34e66c3a356a43669ab49b34d95a91ab649ad4a6b5356c8d35074ab4b56b255ca90
  decide +kernel

theorem part_llrlrlllllrlllrrrllr : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6fec0fd03bd981fb3801ee3b1c1f1d30799cc6c9d3643b38f2601f3a3876707b361d987383d9ce0ecd839e00fb19a3b343ccc7a668037f981e1dc7660f8ecc03f8e39875a0f99b0ec0f64c7b2600ec6c7b347668759a3b340ec760ecd86c1d8dc3e70f383a7079c603b1b367306cecd81d38f31e60ee38d99396a1d9b1b3626ccd9606d64dad20eb587672c1d3a39b501ce674e3a740d9cd9b035e70f06db1acc6ce365a0d74e36c6ad036b349d356a41d99b3343b8cdc69c83a761b536b201b358e59ac3666cd1b1a3669ab51ad330ec761b1b29b8cd4369b1b361cd8d8d5b0d91ad356b0d6a6c721e635cc368d6a58e9d1b1b280
  decide +kernel

theorem part_llrlrlllllrlllrrrll : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.r.r.l.l (by decide +kernel) part_llrlrlllllrlllrrrlll part_llrlrlllllrlllrrrllr

theorem part_llrlrlllllrlllrrrlrlll : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6b35a2cd365ac9535359996a6b4cd9a8ad1aad0
  decide +kernel

theorem part_llrlrlllllrlllrrrlrllr : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.r.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1adb31b661b698dc86d66cc3738c6da60371c738d8e71b03a74765b231ce3b261cb3586b4b56c94e5a8d8d9b19b2da29ad2d5b251ac3a8366c7938e636cc71b9306cd8e730d99ccd073a398d63a751ce8764cd0d5ac8d65cb5334439b34d1b6686ccd3726c6c1ab53a1ad2e94b46cd56a8da6ab54356c8d5b24d6a943d6372ce7183d1d6079c731d8dc07a98b9366c66ce29b363365ad1474b53472b6366c5b38a35a5b29d2d41b2e41cb6cc6d91b66368758db360db8c6d9036c78738d8e71b03ac764764cf261d3a3b3634741cb39686b4b56a535a8d8d9b1c6cb668a6b4b6a51ac3a81d9a2db26d1b1b59b23983566ad90e9674b19ab648e6cd3547366c6a1ccd3699a1aad631acba5a4b40
  decide +kernel

theorem part_llrlrlllllrlllrrrlrll : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.r.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.r.r.l.r.l.l (by decide +kernel) part_llrlrlllllrlllrrrlrlll part_llrlrlllllrlllrrrlrllr

theorem part_llrlrlllllrlllrrrlrlr : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1f98b4750ba4
  decide +kernel

theorem part_llrlrlllllrlllrrrlrl : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.r.r.l.r.l (by decide +kernel) part_llrlrlllllrlllrrrlrll part_llrlrlllllrlllrrrlrlr

theorem part_llrlrlllllrlllrrrlrr : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x7b9e87381ce71d3a3b1d01b6eb41bd0798ec3d1d80dec3c1aec71b36399b10dba3b1acc0e9b2d349d365a601d73b0e7039f0bc71b836e706f07635a68f31d0072e66c396a6c8da6c6ce61cd8d8d68d6436c6e1b361ad2c6b6636cd8368d5a583b31d472e66c3666b1b21ad9b0d58db61b86cd86cd8b00
  decide +kernel

theorem part_llrlrlllllrlllrrrlr : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.r.r.l.r (by decide +kernel) part_llrlrlllllrlllrrrlrl part_llrlrlllllrlllrrrlrr

theorem part_llrlrlllllrlllrrrl : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.r.r.l (by decide +kernel) part_llrlrlllllrlllrrrll part_llrlrlllllrlllrrrlr

theorem part_llrlrlllllrlllrrrrlll : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x738d9a6b50e71c39c6d61ba2367473b06e86ad89acd98d364399ad368738d66ccd0733639c70766c3ad0eb4636cd366c1ba1ba883997326ce2d991ab5649acb5a68a6cb5365b234ea51b2b65a8adaa51b362d9c4d9cc5b36235a6a69b34d63584e669ac6cce635a168e65b26ce2d91ab5649acb5a68a365b26cb469d29aad968a0
  decide +kernel

theorem part_llrlrlllllrlllrrrrllr : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1d8ec3b1d839e1ba376078f0d746ec06ce6e0de1b3603cc7986cece0de1d9b03c6767078f0ecd80369b61ce39c39c7381b36366cc36c9b646d9361b64db2373626d90366cd1b3366c1b06e366c6ce60d6c6b61ccd8dc9c6cc1b36366c3606cd8d9cc399b1ce3983671b346cd8e5c9b06cb66686b2d6688d9b46cd36686cd6399ac3a8ea41b63c3c71e3878f0f1c0d9b361b66c1b64db236cd89b710da9b646d9b136cd881b36366c366c6cd8360e6d1cce639c7381b36366cc36c9b1b931b64db236e26e40d9b31b336706c0e6731cce70738e70e71ce06cd8ec5d8c6e439749b1d8cec63b17620d6b49b1b1b2d6d13748d983669ac6cd8d6846b4d6c366c73360d99b346cd8da686ad9986cb59880
  decide +kernel

theorem part_llrlrlllllrlllrrrrll : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.r.r.r.l.l (by decide +kernel) part_llrlrlllllrlllrrrrlll part_llrlrlllllrlllrrrrllr

theorem part_llrlrlllllrlllrrrrlr : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x79c3b0eceb4d681f603ccd8776c6c0ebb35a00dcce70f1c6e381ccda39c760d9ccd87339c6c1ccd8e71b01d7386ce70359b361b35a366cd0d5b301b366cd86cf039c6b637039c6cd8d9a366c760738d5acc0ed1b34e66c355b2c1b5a9c06f3879878f80d6e63b073363a730da6c7386d36c39c037339c3c71b6073368e71d8366cd8738e71cc1ccd3671b00e66e3c399e1b3b01ce371e1acd9c06d66cd0e71cc738e61b32d4d9c5b20ed1b34d9a355b2c00
  decide +kernel

theorem part_llrlrlllllrlllrrrrl : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.r.r.r.l (by decide +kernel) part_llrlrlllllrlllrrrrll part_llrlrlllllrlllrrrrlr

theorem part_llrlrlllllrlllrrrrrll : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1d938dc78761acc3e8e0d96c9b646cd8d68d66a3669b09ccd98d9b0b55a91b362d9b139c5b36235a6a6a6cd35a35a1399b1ab1cce635685a1b2e4d96356a4d56a5365b26ccb91a74a1b36399b19356ac8d96c9b646cd3668d9a3669b3426ce3668e66c2d56a90d9b1a9b29ad2d3658d64d572940
  decide +kernel

theorem part_llrlrlllllrlllrrrrrlrll : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.r.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1f13cdab9c439d418e5dc39c3c70762d9b51b66c4db3621cd8dce26d9b10366c761a0f1736c39c1d8b6f0d89b9a73a11ab69b1365ab5a21b95b8dc236cd89ab5a6d1035b191cf1c39e839c6ce1ce39b03a674c7633b18ec676306cec6c76381b2da9cd91365b3688d6ad526c3734e626cb5a73511b2d95ad44dd5206cd8d9a366cd820
  decide +kernel

theorem part_llrlrlllllrlllrrrrrlrlr : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.r.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1cb9cd8738396cdb236cd89b66c439b1b9c4db36206b63b0d83731e1ce3670e71ce06d9b0db0dcc9b646d9b136cd886d9373236cd89b66c40d9b1b361ccd9b06c0f1e6b073c1b36366c39b1b3607334ec67631d8bb18367633b18365b64e689b2d69ad4474b55b293686e673a1365b64e688d96ad689ad56ca40d9b1b346cd9b04738e70e71d8e0e71ce1b38e703726c7633b18f17887339368ec67631d8bb181cb5a4da36365b4d689cb5a46cc1b34d6366c6b420
  decide +kernel

theorem part_llrlrlllllrlllrrrrrlrl : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.r.r.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.r.r.r.r.l.r.l (by decide +kernel) part_llrlrlllllrlllrrrrrlrll part_llrlrlllllrlllrrrrrlrlr

theorem part_llrlrlllllrlllrrrrrlrr : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x75e3c1af1e02
  decide +kernel

theorem part_llrlrlllllrlllrrrrrlr : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.r.r.r.r.l.r (by decide +kernel) part_llrlrlllllrlllrrrrrlrl part_llrlrlllllrlllrrrrrlrr

theorem part_llrlrlllllrlllrrrrrl : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.r.r.r.r.l (by decide +kernel) part_llrlrlllllrlllrrrrrll part_llrlrlllllrlllrrrrrlr

theorem part_llrlrlllllrlllrrrrrr : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1e8eed8d80fe40fc273c3e0ed8db0d9c37361ce01bce1e37078f039c79878f381b98f30db1b1ce1b6370e7006ec4dc8ecd879c3c70f1e0d969ad06d66c39c731e38e61ccb535a5b201de18f9b1ce079c71cda35b0db1b600ef16cd83ccd87639c39c365a6b400
  decide +kernel

theorem part_llrlrlllllrlllrrrrr : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.r.r.r.r (by decide +kernel) part_llrlrlllllrlllrrrrrl part_llrlrlllllrlllrrrrrr

theorem part_llrlrlllllrlllrrrr : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.r.r.r (by decide +kernel) part_llrlrlllllrlllrrrrl part_llrlrlllllrlllrrrrr

theorem part_llrlrlllllrlllrrr : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.r.r (by decide +kernel) part_llrlrlllllrlllrrrl part_llrlrlllllrlllrrrr

theorem part_llrlrlllllrlllrr : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.r (by decide +kernel) part_llrlrlllllrlllrrl part_llrlrlllllrlllrrr

theorem part_llrlrlllllrlllr : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.r (by decide +kernel) part_llrlrlllllrlllrl part_llrlrlllllrlllrr

theorem part_llrlrlllllrlll : start.l.l.r.l.r.l.l.l.l.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.l.l (by decide +kernel) part_llrlrlllllrllll part_llrlrlllllrlllr

theorem part_llrlrlllllrllrl : start.l.l.r.l.r.l.l.l.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x7ad35e626bcc4366b41b1d9aec4d46cd68361f25e49d8b91e9720ceab18d769c2eb84e66ad916cd5c88d6569b2d2a3cc5d9c2798bae11d8b93595a06a6b5572d2887b133d898f98bcc4ec5e89d8b90d9d62ec419e55a8c0ecd353a87669a9aa6cd36503d8d3354e999a8730fa669d18e8ea4f48d58dd4af32668b556b4a4669ec99a745e58cbb3899a23a8ea475074c3e709e66a61e93b07d658e8f436364765c91d8eca1ad1b20f16729a9d5a9330
  decide +kernel

theorem part_llrlrlllllrllrrl : start.l.l.r.l.r.l.l.l.l.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x7c74d878f03ad32d643b34d4e66a1c3d9b0d8f1e1f06acd874ad0d6b469ce393350e6c766c36874d8d6b4681b556ad4875a6ca9aa6cd35a356a0c3b34e631d91d66b1ab473358d6a13d20f3398e70d9b1ac6cd0766c6cd86c1d9b1b1ad20
  decide +kernel

theorem part_llrlrlllllrllrrr : start.l.l.r.l.r.l.l.l.l.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x7f8e3701de2d9c6cd807ec80fc4f36b9c439c1b0f9d9c47831ae6c7383dc71373374236d3626b2d6a6b44372b71b11d9c4d5b4d881d283b1d3d3b388f06079b1cb361e6c0ecd8dd8a366d4366c6cd86d91b64d0e59b1b3636366c00f8ef1c780cf1e1e1d93a36cd870f1d3807f1c786c1e8f338d5cc307e67106cd8d9b07e13ce383d8dcb36718379607b1d1cec03a6e9c3599b50f46d83968d9c66cd8c72ad5b146b4b35472b66c639b38a35a66b49ab506ad03d8e3c1d61dacb919b59b23a0d6b41ab2d56a5ad20e79c61f1c786c72ba70d699b50f46ad83581eb1d1e0ecd60db4ce62d56d240daa69b526ccda9803f84f38e6c307e389f8f0f83660eb99c69cce6380fa1f338d0399b00
  decide +kernel

theorem part_llrlrlllllrllrr : start.l.l.r.l.r.l.l.l.l.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.l.r.r (by decide +kernel) part_llrlrlllllrllrrl part_llrlrlllllrllrrr

theorem part_llrlrlllllrllr : start.l.l.r.l.r.l.l.l.l.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.l.r (by decide +kernel) part_llrlrlllllrllrl part_llrlrlllllrllrr

theorem part_llrlrlllllrll : start.l.l.r.l.r.l.l.l.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.l (by decide +kernel) part_llrlrlllllrlll part_llrlrlllllrllr

theorem part_llrlrlllllrlrlll : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x7668de3360e364e6d616355a66ace54d459b54a3766b0e37461b36d1d81cad3539c5a729ad41d4ec386b4e59ca366c738d9339e85c836a36d44738d98d72a3cd4761d95d2834dac4e55a9aa6ad934d964d46720
  decide +kernel

theorem part_llrlrlllllrlrllrl : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1e71ce0de70bb21bcc586c73aa39c366766b1b11b33cd20f53651d80ea6e3636371a6cc76380d5ce39c39c7381ace6c3ce366c1db1b6076c6c0d5e71b383d8ec0ec0d9b1ad8d6c1d9b1b360ecd8d9b035b36366c073363b3636687671b3607574039e713b306f389d41b335a7383b36366c39b1ce0766c6cd80d5a79c6ce1ce39c0f4c03673349d68d66a6b35846ccdd486cd5cb44d69cc751aad5a88d96a1d99a72e635c86cd8d9b0d0f4d69b310db5a1cce635cc35a9cce43669b36186cd975201e5a73398375a3cc31b46dd44d1ba98dc37969b8c31b41cab4e99b480
  decide +kernel

theorem part_llrlrlllllrlrllrr : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1ae71ce1ce39c0d69e71b383ce0f306f38e7079c186cd8e63b36366c1d9b1b3606d9b03997671b343ce36703a06ce8f385d1e6c6d83ce0ecd03798b3b636c1e70606b6336368d99a366c66b46b4e634d1b2d0d99d6c6c46b3a86cd53c6cd4d9b08d99b403ba1bad1e618da36ea268dcf279861b60d56cb5039ce398e71ce06cd8db0d9b0db36366c1b66c6cd81b369b0369b19d96a3b34d90c366c6cd86cd8766c6cd0db36366c0e6c6ad60752dd510d9b1b361d9b1b360ecd8d9b035b6360732ece36687671b3607606cd8db0da6b436cd8d9b06d9b1b3606cd9a6b40da6c6c765a8ecd3643035a65ab5a29a72d49b356b44e9a71aad6a2365a3666ad68b4681ea3725a9b75134dc91c0
  decide +kernel

theorem part_llrlrlllllrlrllr : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.r (by decide +kernel) part_llrlrlllllrlrllrl part_llrlrlllllrlrllrr

theorem part_llrlrlllllrlrll : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l (by decide +kernel) part_llrlrlllllrlrlll part_llrlrlllllrlrllr

theorem part_llrlrlllllrlrlrlllll : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x6cec6e1b0dd8e0d5a6a6cd35a0d9b1b38750ec9d1c6b48d9a6b346cd8d9b1a73341b586cd366c26b5a6a2e90d6731b3986d1b26cad358d999b2c733438e91b34b366c58b4d5aa9435ad8e8738e70e71b0d5ac86b6369ad1cc61ccec6ce1cd0d9b360d9ac6ad60e71ce1ce39c135b26b61c6b4b5a6886b3398d9d30d71b60da68da9b166cb1d1aab5626cb394b4d9b162ea40d56ccd4750
  decide +kernel

theorem part_llrlrlllllrlrlrllllrl : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x732d4d963671726e2c356c9ad1b2d9c4d720d59a6b4acd0
  decide +kernel

theorem part_llrlrlllllrlrlrllllrr : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.r.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1f4ec0f8369b46cd68d1b4da366839d9b0db3606ec7606b53968d69ad0da9b4738e60756c83f0e1f61c1b4cd9b1369d1b4d88733b8761bc0e71e70dce0ec7603666b31b34d9a0c39d873c1e706b4d68ed36839c76076368eb1d90f8e0d69b1d1cce81d8ec37839c73a60e99d8ec1ce8e6c0d69b1b361b3636c0d9b86ce1b8d91d93c8d9a1b98d9b0d6c6ce0ecd87646d937206b3366606d6366c6c6ce31ab50db334e7188396b99b1d3606d9cc760d9ccb9907ce0f8366cd87361ab5839d8ec3b1b606e706b34d9a3669b3606b5a81bb0e74371b83674786ce36740ec6d1d9a3b21cce706b8e3666ce035b2d91b368e70e6d1ce0d659ab06b2da6d1ce1b4da39c1d00
  decide +kernel

theorem part_llrlrlllllrlrlrllllr : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.r.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.r.l.l.l.l.r (by decide +kernel) part_llrlrlllllrlrlrllllrl part_llrlrlllllrlrlrllllrr

theorem part_llrlrlllllrlrlrllll : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.r.l.l.l.l (by decide +kernel) part_llrlrlllllrlrlrlllll part_llrlrlllllrlrlrllllr

theorem part_llrlrlllllrlrlrlllr : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1f38c3dc5a0d6b9c738763b01d9b3463ce2d903ec2791d63999ad0dac6cd8d8db18e95a03e71c1f2d1e5c81f2d1d68e71cc6b340366ad19acd8b594d5a6b1728d9b169a8d9b169b362d46cd2d3503b33961d6875a74366c6c6d2d0ec7321d3366c6b46b49b2cd96335a41e5b2c6cd8d8d96c83ad35a66ad40eccd68d66366c6b46cd881ab3555ad3340
  decide +kernel

theorem part_llrlrlllllrlrlrlll : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.r.l.l.l (by decide +kernel) part_llrlrlllllrlrlrllll part_llrlrlllllrlrlrlllr
