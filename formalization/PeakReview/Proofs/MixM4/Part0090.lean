module

public import PeakReview.Proofs.MixM4.Part0089

/-! Mixed root 4, leaves 1768558 through 1787617 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrllllrlllllrrrll : start.l.r.r.r.l.l.l.l.r.l.l.l.l.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1b33670d35a366c6c6cd8d9b069b39c0d5b8e1cccd686cd8d8d9b4c6cdc0d939c6d8db00dc66ce1a6b47663699cc0d9b1b1b3616b1b8d70dc369b0d39c71cc1b2acd959a83674674e30d9b1b1b36366c19b39c1b36366c366c6cd8339b06ccd36736873370371c6b9c0d9b1b31b363673072733a6d806cd366c6cd834d9ce0d9b1b1b36366c1a6ce7036666ce74371b069cb6c6d81b38d366c6ce7034e5b636c01b36366c35b1b360b71b878dc135a6c6cd86b35a35a6b419b35a366c366b46cd682366c6e1ad8d6c39728ec6d86b50366c6c6cd85ce366c371b826cda6366e0d726c34d9b1b36986b35a359b41a1ccd39b0d9b1b1cb46d8db0e5c8073636371c0
  decide +kernel

theorem part_lrrrllllrlllllrrrlr : start.l.r.r.r.l.l.l.l.r.l.l.l.l.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1b638d8e39b1b16c3666ce1b26cd8d8d9b360e83666969b33663683569b2da31ad35434e9c6b0dc716c6ce2d1b36366c3668e35b361b361c1b36370b639b1b85b0d9b1b36366c1d1b3636366cd83a06b4d68d99b6172dc23569cad1b2da33666d860726ba39720
  decide +kernel

theorem part_lrrrllllrlllllrrrl : start.l.r.r.r.l.l.l.l.r.l.l.l.l.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.l.l.l.r.r.r.l (by decide +kernel) part_lrrrllllrlllllrrrll part_lrrrllllrlllllrrrlr

theorem part_lrrrllllrlllllrrrrll : start.l.r.r.r.l.l.l.l.r.l.l.l.l.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6cd8d9b0db1b360b635b1b361cdb058d9b1b361b35a366d066ce706cd8d9b0d9ac6cd682d9ce0366c6cd86cd8d9b05b61b36366c35b1b360b61b370d9b0d9b1b360e4e71d3b0366c6cdc1b36366c1a6ce74039c6e1738d89b35a366b436a6b5a0b6c6cd61cda11acdb1721b8dc39e0b9b1ce1366b46b35a1b35a366b416cd6366b0dac6cd608db1c6d8db0e5c8e9d1ad00d998
  decide +kernel

theorem part_lrrrllllrlllllrrrrlr : start.l.r.r.r.l.l.l.l.r.l.l.l.l.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1b36366c366c6cd82d9b8366c6cd86cd8d9b05b60d9ce1b361b4d8d9b06ccd9ce06cd8d9ce0d9b46cd834e71d3a0366c6b46cd8d9b066ce706cd8d9b0d9b1b360cd9ce06ce34d9b636c1ba370371c6ce70366c6cc6cd8d9b4db01b8cd7380366c6cd86d36c178dc39e09ad35a35a6b4359ad1ad35a0b66b46cd686cd68d9ad046cd8d8d6c6b61cb91d8ec35a06cd8d8d9c2dc6e1e3704d69b1b86b4da19acd68d66c359ad1acd68235a6d86cd8d8d636c6d872e40371c788
  decide +kernel

theorem part_lrrrllllrlllllrrrrl : start.l.r.r.r.l.l.l.l.r.l.l.l.l.l.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.l.l.l.r.r.r.r.l (by decide +kernel) part_lrrrllllrlllllrrrrll part_lrrrllllrlllllrrrrlr

theorem part_lrrrllllrlllllrrrrr : start.l.r.r.r.l.l.l.l.r.l.l.l.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6b8b95a366c6cd87361a6cd39c30db61b19b8e2d1b36366c366cd8366366c6cd86cd870397472d6c2d6c46d2d68d5b45cb6c20cd9b84d69ac72e335c472b4e568d6cd873619b338c1b36972369c6b70b69066d88
  decide +kernel

theorem part_lrrrllllrlllllrrrr : start.l.r.r.r.l.l.l.l.r.l.l.l.l.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.l.l.l.r.r.r.r (by decide +kernel) part_lrrrllllrlllllrrrrl part_lrrrllllrlllllrrrrr

theorem part_lrrrllllrlllllrrr : start.l.r.r.r.l.l.l.l.r.l.l.l.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.l.l.l.r.r.r (by decide +kernel) part_lrrrllllrlllllrrrl part_lrrrllllrlllllrrrr

theorem part_lrrrllllrlllllrr : start.l.r.r.r.l.l.l.l.r.l.l.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.l.l.l.r.r (by decide +kernel) part_lrrrllllrlllllrrl part_lrrrllllrlllllrrr

theorem part_lrrrllllrlllllr : start.l.r.r.r.l.l.l.l.r.l.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.l.l.l.r (by decide +kernel) part_lrrrllllrlllllrl part_lrrrllllrlllllrr

theorem part_lrrrllllrlllll : start.l.r.r.r.l.l.l.l.r.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.l.l.l (by decide +kernel) part_lrrrllllrllllll part_lrrrllllrlllllr

theorem part_lrrrllllrllllr : start.l.r.r.r.l.l.l.l.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1b36b0dc2d9b1b44d69cb91cb4d9721b58d72d05ad68d9cb4366d608d69b370b710dac6c69738d9b4366e09cb9365b2396ccd235c9d0b99b2d91ad363596b21ad68d9cb9046b4e5a5b3620d5729cccb71b11ad3657286ab6746935ac82d6c6c5b4e26d35ad0e6c2e6d1b846b365a1b39c36c2d9cc6d1359cb46b365c86d635ad05ad8d9b4e0d9b608d69b362d906ad36716ca35ad0d95ca736362dc6c46b36716a04
  decide +kernel

theorem part_lrrrllllrllll : start.l.r.r.r.l.l.l.l.r.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.l.l (by decide +kernel) part_lrrrllllrlllll part_lrrrllllrllllr

theorem part_lrrrllllrlllrll : start.l.r.r.r.l.l.l.l.r.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x736a370b4dc716359ad1acd9721b58d5ad05a6d4d6b439b42c35ac6ce58736b05a6cdb0dc2d1cb8e5c5b235c5ad1b3639b0ce5c4359e4b91cb35b385b482dc4d9cb473365c86d68d9cb41683959a9cda8d8b367161b8d8b4d99636b46b3968736a16c9cda8dc2d02
  decide +kernel

theorem part_lrrrllllrlllrlrl : start.l.r.r.r.l.l.l.l.r.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrllllrlllrlrrl : start.l.r.r.r.l.l.l.l.r.l.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x73a362d36716359cad472d371b16cc86d36b41ce8f05b4d6ad0dc3c48dac6b9687385b3c2736a370b646ce2e4f1e86e1738d88e786e179276c36b60f1e82f1da1ce10d672b51ab4e656cc835ac6b39686b6366ad0335a6ccb9472d39c6c5b3886d4d6ad074dac39b6060
  decide +kernel

theorem part_lrrrllllrlllrlrrrl : start.l.r.r.r.l.l.l.l.r.l.l.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x72e396e16e2365ad1b336c3396c60d674b91cb37317482db13672d1b4cdc5b21b5a3672d05c8d9b1b361b4db05b1b635b0e70b1b368d9b0d9ad1b35a0b71ce8366b1b3686cd6366b416cdc06cd8d9b0d9b1b360b6c366c6cd86d35b05b0d9b1b361b35a359cd072db06cd8d9b0d9ad1b35a0cdc7380738d8b71c4d6b46cd68736b05b635ac39c2359b9c2e436c6b61ce173c3709b35a359ad0d6b46b35a0b66b46cd686d4d6b411ad373866d881cb1cd8d8b67136c6cd873685b36c3708d9b36370369ad87385b3709b36366c36b1b35a0b66c6cd86d36c11b33a761ad1b8d80e56a6e362d9c46b9686e38b664da6b586e17368d88d66e2d0350
  decide +kernel

theorem part_lrrrllllrlllrlrrrr : start.l.r.r.r.l.l.l.l.r.l.l.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6b3968d66cb90dac6b5a0b936b1ad6873685a371b16ce26d8d6b0e6d0b9b61b846cd686d35b0dc2ce6c6c58d9ad1b35a1b358d9ad05b361b36366b0da6b60b701cad371c5b3235b0d9c5ca6d36b0dc2e71b11b35a069ab4d9c5ca36c3665ca7368d8b71c46b5a0d6b4746b4d95ca36c0d0
  decide +kernel

theorem part_lrrrllllrlllrlrrr : start.l.r.r.r.l.l.l.l.r.l.l.l.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.l.r.l.r.r.r (by decide +kernel) part_lrrrllllrlllrlrrrl part_lrrrllllrlllrlrrrr

theorem part_lrrrllllrlllrlrr : start.l.r.r.r.l.l.l.l.r.l.l.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.l.r.l.r.r (by decide +kernel) part_lrrrllllrlllrlrrl part_lrrrllllrlllrlrrr

theorem part_lrrrllllrlllrlr : start.l.r.r.r.l.l.l.l.r.l.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.l.r.l.r (by decide +kernel) part_lrrrllllrlllrlrl part_lrrrllllrlllrlrr

theorem part_lrrrllllrlllrl : start.l.r.r.r.l.l.l.l.r.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.l.r.l (by decide +kernel) part_lrrrllllrlllrll part_lrrrllllrlllrlr

theorem part_lrrrllllrlllrr : start.l.r.r.r.l.l.l.l.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x6ccb94e6c6c5b8d88d5ab4371b16d389b58d6b439b0b66d61b846b39b1683572b46d86ad36716ca35cad02d5b32d1b4732d371b16ce235ac1d4e35ab46d04
  decide +kernel

theorem part_lrrrllllrlllr : start.l.r.r.r.l.l.l.l.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.l.r (by decide +kernel) part_lrrrllllrlllrl part_lrrrllllrlllrr

theorem part_lrrrllllrlll : start.l.r.r.r.l.l.l.l.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.l (by decide +kernel) part_lrrrllllrllll part_lrrrllllrlllr

theorem part_lrrrllllrllrllll : start.l.r.r.r.l.l.l.l.r.l.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6
  decide +kernel

theorem part_lrrrllllrllrlllrlll : start.l.r.r.r.l.l.l.l.r.l.l.r.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6cd8d96c8e365b1acb6470d9b1b1b2d9b06cd8d98d996a0d99b1b2d1ad6365a1ad99b0d99ad603666cd8d9872d86cd8d9b1b360cd9b06b66c6b0d9b0d96cd8d9b06e06ad9b1b0cec3666cd8d9b06760d99b32d91c6cd8d9a5ac8e0366c6d8374e0d6cd8671b2d9b0ce1acd65b0cd66b2d9186b365b0cd66cb6463666b1b635681ad3635b1b360b66c35a6b46cd6c1730d96cd8d9b06b86b34d9b1b360dc0d9a6cd8d9b066b61b34d9b1b360cdb076668d9b0d5b34d61701b36361e60
  decide +kernel

theorem part_lrrrllllrllrlllrllr : start.l.r.r.r.l.l.l.l.r.l.l.r.l.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x6b670b8e66cd858d6cd85c6b66c33836cc5c6b66c2e1ccd96c38d9b1b2d91c0d9b1b85a736362c6cd8d9b1b360e366c6cd85ce06ccd9b0b6366c73616c35acd86b86cd35a6c2d9b00e6c6c367383671cd859b3636c2c73366c2d8e66cd85b06b66c336399b36198d6cd85d1ad9b0b81b8e2cd996366c6e16c736362c366c6e169cd8d8b1b36366c2d9b0d9b1cd85cc06d8d86dc0
  decide +kernel

theorem part_lrrrllllrllrlllrll : start.l.r.r.r.l.l.l.l.r.l.l.r.l.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.r.l.l.l.r.l.l (by decide +kernel) part_lrrrllllrllrlllrlll part_lrrrllllrllrlllrllr

theorem part_lrrrllllrllrlllrlrl : start.l.r.r.r.l.l.l.l.r.l.l.r.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6b66c3963666b4d8670ecd1b66c361acd69ac33835acd8671b335a6c3386cd8d9b0d656b2366c6cd2d91c0d9b1b361ad9b071b35b0dc2d86cd8d6366c6cd8366c366c6cd86cd8d9b06c1ad36366c6cd8370d9b1ad1b6366c16ce0d66cd8d9b06d361acd8d9b1b360e5b00e6c6c36738366c6cd859b3636c2c6b66c396399acd86c1ccd9b0cd8d99b36198ecd1b361b2d9b0b81b8d8b36716366c6cd86b66c1c6d8d6c368c369ad1cd85b1cda370b1ad36366c6cd8368d9b1ad1ad9b0701b386dc0
  decide +kernel

theorem part_lrrrllllrllrlllrlrr : start.l.r.r.r.l.l.l.l.r.l.l.r.l.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x736362cdc7163671b4d871b3636c2c39c6cd859b3636c2c6b66c358e66cd85b03959a9b4d8cd99686e38b36658d6c6b46b471cd8d8b6036639b0d9572a6d8d8b367161cd8d8b371c53671cd85a6cd8dc2c1acd5a6a3959a9b8e2d39581c9b0
  decide +kernel

theorem part_lrrrllllrllrlllrlr : start.l.r.r.r.l.l.l.l.r.l.l.r.l.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.r.l.l.l.r.l.r (by decide +kernel) part_lrrrllllrllrlllrlrl part_lrrrllllrllrlllrlrr

theorem part_lrrrllllrllrlllrl : start.l.r.r.r.l.l.l.l.r.l.l.r.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.r.l.l.l.r.l (by decide +kernel) part_lrrrllllrllrlllrll part_lrrrllllrllrlllrlr

theorem part_lrrrllllrllrlllrrl : start.l.r.r.r.l.l.l.l.r.l.l.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b33635a3672e18d6ccd86ccd6cc0d6cc6ccdb073a835b3166cd9b0b1ccd97233969b2d9186cd633666cb918d99ac6d988366c6d0e366b86733968c6ccd6b0db11b3358db136b1ad81ad9c2cd9b36163b3859ad9b0b0e5a6cb6466b670b1ad98cd9b2d181b3635b0635b31ab61ce873a361ad968b59b2d44d99ac6d48d9b1d26d98d6c06c99acd8e4e9b60e9b61b0ecc56b668a6d4b5ac46d4b5ac4d6c6b6036630
  decide +kernel

theorem part_lrrrllllrllrlllrrr : start.l.r.r.r.l.l.l.l.r.l.l.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6cd68cdb16359b1ad9b06b5a35720d9b1ad1b358c6ccd99b0d9b1ad9b00d73859b3670b1e6358d6ce161b98b8d73858e672e4672d8e5c8c0d9b361b60f0db166b98b1acd68cdb161b35a336c58d69b1cb46cd70c1ccdc2cdb1b14d6ce19b39b0b0d6ce166ce6c2c6e70b35b38581cd8dc1c366c6c6b66c1ad98e5721ad99b0d99b3636606b666c3666b660e9b6606b66c2ce66cd858d5b361b2b646cd8d96c8c3666cb6466cb6365b231b336356cd8366c6b1b2d01b363619ad98e568d9ad13666cd8d61b33583666b661b34d61b6635b3035b36166cd9b0b1e636c6c35b36161cb6365b2335b36163669b1b2d1b365a20d9b1b430
  decide +kernel

theorem part_lrrrllllrllrlllrr : start.l.r.r.r.l.l.l.l.r.l.l.r.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.r.l.l.l.r.r (by decide +kernel) part_lrrrllllrllrlllrrl part_lrrrllllrllrlllrrr

theorem part_lrrrllllrllrlllr : start.l.r.r.r.l.l.l.l.r.l.l.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.r.l.l.l.r (by decide +kernel) part_lrrrllllrllrlllrl part_lrrrllllrllrlllrr

theorem part_lrrrllllrllrlll : start.l.r.r.r.l.l.l.l.r.l.l.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.r.l.l.l (by decide +kernel) part_lrrrllllrllrllll part_lrrrllllrllrlllr

theorem part_lrrrllllrllrllrl : start.l.r.r.r.l.l.l.l.r.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6
  decide +kernel

theorem part_lrrrllllrllrllrrlll : start.l.r.r.r.l.l.l.l.r.l.l.r.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6cd8d8d9b1b360d9b1b31b2d9b03666cd8d9a1accd9b1b36035b36361b3366c6cc1d936cc0d96c6cd8b646d86ccd9b1b0cdb06cd68d9b0d9b171ad35a3836719b361b362e366c5c06cb6395a366c6cb6474366c6c6b2d86cd8d9a35a699b2035a6b46b4d686d6359ac1d0e5b361b2b646cd8d96c8e1b34d8d9b1b360d9b1b31acb506cccd5b360d9a6c6cb435b3361ad9b1b01b3366c6c35b0d9b1b36366c19b360d6cd8d61b39c1b2d9b1b360d9b0365b1b362d91d86cb66c6c2ec1b2d9b0d995b23669b34b64701b363686b69b40
  decide +kernel

theorem part_lrrrllllrllrllrrllr : start.l.r.r.r.l.l.l.l.r.l.l.r.l.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6cd68cd9ad18d9b1b1ad9b06cd8d9b0e5a0d9c6b1b3635a1b3366c6c366c6cd8d9b00d6cc71b366c2d86d98d9b0d6cd86cd81b4b35b3170e66a69cb8d972360366d1b839c74e8373171ad9c2e1cce5c38d9c6cb91c1b358ce672d18d69b1ad9b06cd8d98e5c81b3366c2d8d9b1cd85b0d6cd86e1b3366c6c37035b385b1ccd9b0b61ad9c2db0d6cd85b601b36370738e740
  decide +kernel

theorem part_lrrrllllrllrllrrll : start.l.r.r.r.l.l.l.l.r.l.l.r.l.l.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.r.l.l.r.r.l.l (by decide +kernel) part_lrrrllllrllrllrrlll part_lrrrllllrllrllrrllr

theorem part_lrrrllllrllrllrrlrl : start.l.r.r.r.l.l.l.l.r.l.l.r.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1b36366c3656c8d96cd86cad94366c6cd86cd8d9b06cd8d9b0d9b1b360366c6cd86cd8d9b06cd8d9b0d96c86cd8d8d9b1b398366c6cc6cd8d9b00d99b36366872e1b36366c6cd835c1ad9b1b30d9b1b361ce0d99b370d9b06d39c06b669b0d9b0d99b36366866d8369ad1b361b362e35a6b4706ce3366b4366c5c6cd8b80359cae51cad36716cc86cdad06d836cd86db0d86ccd9b1b0b86cd8d9b0d656c8d96cd86cd2b6506cd8d9b0d95b2366c6cb6470d9b1b361b36366c1b36366c3596cd806cd36366c6cd8336c366c6cd86cd8d9b05b8359b36366c1b3386ccd8d9b1b360e5c0d99b3635872e1b36366c6cd8336c1ad9b1ac35a7383666cdc366c1a6e601b58d69ab439b0e0
  decide +kernel

theorem part_lrrrllllrllrllrrlrr : start.l.r.r.r.l.l.l.l.r.l.l.r.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1ad98e399b36163cc6d8d86b66c2e0dcc59ad98b1b36366c395c8e71b2e47036c6c6db06736370b46cd8d9b1b360d9b0d9b1b1b36366c1c1ccd6c6c38d9b1cd85b0d6cd86cd86ccd9b1b0f00dc70dc73839c6cd85a6ce39b0b1ad9b0d8e66b4d86c1ad9c2e399b36163b31b361ad9b0b81b8e2cd996366c6cd86b66c1c6d8d9b0da30d9b1b85b1cd8d8b1b36366c6cd838d69b1ad8d9b0701b386cdc0
  decide +kernel

theorem part_lrrrllllrllrllrrlr : start.l.r.r.r.l.l.l.l.r.l.l.r.l.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.r.l.l.r.r.l.r (by decide +kernel) part_lrrrllllrllrllrrlrl part_lrrrllllrllrllrrlrr

theorem part_lrrrllllrllrllrrl : start.l.r.r.r.l.l.l.l.r.l.l.r.l.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.r.l.l.r.r.l (by decide +kernel) part_lrrrllllrllrllrrll part_lrrrllllrllrllrrlr

theorem part_lrrrllllrllrllrrrl : start.l.r.r.r.l.l.l.l.r.l.l.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x73366c3666b0db31ad983a6d91b0d9ad19ace5a31b36358e5a3672e186d8d635b18d6d86ccd80d9b0e3669ac6d8d686b6668d96d81b6635b60e741ace5a335b3858d9cb866ccd97230d6b19b3968c6ccd636c6b01ad3618d6c5b3626d98b6c474b6c4d721b66365a35b2c4d99b363661acd3582d9b16cd89ad98b5b1066ccd8b94db16b6236c5ad89cba435b2c5b365a26ccd636c6b05cba4d6d1ad8230
  decide +kernel

theorem part_lrrrllllrllrllrrrrl : start.l.r.r.r.l.l.l.l.r.l.l.r.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b1b360d9a6c6cd8d9b035b3361ab669b036cc6b666c1d3a0e5b361b2b651cb6365b231b36366c365b360d9b1b361b2b641b36366c365c8e5b361b2b643666c6cd8d9b06cd36366c6cd80366c6c3a3669b1b36366c1b3636639686b669b0d99b3636606b666c3666cd8d60e9d981cb6365b23399acd858d9b1b361b2b646cb66c3656ca0e5b361b2b646cd365b231b336366c6cd8366c6c6cb406b63618
  decide +kernel

theorem part_lrrrllllrllrllrrrrr : start.l.r.r.r.l.l.l.l.r.l.l.r.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1b38d6b0d9a6c6ad0e66cd86cd8d9b1ac0d9b386ccd99b06b98d6cd80dcc59ad9c2c6b66c395a8d71b2e461b35a3359ad18d9a6c6b66c1b36366c39680d9b1b836c35b1ab46cd68c6cd8d9b1b30d9a6c6b41b38d6c366c6b435b361b3366c6c06b670b366ce163cc6d8d86b66c2c359cb466b670b1b36366c395a399b2e4606cd8dc1e0
  decide +kernel

theorem part_lrrrllllrllrllrrrr : start.l.r.r.r.l.l.l.l.r.l.l.r.l.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.r.l.l.r.r.r.r (by decide +kernel) part_lrrrllllrllrllrrrrl part_lrrrllllrllrllrrrrr

theorem part_lrrrllllrllrllrrr : start.l.r.r.r.l.l.l.l.r.l.l.r.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.r.l.l.r.r.r (by decide +kernel) part_lrrrllllrllrllrrrl part_lrrrllllrllrllrrrr

theorem part_lrrrllllrllrllrr : start.l.r.r.r.l.l.l.l.r.l.l.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.r.l.l.r.r (by decide +kernel) part_lrrrllllrllrllrrl part_lrrrllllrllrllrrr

theorem part_lrrrllllrllrllr : start.l.r.r.r.l.l.l.l.r.l.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.r.l.l.r (by decide +kernel) part_lrrrllllrllrllrl part_lrrrllllrllrllrr

theorem part_lrrrllllrllrll : start.l.r.r.r.l.l.l.l.r.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.r.l.l (by decide +kernel) part_lrrrllllrllrlll part_lrrrllllrllrllr

theorem part_lrrrllllrllrlrll : start.l.r.r.r.l.l.l.l.r.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6
  decide +kernel

theorem part_lrrrllllrllrlrlrl : start.l.r.r.r.l.l.l.l.r.l.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1b38d9b4367382e66ce1ad84d66cb46cb536c6c5ac86b35a359b2e419b358d5a72b350db1b360c359b8b4366b46d46b535728db06ce8d9b50726d8e8d69ab51b43671b368346cd8ce56366e1c9b38d8d0d6c66cd8b1b98d9c35b386cc0e5a6b2d91b2d5a371b19cb30393956a9b38b366586ce2cd9c58d9b85a738d8b06cd69b0d66a72b4e5681c8738cd5c9ab946d3680
  decide +kernel

theorem part_lrrrllllrllrlrlrrl : start.l.r.r.r.l.l.l.l.r.l.l.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x72d6c4dd235b30e59d2c6d8cd9ac60e5729b2d9c46d61b2d9c4e5b6235b340db1b0d9b16cd89b62d9b11b5874b5b135b6235b341ab5395ca368d9c5b389ad8b66c46d606d8d8366b19acd68c6cd8d68d9ac61b3358d9b18d6ce1b335b01d8d98d6c58e9b386d8d983a59b62c6b4d5a366b4606cd8d8762cd6c58d9ad19b62c366b46762c6b63366b18366c59b8d8b1ae638d9b161ad8b35ce1636c5b1ad8b40d9b1b80d9b1b1cb93972366b40
  decide +kernel

theorem part_lrrrllllrllrlrlrrr : start.l.r.r.r.l.l.l.l.r.l.l.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x72b94d9728da36716ce272d6c46d60db1b46b4d5a8db03935a6ad1c6cae536716ce23686ce366b4741c8db1c9b362c74d98db1c874b36c58db8e1d8b06cd8b95366e19ce362366e1a6ce2c6d8e4d9ce1c81b386ce2b6714d7319b362c35b166cd8a6d8b35b160d5a9aae546ccae54e66c66ce2c0d983666b9356a39c0
  decide +kernel

theorem part_lrrrllllrllrlrlrr : start.l.r.r.r.l.l.l.l.r.l.l.r.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.r.l.r.l.r.r (by decide +kernel) part_lrrrllllrllrlrlrrl part_lrrrllllrllrlrlrrr

theorem part_lrrrllllrllrlrlr : start.l.r.r.r.l.l.l.l.r.l.l.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.r.l.r.l.r (by decide +kernel) part_lrrrllllrllrlrlrl part_lrrrllllrllrlrlrr

theorem part_lrrrllllrllrlrl : start.l.r.r.r.l.l.l.l.r.l.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.r.l.r.l (by decide +kernel) part_lrrrllllrllrlrll part_lrrrllllrllrlrlr

theorem part_lrrrllllrllrlrrl : start.l.r.r.r.l.l.l.l.r.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6
  decide +kernel

theorem part_lrrrllllrllrlrrrl : start.l.r.r.r.l.l.l.l.r.l.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1acd6a356a6cd8b950d6b1b35833671b35a368738d9c18d9b19b3626cd9c34e67361a1ad8d366c63b1c9ae639072d371b16c8d9726ce362db1b1066acd4e71b19b8d8c367166ccb1b3670e4e66d860d9b2e46b34d65b20d0dc66ae4d68da6c0d56a9b4cd961ab65357286cd6a35a6ad5069ad35728db0d5ca6cb5c46d8366d1b35a36c0e474d36c639c9d8e436672c6e36366c0d9b16cd89ad9c3399b6186ccd6c639a6b98d03935b166cd8b1b63670d6ce1c1d2cd6c58e966d8b072b4d58d9c6c66d8d8c36659b32c6b670e4e66d8606cc1b3636397272e51ad35a80
  decide +kernel

theorem part_lrrrllllrllrlrrrrl : start.l.r.r.r.l.l.l.l.r.l.l.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1ad936c6cd8366d8736835729ae586b535b20e6c6c396729b3366c61ad935b1b21b2d71396d88dac395d29cb3a581b36360db1b3706d35cc1cda39c1b363698e66cd86d8d8366c6c9ae6399b601cd8d86cb66b18d9b61b38d60d6c73361b635b303b166b62c736636c586ccd9ad18dc6c6cd630366c6c0d9b1b1b6368e5c8e71ae40
  decide +kernel

theorem part_lrrrllllrllrlrrrrr : start.l.r.r.r.l.l.l.l.r.l.l.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1cada539674b0d729b2d90d56a9b6336651b2b65399b62c0d98d716ce272d6c46d872b6c5396762c1ad356a368e5729b2d9c46d81b38365b358c73366c366c6b06cdc3666c35cc6cd9c076364d6c723a6c9b636439c9d8b1b3636359ab406e3874b36c58d9ac6762c35b19b35a31b38d6c366b18366c66ce2c6d8d9c35cc61d8cd6c58e9b361b62c0db1b0371c74da3972371b40
  decide +kernel

theorem part_lrrrllllrllrlrrrr : start.l.r.r.r.l.l.l.l.r.l.l.r.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.r.l.r.r.r.r (by decide +kernel) part_lrrrllllrllrlrrrrl part_lrrrllllrllrlrrrrr

theorem part_lrrrllllrllrlrrr : start.l.r.r.r.l.l.l.l.r.l.l.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.r.l.r.r.r (by decide +kernel) part_lrrrllllrllrlrrrl part_lrrrllllrllrlrrrr

theorem part_lrrrllllrllrlrr : start.l.r.r.r.l.l.l.l.r.l.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.r.l.r.r (by decide +kernel) part_lrrrllllrllrlrrl part_lrrrllllrllrlrrr

theorem part_lrrrllllrllrlr : start.l.r.r.r.l.l.l.l.r.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.r.l.r (by decide +kernel) part_lrrrllllrllrlrl part_lrrrllllrllrlrr

theorem part_lrrrllllrllrl : start.l.r.r.r.l.l.l.l.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.r.l (by decide +kernel) part_lrrrllllrllrll part_lrrrllllrllrlr

theorem part_lrrrllllrllrrlll : start.l.r.r.r.l.l.l.l.r.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel
