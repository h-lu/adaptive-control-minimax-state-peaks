module

public import PeakReview.Proofs.MixM6.Part0010

/-! Mixed root 6, leaves 193735 through 210889 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M6

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrlrllrrl : start.l.r.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6ccd8cd9935b1b3619cd88d9a6cd86c6ccd9b0c3669b3619ad89b34cd6434d59ab1ae62d46b513a6d866e278b46cd8d9b0d36c6d84da6cd86c73a21ad8d6c2d4e9c5a366c6cd19b6389b36366d0ce6416b34e659ac35a6ad08d9b1a73635b06c6b34da6c31b36353366c6986cd336649b635b0dc6b60d6c366c6cd86366c6cd86cd8d9b06b61b36366c35b1ad8360d6c6b1ad8d6c1b1b34d9c26cd8d8d98d3669b181ad1b33662d93665a8d5399b169b4d8da6c2d646cb35608d99cc5a6ccb46a9b34b35a71d385a8d5aa16b49b4d358cd4d59a8d54b5a50
  decide +kernel

theorem part_lrlrllrrr : start.l.r.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x7d3b07683ba3b470e67583ac71d8e03f0bd987d01e71db0e3873363b1c7300fb067b8d836ecd01bc78799b0763b30763689d8f0ec3e1e1e6c7380f3361b61d99b0e7200db4f0e70da743a691cb98db1e1e66c0ecd8e70d61d99b1ac81e5b266ba487359cc6d986ada86d4d688d734d35a68c0
  decide +kernel

theorem part_lrlrllrr : start.l.r.l.r.l.l.r.r.ok :=
  Work.join start.l.r.l.r.l.l.r.r (by decide +kernel) part_lrlrllrrl part_lrlrllrrr

theorem part_lrlrllr : start.l.r.l.r.l.l.r.ok :=
  Work.join start.l.r.l.r.l.l.r (by decide +kernel) part_lrlrllrl part_lrlrllrr

theorem part_lrlrll : start.l.r.l.r.l.l.ok :=
  Work.join start.l.r.l.r.l.l (by decide +kernel) part_lrlrlll part_lrlrllr

theorem part_lrlrlrlll : start.l.r.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x74d3d1a397236c9ad31d34369d1b3344f19a6b4759b0ec98ed9a1c8ed19e21b63b0ec760d9b1b386b0d69b87361b34d8d660359b1ac6a9b335a6c36578cd035699b54d86a36a6cd8d86cd366c35a1b669b0da986cad65355b286cad4d55a89e8d34d69a359a91b2d3350
  decide +kernel

theorem part_lrlrlrllrll : start.l.r.l.r.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6cd634d9ac6d435a69d360e59ac6ca6ad0e6a5a4b5b1b46d8d878f06ace958e66974d8c8d9b1aae71e190d69b1d81d35b0bd44d68d9a6cf0d86cd8d61a6d6884
  decide +kernel

theorem part_lrlrlrllrlrl : start.l.r.l.r.l.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1b356a3c71b16d8ec39b1e08d9b1aaf19e310d9ab1abc6691b3636a83c65d8e26d8f0b9cc77046cd8e6c366c6c6cd82e71b1ad8d8d846b539978c8ec786d8ec17363b0db1b473608770f0bd19366cd86db05d9a3b3608d6c6c76361d38f05b3636368d9a6c6c2356a78cb94738f0e62db1b47361b63639b040f19b1cd8e6c36c781b3635a1a6af1e1e30d9b1acd831ab9c6c366c6b0d3a9b3366c187338d8d5b1b0e9b361d366c0e71a6e361b3634e6c6c0e67272d1b533660d9369b1b1b6c386cd8d35b1b0d69a74d81ad358e5c86c82
  decide +kernel

theorem part_lrlrlrllrlrr : start.l.r.l.r.l.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1d3b0b6784e96d23669b14e65b2763c2db1e11cd8db0dc782d9c6c6ad8d84365a9b2d1b29acf4716c8d9a5ce38836c5b3989ab51ab6529acd9b0b9d1355a355a50db1c6b46b269b36364d12
  decide +kernel

theorem part_lrlrlrllrlr : start.l.r.l.r.l.r.l.l.r.l.r.ok :=
  Work.join start.l.r.l.r.l.r.l.l.r.l.r (by decide +kernel) part_lrlrlrllrlrl part_lrlrlrllrlrr

theorem part_lrlrlrllrl : start.l.r.l.r.l.r.l.l.r.l.ok :=
  Work.join start.l.r.l.r.l.r.l.l.r.l (by decide +kernel) part_lrlrlrllrll part_lrlrlrllrlr

theorem part_lrlrlrllrr : start.l.r.l.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6cd8d58d5a8d69b1b0d9a6cd86cd586d68d9b0365a9cb46ca6b3996c8e6696e3886cd634d9b1b5039b25cd99b09cbd11b36364d3a6a42e6c66e8c6b634db1b0d9e06b4d8e5a1356cd1b361cdb074d6c3c1b36359b0d59e8cb50d66cd86cd83666cd1b3586d6366c0756cd0b93d168d73346cd8d9b069d4d66cd09d3669b360cf5105aba9ad8787a30d9b1cb4d608
  decide +kernel

theorem part_lrlrlrllr : start.l.r.l.r.l.r.l.l.r.ok :=
  Work.join start.l.r.l.r.l.r.l.l.r (by decide +kernel) part_lrlrlrllrl part_lrlrlrllrr

theorem part_lrlrlrll : start.l.r.l.r.l.r.l.l.ok :=
  Work.join start.l.r.l.r.l.r.l.l (by decide +kernel) part_lrlrlrlll part_lrlrlrllr

theorem part_lrlrlrlrll : start.l.r.l.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1cce366c366c6c78e0d5b28ead513ce1b4d8d9b0d66b46c1ba39e1b1cc366c6b3586b4d8d681b653c56b5286d35a656b2a235a5a6a6b2d350
  decide +kernel

theorem part_lrlrlrlrlr : start.l.r.l.r.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6d8d8d93a6d86cd8366c7626cd8ed1da03671b26cd8e43b34da684dc6b361b39b06cd8e760d9b1ce07368d9b0d9b360d9b1da3c1b363c780766c6cd86d8d68dc6d03b336399a74c6b4036cd8d8d46d9a6cd86ccd81d4d99b18eb61b668e07366c6c8db26cd8d41ec8d69a6cd09d5b361ad9a0ed4da83b474c78d839b36366c366c6b41b66c6cd86cd8d66b4075b1b0d9a6cd86ad60ecd9b06ad9b0db203d8ec1b4da369b4369b1b3606ecd836669b3631ab51ad35935a00d9b16c9a9ad362d9b13996c86cd8b64d4d996cd89ab40
  decide +kernel

theorem part_lrlrlrlrl : start.l.r.l.r.l.r.l.r.l.ok :=
  Work.join start.l.r.l.r.l.r.l.r.l (by decide +kernel) part_lrlrlrlrll part_lrlrlrlrlr

theorem part_lrlrlrlrrl : start.l.r.l.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b38d4d9b1ac366c729b36369720e669b38e50d9b364c4cd9b1b1ce361b3635c8d9b1b41ce36399b0d9b1d2d1b3635a07336366d8d866db1b60c39a6b36c70d41a35a9b46e29b36a399d385ce21b2e7135c8da6b4535a9ab991d8f0db1d82db1b36106b4da36535c9ad1b4a1cdb0d8d9335b1cd86b51ad26899b363696b988d9b1ae4366d1b3c62f19d8f046cd8e5ad20da6d46ce70b711b363696b9886ad9365ce23b1d86d8ec16d8d9b08d9ad4733c70bb1c6d8ec103678c733a781b36361a74d68d9b1b360c763c3b1e0db1d86cd8ec0d69ac72e434d731e33b1e06cd8d66b41873a37836738366c6c3536c6b361d68db3606d3b0d9a6d81cb4e5e235d21a830
  decide +kernel

theorem part_lrlrlrlrrrl : start.l.r.l.r.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b0d9b1b361acd60d99b361b361b3366c366c0d9b1b361acd61b36366c35a72d06cd8d9c366c366c6cd86cd80e6cc6d366c6cd83474f339861d36635b1b3636c1cc369b671b38340e66c366c6cd86b39686cd8d9b0d9ac1acd98d9b0d9ac6cd81b36366c37169cec2e4366c6d361e32d4eb475b05cf083669b361acd61b3366c359cb406b998d9b1b360d3a6cd366c18e6cd366c19d6cd08ed1e86e1d63b30e7681b36366c1c9ccd36b1e1e8e0d9b1acd8391b398d9b1b360d36cc6cd8d9b06068
  decide +kernel

theorem part_lrlrlrlrrrr : start.l.r.l.r.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b363635a369b1b46e70b64366c6cd86b4d686cd8d9b0dc5a6e8b90366c6a6cd8d686d36365366c6d8b640e69cd1d38d934dc6b6361a1cce66c983535a6d1ab6474ec39c2e6d11ad36365b2366c5cc86cd8d9b0f196c9d63ac2e784366c6b361ab3c716c81ab64da39d14d9ad4733b1e0b9d10d97389ae46d38a6b5357323b1e1e385b639b081ce3639c364d3669d8f0e61b36361a359b1b269b668d9b1b0c3b1b61b1b269ce358d93418
  decide +kernel

theorem part_lrlrlrlrrr : start.l.r.l.r.l.r.l.r.r.r.ok :=
  Work.join start.l.r.l.r.l.r.l.r.r.r (by decide +kernel) part_lrlrlrlrrrl part_lrlrlrlrrrr

theorem part_lrlrlrlrr : start.l.r.l.r.l.r.l.r.r.ok :=
  Work.join start.l.r.l.r.l.r.l.r.r (by decide +kernel) part_lrlrlrlrrl part_lrlrlrlrrr

theorem part_lrlrlrlr : start.l.r.l.r.l.r.l.r.ok :=
  Work.join start.l.r.l.r.l.r.l.r (by decide +kernel) part_lrlrlrlrl part_lrlrlrlrr

theorem part_lrlrlrl : start.l.r.l.r.l.r.l.ok :=
  Work.join start.l.r.l.r.l.r.l (by decide +kernel) part_lrlrlrll part_lrlrlrlr

theorem part_lrlrlrrll : start.l.r.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x75a3669b360bc4ead685a3d19c9b5a366c3760e6b61c1cb358eb645c9e8b417535a6cd826af4672366c6b3582f5a10d9a6cd86b4bb19cc6a87361ab5a35ac8f06cae51ad358e6731ad0ec761ce1ad31d8ec36660d69b346ab50d9b1acd878cd353b1e1e31b38b941d4daa0d996ce20
  decide +kernel

theorem part_lrlrlrrlrll : start.l.r.l.r.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1b3670d9b1b0d9b1b361ce0db1ce366c1b36366c37036c6c6cd87636c366c6cd81b363639c366c6cd873ac03b36366c366c6cd81e66c6cd80ed8e1cd1d8d86d99b1b0eb668da83b1b31e3981ec3e8366c6cd86cd8d9b03d86cd8d9b00dcce7073366c361db0d6c6c1b363671b360d9b1b361ba0e738e706ce366c360769b0ecd8d9b0d9a6cd80e66ce1b1d9ac6cd603b36366c366c6cd81d9b1b360ecd8d9b0d9b1b360073398f4e873476383c5b36366c366c6ce07ad83e8366c6cd86cd8d9b00366731b33616b4d689b38b51ad2d664d686ccd36668b6669b3344d66b16cd88d5ad26d40
  decide +kernel

theorem part_lrlrlrrlrlr : start.l.r.l.r.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x75b0d6c6c39cd83a738d9c1b36366c361d730d9b31b039d9ac6cd81ae6363ce076c6c3b36366c366c6c0ec759b346cd9a00d9b1cce61b66c731b36343c5b36366c366c6ce00dd87c1e8e9b0db6074d9b0e3b618d9ce1b1db1b606d8d9b0ec06cd8d9b0ece3364766c731b36300e667325b38d367189ad2d6a46d4d86ad4b666733135a5ab52366c0
  decide +kernel

theorem part_lrlrlrrlrl : start.l.r.l.r.l.r.r.l.r.l.ok :=
  Work.join start.l.r.l.r.l.r.r.l.r.l (by decide +kernel) part_lrlrlrrlrll part_lrlrlrrlrlr

theorem part_lrlrlrrlrrl : start.l.r.l.r.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b36366c359ac366c6cd86cd60d9b1b361b361b36366c366c0d9b1b361ad35a1b36366c365a6f42d906cd8d9b0d9ac366c6cd86b35a036cd1d9b343987663d1a1d8d98db1b36366c1b30db31b669b360d03668d9b1b361b361b5a366c1ad3668d9b0e6cd81b36366c359ccb50d9b1b361b358366c6cd86cd61acd9b0d9b01d66cd833b584ed617235b346cd8d9b07274d9a6cd831d3669b360d3ad9a104d99b361b361b3366366c1ad8d9b0d69b3606cd8d9b0d9b0d9b1b361b360d9b31b361b358d9b01d398e68e9d6cc31cf181b8d86d6366c3d0dad870d99b346cd86d6366c1ad366c36b603969ac756cd0cf44f45a0d0
  decide +kernel

theorem part_lrlrlrrlrrr : start.l.r.l.r.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1b36366c366c35b346cd8359b346cd874d9b0366c6cd86cd86cd8d9b0d9b06cd8d9b0d9b0d69b361b3603a69cd1d98e63cc6c0d9b0dad867a31ad68d9b0ed839b361e06b363d169ad04db1b361d9b06d9b0f41b366366c36b1b360da6cd86d9b01ccd8e69cc1b3872d3b619e2366c6b3608
  decide +kernel

theorem part_lrlrlrrlrr : start.l.r.l.r.l.r.r.l.r.r.ok :=
  Work.join start.l.r.l.r.l.r.r.l.r.r (by decide +kernel) part_lrlrlrrlrrl part_lrlrlrrlrrr

theorem part_lrlrlrrlr : start.l.r.l.r.l.r.r.l.r.ok :=
  Work.join start.l.r.l.r.l.r.r.l.r (by decide +kernel) part_lrlrlrrlrl part_lrlrlrrlrr

theorem part_lrlrlrrl : start.l.r.l.r.l.r.r.l.ok :=
  Work.join start.l.r.l.r.l.r.r.l (by decide +kernel) part_lrlrlrrll part_lrlrlrrlr

theorem part_lrlrlrrrl : start.l.r.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1ccf18db18d66b0ba6b44d69db0ce61acd8e59ac176b423569b1b1d366c3c1b3634d6c6c39a736072f135a369685ad3668d9a6b08d66c6b4d8738d8d4e99a86ad9361b29ad2b54d50
  decide +kernel

theorem part_lrlrlrrrrl : start.l.r.l.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6ce70d9b1b1b0dcce706ccd9b0d9b0366c9b366c1b3634d9b1b03b1d8766c6a6cd8d9b01d9a6cd03a6c731d8ec366c1d3669b361b33660f1b34d980d965b3326ad98d6272b51b35360d9b1b26cd8d15d98e68a6b4ab550
  decide +kernel

theorem part_lrlrlrrrrrl : start.l.r.l.r.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b4d8da35a359b1ab51b62d90d9b1b361ad35a1b36366c3569b2d90369b1a9b3635a1ad9368dc5366d1ae62dd840e6a73661cd93536d361cc1cd4d9b26835366c6c6ad46cd8d8d86cd8d9b0d9ab0d69b361b3606acd68d94d9ab51b34b990d9b1a9b3635a81b364ce6cd8d8636a5d6c235b1b269cd9304
  decide +kernel

theorem part_lrlrlrrrrrr : start.l.r.l.r.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6cd8d8d68d9b1b1b4366c6cd86cd686cd8d9b0d9ac0d9b1b46b46cd8d8d5a836b4c76346d4da0d366c6c6c6b4d86b4d9b0d9b0e9b3606cd8d8d8d69b1b0768b935684d9b1b361b361b36366c366c1b36366c366c3669b361b3606cd8d9b0d66b4366c6cd86cd5a0d9b1b361b3586cd8d9b0d9b01e98f463c9a36cd8c75b0d1d6c70ed61a06cc6ad68d9b0dad83a6cd878366c6cd86cd86b5a366c1ad366c366c39b3603d85a72d1b666c2ec4eb6685e208
  decide +kernel

theorem part_lrlrlrrrrr : start.l.r.l.r.l.r.r.r.r.r.ok :=
  Work.join start.l.r.l.r.l.r.r.r.r.r (by decide +kernel) part_lrlrlrrrrrl part_lrlrlrrrrrr

theorem part_lrlrlrrrr : start.l.r.l.r.l.r.r.r.r.ok :=
  Work.join start.l.r.l.r.l.r.r.r.r (by decide +kernel) part_lrlrlrrrrl part_lrlrlrrrrr

theorem part_lrlrlrrr : start.l.r.l.r.l.r.r.r.ok :=
  Work.join start.l.r.l.r.l.r.r.r (by decide +kernel) part_lrlrlrrrl part_lrlrlrrrr

theorem part_lrlrlrr : start.l.r.l.r.l.r.r.ok :=
  Work.join start.l.r.l.r.l.r.r (by decide +kernel) part_lrlrlrrl part_lrlrlrrr

theorem part_lrlrlr : start.l.r.l.r.l.r.ok :=
  Work.join start.l.r.l.r.l.r (by decide +kernel) part_lrlrlrl part_lrlrlrr

theorem part_lrlrl : start.l.r.l.r.l.ok :=
  Work.join start.l.r.l.r.l (by decide +kernel) part_lrlrll part_lrlrlr

theorem part_lrlrrll : start.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6d35a6b42b5738d8da4d4da6738e398c6b546ab549a28
  decide +kernel

theorem part_lrlrrlrlll : start.l.r.l.r.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x7334cdb1e1b8d8d86b0d9a66ce398d9b1b0c35a66cd23969ac6b269b3636492d6e1cd86d8db0d8dd86c1b361d35ce0f19bc1b63c360d9b06cd8d9b0d9b1b360cd9b1b361b36366c186e3366c635a39b86d874db0d8d9b06cd839c71b363619b36366c366c6cd8306b3635a6b4365c9b1b2d0d8d9b1cd86c6cd61ad3639726b41b0d9b1b361b363616cd8d9b0d99b3608d69cb91ad35a1ab935a35a1ac6b4d6359ad0d69ad1ad0c136696b365a26ad46b4b646ccb25ae635b22da9b644d5a399a6d38d16cd3670d99ad3609ccba6436c9974c9b1ad365362d08dc6738c6b46d8ce746346cd46b2b35a5496d8ce9a62d99b1356a3555a48
  decide +kernel

theorem part_lrlrrlrllr : start.l.r.l.r.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1cb59b1399b366c30d69acb6690da5ad8c6ccb66c61ab590d3665b26d8dc33991b32d9b1365cc86cb66c4d6c8d96a139c735b0c6cd8d9b0db46b81ccd9b3618e6c6d9b0e06cd9b0d730d9b1ad8db06c366cd86ce366c1b398d9c6ce60e60d9b319b3636631b366c35cc371b1b3636c1ac0731b6366c3371369ad866c8d9b1b3619b3626cd8d9b0cd9b10d9b1b3616ce26b68d9ad0b646cd8d98cd9a4da6c6b636866b635b08235a6ada46b46b5266b63696d88d69b2d90da5b631b34b66c61acb5a43586b2d9a4d996cd88d5aa355a92d9b16cd89b362d9b11b2d6936696cd886cd8b66cc4d9a5b362396972d210
  decide +kernel

theorem part_lrlrrlrll : start.l.r.l.r.r.l.r.l.l.ok :=
  Work.join start.l.r.l.r.r.l.r.l.l (by decide +kernel) part_lrlrrlrlll part_lrlrrlrllr

theorem part_lrlrrlrlr : start.l.r.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x7371b6760db40e76b60f83b4e67381e6b980374f0db344f91cb6738739c0e6ce367003b871ce71b227c70e5e8d69ce0ed681b63c71ae70738d9c3673006cd39d360e71a7363703669d9a0d9b1b2736613ba1e1b8e639b81b39b1b0f1d366e0366c738736636701d3663666c36d1cd9839cc760d9cc6dc31b33a1e35a6c6b401f238db293671b36386db1b1b38d06aea1ccad6ca20
  decide +kernel

theorem part_lrlrrlrl : start.l.r.l.r.r.l.r.l.ok :=
  Work.join start.l.r.l.r.r.l.r.l (by decide +kernel) part_lrlrrlrll part_lrlrrlrlr

theorem part_lrlrrlrrll : start.l.r.l.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6b968cd536668dc66cc6d33661b86cad5b289accd0
  decide +kernel

theorem part_lrlrrlrrlrl : start.l.r.l.r.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1cce4e66c6b4d8359a9b34dc69b03669cc39749b46ad527368d8d6a4d66c6c84d663666c6ad4d721b33663669ad41cce635d3869cdc3436731b93378c681b36366366c6d936c0d9e31ad8734d8d73c1a738d8078e2db1e13674db0723671ce366367360726d66c3439978c9ccb6c7846d8d8b67361b61366cd8e6c1b30399cdc36c1d3c3a6ce606ce639b8366c73360e6731b06ccd6359a1cce6c760d3b1c6cd8e6c1a367386d86cd8d9b069b8e639b8366c6cd83603669ad6b11b61acd8d8ec1cda39cd6c0d9b6c0d66d1b34e71b06d9a0d66b46cb46cb3601ad30
  decide +kernel

theorem part_lrlrrlrrlrr : start.l.r.l.r.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1ad3c67338399a6cd8da6c0d6b436669b938d513593666c6cd86ccd98d99b06d34dce16cc366c6b99364172d3999b0d9cc6cd8da70346cd8d9c366c6ce0d6b636c19b8c6cd8d9b0cd86db1c2e66366c6d19acd02d99a74e3b0e9c10
  decide +kernel

theorem part_lrlrrlrrlr : start.l.r.l.r.r.l.r.r.l.r.ok :=
  Work.join start.l.r.l.r.r.l.r.r.l.r (by decide +kernel) part_lrlrrlrrlrl part_lrlrrlrrlrr

theorem part_lrlrrlrrl : start.l.r.l.r.r.l.r.r.l.ok :=
  Work.join start.l.r.l.r.r.l.r.r.l (by decide +kernel) part_lrlrrlrrll part_lrlrrlrrlr

theorem part_lrlrrlrrr : start.l.r.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x7636d0db0d9b35b070e5a36cd1cd9b3606cd9b606cda3669cce60dad06d8cd983a73366c1b63666cd81b6c39b39c0733670dc6c736370366c6ce636c1cd8e70d9b1b36035a6ccd9873371c366c73637006d8db0d69b606ce6366c738e70366cd86cd8e71ce035b1b3639c6e06d98d9b1ce39c0366c7363706cd8e6c366c6d81ce370d9d8c6cd8366c6cd86cd8d9b01b38d98dc6c6cc366c7363706cd8e6c366c6d80366c6d86b636c03969ac76363673686399ccc1b70e36c4dce1b61b8d9b1b39836b40d5a6b4d8e5a680
  decide +kernel

theorem part_lrlrrlrr : start.l.r.l.r.r.l.r.r.ok :=
  Work.join start.l.r.l.r.r.l.r.r (by decide +kernel) part_lrlrrlrrl part_lrlrrlrrr

theorem part_lrlrrlr : start.l.r.l.r.r.l.r.ok :=
  Work.join start.l.r.l.r.r.l.r (by decide +kernel) part_lrlrrlrl part_lrlrrlrr

theorem part_lrlrrl : start.l.r.l.r.r.l.ok :=
  Work.join start.l.r.l.r.r.l (by decide +kernel) part_lrlrrll part_lrlrrlr
