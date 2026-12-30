module

public import PeakReview.Proofs.MixM2.Part0001

/-! Mixed root 2, leaves 34959 through 52379 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M2

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lllllllllrrlrllrrlrrl : start.l.l.l.l.l.l.l.l.l.r.r.l.r.l.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6ae69cd1ad0d99cce639c35a435cb9361ad9a6c683669b361b4da366c367346cda06d8d63669b361accd581b358da66c72d358366c6b4d60371d8e369d81e2d6c98d5b21b366e0d5ad346d0366c6cd86d86cd8d8d99a6cd06cdc366c35b0e6731b1b363939c6c06cd8d8d935b19c8da59a8db1d3686b46c9ab359a9a368da46b4b35072ce5d09b3636365366cc6cd1b3634c366c6b61b36386ce367074e398d9a1b34da26ce6359ab30d9cc6b4369ad1ad35a0d6a6b46b5386cd8359a9b460d9c6b1aa6cd335a36561ad334d4e54d9ac6d1b26d331aa80
  decide +kernel

theorem part_lllllllllrrlrllrrlrrr : start.l.l.l.l.l.l.l.l.l.r.r.l.r.l.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1dc70db3703d3a361b59b3603733c60d736361b8e6b439c366c733561ad81cd35cc6e383666cc733661b35a366b501b2e6b58761cf40da6ad61ad63999ab06cdb06ba38d5a9a366d86cc6b3366356839a6b340d9ae61b3398d9b1cd68d81b3639b1b31b0d9b1ad358d835a9ccd96686cd6399ab3401d3719b52365b36386e39ac370d9a6cd1ad00
  decide +kernel

theorem part_lllllllllrrlrllrrlrr : start.l.l.l.l.l.l.l.l.l.r.r.l.r.l.l.r.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.r.l.l.r.r.l.r.r (by decide +kernel) part_lllllllllrrlrllrrlrrl part_lllllllllrrlrllrrlrrr

theorem part_lllllllllrrlrllrrlr : start.l.l.l.l.l.l.l.l.l.r.r.l.r.l.l.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.r.l.l.r.r.l.r (by decide +kernel) part_lllllllllrrlrllrrlrl part_lllllllllrrlrllrrlrr

theorem part_lllllllllrrlrllrrl : start.l.l.l.l.l.l.l.l.l.r.r.l.r.l.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.r.l.l.r.r.l (by decide +kernel) part_lllllllllrrlrllrrll part_lllllllllrrlrllrrlr

theorem part_lllllllllrrlrllrrr : start.l.l.l.l.l.l.l.l.l.r.r.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1b3b1e6d073874db1d03ae0eb591d0
  decide +kernel

theorem part_lllllllllrrlrllrr : start.l.l.l.l.l.l.l.l.l.r.r.l.r.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.r.l.l.r.r (by decide +kernel) part_lllllllllrrlrllrrl part_lllllllllrrlrllrrr

theorem part_lllllllllrrlrllr : start.l.l.l.l.l.l.l.l.l.r.r.l.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.r.l.l.r (by decide +kernel) part_lllllllllrrlrllrl part_lllllllllrrlrllrr

theorem part_lllllllllrrlrll : start.l.l.l.l.l.l.l.l.l.r.r.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.r.l.l (by decide +kernel) part_lllllllllrrlrlll part_lllllllllrrlrllr

theorem part_lllllllllrrlrlrlll : start.l.l.l.l.l.l.l.l.l.r.r.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x733635366b1b4e1366c6c74c6b63708d56a7334b9a43671b1b3a39c1b63c3731b606b4d686b363566b09b36366c366c66ca6cb3650e69cc6ccd5359a8366c3666cc46b3963974c2d935a6c6ad4d61b3356a6c16b20eb27651b86cd68db0d746c36668d96d26b44d6a6cd6687351acc6ce362399a59cd68e392d40
  decide +kernel

theorem part_lllllllllrrlrlrllrl : start.l.l.l.l.l.l.l.l.l.r.r.l.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x766c738e706ccd9b03b4e6369a0ecd9b0d68766cd86b40dc6e1e3b0f1d81b3b0dc39c761ccec06cd8d68d9b1ad0e74c6cd86d36687663b0e4e9c68e9c674e30366c6c6b635a1acd635a3a667331ad406b9b0f38e70798365b36361e71a3b036cc6d46cd358d639c6c69b306d636a355a6acd01b38e761b83c71ae38366731b36368d5a9ad06b4d6839b1b61e63ce0e741b36370e9d1b06d38d698d9b1ad1ab535a0d9b1ad00
  decide +kernel

theorem part_lllllllllrrlrlrllrr : start.l.l.l.l.l.l.l.l.l.r.r.l.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x738eb60db36366c0ec9b36366c6d039c761b666c1d9366c6cd8d80e6d1cd87370d6c6b60738e70e6e1ce70366c6b46b36366c06cdb0d6cc39c7361ccda6399b306ce63669cce60369b1b4da1b4d8da9b406e38d9b0e71b3360d9b1b6361ccd8d6839b1b706cd8e6c1ce39c399b31b35839c6c73398d6c06b3635ac359b1ad368359b1accd6600
  decide +kernel

theorem part_lllllllllrrlrlrllr : start.l.l.l.l.l.l.l.l.l.r.r.l.r.l.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.r.l.r.l.l.r (by decide +kernel) part_lllllllllrrlrlrllrl part_lllllllllrrlrlrllrr

theorem part_lllllllllrrlrlrll : start.l.l.l.l.l.l.l.l.l.r.r.l.r.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.r.l.r.l.l (by decide +kernel) part_lllllllllrrlrlrlll part_lllllllllrrlrlrllr

theorem part_lllllllllrrlrlrlr : start.l.l.l.l.l.l.l.l.l.r.r.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1be1e1d9b0378f0ecd80ec760d96d4e3987370d6cc6d6366c0db1b6369a0ec71d35a39ac0db1c6b35b166a359ab3406b58da7391cda1b369b0769d01f385ad88f98a0
  decide +kernel

theorem part_lllllllllrrlrlrl : start.l.l.l.l.l.l.l.l.l.r.r.l.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.r.l.r.l (by decide +kernel) part_lllllllllrrlrlrll part_lllllllllrrlrlrlr

theorem part_lllllllllrrlrlrrl : start.l.l.l.l.l.l.l.l.l.r.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1adb30e9d0dc786d6c6d0764e66d30366738ec366c686b5ca4ea1b8d8f1ce0e71ce1b636c1b4da369b40dc69b398e6749cce9835ccc1ccd8d9b1b00f4f1c369cc1d8738f1d83731ce3b03b2751ce6366c3a746c6cc1b64da8d9a6b1ce33660369b03c6e19b3631ad356a38da61ab693651ce363671b0d69ab51b368730e71b19ad98c6cd8d8d06b6366da0d9b51b39ce340d9ce4395ab1b9586ccd4d958d96b6362c1b35a0d5a9ab46c6b530e996b66325aab65526a36746ce1b36e34367641b636c39e4c73a606d53637329b43671b54da06ad4d636a6c3686d4cd698e66d30d99b4d869ad931b398cd9b183669ad68d350d569ac6cad361ad50d99a681da64e8e5b361cce86cd8c6d4ea35a8d91b2d340
  decide +kernel

theorem part_lllllllllrrlrlrrr : start.l.l.l.l.l.l.l.l.l.r.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1bc7b0760ec3996f19d6237334d0e1cdad0d6cc6b4dc6c786b4c0e736b06ccdb1c6c366cc73398d99b300dad874d68366b519ce339c70e97530d99b334751ab5630d646d5aa38d9b1b61a73366c730d9b360d366b4646cd335728075b20
  decide +kernel

theorem part_lllllllllrrlrlrr : start.l.l.l.l.l.l.l.l.l.r.r.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.r.l.r.r (by decide +kernel) part_lllllllllrrlrlrrl part_lllllllllrrlrlrrr

theorem part_lllllllllrrlrlr : start.l.l.l.l.l.l.l.l.l.r.r.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.r.l.r (by decide +kernel) part_lllllllllrrlrlrl part_lllllllllrrlrlrr

theorem part_lllllllllrrlrl : start.l.l.l.l.l.l.l.l.l.r.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.r.l (by decide +kernel) part_lllllllllrrlrll part_lllllllllrrlrlr

theorem part_lllllllllrrlrrlll : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x7a3d0ced46b9c6c35b31ad076cc373346d35a074c3a6b663566b307369c1d3ac6b4391ad1b4d39699ad31ad30d65ad30dcc69accd66346b4b6435a0d6738d86b4d6867529d2a6d68e8d99cb4d435a6b43a64e5ad514e5d1586acd668d66ac366c2da714d4d69a9acc6ac6cc66b4ca6a0
  decide +kernel

theorem part_lllllllllrrlrrllrll : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x79c38e63a6d8d6c1ce706e9b0e0d99cc6ce4cdb47361cc1ae5635b2b0d9b2b1b39c560359cce61ad35a360d9b369ad06cd8d8e6c6d0d73630d9a6d06db0db271b306db64395e326ad583ba1ad3606b91ada370e6c6c3968db19c9ac39c6d386e472cd98d68366c9c7636c6c39c81ad8d9b0d9b0d9b18d9c66b0d9ad8678c6d33439b19b1e2d0d9669b31b8b34d6686b365681cd68e68f1b1cc33569ccd91ad0d9a6a6ac6b31b0357938c6e64e96b530753a91b38ccd9cc67323666b19acc6ad4b5436572d1b2d20
  decide +kernel

theorem part_lllllllllrrlrrllrlr : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x6e64e5738e61d335a9ad039b588d73c1b986c6e6639ad8359ad361b4db0369b61ad8e6c0f1d3c1b81ad98da36c9b1b38d9361ccdc9c0738d8e719a8d6c39b86cd8731b34d8ce5878cd39c668359a9ad872ccd6396672cd01ccce5cc6c730e66b4e835a9c6b353586c0e66d4d748d6d27690e5d20
  decide +kernel

theorem part_lllllllllrrlrrllrl : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.l.r.l (by decide +kernel) part_lllllllllrrlrrllrll part_lllllllllrrlrrllrlr

theorem part_lllllllllrrlrrllrr : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1ae6d1ce1b0d999b39b270ec0dac6b69c0f4783b36c3670dc706af1c74ce61b35a1ce307666c357335a35a360736cb0e6d940
  decide +kernel

theorem part_lllllllllrrlrrllr : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.l.r (by decide +kernel) part_lllllllllrrlrrllrl part_lllllllllrrlrrllrr

theorem part_lllllllllrrlrrll : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.l (by decide +kernel) part_lllllllllrrlrrlll part_lllllllllrrlrrllr

theorem part_lllllllllrrlrrlrllll : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1aad599a363666b4d870daa71b64c35b26748da672359ac6c69b4cd1aa6cd8d8d4c6ad4cd356a668cd69b1b3446ccb3551ab35435535b266cc6cb46cd8b4d686cb4e5a1aad354d959a8d59a86a8e5a5a9a9ab3659a2d35353516ab4d35a48
  decide +kernel

theorem part_lllllllllrrlrrlrlllr : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x6cda3599ab46cd60d8dc6b4d86c39ce1c7330d69b1ab356366c1b1b3635a6c361b5b1ac38db318366738e1b1cb6631ba70cda61ab653636cd18da99b30359ab46d35a86e370729b3633473a39d0d3c646ad6356b0d69ad4366c7360d94dc6c69a356ad1aad586ad68d9b5069b36366c21cda370dc70d3666636a6d46d3a1a738e623699a6a69b36331b32da668cd9a7240d59ac6b46b2366a66c9cb46b64cd98d9686ccd35a36669cb41ab4d53569aa3569aa6ad3541ad28d972e49b2e5a46b2f1ce85a98d596b98b4d066b54d5a3a48
  decide +kernel

theorem part_lllllllllrrlrrlrlll : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.l.l.l (by decide +kernel) part_lllllllllrrlrrlrllll part_lllllllllrrlrrlrlllr

theorem part_lllllllllrrlrrlrllrl : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1d6c3d0e6d4e35a6d06b5a1ce66cc383c6799b0cecd860ece1d70763c1ad666a368d69ad366a1c3ab19da3036c73a3a741b366c272ec46d8e9d1d3a83a4d61b363a9d474e835a6cd84d9b1a35a758eb0e9d069cd886b3668d69b34359ad1ad35a0d5a9ab51ad35a8369b135a6b46cd86cd868d69b1ad3b161ad3535a6a1ab58d66b0d5ac6ad6069b358d68d9b08d69b346b46d26ad4cd1aa9ad35a366c364c72d3963535359ac668cd9b1ad1b3440d699acc6acd1ad3436766c33b186ec5a1d8e36369b358673631d8b41b3358d69ad0d9b15a6cab1b362b4d5581ad35a2375a2e91c6ae9691cdd2334d8dd68e8e9d05a72c36a6b546b59356acc17329a6accd356699a2d54d419d4b5aa356a9ad08
  decide +kernel

theorem part_lllllllllrrlrrlrllrr : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1ad68dc3a70f1c36c6cd8ecd836c1cd675861cd5d618eb8c0d6c6ce26d364739386cde0e9d1366c8e6e46e26cc1ab66c365acd835ac6b60d9b136c6d87268f1e1a6b0d9cc6b3661acd68d66b41ad35a8da6b41b3626d368d9b0d9b0d1ab66365ad3435ac6ad5a0d369ad1b36180d9a6b4d1acd35986ad35a0e71b1dc63c8f27073363999cb0e5669ac6ce2b4d5681ab535a2357389b2e64d96cb4c19ae64ea7508
  decide +kernel

theorem part_lllllllllrrlrrlrllr : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.l.l.r (by decide +kernel) part_lllllllllrrlrrlrllrl part_lllllllllrrlrrlrllrr

theorem part_lllllllllrrlrrlrll : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.l.l (by decide +kernel) part_lllllllllrrlrrlrlll part_lllllllllrrlrrlrllr

theorem part_lllllllllrrlrrlrlr : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6e8dd0cd7661ae8e707a35ce386b635a072e43a6b66c3972672e4c1ce39c1d35b31ad33969836b4d81d34b9b11ae5c99a6a394e9a78bc4d8d698d6986ad660d56ca0
  decide +kernel

theorem part_lllllllllrrlrrlrl : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.l (by decide +kernel) part_lllllllllrrlrrlrll part_lllllllllrrlrrlrlr

theorem part_lllllllllrrlrrlrrlll : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x7d0fa0be4d66b41c3c717936b3909b743b83a6b46d35b3073723a6e903c8ec5c9b66e346397635381ab998db49ccb66ac7406b93cc6d18d966cc72d0d99c9cce6358c6cccd98d5a81e3c39b00f8717cc9ad83d360e61aba9dcc873d04f19e8e70d866d39ac3b0d7336631ab51cb666cc70d86b64b690d6cc03d86e86678e74331d39d1b4e835a6b4363b84dae46b4d66b071e5ce086da7436b4da0da7434f19374e1b91b58da19ba70e30d69b46b4da1ad635ac356b1ad981b3366359ab06cc6b4d68d6ac3874e3a70da5c8d69e2c6ad0d8db2746d9386d9180
  decide +kernel

theorem part_lllllllllrrlrrlrrllrlll : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1ad3363699b0d5a8d6635a6d1b361b336351ab34d435a65b2d3523599ac72d34d96686b34d6356a69b30356a6c69b38d9c3563561b2d6646b4d66c3669acd036666b3346b51acd68d5ac1ab536366c0d5a69accd68d46ab55a1ad360d6738e706cd61b1b34d68b6c46d8d66c38d99cc6ac6b4d1b6381ad68d6363665c8e6c71accd63981ab534d371a356a35a6d1ad35a0d666cd1ad46cd8d6b406ccd366c3598d9b61cd0d9a6b46a6ce368355aa6b540d9ac71ad31ad1ab335a6c35a359ac743568359ad1acd686cd86cda361b36363646ad69ac38d98e5a1cd8cd66c730d9ad0d99acd1b8366c6c6c8d9a6b46d8e6cc1b9b06cd8e6d0e1b3341ad35a363713658d9b1acd9873a1b4d68d86cb40
  decide +kernel

theorem part_lllllllllrrlrrlrrllrllr : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.r.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1ce8e70f1c371b8738e703731cd86b6399b06d339351b639b4356b33703566b31d074d62ec9b446cd8d966c39c66d1acb64d835a9ac6b346b99a368d69c03569b1acd586b4cd36a663568d5a6b46ad39603569a6aa6b335a353719a6b46a1b35a0e5a72dc61b6e0d9c33a745a3c6d3619b66368da9c3981acd68d95a6c6b34d5a06b3a6672e4729b8d0d6b035cce98d86b546ea67263a0d9b1b8dc1b3661b36359ac366c6ccd60d9b46ad606cd8d68d66b1ad81ad358d668d58d69ad1acd35a1b668359b306b6635a36c674ce4d1b2d660d66c6cd8d83566c72e4e5c8e6d0d586b581b938d9b1acd986d36835b30e5cb3968d686c0
  decide +kernel

theorem part_lllllllllrrlrrlrrllrll : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.r.l.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.r.l.l.r.l.l (by decide +kernel) part_lllllllllrrlrrlrrllrlll part_lllllllllrrlrrlrrllrllr

theorem part_lllllllllrrlrrlrrllrlrll : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.r.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6da38db46db0396cf03719b4d8d86b58359ac7368734d6366c6b41ae356b06b370d69acd0d9b035a6b346b34d9a1cdad0d6b46b34d681b4d68f1cd606cd8d9b0db46d359a0dcda06cd8d9a35a6cc6ccd9836d358366c6b4d6870372746d3872e718d6b0d6cc6d0739b583c3e18db86788e6d61b635a6c1cdb41e39b0f06e39b30f839b180d9ae1ad9372d906cdc1acd68e66cd0d9ad0d6c6b586c1b9979236d0dac66b64d58dcce41cb6741b2d59a6d60d6b00
  decide +kernel

theorem part_lllllllllrrlrrlrrllrlrlrl : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6b3639e7039b68399ac74e356a1b361ab356a68d6835ae46cd9c6e0e3a69b60d6b466ace80
  decide +kernel

theorem part_lllllllllrrlrrlrrllrlrlrr : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1b369ad83c39ad46d83674e3c61c6b4d66b3436d036b1ad986e1b668b91cd72c38d6ccd1ab51d380db474e86b8db8366c6d81ab8d63699c86b9c738399b3606b66365c8b69acd611ce3365b23786c6c9b2c36c72cd9c720d5ccd1b3351ccd3586cd8d66c6cd0d66c72d01b4e8e70d71b86c8d666a35ce346cd98365a6a5b35688e569cad1cd72c1b2cd4d58d9a6cb51ad3600d69acd61b346cd8e66c1b4e398d86d36c39ad68366ad1b3606b4d8d9ac39668e6d86db06d8d981d334d366c3598d69b31b31b34e6686ce34d0d666b46a6cd36366b0d6680d726f186b635b0738cdb163719b5a368d0dc674b1cce9c606ce39b0d8e71b870d9b61cdb06b58d98738dc1cd8db4369b0d9b00
  decide +kernel

theorem part_lllllllllrrlrrlrrllrlrlr : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.r.l.l.r.l.r.l.r (by decide +kernel) part_lllllllllrrlrrlrrllrlrlrl part_lllllllllrrlrrlrrllrlrlrr

theorem part_lllllllllrrlrrlrrllrlrl : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.r.l.l.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.r.l.l.r.l.r.l (by decide +kernel) part_lllllllllrrlrrlrrllrlrll part_lllllllllrrlrrlrrllrlrlr

theorem part_lllllllllrrlrrlrrllrlrrl : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.r.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1ae70ec3a70d6c6d87386cda3672d83b1b346d8d69b0366c6d39ac0371e1af0d86ccf1d1a1ad63a3c746c36674cc1b4d9e4e0e5a6d93721ab96b386c06b36359b439b61ae636b01ad35a3c669ac399a6b1cb4d60da6b3966c1acd66c39672c6e33c40d9ac6b358736c36c6b3601ccd8da70da71b38399b1b4e1b4e3670359b1acd1b398e6720d9a6cc6ccd61ad358e5a6c35a6c6b4d81ad35a359ac6b3600d6b3c5e38c6b9981b742f84f1cd9ad06736c236e1cd9867368c7366d0e6d1acd63683c36c73661c036d1c6b968da0
  decide +kernel

theorem part_lllllllllrrlrrlrrllrlrrr : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.r.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1b5b0e3b5a18db4783666c6b63c1b8dc1acd6668d6b1a6ccdc390e6c6b58e746b03b45b688d71b1b70d873638d96a1ce3c70dad1b61ccd9c06da8d69ac36d686b358e67200dc6b8e5e06b4d6c6b86d981b6635ae621d8d6b90dad1b6581acd636671ae1ace0d6e1b61b538356e1b46d4e1ac366cd1b3719b21acd99a8d69ce01d5b34379a0db0ec70db1c63a746d1d8c6d8cc356a71d31cb473347333472e4d63599acc35b1b473835b1b4731ac0366cf178b1e2dd878606f0b71cf06371c99b639ad0e6d1b30d80d9ad0
  decide +kernel

theorem part_lllllllllrrlrrlrrllrlrr : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.r.l.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.r.l.l.r.l.r.r (by decide +kernel) part_lllllllllrrlrrlrrllrlrrl part_lllllllllrrlrrlrrllrlrrr

theorem part_lllllllllrrlrrlrrllrlr : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.r.l.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.r.l.l.r.l.r (by decide +kernel) part_lllllllllrrlrrlrrllrlrl part_lllllllllrrlrrlrrllrlrr

theorem part_lllllllllrrlrrlrrllrl : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.r.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.r.l.l.r.l (by decide +kernel) part_lllllllllrrlrrlrrllrll part_lllllllllrrlrrlrrllrlr

theorem part_lllllllllrrlrrlrrllrrl : start.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1ce6b46b4d9a0dd8db037535b079c0d9b31b398e673835a6c6cd3581ad8d9ad86ccd9a06d399a738e61b3366839b358d9b00d5b3986d98d9a6ccd981b639b81d4ed439e073398e66ce0d9cc6cda61b3369b0d9a6d360369ad1b4da3a740de1c6c6cd9b0e3a76873c06ae7871a36c6c6c7365c8d8e78c6d01acd9cc36c9acd73006cd723b0d9cc6ccd986d35a1b635b0d86cda3636436c7361d86cb69c6c3666cd835ad31b0d6b1b1b20d9ad1cce61b361ad3668d9a6cd835b1b360d9ac6cd686c369ad86c6c86cd68d666b4c366b4366b1ccd9873358e66cb4c1b36366c1ad3668d69acd0d86cd8d9ac368d900
  decide +kernel
