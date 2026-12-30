module

public import PeakReview.Proofs.MixedTrace

/-! Mixed root 1, leaves 1 through 19477 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M1

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

def start := Work.root 1

theorem part_llllllllll : start.l.l.l.l.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1b66d368da6d06cd8b66c51b366d1b4365b38a1b66b4735a0d96cca0d6c6cd86ce8dc366c356a63a71ce86b61cae5395ca30db31ac6e2d98d5ca582e71ce146ce4e71b85b2b49ce39c2e715b8a61ad4dc56ac85b8e286d9b0db15b8d8a1ce39c2b34e7159a39959a0
  decide +kernel

theorem part_lllllllllrl : start.l.l.l.l.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b0b66c6cd8635b1b16ce28e71c5b3631b34b650d5b26d0
  decide +kernel

theorem part_lllllllllrrlll : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6cb64d6c3566b43b693d21d876b49d690ec1d8cec61b93b48e59d8e3690ec36b49c6cf18da369c3c67790c6b46cd9d18da0760d716b621d33e4c7435a399d33a9c31d1ccf319d26b46cda8cd6b18d7621ba9683a1d2ec40e66cad0
  decide +kernel

theorem part_lllllllllrrllrl : start.l.l.l.l.l.l.l.l.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1cf196a6cb51d532b4368
  decide +kernel

theorem part_lllllllllrrllrrl : start.l.l.l.l.l.l.l.l.l.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x7a33353d619c9e8b91ae35729e50d6b1d61ab658db33036c36b44f2a78cd2d66c691720
  decide +kernel

theorem part_lllllllllrrllrrrll : start.l.l.l.l.l.l.l.l.l.r.r.l.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1b6368e71b4dc0d9b1b39c0d9b1b39c1b3636c0d669cb1b34d686b4d68e66b03659ac6b3686cd8d73835a6d07535a9ac0d71c97389b35a2d916d6696a2367386d1b4e1b638d9c1b339c68d6c8d99b36361ad90d9ad8d61b987336c6c35c81cda718e752e41ae3639c68f17388e9c6e3472ec60ec6d86cd8d9b41ce35b1ce0738e6c35ce03965a9b38dc353991acda35b90d9c6e0e7278730d9b1b61b386cda36039b8b9934da706e556a80
  decide +kernel

theorem part_lllllllllrrllrrrlr : start.l.l.l.l.l.l.l.l.l.r.r.l.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1b34d6366c6cd836731cbc46cd39c7a306cd6356c8e6c6b6366c0366cd69b2e40d999cae53728d99a72d1ab671a06eb40d65f0e3d12d69b46e4e116d572a2366c9b1ae668e366d8db06e60738e5ad9c7236cc06d6d9237906cb4d8f91e873872d1b2d1b3a738c366e839b31e1e30d71b1cf90d80d5b36e1c738729cb40dab65a91e80
  decide +kernel

theorem part_lllllllllrrllrrrl : start.l.l.l.l.l.l.l.l.l.r.r.l.l.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.l.r.r.r.l (by decide +kernel) part_lllllllllrrllrrrll part_lllllllllrrllrrrlr

theorem part_lllllllllrrllrrrr : start.l.l.l.l.l.l.l.l.l.r.r.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6e71c9ccf10f4a398f294de5c91bb2d48746ecb523d430
  decide +kernel

theorem part_lllllllllrrllrrr : start.l.l.l.l.l.l.l.l.l.r.r.l.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.l.r.r.r (by decide +kernel) part_lllllllllrrllrrrl part_lllllllllrrllrrrr

theorem part_lllllllllrrllrr : start.l.l.l.l.l.l.l.l.l.r.r.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.l.r.r (by decide +kernel) part_lllllllllrrllrrl part_lllllllllrrllrrr

theorem part_lllllllllrrllr : start.l.l.l.l.l.l.l.l.l.r.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.l.r (by decide +kernel) part_lllllllllrrllrl part_lllllllllrrllrr

theorem part_lllllllllrrll : start.l.l.l.l.l.l.l.l.l.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.l (by decide +kernel) part_lllllllllrrlll part_lllllllllrrllr

theorem part_lllllllllrrlr : start.l.l.l.l.l.l.l.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1d4cd8ceacd86395e4e0
  decide +kernel

theorem part_lllllllllrrl : start.l.l.l.l.l.l.l.l.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l (by decide +kernel) part_lllllllllrrll part_lllllllllrrlr

theorem part_lllllllllrrrlll : start.l.l.l.l.l.l.l.l.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x738e70e786e0f31d879c3b039c71b8f0e7074f38760366c6cd6b1b58366c1bb186ccd98d98d5b4d86b35a6b41b38d8d3c63ce86c69ce8e760da06e366c0d573a8d9ad4306b9935a6b983a9b0d9ada1b61d33635ac751d8c366cc1ad38d98d99b30753a8d5a9ad436036ca9b65a91ad2d6935a5ad20
  decide +kernel

theorem part_lllllllllrrrllr : start.l.l.l.l.l.l.l.l.l.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x72e63a5a36c71b9c1b6d36837643b036794ee285b366b5350d8dae5446cd58e66cd19d35d0dc37471e383747a1b36036e66a839d1ce1b5b34a37406e4e539c3aca70b6a6d4e472d9399a369b60735a1b6c7166e2d4236c69b38d39c47336c781ada367346d3c0d6d46b8e7a03e1f01ab4dc6b48e6c7878e3391d8d66c6d3806e536568da6ab5436738e62d53b1b3173886e5572a8035b98e1cb6668e6ea16cd8d8d039d946da38b53716c8daab55196a6cb506b9968d9969acb40
  decide +kernel

theorem part_lllllllllrrrll : start.l.l.l.l.l.l.l.l.l.r.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.r.l.l (by decide +kernel) part_lllllllllrrrlll part_lllllllllrrrllr

theorem part_lllllllllrrrlr : start.l.l.l.l.l.l.l.l.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x754cdcacd9687560d69d9b0ecc0
  decide +kernel

theorem part_lllllllllrrrl : start.l.l.l.l.l.l.l.l.l.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.r.l (by decide +kernel) part_lllllllllrrrll part_lllllllllrrrlr

theorem part_lllllllllrrrrll : start.l.l.l.l.l.l.l.l.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6ce70d9b0ecd87439c7386e361d9b0ece039c7386c9d9b0c738e364ecc60e71b51cb66c1e31ce2d9b1c3586cda743671b360ec636a6b46d46e36369b60733306ccd6b46b35a83b360f3618da9ada1cda86cb9c1cd8cc365ad4d6a35a87661d98c6b4da368d5ccc6ccd0d96cc3666cc60366c7361ab5356a3566ac0
  decide +kernel

theorem part_lllllllllrrrrlrl : start.l.l.l.l.l.l.l.l.l.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1b656ca36b46d6a1b68db416cd89b4da8da9b542d9b10db2b651b68db436d1b82d9b13738ad1b6695cca1b6695a36ac16cd88366da36d0db4782d9b136a6d95a1b53ac16cd886cdc6716cc9b58ccb6640
  decide +kernel

theorem part_lllllllllrrrrlrrll : start.l.l.l.l.l.l.l.l.l.r.r.r.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6b71b0ec3c8e663761bb06f2d07660d9b34736366c1ce3935b347707708dc73ad073d83d1ea0369b358d91bb0db1b373201ccd3e8787ac8e1ab3723a6ce361b56c01ad3ab707a1ec8e1b368e7389b5806cceb5878789ca738e709b536b0da4f471c8d9b873d06cd0372bd4710dcaf47181cd8cd3c738738e70736278e9b60db80d967a3d0e70d93673991b37906d8d80d999cf90e70d935b46cdc1b636036b66c51b5b286d6ca06d8db8398dc7c1a39ce1c6d9ad0c369ce1b1cd6c3836696cd26b4734d9c7239b61b8dc0d9a1ab536c9d8727306d3671c9a0de19a73274e70e4d8db687a1876363936639d1b86c1b4f1668d9ce2d4d60e6e2cd00
  decide +kernel

theorem part_lllllllllrrrrlrrlr : start.l.l.l.l.l.l.l.l.l.r.r.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6d8d9ce0d9b361b9c7303a9c738369b686ec37581d9b03c71bc38d86e6c37360e6e1b6366b66078f1b81bd0f80739b0dcd839e1b8dac1e39e073c360d9b34736366c1ce3935a9d8762371ceb073c39e80e69b6351cdb0e9ada007338e6e1b8dc1b89bc383671ceb43a9d6c0e71ce0e71ce13b1ada1b8e7073a39b00d99ba378371e0dc784e6d8737078dc06cceb478789ca738e709b368d939c7236c6ce1b3401ccd93669ce7833983666f0cd87363339b86e39c1b89e39d8378036b46d78a1b5a8dae6c501ab39c66c8d9c6c7331cd8f1b83670db1bc1cc0d669b26e2e4d8db86c6c1e2d3636668d9a5cd26b46ce63c7383660366ad1acd37869b1ccd06b366a35a9cd6600
  decide +kernel

theorem part_lllllllllrrrrlrrl : start.l.l.l.l.l.l.l.l.l.r.r.r.r.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.r.r.l.r.r.l (by decide +kernel) part_lllllllllrrrrlrrll part_lllllllllrrrrlrrlr

theorem part_lllllllllrrrrlrrrl : start.l.l.l.l.l.l.l.l.l.r.r.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6d9b0d6ec0db1d6875383671b636e606b9c7380f361e6c1e3c39e0dd1e06e4e6c3e19e3876393a73501b38e669cd8d8399b2e66c0e671cf90eb61d72c0e71ce0d9ce135ac6b39cc873d0e7a074d6d0d9b01b3399e2729b39c274d4d8dae13d1c723671b68f506cd0076339c69c8e66732e6c6c0e6731cd738a39ad9b140738b3b1dc1a6e23c99b1d326cb4f8635b1b1a1ce2f1398f1d36d06e706c399a5b349b4e46d3536a71c8e9adb21ce39c0db1bc00d59dc38cd46b3369a369b26d39b85e26c00
  decide +kernel

theorem part_lllllllllrrrrlrrrr : start.l.l.l.l.l.l.l.l.l.r.r.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b36c366d8763ad0367368771ce0366a7c3e0f1e18738f198d9c78e36371c0d9c78e6e0d3987338dc73a8738e7073709e39b8373801ccf19a8e6738735a39ad01ad58d5ccb1b2d36669cc835a6b54d66b500
  decide +kernel

theorem part_lllllllllrrrrlrrr : start.l.l.l.l.l.l.l.l.l.r.r.r.r.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.r.r.l.r.r.r (by decide +kernel) part_lllllllllrrrrlrrrl part_lllllllllrrrrlrrrr

theorem part_lllllllllrrrrlrr : start.l.l.l.l.l.l.l.l.l.r.r.r.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.r.r.l.r.r (by decide +kernel) part_lllllllllrrrrlrrl part_lllllllllrrrrlrrr

theorem part_lllllllllrrrrlr : start.l.l.l.l.l.l.l.l.l.r.r.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.r.r.l.r (by decide +kernel) part_lllllllllrrrrlrl part_lllllllllrrrrlrr

theorem part_lllllllllrrrrl : start.l.l.l.l.l.l.l.l.l.r.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.r.r.l (by decide +kernel) part_lllllllllrrrrll part_lllllllllrrrrlr

theorem part_lllllllllrrrrr : start.l.l.l.l.l.l.l.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6d6c6b60cd6cb6365a18d9b1ad86cd8d9b071b2cd998c3d3a3a70b66c46e71ce16cd21e71b85aa3aad035a6b4763b0e9d80
  decide +kernel

theorem part_lllllllllrrrr : start.l.l.l.l.l.l.l.l.l.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.r.r (by decide +kernel) part_lllllllllrrrrl part_lllllllllrrrrr

theorem part_lllllllllrrr : start.l.l.l.l.l.l.l.l.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.r (by decide +kernel) part_lllllllllrrrl part_lllllllllrrrr

theorem part_lllllllllrr : start.l.l.l.l.l.l.l.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r (by decide +kernel) part_lllllllllrrl part_lllllllllrrr

theorem part_lllllllllr : start.l.l.l.l.l.l.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r (by decide +kernel) part_lllllllllrl part_lllllllllrr

theorem part_lllllllll : start.l.l.l.l.l.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l (by decide +kernel) part_llllllllll part_lllllllllr

theorem part_llllllllrll : start.l.l.l.l.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1b3635a3671b0b59a9365c9b2d919b3628d59cb4cd0da56a6cb933650
  decide +kernel

theorem part_llllllllrlrl : start.l.l.l.l.l.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1ec70db3633650
  decide +kernel

theorem part_llllllllrlrrlll : start.l.l.l.l.l.l.l.l.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1ad35ac5a6a8d366b469ab52e90
  decide +kernel

theorem part_llllllllrlrrllrlll : start.l.l.l.l.l.l.l.l.r.l.r.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1ae5638da4ea5d926ad4b99a6c91cc6b0d58ec71d8e1b1cba98e1b668cdb18e71b1b33469b8d8c35d49ab2d6a435d49ad5a9186cd30da96ad64c6cb6472749aab65a935a3266cd5a339353a5a68d6935b1a6c97296aad6a4930
  decide +kernel

theorem part_llllllllrlrrllrllr : start.l.l.l.l.l.l.l.l.r.l.r.r.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x6f0ed383b360f1d83c71d1d4738f30ecd03b3471d9a3872ea7035a6d8db1c1a9ced0d1b358d9ac6e8359a6b36343693ad1d61c86adac668cd9d39868d9ad1e1b1acd634d1a9ad8da6359acc3506d93356d3346365a96ad2d59235d49ad5a9039ad1c6c6b4cd239763c361d8e363b271da381b2d9373869b1ad8d6c34d83a6e61a731d2b46e64ce6e463596b25d3881d3a363599b2436d31ab59a7486b91ce31ccb47334d66b1a68d8db1ab5a61b0d96c973886b2d64d5a86ad6698ea8d36358d66b19a6cc99ab598da8c6b4269aae7199a8d66ad0d5ab24d0
  decide +kernel

theorem part_llllllllrlrrllrll : start.l.l.l.l.l.l.l.l.r.l.r.r.l.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.r.l.r.r.l.l.r.l.l (by decide +kernel) part_llllllllrlrrllrlll part_llllllllrlrrllrllr

theorem part_llllllllrlrrllrlr : start.l.l.l.l.l.l.l.l.r.l.r.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x78bc78761ce0d96c9b369d0cd8d69ad61ad366866c0dc6c6ccd86cd8d8374c3716c9ce35a6b5835b0d8da9b519a1b2d4d69acd1acd61a6c753a3341acd359a3561b343c7474738e1ab1bc2d35d4c66e623c76169ad4cd5a6339c6cd10ec5d26ba46b662e9355ad206ca72b95b29d2b5a50d51ada66c3a8d6cc70d6b331d1d88e9663b1d8669d3a3346b4cd8d99a3366c6cd8635999b325b4e21ad692e9355ad23d2740d64f38cb535a572860
  decide +kernel

theorem part_llllllllrlrrllrl : start.l.l.l.l.l.l.l.l.r.l.r.r.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.r.l.r.r.l.l.r.l (by decide +kernel) part_llllllllrlrrllrll part_llllllllrlrrllrlr

theorem part_llllllllrlrrllrr : start.l.l.l.l.l.l.l.l.r.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x756a3ab3650e70dc68dad68d1d8769a3b03ae53361cb1d68e0
  decide +kernel

theorem part_llllllllrlrrllr : start.l.l.l.l.l.l.l.l.r.l.r.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.r.l.r.r.l.l.r (by decide +kernel) part_llllllllrlrrllrl part_llllllllrlrrllrr

theorem part_llllllllrlrrll : start.l.l.l.l.l.l.l.l.r.l.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.r.l.r.r.l.l (by decide +kernel) part_llllllllrlrrlll part_llllllllrlrrllr

theorem part_llllllllrlrrlr : start.l.l.l.l.l.l.l.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6b634e36696a366c726ccd1b366365b306d583acd1d1b55ad23b40
  decide +kernel

theorem part_llllllllrlrrl : start.l.l.l.l.l.l.l.l.r.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.r.l.r.r.l (by decide +kernel) part_llllllllrlrrll part_llllllllrlrrlr

theorem part_llllllllrlrrr : start.l.l.l.l.l.l.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x766c78b661e716cc1ce0de8e9d05b5365a636a6d32c39a6d036e38d9b072eb19b0db1c6acd8d9b01d3b21b363671b387386cd83b3623a738e639c31d9b10d972d98766c46ad968ecc81d98db631b66c60f1738e1b699b4d1ad83b3620f1cda83738b5ac46da51cd8e399a36674c6d86ad53683966b21f42f53a84d9cd86c6ccda68d683cc5e626b533a437479387663b383b361c1b3a706d68d726366a8d9c6d8f06ce31b638e93a51aba399a6e60cd69d143667933607336399b0d56a9ab541b34ce5c99a68db0d5aa70e90794e39749b2e46b40d9b16d1b32d1b368db41b363635a4b53a54d69b1acc5a6a3599caa6acd500
  decide +kernel

theorem part_llllllllrlrr : start.l.l.l.l.l.l.l.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.r.l.r.r (by decide +kernel) part_llllllllrlrrl part_llllllllrlrrr

theorem part_llllllllrlr : start.l.l.l.l.l.l.l.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.r.l.r (by decide +kernel) part_llllllllrlrl part_llllllllrlrr

theorem part_llllllllrl : start.l.l.l.l.l.l.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.r.l (by decide +kernel) part_llllllllrll part_llllllllrlr

theorem part_llllllllrr : start.l.l.l.l.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x6cd8e71b1d8e1ad839c6e1b38738e70e66c6ce610d6a72d35b320d72d1b5b320
  decide +kernel

theorem part_llllllllr : start.l.l.l.l.l.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.r (by decide +kernel) part_llllllllrl part_llllllllrr

theorem part_llllllll : start.l.l.l.l.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l (by decide +kernel) part_lllllllll part_llllllllr

theorem part_lllllllrll : start.l.l.l.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6db386ce2e651ad9b46cda0d9b16cd8a1d358db68e1b32d50355ccd9b0dc78768c91aec5cce921b38acd371b159a35596ccacc0
  decide +kernel

theorem part_lllllllrlrl : start.l.l.l.l.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1b38b66c4d9968e6c6c5cd8dc31ad362d50da99cae64d5a0
  decide +kernel

theorem part_lllllllrlrrl : start.l.l.l.l.l.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6b663cc366cd66a86e1b4c72d98e50d6c673a361adc706e339396366c731ccc6d8da3939c436b46b9c7307374e390738dc1e375837a83cc1acda6c6ccd98366cd5b340d66b356b06dd036cd686dc1b63835a6c6cd8d98d99b06b4d68d69a6cd3646cd399c81b359a6b3436b4d681b35a68d6b535a0db1d00dcab951cb4e58e786726e38e46e39ad0ce4db871a039a9cdc71729ce2d41b6a0d9b8e2d1b61ab53b1c6c74e39c38d436b3506ce36a700
  decide +kernel

theorem part_lllllllrlrrrl : start.l.l.l.l.l.l.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6cf4d9e307c0d9b5b1c3a0ee8e2e51e9d1ce85b388763b32d40da7474e8e740ec6cd86cd8ee078da6d60e73839b61b073636c738366c766c0e786cce66a399a6ce39981ce35b1b39a0738da6b5836736806cdc371b8371b8790d9b1b5361ce3986cdb0da70dc720dc6d8db073a3a7507368d9b83b3606cd9a8d9e38e66c0e66a6ce3719a1b363671b3366036c6b99a1ada8d6e035b1acd6686cd58d66cd3506d35b0da6d6006d9b14db1b45cc9ce2c36cd8b946d4dad0da9b5a0b66c4da6d1738836732d39586cd9b5a1b7416ce26b636c2e7101b8d9b0e639b1b361dc30e71a731ce39c364ece183671b31aee0d8d69a1b34d668d9ce1e61cc7363c353580e71ce1ab4d5a8d59ab00
  decide +kernel

theorem part_lllllllrlrrrr : start.l.l.l.l.l.l.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1ce3b1d873a0f38d8366b1b361cd9c39b1c3b1c6e306cd68e71a7331b33371981cd4daa6acd0d73506cda6c36c35a73346d68371b1b5380
  decide +kernel

theorem part_lllllllrlrrr : start.l.l.l.l.l.l.l.r.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.r.l.r.r.r (by decide +kernel) part_lllllllrlrrrl part_lllllllrlrrrr

theorem part_lllllllrlrr : start.l.l.l.l.l.l.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.r.l.r.r (by decide +kernel) part_lllllllrlrrl part_lllllllrlrrr

theorem part_lllllllrlr : start.l.l.l.l.l.l.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.r.l.r (by decide +kernel) part_lllllllrlrl part_lllllllrlrr

theorem part_lllllllrl : start.l.l.l.l.l.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.r.l (by decide +kernel) part_lllllllrll part_lllllllrlr

theorem part_lllllllrr : start.l.l.l.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x6cd8e6731ad8730d5b3369b10d9b1ce39c399cc36706cce4dc6c6ce63688366c74c9ba86cd8d99a36b6640d7c931ab9b61d874a1db8e1b38d6cd074f03d3b30e668dad1cb4c397340eda743a366c6db0f0d9b076710f271ad6cc3ca06dd9833d34744dc719b4733633687368d9b41cab4d39c6c7266a9b362a3955b3355006e53b8c79c63906d36365b326c3666d4d82d65ac9b2d644d5b26b466cd8a356c9b1acd86cd8d9b05b2d3596c89b2d9365b23366c50d6ce1c5ab64da26b4e8cd9c51ad8d8d2d5a6c4d6c9ad19b36280
  decide +kernel

theorem part_lllllllr : start.l.l.l.l.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.r (by decide +kernel) part_lllllllrl part_lllllllrr

theorem part_lllllll : start.l.l.l.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.l (by decide +kernel) part_llllllll part_lllllllr

theorem part_llllllrlll : start.l.l.l.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6f4969bc62d9b16b628d6b6174ba039d1cb3635cc5e26ba42d9b146cd6cc5a86cd9b0e71ce1d1ba4c6b98b66ac61ce39d0d9b0e97298e71ce19cad395a8c17339c28e66e938f25b3626d0b5a506cd8acd355a399ce159a6b62b340
  decide +kernel

theorem part_llllllrllr : start.l.l.l.l.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1bcd360dae6439743d8e1e47334ecd8e436ccd9b1a074e3751b81b3398f98e61aee36036cd86da70378cbb11d8cec46d5cc8ec5c86d9b16cd88e66da3706cd86b626acd9b50bb10e73362d9b11b636c36639c4db1b6173880e9b66c35c9e34e606d760dacd06dc5372a366d9c50d69a9ab5356a01cb6b4d1e60f3a0dd8ea1ccb474c7a38db6360d99b1acd8374b5a741acd68d5d0d66b4439b53991b35364d9a9b20738dd319c6d660ead4d5a8036c71ad8d6c1738d9c31accd98d666b30b66c51ada70b5cc4d99accd616b6286cd8d6c366cd82d9b1b3618d99acc6ce616cd8a36c746b63685cce70c6b33598d99acc2d9b140
  decide +kernel

theorem part_llllllrll : start.l.l.l.l.l.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l (by decide +kernel) part_llllllrlll part_llllllrllr

theorem part_llllllrlrll : start.l.l.l.l.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6ccd9a2d5ac4d66b466a3a56b4b43666c6cd3616b35a272d365c8cd6c51ad2d6935ac5a0
  decide +kernel

theorem part_llllllrlrlrlllll : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x6ccd9c355752acd0
  decide +kernel

theorem part_llllllrlrlrllllrlll : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1ad2cce5738c7479268ead9a19ab668d5a89a9ab1d3a669d3360cf2669b93361b2d4cd39699a18f5175323d45d4e89835a6b43d155ad365b4cd0e3755137514d1aaad596b4cd1ab5a66869d54e89d2a61d235a9ab5a19d4c8
  decide +kernel

theorem part_llllllrlrlrllllrllrl : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x75a8cd34eb36687a1e8c7a2c3ab516ad4e89a6ac74d69d33433669ae4cd1ab559a18d68f45d4a60d5ac750d6a7516969ad35a35a72ad0b4ba74546aacd5aab4556a84
  decide +kernel

theorem part_llllllrlrlrllllrllrrll : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1e2b34d6959ab0d55aad0
  decide +kernel

theorem part_llllllrlrlrllllrllrrlrl : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.r.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6b99a4d73348d9c7385acd89ab63568b9c435a6cd8cd698369b47334b593951b3596a0d9b135ac9ad46cac6b4d99a1b4d35535ac1ac8e71699a6cd2d64d39561ad35a66869ab5568ea2356d1ab685ce2669b362d6939c5a8d6716986ace2d32d65a9a9caa1c9d553aa89d4ca3ad175a26c9d62ea4d46b64d6a3596c98d66b535a0d69ab4c6b56835b1356a9d47491accd98d96c9a8d69ab43569ab4c6b4d68364d9a6a9ab5a1acd535a1b2355a6ad3346ad59a19ab55a3a20
  decide +kernel

theorem part_llllllrlrlrllllrllrrlrr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.r.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1b6723a6369b60d9b98c6ce673186d8cd9ac68f173886cd8e9a6b4d0359cd1b334d69b0366d26cd91cb4d46cd39a6c1b3669366c8d99a6a3669b34da06ad5a355ab40d9a793361e2e71334da66b49a9ad3074ea1ab2d9699a3556cb4cd0c365d33478b71334e5b4c6b91ad3074ea1ad5935b2b231d4d6a2d0f45d9b09b38d9b1c1d62ecc4e5c86b5a3a6366d436726b36472d9346ccd9c9b340d66d1acd5a0d59cac6d46acd958ea1874d8e6399b31ae4c6b4d683569b34d83669a9ab586ccd354d66b41ab3570359b346b34d699a1ba1ab55a356ab420
  decide +kernel

theorem part_llllllrlrlrllllrllrrlr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.r.l.l.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.r.l.l.r.r.l.r (by decide +kernel) part_llllllrlrlrllllrllrrlrl part_llllllrlrlrllllrllrrlrr

theorem part_llllllrlrlrllllrllrrl : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.r.l.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.r.l.l.r.r.l (by decide +kernel) part_llllllrlrlrllllrllrrll part_llllllrlrlrllllrllrrlr

theorem part_llllllrlrlrllllrllrrrl : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1ad2d34d9b19c9ac35a669ad35a3660
  decide +kernel

theorem part_llllllrlrlrllllrllrrrrl : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.r.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6cb56368d69cb5a4d6d886cd6d20d935b49ae546d8b99cc4f16b35b421ad3a5ae621b4da396972d26ba370b5c710d9ccd2d6906c8d5ab1b4ce635a7474c1a72e6c4cd8e96b49b46bc4c355a99a6b4d4e65a60e90d5b31ae6ada138e98d6d89f11bc4c19e2d59ad3684e8f26396b6626b6b11adab130d9a6d1ad3685ab68d589a9b2b1cce62d9a4d59c5ca3566ac5b3898364756b43356b46b510e5d689a75a2eb44d46cd3635b46b931b368364d726b6472da4e1ad35c86d368d65b26366ad06b21b4d8d726b93a1b4da0cd6d26b693c86b4d721ad2d935a5b26cb0d69b2d06a3a9ccd3a66c19d334d7266c35669b2d334340
  decide +kernel

theorem part_llllllrlrlrllllrllrrrrr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.r.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6cdb643cc783b46da0f1c73c0f31d1b6c98ec1d6c0e9c727638e9c1cb9872e98c3785b8d86dac3d30ec7683cce6078e9c39c39c6e0ec71e63a1e80
  decide +kernel

theorem part_llllllrlrlrllllrllrrrr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.r.l.l.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.r.l.l.r.r.r.r (by decide +kernel) part_llllllrlrlrllllrllrrrrl part_llllllrlrlrllllrllrrrrr

theorem part_llllllrlrlrllllrllrrr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.r.l.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.r.l.l.r.r.r (by decide +kernel) part_llllllrlrlrllllrllrrrl part_llllllrlrlrllllrllrrrr

theorem part_llllllrlrlrllllrllrr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.r.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.r.l.l.r.r (by decide +kernel) part_llllllrlrlrllllrllrrl part_llllllrlrlrllllrllrrr

theorem part_llllllrlrlrllllrllr : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.r.l.l.r (by decide +kernel) part_llllllrlrlrllllrllrl part_llllllrlrlrllllrllrr

theorem part_llllllrlrlrllllrll : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.r.l.l (by decide +kernel) part_llllllrlrlrllllrlll part_llllllrlrlrllllrllr

theorem part_llllllrlrlrllllrlrl : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1d4d55d5a8b4d30cd4d94
  decide +kernel

theorem part_llllllrlrlrllllrlrrl : start.l.l.l.l.l.l.r.l.r.l.r.l.l.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6b359a355a6b4cd0e93aa9d44
  decide +kernel
