module

public import PeakReview.Proofs.MixZ13.Part0002

/-! Mixed root zero, proposed leaf ranks 11981305 through 12003293. Every instruction is checked by kernel reduction. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M0

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llllllrlllrrrrrrlrll : start.l.l.l.l.l.l.r.l.l.l.r.r.r.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6d6c6d0db4e0e6c6d0ee1d836b36730d9ad06d9b46d81b4e371b839c7307a70db4db03cc6d980f31d1b4e1e63b06db18f30d731ad0e9e61d3a036c71c6cd1ad1ad8dc38e668e5ac1b368e6c3c36c71b0e5ac369ad1b3686dc1b36370dc61e2d981acd353669a6cc399a6b1acd1b638d8d98d6680ec66c9d8e1b6c70e8d9a68ec6d87381ace4e5a738c1ab3599a3665a9ccd35358369b560399b19ce26ccd98e8e6734741b334e668d669a9ad3636606ad4d5a8d9ac6acd581ab53596cd30d69ab50d69ad1cd80
  decide +kernel

theorem part_llllllrlllrrrrrrlrlr : start.l.l.l.l.l.l.r.l.l.l.r.r.r.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1b368d6c36c70db1c730e671b30e66cd8dc1b3986ce36366835a6b61b35a1b3639b06cd68d9b0dc706cd8db0d8d99a1ae66368da6b46cd836a6d1b36370366c7361ce1b638d80e5a6b1acd1b98da359a1b638d98e5a399a6b0e66d8e1ae61ccd8d6036669a9cccd635a1b334d4e71b871ccc72d06acd666a355a9b334d603965a9ad2d91ce332d53a66e319ccd306cdad06d58dab0f035a66b4c72d63399ac706acd99a359a6a6b34d41cea35a6b581ad4d56a8d9b4366c60
  decide +kernel

theorem part_llllllrlllrrrrrrlrl : start.l.l.l.l.l.l.r.l.l.l.r.r.r.r.r.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.l.r.r.r.r.r.r.l.r.l (by decide +kernel) part_llllllrlllrrrrrrlrll part_llllllrlllrrrrrrlrlr

theorem part_llllllrlllrrrrrrlrr : start.l.l.l.l.l.l.r.l.l.l.r.r.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1b34d8d9a3b1c6cd0da71cc73346ccd1b98da3666c0e5a73361accd98e9c7303566ccd1ad35359a6a1b358d66ac0d66b1acb4e5a87386d36c30d5a6b2d646cd6359ac1b8d9b41ad35a39b0e71839c731798ec3a70e706b4ce9c731ac1acd353669b0e666b1ac7338d635a0d59ab46b34d669a81cb4b969cc35b0d9ac6b3561ce06ad96356b343ad1ad35a0d5ad1b61b36380
  decide +kernel

theorem part_llllllrlllrrrrrrlr : start.l.l.l.l.l.l.r.l.l.l.r.r.r.r.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.l.r.r.r.r.r.r.l.r (by decide +kernel) part_llllllrlllrrrrrrlrl part_llllllrlllrrrrrrlrr

theorem part_llllllrlllrrrrrrl : start.l.l.l.l.l.l.r.l.l.l.r.r.r.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.l.r.r.r.r.r.r.l (by decide +kernel) part_llllllrlllrrrrrrll part_llllllrlllrrrrrrlr

theorem part_llllllrlllrrrrrrr : start.l.l.l.l.l.l.r.l.l.l.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x76b43a33d464eb4b59b1c1ad986756ca38c3e63b0e63cc6d6b1b41e636b63681d8e83a719d3a39d0e607a669d3b30d8e61ad581d93a36c6c6b4738d86ce70d6c399b0db38761b36073363668da71cc74e3980e972ce58d699a74cd0d66b3601f8f08dd68c3b91e40dd2676a339395ce39c1d8723a960
  decide +kernel

theorem part_llllllrlllrrrrrr : start.l.l.l.l.l.l.r.l.l.l.r.r.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.l.r.r.r.r.r.r (by decide +kernel) part_llllllrlllrrrrrrl part_llllllrlllrrrrrrr

theorem part_llllllrlllrrrrr : start.l.l.l.l.l.l.r.l.l.l.r.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.l.r.r.r.r.r (by decide +kernel) part_llllllrlllrrrrrl part_llllllrlllrrrrrr

theorem part_llllllrlllrrrr : start.l.l.l.l.l.l.r.l.l.l.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.l.r.r.r.r (by decide +kernel) part_llllllrlllrrrrl part_llllllrlllrrrrr

theorem part_llllllrlllrrr : start.l.l.l.l.l.l.r.l.l.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.l.r.r.r (by decide +kernel) part_llllllrlllrrrl part_llllllrlllrrrr

theorem part_llllllrllrlllll : start.l.l.l.l.l.l.r.l.l.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1acd68d6b42d69ad1939535a9ad2d51ad35c96ac16b54d6a8c9b3628d95b4e3266b4d532d6a9ad5193543556aa6b550b55aa9aab5514
  decide +kernel

theorem part_llllllrllrllllrl : start.l.l.l.l.l.l.r.l.l.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1b4dc2b39c54d9ab51b35a8569b4da2b4366c566ce2b1b35a39ac2b5369b456832
  decide +kernel

theorem part_llllllrllrllllrrl : start.l.l.l.l.l.l.r.l.l.r.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b362
  decide +kernel

theorem part_llllllrllrllllrrr : start.l.l.l.l.l.l.r.l.l.r.l.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6ce8d6a6b50d9ce0d9b35a1cd83671366b1acd61b38d9ac1cd86399ad3a1b361b35a70d6c1a6acd58d9ab439b0c36666b1accd46cd8eb1d86366c68f3361e71ad075a3b3581cc9d68ecd60e760c1b53a8d9b1ac6cd8d1da33b18d3b4d1d9874e181acd5a3659a9bac33350e746ab53665a81ad58db09ad358d999a9ce8ccd435a6b1b3334e9c65a839ad1b68346cb4d68e9d69874eb350674ea8dc31cf0b643a74753398cea7473863996c835a6b1b8cb4d5a1d3a35969ab40e713566e2b4d61ab4d569ac1b536a1835b19c96ce70db0e4c74b92d9b1d87261b3599ccd30cd9ad46354d66b1acd399968738d69aad06d8d868d9ad336466cd68c6a6ad4d5a6b0d9ab4d4369b0c0d56a9ce2b3951ad3559aac0
  decide +kernel

theorem part_llllllrllrllllrr : start.l.l.l.l.l.l.r.l.l.r.l.l.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r.l.l.l.l.r.r (by decide +kernel) part_llllllrllrllllrrl part_llllllrllrllllrrr

theorem part_llllllrllrllllr : start.l.l.l.l.l.l.r.l.l.r.l.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r.l.l.l.l.r (by decide +kernel) part_llllllrllrllllrl part_llllllrllrllllrr

theorem part_llllllrllrllll : start.l.l.l.l.l.l.r.l.l.r.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r.l.l.l.l (by decide +kernel) part_llllllrllrlllll part_llllllrllrllllr

theorem part_llllllrllrlllr : start.l.l.l.l.l.l.r.l.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x6d38cb9c53965a8d9cc6b61d8c66cd9a35b0cc6b63a3a4b5b1b6198355a9ad1b2ada54d5ca8366b46d834d56a9ce2ad51b3955aa193656a66d362e71931d2d6986b4e85aad535aa28
  decide +kernel

theorem part_llllllrllrlll : start.l.l.l.l.l.l.r.l.l.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r.l.l.l (by decide +kernel) part_llllllrllrllll part_llllllrllrlllr

theorem part_llllllrllrllrl : start.l.l.l.l.l.l.r.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6acd63668e59a9acd1ab4d60dad360da6d1359a6b3535866359a6b4d68d9875869ad668b0d69ac6b363966c1ce1d61ad9a29ab59a2ce943666b1b3346cccd63666a1ad4d6a3599ac6cccd41acd6356b0d9ad1acd5a06d3689ad3535a6b0d66b1ad358370d1ad35a35a6b435a746cb4d68359a9ab51accd69a834d66ac6acd58661acd35639d61c72733436666cc733351ec3a743713c6723d9866e278b9035a6b46ad3568e566ac0d6ac6b56135a6b346b4d63966a72b079868d9b1b31b2d35a397272c72d06b35a6b1b341b89b34d59acd0e8c0daad5355aa0e6c4e956a9aad1b4da2b354d6cd615a74ac19366ad174a674b531acd4d66b42d9b464ec53566b4d45b5a3274a1d55aa16ab355aa28
  decide +kernel

theorem part_llllllrllrllrr : start.l.l.l.l.l.l.r.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6b4d635a6b4366b4d6836c760d36ac6b585366b4c6cd61b4e866cd8a36669ab46b35359a1ad35a36669b3341ccd9ab507389ab4d668d5a9ab50cc6b4d8d69b0d69c6b4d6835b356834d69ad8660d9ac6b61c99ad8db0a6b6368e4cd9c646d35a35a6b43666cd68366b51b60e7135a6cd46b366a198e66b4e86ce61b358db069ad635ac3303699b356a834d56a6ab546ab53956a85356a6b516a6a6ad4d5a8b714d46d362d53356b1ad616cd8a6a1aacd6a85aad5355aa28
  decide +kernel

theorem part_llllllrllrllr : start.l.l.l.l.l.l.r.l.l.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r.l.l.r (by decide +kernel) part_llllllrllrllrl part_llllllrllrllrr

theorem part_llllllrllrll : start.l.l.l.l.l.l.r.l.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r.l.l (by decide +kernel) part_llllllrllrlll part_llllllrllrllr

theorem part_llllllrllrlrlll : start.l.l.l.l.l.l.r.l.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1ce2d94d9b16ca366c5b29b362f1942
  decide +kernel

theorem part_llllllrllrlrllrll : start.l.l.l.l.l.l.r.l.l.r.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6b4d68
  decide +kernel

theorem part_llllllrllrlrllrlrl : start.l.l.l.l.l.l.r.l.l.r.l.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1ad368d69b435a6d1ad3683569ab46ad3568366c6359ac6b3586cd86c8d69ad1ad35a19ad35a38c35a6d1b3639c366c68e71738dc306b4e8d9b1ce1b331ce2e66c606ad366669b8ccd0d5a6b34e65681b4da346b3659a6cb34359acd3656836ac6d60e9c46ba4d748d6b351ad5a8336ac6b561ce1a0d69b46b4e874e8d69d06ad3568d9ad06ce26b358d66b0d9b0d1ad35a35a6b4335a6b46c61ad3a369cc6cc738b6690d69d1ccd639c5ac83569acd365686ad35a6ad0369b46359acd35686b359ab41b58dac1b388d749ae91ad5a8d6ad419ad58d6ac366c340
  decide +kernel

theorem part_llllllrllrlrllrlrr : start.l.l.l.l.l.l.r.l.l.r.l.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x72b94e5728e5729cae51b334d99a36669b3340d9b0d69ad0e57629caec5872bb1a6395d8cd836669b36366368ec738c706b34d9b1b31b46d3663806d4da86b94d728395ca72b9472b94e5728d99a6ccd1b334d6681ce1ad35a872b96356a395d2d1cae586b34d9a6c6cd638359a6cd8e6980da9b50d729ab940
  decide +kernel

theorem part_llllllrllrlrllrlr : start.l.l.l.l.l.l.r.l.l.r.l.r.l.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r.l.r.l.l.r.l.r (by decide +kernel) part_llllllrllrlrllrlrl part_llllllrllrlrllrlrr

theorem part_llllllrllrlrllrl : start.l.l.l.l.l.l.r.l.l.r.l.r.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r.l.r.l.l.r.l (by decide +kernel) part_llllllrllrlrllrll part_llllllrllrlrllrlr

theorem part_llllllrllrlrllrr : start.l.l.l.l.l.l.r.l.l.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x7334d6d8676235a73343b3615b38cce6661d9b0ad9b199b33307662b66730ecd856ccccd66038d9c74ba4e97488d9c6d866d89b38dc76383d4e83a74798eb6811d8cec4e67339879c1d33ad876821d9b0ad9b199b3330d9ce1764763b0e9d0e71ce0dad1d6d0753ac1c0ecd856cd8ccd9986ce62ec8ec6731ce391d6d0eb43ac760e01d1baa3750e9738b931d2e7172610d6a71ab668f25733983569ab5a0675d26d11b34d6c678c8cec56b335986d8ba8d9b1ce31d8ec3a743074ae6730ec5d1b3635399ce180e36a99d2e717263a5ab4c20
  decide +kernel

theorem part_llllllrllrlrllr : start.l.l.l.l.l.l.r.l.l.r.l.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r.l.r.l.l.r (by decide +kernel) part_llllllrllrlrllrl part_llllllrllrlrllrr

theorem part_llllllrllrlrll : start.l.l.l.l.l.l.r.l.l.r.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r.l.r.l.l (by decide +kernel) part_llllllrllrlrlll part_llllllrllrlrllr

theorem part_llllllrllrlrlr : start.l.l.l.l.l.l.r.l.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1ab536a3566ad686d5a0bcc8d69cb46ad472b668ece15b33660d5ad1cad9a0675c9ad10e5b8d859b4cd59ab5a1b60bca0d729b51ab5356a36ad1b56817472bc5395ca395ca72b946ccd36668d99a6ccd033a741b4e36a71b5a382e4d5ca6d472b94e5728d5a6ccd1ad359a0674da06cd698d6c36c7434e9b464e9725ce28d69c6b4da1ad3a35a6d06acd5a366ad069acd6359ac39c31ad35a369b42d9b4660db1c725ce29ae546cd69d0d9b0d9b1b60cd9ac6d873863a746d385b4da3301b4da0ea6b51d4d7284
  decide +kernel

theorem part_llllllrllrlrl : start.l.l.l.l.l.l.r.l.l.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r.l.r.l (by decide +kernel) part_llllllrllrlrll part_llllllrllrlrlr

theorem part_llllllrllrlrrll : start.l.l.l.l.l.l.r.l.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x753a8d6a6b942
  decide +kernel

theorem part_llllllrllrlrrlrl : start.l.l.l.l.l.l.r.l.l.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6b4e5728d59ab51acd66359a6b340e33a754d5accd981b536a18e5729cae51cae5395ca36669b3346ccd366681cd86cd6872b9395e28d5a72bc646ccd39b1b8e1c36669ce39c39cc8f1cc700da9b50d6b940d69c6cc6b4e35a706b34d59ab06cd8c6b4d66b0dc34758d6c335b1986b4d99b23c35b358635b3586e1c8db174a1ad38d69b435a6d1ad3683566ad1ab4d5a0d9b18d66b1acd61b361c8d69ad1b4d6866cd8cc35a7478e70e1ad368e71ce1ce3472e7181ab4e59a3569cb35396681b4da3706b39668d672d3539668366d583a7446ad748da6b560cda6d587180d69ad0
  decide +kernel

theorem part_llllllrllrlrrlrr : start.l.l.l.l.l.l.r.l.l.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x74e3393c9366c6c67274e3390eb615d3335874b561d9b0ad9b199ac3ad856d33396038dace5a2357a2bc91ccd93a5ab1ce4e0c7a8366c6e19c9b370db833b11cb6c33b1366c6d866d886d9b0ad9b199ccc3b3615b3636336660db3615b363336661b66c2b66c6c67363301c7635c9cba4474e339397a270d9b1b619d627362d9ce1d3839ba20ed15b4cce661f12f1b8789cb41d9b0ad9b1b19ad8cc39b85e1cd8e70e71ce0e785ce300f3839ad3a5cb220
  decide +kernel

theorem part_llllllrllrlrrlr : start.l.l.l.l.l.l.r.l.l.r.l.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r.l.r.r.l.r (by decide +kernel) part_llllllrllrlrrlrl part_llllllrllrlrrlrr

theorem part_llllllrllrlrrl : start.l.l.l.l.l.l.r.l.l.r.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r.l.r.r.l (by decide +kernel) part_llllllrllrlrrll part_llllllrllrlrrlr

theorem part_llllllrllrlrrr : start.l.l.l.l.l.l.r.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6cb4e5c6723969b334356ad472b56a1cad68e56ad40cdad35a2366c719c9b3638ce472d8ce4d9b1b19c872b659a8f3856d8ccd43b15cccd479b0ae7199a819b5a6b4435a72d1ab5a1cad68ec56ad0d5ad1cad6819d69b446ccd396c6723969e3343b856cccd4766c2b9c666a1e70ad99a36cd85738ccd980cd6b4d68839d1b66d056ad4d5ca36a6b51ad4d5ac0b1d4f28e6d46d4dab40b395ca72b946ad4d5ca3569acd1acd3666819e06cd58d66ac39b43394f196a3566b31accd6986cd6366b069b368cc6cd68e6c2e50d59acc6acd6986d36c19ce3273a39c2d46b4cd69c35a71ad38359ab1acd5834d6b1acd61e1a35a6b46cd85cd8cc06d3683a9d46b535a84
  decide +kernel

theorem part_llllllrllrlrr : start.l.l.l.l.l.l.r.l.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r.l.r.r (by decide +kernel) part_llllllrllrlrrl part_llllllrllrlrrr

theorem part_llllllrllrlr : start.l.l.l.l.l.l.r.l.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r.l.r (by decide +kernel) part_llllllrllrlrl part_llllllrllrlrr

theorem part_llllllrllrl : start.l.l.l.l.l.l.r.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r.l (by decide +kernel) part_llllllrllrll part_llllllrllrlr

theorem part_llllllrllrrllllll : start.l.l.l.l.l.l.r.l.l.r.r.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x6ab369accd59874e3a9d05cc9cd8a6ad99a3a718b34758ea8e56a32d53a5a950
  decide +kernel

theorem part_llllllrllrrlllllrl : start.l.l.l.l.l.l.r.l.l.r.r.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6acd9b1cc6b34359ac6b3583566b3634d96a0d6b351b61d439975474a356b33661d66875272c366c6c74c6cd358e61b358d8d66c6b474c1acd6399b306b4d3598d9a6cc35a6c6cd8d8d698356a6b581acd63669b34366c366b1acd6861ce39c2d5a9ad44d9b146cd36358e66cc6b474c6cec9d9836753ac0e7386c3974c6b40d66b4cd46ccd699ac0d66c69b36358d698e73a1b1ac7334d06b358d66b40d666cd359a6a1b4da1ad69ab430d73685ab56a26b68a0
  decide +kernel

theorem part_llllllrllrrlllllrr : start.l.l.l.l.l.l.r.l.l.r.r.l.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1cd39363668e69cd1b39a1b361b5356b0d9b4399b346d36a1ad36700d5a9ac6cb64e6c730d5a9e3c06d38ea639c730359a6c734d39a68d98d99b31b336606b4d569ab34359ac0e99b4e3726e41b3366c6c366c6c1ab6669ab50dad31a83c71ce1ce3986cc6ccd34d66686b358d356a1cd3359a6a3566a0
  decide +kernel

theorem part_llllllrllrrlllllr : start.l.l.l.l.l.l.r.l.l.r.r.l.l.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r.r.l.l.l.l.l.r (by decide +kernel) part_llllllrllrrlllllrl part_llllllrllrrlllllrr

theorem part_llllllrllrrlllll : start.l.l.l.l.l.l.r.l.l.r.r.l.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r.r.l.l.l.l.l (by decide +kernel) part_llllllrllrrllllll part_llllllrllrrlllllr

theorem part_llllllrllrrllllrl : start.l.l.l.l.l.l.r.l.l.r.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6b3668d69ad1b4d834dacd4d5a135a6cd85d688d69b4e1acd6175326e6352c356a6ad46e38e4d99a366b1b360e666c9b3346cd636c06da36ad0db46d5a074b4ea5a356a1ab358d996a6b1b32d99360db1b46d58daa0da6c1b2d93699b30d69ad0d9b1b435a6b4b646b4d6861b3356a6ad1b1b30d9b1b0e9669ac3666ad4d3661b368d86b4356b46c69ab53a886b4d8d5a8e71b2d358635a6b46a8d69b37186b35ae306cd8db61a3669d68d06acd3959a8e66ab35606b34d5a2359ac6cd31a9b36a370e6668d5a9ad43540
  decide +kernel

theorem part_llllllrllrrllllrrll : start.l.l.l.l.l.l.r.l.l.r.r.l.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1cb935a364e71ce1cd8d86cd8dc706cd8d839b1d1cd9b0ecc1b336d1d072e635a1b4d68e6b0e66b386cd98369b1b368dad0399b361b3980d726b4726d3a6cc369b435a740e566e669a31ce2d4e66cd366356861b639c370d98e6b39987961ba6376630d9d93c86e3b3361d6980da6e8e700d6673b433716e88c78ce66732e9c470399d31b346cd86b359b30e9acd60dd98c6db186cecd1d9836753b01ba636c369ce86cc06b4cd639d866e89e2d1b8b4c369c73335365a3569806acd6a636a69d4e98d6a6d35306b4d680
  decide +kernel

theorem part_llllllrllrrllllrrlr : start.l.l.l.l.l.l.r.l.l.r.r.l.l.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6b7134ea746e0d6c6d1b4d86d3636369c73035a678e6c370d9b186b2d64e66b306b3358d9a366c6cd1b361ccd36359a035a6b4d68734d35a6b40d95ab51e6336cc6d60d9b619b370d9c072ce96c67388d5a6accd8e59b01aba5a36b40
  decide +kernel

theorem part_llllllrllrrllllrrl : start.l.l.l.l.l.l.r.l.l.r.r.l.l.l.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r.r.l.l.l.l.r.r.l (by decide +kernel) part_llllllrllrrllllrrll part_llllllrllrrllllrrlr

theorem part_llllllrllrrllllrrr : start.l.l.l.l.l.l.r.l.l.r.r.l.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6ae65e3390d9b1ab5a3b1d83674ec06cd8e6c0db1c731b68d8e39b46e1cda3701ab53635a6a7636c1ab53b1d80e71ce1b3980db3633646b4d6c6cd8cdc6035738f0d86ad3669b341b66cc0
  decide +kernel

theorem part_llllllrllrrllllrr : start.l.l.l.l.l.l.r.l.l.r.r.l.l.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r.r.l.l.l.l.r.r (by decide +kernel) part_llllllrllrrllllrrl part_llllllrllrrllllrrr

theorem part_llllllrllrrllllr : start.l.l.l.l.l.l.r.l.l.r.r.l.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r.r.l.l.l.l.r (by decide +kernel) part_llllllrllrrllllrl part_llllllrllrrllllrr

theorem part_llllllrllrrllll : start.l.l.l.l.l.l.r.l.l.r.r.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r.r.l.l.l.l (by decide +kernel) part_llllllrllrrlllll part_llllllrllrrllllr

theorem part_llllllrllrrlllrll : start.l.l.l.l.l.l.r.l.l.r.r.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6ad4d68d56a74d6b0d730b64d9c51cb4e746a73866a0
  decide +kernel

theorem part_llllllrllrrlllrlrl : start.l.l.l.l.l.l.r.l.l.r.r.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6ad399a68d6b46b5a1ad68d6b40e672cda0ea73a39d0760d5a6b46b36359b0d66b06ccd8d99b0d99b1b33606ad35a356b1b46b3581b35a6d0d66b1acd60eb035a66d3a3671c86d686ae668c6cd34d9b1b346e38e6399a0dab4d5a0d5ad356870369c6b1b346d636b43c75a072d398d9c1ad39c738361ad34d9a68d669b34d8366b91ad33669cc0d99ac6b3361b363599ac0d5acc6b35661b6356b4c1b4d5a366ad035a9ad61b58dac1acd6359ac1b8d8c1b99a73361cb4e66c0db536a0dab5359a86c371b1cc66ccd9b1b0ee8770770ec06b336367386cc6cd1ce8cdc4d960d699ac6ce636635a3a7467389b2d01accd5acd1dc3c3983569ab3561ab4d59ab01ad335b31ccd8359acd1acd66837351b00
  decide +kernel

theorem part_llllllrllrrlllrlrr : start.l.l.l.l.l.l.r.l.l.r.r.l.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1ccd39a7343635a5b363668d6b1acd61ccd6366c035c6c6b359ad0e71cc0d6b19acb5a6b34e6681cb6b1a8399a5ac9b28
  decide +kernel

theorem part_llllllrllrrlllrlr : start.l.l.l.l.l.l.r.l.l.r.r.l.l.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r.r.l.l.l.r.l.r (by decide +kernel) part_llllllrllrrlllrlrl part_llllllrllrrlllrlrr

theorem part_llllllrllrrlllrl : start.l.l.l.l.l.l.r.l.l.r.r.l.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r.r.l.l.l.r.l (by decide +kernel) part_llllllrllrrlllrll part_llllllrllrrlllrlr

theorem part_llllllrllrrlllrrl : start.l.l.l.l.l.l.r.l.l.r.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b3636c6e0bb384da6d86b4d68d9ad071b5a9ad4235c72c5a9ad369b90e5c9cb90bad190d6c6c5b349b4da39c33a6d1b846cd58d59b1b2ce535b1839c6cda0da9c35b1acd5a68738da6d06356a6cd986b4d686e3706b4d5b23a6b4307698d8eb536a18d69a9b4da8e666ccd0c74ce586b8d9b4366730d66ac6ace561ce3566ab039a40
  decide +kernel

theorem part_llllllrllrrlllrrrlll : start.l.l.l.l.l.l.r.l.l.r.r.l.l.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1ba763b06373b1d0c36e34e63b1d8763b03731d8e8ec701b59d8e39873a66c03b169ce36731b3b18733a63c60c6d2e4db1e1b398d9cc3699d31b3341a1ce368e71b0d8dce1b369b0763b0ef077600d9b1b31ad635a1b3b1e0d9d63a0d9d8ec1b39c0e7a1cc763acd983ac76074ec39c3a75873806d9a3ad0d9cc6ce61b3a70d9cc1ccd3b19cc3b1e61ce1d63b0c03671b31b1ae6366b360ec761dc3b806cd363569ad0d9d386cd86cd3474ead0e70dd18dd178836c6d686cd3668d99a399a7331d3a2e6400
  decide +kernel

theorem part_llllllrllrrlllrrrllr : start.l.l.l.l.l.l.r.l.l.r.r.l.l.l.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1b8e366366c73839c6c6cc6cd8d8366e1cd86ce1b8d9ae439b81ce35a366366e1b80e71ce1b37073398d687363a6d0e6c7360d9b87360db1b386cd81cda36d0d66cd8734d66cc0e6d1b8db036c6c6cd98dad07339c0d66b1ad35873398e66b381b36369cd681b635b1cd68366ce00
  decide +kernel

theorem part_llllllrllrrlllrrrll : start.l.l.l.l.l.l.r.l.l.r.r.l.l.l.r.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r.r.l.l.l.r.r.r.l.l (by decide +kernel) part_llllllrllrrlllrrrlll part_llllllrllrrlllrrrllr

theorem part_llllllrllrrlllrrrlrl : start.l.l.l.l.l.l.r.l.l.r.r.l.l.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd8dc6c363a6b66c1b36366c0d99a69b366c366c6cd80d99cc69b98dcc366c6cd81ab669b339036c74e86e1b31ce69b3367036d3670366cc7370ec6da6c06ce9b5a807334d8d9a6c366b6361b3666b06ccd8e9b661ba0e99b1cecd0dd0074cd3636639a6cc6b61d3938e698736c3a75839d86e837473ac1ba3700d99b31accd35668dd1c726e38d00
  decide +kernel

theorem part_llllllrllrrlllrrrlrr : start.l.l.l.l.l.l.r.l.l.r.r.l.l.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6b5366e1c36b46b6686cd9b0e66b34e60738f1d80d69b3586b9367306d368dc366d380d999cb1ce3670d9a1ad36359a6b0d9b1ccd3660d9ad1b34d9a7301acd5a35ac369b46d86b4d6680d69d1cd8dc36c70735b0f23c7339ce06e60d9c6d8e81acd6366b0d9b8c6ce60d69b361b361b4db0da6c072ce58d66b0d9c6ccd61b8e66b06b38e9c39c74c0d9b1b1ad35a1b36358d69ac1b358e6b4366c6b1ad4d680e6669acd1ccd3586b936730d69b0e669b31ccd36600
  decide +kernel

theorem part_llllllrllrrlllrrrlr : start.l.l.l.l.l.l.r.l.l.r.r.l.l.l.r.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r.r.l.l.l.r.r.r.l.r (by decide +kernel) part_llllllrllrrlllrrrlrl part_llllllrllrrlllrrrlrr

theorem part_llllllrllrrlllrrrl : start.l.l.l.l.l.l.r.l.l.r.r.l.l.l.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r.r.l.l.l.r.r.r.l (by decide +kernel) part_llllllrllrrlllrrrll part_llllllrllrrlllrrrlr

theorem part_llllllrllrrlllrrrr : start.l.l.l.l.l.l.r.l.l.r.r.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6cd8ce5ce38e71b80d9d86c6b4d6a7a3760371ce035a6b9a1c6d2d9b1b86d368d9ad806ce8d8d69ab5371b0738e700d7326b50
  decide +kernel

theorem part_llllllrllrrlllrrr : start.l.l.l.l.l.l.r.l.l.r.r.l.l.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r.r.l.l.l.r.r.r (by decide +kernel) part_llllllrllrrlllrrrl part_llllllrllrrlllrrrr

theorem part_llllllrllrrlllrr : start.l.l.l.l.l.l.r.l.l.r.r.l.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r.r.l.l.l.r.r (by decide +kernel) part_llllllrllrrlllrrl part_llllllrllrrlllrrr

theorem part_llllllrllrrlllr : start.l.l.l.l.l.l.r.l.l.r.r.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r.r.l.l.l.r (by decide +kernel) part_llllllrllrrlllrl part_llllllrllrrlllrr

theorem part_llllllrllrrlll : start.l.l.l.l.l.l.r.l.l.r.r.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.l.r.r.l.l.l (by decide +kernel) part_llllllrllrrllll part_llllllrllrrlllr

theorem part_llllllrllrrllrlll : start.l.l.l.l.l.l.r.l.l.r.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1ad35a399b1ad0d69b1ad35a0d66b1acd86b35359a6b40d9b1ad86d383566ad1acd5a1b3706e239c6e1ab4d6a869ad35a35c30d9b1b346b361ccd8d9b0da69b1b3606b4b59b1b346b3581ab356359acc35aa6b5606ad358d5a6b343ad30d9b18733a6d0eb3350d9b1356b47460d69acd86ccd9b06ad4d69a8d66ad06d3639c1b358d9ac371c3991b3635a6d0cda71c986cd8d68e6731b360d9ad1b3635a0e669ad1b3358e66c1ad353969ad0366d31ad86b6368359a6ccd46cd3666b06b356a366ad41b368c3751b1aad698d68729ad35a366c3039959cd2a752ba51b6362b4d69b454da6b46cd6a1b1a6a6ad4d6a8ac0
  decide +kernel

theorem part_llllllrllrrllrllrl : start.l.l.l.l.l.l.r.l.l.r.r.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1ace5a36a37362764764e872cd359a86b335c99a35a669ab64f2360d66d035ad3636c43569ab4d996ccc706b66b520d669ab646b358d5b8e06c7538d6b61d4346cd8b5a46ccd5b2334ea719a3595aa0
  decide +kernel

theorem part_llllllrllrrllrllrrll : start.l.l.l.l.l.l.r.l.l.r.r.l.l.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1ab535a761ad36c0d9d3c3a780eb1b5a1ce0d6c69b626b4d3a686b4d60da71b4c6cd86d8db0e6c1cce635a3666d31cce606b68d68d66c35a6c396b61c6ce1b638d98734d8e66c369c6d3803569ad3b0d586cd99b06d638da6c1acd68d86ccd8d9a366c6cc399a6b46cce6399a0e6731ad1acd399a35a69acd00db61d1ad2d1ce3a7439c6731ccd3366c606d68e3998d968d5a9ab591ab4d56cd300
  decide +kernel
