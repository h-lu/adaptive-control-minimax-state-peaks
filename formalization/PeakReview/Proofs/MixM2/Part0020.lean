module

public import PeakReview.Proofs.MixM2.Part0019

/-! Mixed root 2, leaves 352262 through 369998 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M2

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llllrrl : start.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6b936a367706726b3b683e0f8472d399c8d99a71b26cd38d8e71a70356b31ad9a43cb4e0d72d3999a1b544e6731d33986ce70e3c70d9b61b473835b8dc19d8e1b359b3438ec7601b34e5a6b0e719a6cd8cd93696c8366c6b41e399c9b33986d68d9ab501ad3996c9ad358b51ad35a34d8d663666c9c6cc0d96c9a3cb4d403e9ac660
  decide +kernel

theorem part_llllrrrl : start.l.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x74da9dd071a732f1e1c8d5a7343e51b0f846b719a359ce39358356e70cd1b34d9b1cc6cc1d3a0d9c66ace0e6ba13b1e741b1d8e9c3cec0f387079b0ceb98730f178d83cc6cd8d9cc1b1ccd9a36671b3360ec61cd68e63ad1cf3006cd39c66d31ccd90d9a6ccb64d96c83666cc1ad35d1ab1d2738e61cb59c35ad38356cd1ab59a0e9d1a36cc6d327534734d80d6569ab46c1d8d667363b0d86b63666b4c0f333500
  decide +kernel

theorem part_llllrrrrll : start.l.l.l.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6e3b1b60d9d8f06ce706b0dc736c1b39c3738371b8367386ce706e39c0d9a0d9ce1b36c706ce70d9ce07339e0e71ce0d86e636738371cc6ce7036c6d86e36706e70db0e71b81b340dcf30f43e71b073733601b36366c3716c9cb4366c6cd86cda2e6d13716c8366c6cd9b06ce6371b60738b9c4d96c86cd8da6b4366d1b370db0369ad45b535a89ce2dc403cf1e1e381dcce701b63639c365a72d0dc6e1b9c1cec3c1b62e4dc5a0e71b361b36366c1b362d939b1721b36369b435b1ae61b3639c0d9b16d89b368b7101b3639c70da738d8373c39c1acd4da6c6cc3665a9ab47368cd365a365a6a00
  decide +kernel

theorem part_llllrrrrlr : start.l.l.l.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x738db1c359a39c6d8dc1ad8d98c366d8db06cd9b41b370dc1b346cdb1b60d9b636c0d9ce1b370365b26cb40eb34e6726b078e7386e1b89a6ce6366d836761bb03660367638dc4e9d1b9c3701ad5366b350d69cad1b3670dc5c9cb4072d369ab540
  decide +kernel

theorem part_llllrrrrl : start.l.l.l.l.r.r.r.r.l.ok :=
  Work.join start.l.l.l.l.r.r.r.r.l (by decide +kernel) part_llllrrrrll part_llllrrrrlr

theorem part_llllrrrrr : start.l.l.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1ce36b1ce660ee8d740ece741c3b47695b0739c6c6c39ae6367383673835b361b83581eb1d69a1d663b62e4d601e6b583d3656b40f56b00
  decide +kernel

theorem part_llllrrrr : start.l.l.l.l.r.r.r.r.ok :=
  Work.join start.l.l.l.l.r.r.r.r (by decide +kernel) part_llllrrrrl part_llllrrrrr

theorem part_llllrrr : start.l.l.l.l.r.r.r.ok :=
  Work.join start.l.l.l.l.r.r.r (by decide +kernel) part_llllrrrl part_llllrrrr

theorem part_llllrr : start.l.l.l.l.r.r.ok :=
  Work.join start.l.l.l.l.r.r (by decide +kernel) part_llllrrl part_llllrrr

theorem part_llllr : start.l.l.l.l.r.ok :=
  Work.join start.l.l.l.l.r (by decide +kernel) part_llllrl part_llllrr

theorem part_llll : start.l.l.l.l.ok :=
  Work.join start.l.l.l.l (by decide +kernel) part_lllll part_llllr

theorem part_lllrlllll : start.l.l.l.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1e750e363e86ad9a365b3341e6d41d330dd1ad399b0753a876386a6b63a71acd83c5c9cd1ac9b66b48e6b543b46da0f19a35a0d65cb4b46cad96960dad1ace719a986ad535aca0ea6b19c8365d4e8b5346ba65a43572c6af46e1987530
  decide +kernel

theorem part_lllrllllrl : start.l.l.l.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x7e84ee17d23d36a870359754daa2cd1b2cb5aa6ad6645e89a0
  decide +kernel

theorem part_lllrllllrrl : start.l.l.l.r.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6b6366c366c6cd834db474d5a1356cc6ad9173a23a66b1e3713c8dc6686e34e35a366b61ce16e39c2738cbc506ad9935b286ad8d726c35a6c78b4d5a0ea9d41b34d59ac359a6ad4d6834d5b346ad69a10d66c73339686e2d358dab59857a29b8ad416ad356c3569cad35a09ad93b22d91ccd8b99395a36b1b6473685b368e742738cb650d9ad3635a6b41b17359b34389cd6cc2b6d146d8d9ac639b0da6cd8c7360d9ad335919cd66c88c3a9c3569ad1ce370b9935686da32e5395a366b4c7387363706da2f111d30d5a69cad4d686ad4cdc5b89a45aad69a35972ca20
  decide +kernel

theorem part_lllrllllrrr : start.l.l.l.r.l.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1e9d82f91f26ccda6c075d03cbb5c1c1e8e66ce1b363b86a7301e9ba06b5b8c3ce45f436b359b03b81e6730e3cbc61b59b1b34d98387a36b4d6403f5b0439fa0cef417d436b399b063da80770ce698f2786e370ce720ed686da89e3c46e8cb991b99ad1b336630d9ad358d66c43b4d6b06d66b20d9acd359a4738736a8dc0e81f23a6b5a1cb58f1e871e331a00
  decide +kernel

theorem part_lllrllllrr : start.l.l.l.r.l.l.l.l.r.r.ok :=
  Work.join start.l.l.l.r.l.l.l.l.r.r (by decide +kernel) part_lllrllllrrl part_lllrllllrrr

theorem part_lllrllllr : start.l.l.l.r.l.l.l.l.r.ok :=
  Work.join start.l.l.l.r.l.l.l.l.r (by decide +kernel) part_lllrllllrl part_lllrllllrr

theorem part_lllrllll : start.l.l.l.r.l.l.l.l.ok :=
  Work.join start.l.l.l.r.l.l.l.l (by decide +kernel) part_lllrlllll part_lllrllllr

theorem part_lllrlllr : start.l.l.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1fa13c5e2ecda86d80d9669ad68d5b30b9c4d61b2cb56c9ab645ce268366ae50d973346cbb1991d273a88
  decide +kernel

theorem part_lllrlll : start.l.l.l.r.l.l.l.ok :=
  Work.join start.l.l.l.r.l.l.l (by decide +kernel) part_lllrllll part_lllrlllr

theorem part_lllrllr : start.l.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x6b363b166b0f1738a7b18d9b1ce18356b1b0d6a6d51e0dcd68753a1e27a2c6d8d9b1b360d9a6cd26b4cd9b10db686b54d6cc839acd9a1d4ea1e21e2e6c760da6d46cd86ce23c79396e0786ad68e9dc5c836c1aad9b1a3557332c36cd26d50daa6d1b36806cd3668f38a78b6a9b473a1b206cd3c59a3b19675363b0f139c50ea6e540
  decide +kernel

theorem part_lllrll : start.l.l.l.r.l.l.ok :=
  Work.join start.l.l.l.r.l.l (by decide +kernel) part_lllrlll part_lllrllr

theorem part_lllrlrlllll : start.l.l.l.r.l.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x6b64e8b534d669b2b53586cb59a6c16cb59a356b4c2752b435696ad6638bb27130
  decide +kernel

theorem part_lllrlrllllrll : start.l.l.l.r.l.r.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x78d9b439cd8399cc6b436d1cd8d9b0768db1b81b8e6c371b360f1b86e39039acd6358d999b07365a1ce3661cd99b1ccb5360e6ad90d686e8cd9b18dd19cc86ce666c4d9aa3678cf18d3668e9da1ce1b31b3581b36666cad40da9a7358d83666cc738d986b4d364da6d1c80dc669b8b1ad1b36398d9c639b1a73235a9ac1b2d3658d8d999ce31b1b2b94d03d8786b361e3718f88e67272d06d66b4d836b6433b5a1ba86399a6b0d9ccb64d68ed1e1e3c1ad1ad06cd699ad2d41cd66c738d8d68c366cb5a581cd638dc61ad3366c6681acd4d8e6c669b8cc6b34356a69ce339c4d359036669a7398d8da635a1b4e335a5ab4c1ad9386b2d669a365acb543a9c0
  decide +kernel

theorem part_lllrlrllllrlr : start.l.l.l.r.l.r.l.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1e38e668ed87c1d8cf1839ad469da346b361d96ccc34dd18ed45e88e5a6b035a66b35361ad2d66a6835b1cce5878d38d68f17278d1ab41b2d698d65ac8356b26ad919d3a88
  decide +kernel

theorem part_lllrlrllllrl : start.l.l.l.r.l.r.l.l.l.l.r.l.ok :=
  Work.join start.l.l.l.r.l.r.l.l.l.l.r.l (by decide +kernel) part_lllrlrllllrll part_lllrlrllllrlr

theorem part_lllrlrllllrr : start.l.l.l.r.l.r.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1e4dce0d9a73361b34e669b03d1ab668d5b30365ccd1d31d4c367c3c1f0f0db61ec0770f0d98f1b536cc1ce6d078e70e60e6c7386e361b2d1b35a39c72366d1ce2366c69ce301e70d7c3c0d9b1dc38d61cccd8db1b278d1cb40738e636d86dc1ce0d96b361b2d668399738d8753a80
  decide +kernel

theorem part_lllrlrllllr : start.l.l.l.r.l.r.l.l.l.l.r.ok :=
  Work.join start.l.l.l.r.l.r.l.l.l.l.r (by decide +kernel) part_lllrlrllllrl part_lllrlrllllrr

theorem part_lllrlrllll : start.l.l.l.r.l.r.l.l.l.l.ok :=
  Work.join start.l.l.l.r.l.r.l.l.l.l (by decide +kernel) part_lllrlrlllll part_lllrlrllllr

theorem part_lllrlrlllrl : start.l.l.l.r.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1b33569b0d96a2d96b346b644e95a3665cc9ac6b4b51ac96cb4d8e6725ccc9ab43599b2d3426ad2b5b264356a5ad328
  decide +kernel

theorem part_lllrlrlllrrl : start.l.l.l.r.l.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x7368e6d8369b1b637039b346d3683a9b1b46d4c4d999b3626b1ad3346a8f61f076363c61e39b0e6d839b1b1b6341b3656aa398e6ad9468da66b0daa6b1d56b30d86cdd0d5a1b8cd99cc681ce2d9363659ac6b435a66cb4c0d69a6ccc6a9a6b2e669a35a5b523a43a761b34d9b41b639c36b1ce41b4d9b30e6d1b36606d664d8d66cc3666cd3426ce4dc68d98d998d9a6ccd1ad4356a646d36398d4db1b4723694d5a60
  decide +kernel

theorem part_lllrlrlllrrr : start.l.l.l.r.l.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6cf1e0f1bac0ee1e1b31cd9b0e7360e6c6d06d8e636c68d5a369cd86cce61b36340de386cf8781ccd8ee1e1b30f19a6b1cd8e70db1a365a039c731b36361b335a6c365a8738d8e71cc356cc6b640f1bb06d1cd9a3c6cd8366b1e39c0d9ad8d1b36683669b346b3447c70dd8ec0f6706cd9b36039b361e6c1cd8d87635b361ad83c6d98d6c0db1b361e39b01b368da6c39b46cd839b19b8c3669b35b06b36639b1b306cd366c35a680736363968da6c6b1b34d1ac8d9b8e1b61ccdc6cd8366b41acd8d9a731ac3599ad34d00
  decide +kernel

theorem part_lllrlrlllrr : start.l.l.l.r.l.r.l.l.l.r.r.ok :=
  Work.join start.l.l.l.r.l.r.l.l.l.r.r (by decide +kernel) part_lllrlrlllrrl part_lllrlrlllrrr

theorem part_lllrlrlllr : start.l.l.l.r.l.r.l.l.l.r.ok :=
  Work.join start.l.l.l.r.l.r.l.l.l.r (by decide +kernel) part_lllrlrlllrl part_lllrlrlllrr

theorem part_lllrlrlll : start.l.l.l.r.l.r.l.l.l.ok :=
  Work.join start.l.l.l.r.l.r.l.l.l (by decide +kernel) part_lllrlrllll part_lllrlrlllr

theorem part_lllrlrllrllll : start.l.l.l.r.l.r.l.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1b4d8d3366d1a6366c59cd8b0d69ad1b19b2da70d6cc369c31b333366c660d9ab535a35a8666d356a6b46b4d6a0cc6cd99a2cd9b3366146cd93369b4e1b0da97359a236683698d9b1b1736362738b3651ab59b0d6cc369b4335b31b661b4da1366c667363306d3569ad1ad3568362d9ad35a35a6b41b1366ccd9857365ad30a35b1b368e1ce1ad8d9ad1c39b06cda66c8b66b4cd9186b06d4e0d966ca6b46cb3658d95a86cad94d8e5e26c685b2b94d68e5729ab50d95b29b1b62dc4d6308
  decide +kernel

theorem part_lllrlrllrlllr : start.l.l.l.r.l.r.l.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1ccd9b0cd9b18da6d17362366c6b469b368d1b362b6c50db1a6ccb5a6c466cd3656cd88c6cad946cd5a6b46ad4d682cd9ad358d5a6b419366b6459b35b2282db19c9b8b46cd8d3718dc56d886cd5b323366b513656a366cd8d69ad065cd9a6b4d60a6cd6c8ae7514135a66ab5361acb56985b2d5a68d96b488
  decide +kernel

theorem part_lllrlrllrlll : start.l.l.l.r.l.r.l.l.r.l.l.l.ok :=
  Work.join start.l.l.l.r.l.r.l.l.r.l.l.l (by decide +kernel) part_lllrlrllrllll part_lllrlrllrlllr

theorem part_lllrlrllrllrl : start.l.l.l.r.l.r.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x738d9b0d9371b61b88db1cd869b4da3439c6cd86c9ce366c3691b4db0d99b234d9b1b364720d9b31b3986e26b6636cc39c46cd35a34da6b461b38e66c3634d9c6cce6c1b3618da6c66a6d368d3035a66cc9ae50db86e27391b3633c46cd9c35b139b86d88db1b36686c9b36c341b58da364d9b1b2366c6738c36761b3366c1b3619b8d5ad8366c26d368d3369b1981accd9935b320e6c6b466cda26d38ba711b4d8cd366c58d9b1a5ce287362b65356a36716a9ce2c6cb53581d31cd8b9358d9b166e29aad4395a9ac732cd535683a60
  decide +kernel

theorem part_lllrlrllrllrr : start.l.l.l.r.l.r.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1e39c370e7172366c6c9b6391b36339c60d9b1a78c6cd8b711b370d4d9b1a36c6cd19b3620da70d9b1cd38d686ccd639c69b1b62e41d30d66c6cdb0b713586cb4d8e656ca6b05b34d66c3666ad3608
  decide +kernel

theorem part_lllrlrllrllr : start.l.l.l.r.l.r.l.l.r.l.l.r.ok :=
  Work.join start.l.l.l.r.l.r.l.l.r.l.l.r (by decide +kernel) part_lllrlrllrllrl part_lllrlrllrllrr

theorem part_lllrlrllrll : start.l.l.l.r.l.r.l.l.r.l.l.ok :=
  Work.join start.l.l.l.r.l.r.l.l.r.l.l (by decide +kernel) part_lllrlrllrlll part_lllrlrllrllr

theorem part_lllrlrllrlrllll : start.l.l.l.r.l.r.l.l.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x72fc1c3e9ad701f07a6b58366b4b666b10fa1b5ad2075f6a0fc03ed0f83c789ce43b1da27ac1d6d83b35b033b876c180f475d31f0cf1e17900e74f0e71723b476878f41da3b43c781cc1b3c7873878cd876b0bb584f1788f45a78b40d9b81d6b1d3371720e6ccd8e5c9ad1ad36073803c6e35a1d9b41cda371371c87639b18e6e239b61b361a9cd8d9b0c1b8d66c5e38e63668c366ccd5a6c1366cd399b11b356b342366cb5a6c1b19cd6b30cc36770ec33c784f1e17388ecc798763b0766c8eb43b47681ad81b3c5729ad1d8bb135a341b39c5c9b2d1d8ec39c3b47878e0e0d9ab4d68f1726b4606b6395a9b1e33c6358d60d9ad4369ad363c66c6c61cea06cd580
  decide +kernel

theorem part_lllrlrllrlrlllrl : start.l.l.l.r.l.r.l.l.r.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1cdc35a726ad90db1b34d720d9ad1b3626cd68e710e71b6386cd8d986e39c366c686d35a366b0d9b1b30da6b586cd61ccd0371e38f1e0e6730e5e272f11cb935a06cd86b8d699b2cd0d986cda39c6c6cd1768ed0ec783c71e3830d66b4cd5a9b0686d35a66cac398d4da6b4cd5a9b06c61cce9d19d33135ab48e71d9b0eb60ed8770363b61c768e1b0e9d9874f30764ece439d81b41b397266c9b8b4d0359acc9b31ad8d7269a73c3634d60d9ac0e69b1b334e6680
  decide +kernel

theorem part_lllrlrllrlrlllrr : start.l.l.l.r.l.r.l.l.r.l.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x7da0f839739ce0edc03e33e701b39d87c1ae4e6873c39788e7873c181f239e33a70e7687c1cbc4e7201ce69c6e2d91ce39e0e71ce0c36738e70d68e5c9ae46b4d81b360db35c3a71ce2d9073666c6b4d68d66c0e701dba13974e93a74623f687c0e71ce39975a01bb87709e3b11db0ed83c768361d3b0e9e60ec9d9c8764ece40f00ecda1d9b066ce46ce5c9ac4d9c86cf1d878f078ec3c781c74ed0ea75a83a768753ad0370366e2f13c5c8e59cb0e99db0c74ced861ccf44d9a06cda6c00
  decide +kernel

theorem part_lllrlrllrlrlllr : start.l.l.l.r.l.r.l.l.r.l.r.l.l.l.r.ok :=
  Work.join start.l.l.l.r.l.r.l.l.r.l.r.l.l.l.r (by decide +kernel) part_lllrlrllrlrlllrl part_lllrlrllrlrlllrr

theorem part_lllrlrllrlrlll : start.l.l.l.r.l.r.l.l.r.l.r.l.l.l.ok :=
  Work.join start.l.l.l.r.l.r.l.l.r.l.r.l.l.l (by decide +kernel) part_lllrlrllrlrllll part_lllrlrllrlrlllr

theorem part_lllrlrllrlrllrl : start.l.l.l.r.l.r.l.l.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1aee1d8366c786d9cd0f380d9e2ec761e2e43c5b3a5c81e5cc6b9c07cc78bda1f00e69d8e398e668bb1d8763c1da3c3c7060f2f306cd9b16cd35881f9d83e0dce4da03cbe1839c733672d0d706ceb61d81b8ed8761d6c3b41da3b0ec7606ce5c8d9ad0366c36763c3b1e0ec7878e0da6d1b35a07600
  decide +kernel

theorem part_lllrlrllrlrllrr : start.l.l.l.r.l.r.l.l.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1e7b61e0f6731b9c01bf41f01b9e6e10f73b0f81da7b000e6e1ce1b71cd83b3701db1b43b8da0f1ce35a1b71cd01d7b0f60773b00dc738bb1a3b1c5d8f08dc7386cdc183ec2f61e06ce69b1e38b991b3a7173880d9d8ec4ec75a0ec786768f10e9d873b09d3b0e9d8306ceb1c768f078cf1872e4d68d726c0d6c1bda1f078e4e68763b13d83b87706763c20d9d8e3c6399cc397272d1e2ce581d80f89d939a1f1c4d9b363381ad974e8c4dacd49d0e7634e68ec761d8ec1a3a761ce39d81c1b359b1cb3961b3635a6c0ec00
  decide +kernel

theorem part_lllrlrllrlrllr : start.l.l.l.r.l.r.l.l.r.l.r.l.l.r.ok :=
  Work.join start.l.l.l.r.l.r.l.l.r.l.r.l.l.r (by decide +kernel) part_lllrlrllrlrllrl part_lllrlrllrlrllrr

theorem part_lllrlrllrlrll : start.l.l.l.r.l.r.l.l.r.l.r.l.l.ok :=
  Work.join start.l.l.l.r.l.r.l.l.r.l.r.l.l (by decide +kernel) part_lllrlrllrlrlll part_lllrlrllrlrllr

theorem part_lllrlrllrlrlrl : start.l.l.l.r.l.r.l.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6b98fc1c7d0dcd6c0f6078eb63c66d380f6d80eb6399ae06cd9a5b3358879d839ad366900f361dc1e36361d8db1b3439b36839b1b26d8d06cd69b360e744db586cd83659cd8c371b335a399b1ac46cd96b489b366c6ccd68366ad911b365b23339ad91980df0cf178ed683e01ccd8f361e1cd383c6e1e1e3347366cd839b513b46e236d465cb00
  decide +kernel

theorem part_lllrlrllrlrlrr : start.l.l.l.r.l.r.l.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x72f361b60f1767383b60371e668f89d8ec39681b5b1b8e607a760db1b363666b03e86cd66cd807e23e33d8ec3c7803bcc0dc72ec783b176878bc43b1c79b0ee0762ec4ec5d881b3c5d8ec39687b1c3ad1d8762f101b8dc3b1e1ad1ce349db0ec3b1e0ed1d86c30e787334d668ed1e1cb478e36200f176c707742f3686d83cb639c74c1e741f4371b363566b40f1b6b3400
  decide +kernel

theorem part_lllrlrllrlrlr : start.l.l.l.r.l.r.l.l.r.l.r.l.r.ok :=
  Work.join start.l.l.l.r.l.r.l.l.r.l.r.l.r (by decide +kernel) part_lllrlrllrlrlrl part_lllrlrllrlrlrr

theorem part_lllrlrllrlrl : start.l.l.l.r.l.r.l.l.r.l.r.l.ok :=
  Work.join start.l.l.l.r.l.r.l.l.r.l.r.l (by decide +kernel) part_lllrlrllrlrll part_lllrlrllrlrlr

theorem part_lllrlrllrlrr : start.l.l.l.r.l.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1d7b0c3ce3c71c39c6c7743b83c700f47c9acd9b00d79c3b07c2e71e1d9b0ecd8072f5d81f01bb87879b0ee0771b83b60eb5b0d9ad81dc6b680771adb03b3703c6d35a1cd9b40f1cd8db1b06e71b3681cdb0db1ad86ce0e6c6e36c3900f98ec71e6e0f03b619dc38766e0f383c736273c400
  decide +kernel

theorem part_lllrlrllrlr : start.l.l.l.r.l.r.l.l.r.l.r.ok :=
  Work.join start.l.l.l.r.l.r.l.l.r.l.r (by decide +kernel) part_lllrlrllrlrl part_lllrlrllrlrr

theorem part_lllrlrllrl : start.l.l.l.r.l.r.l.l.r.l.ok :=
  Work.join start.l.l.l.r.l.r.l.l.r.l (by decide +kernel) part_lllrlrllrll part_lllrlrllrlr

theorem part_lllrlrllrrll : start.l.l.l.r.l.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1cce4cd9b1b34635a696b4d688d699acd235aa699aa4b69b1acd86738d9b0c6b4da2d69b446cd358d366c6b468d6999ad8a1ad35a65b8b2335a6ccb969b118d95b28d6ad26cd95a9ab4199acd9ad0b04d5a9b1aad1aa5ad36355aa6b0d696ac2359b361b1a6b63346b4ccd586b592cda589a6b62d535359a8d5648
  decide +kernel

theorem part_lllrlrllrrlrl : start.l.l.l.r.l.r.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6d334cd9b1b38635a6c699b366c366c30e6696d38d48d9a66ccc4d4d9b1b361a736366c346cd68e6c34db1b61a1b38d98ce71b361a3669b346cd19b6368d9a8d06b6368d35b1b468d69b19cd35a30d5b361c69acd9b0e3641acd35a0d99b1a66cd8d68c6b634cd6c6d186ccd92d99ccc46d335925b3635a3366c6b4635b1b45ad3688da6c6cc66d3634c6cd8d98cd9b1c9836666b629b2b546b63356a4dc5ad208
  decide +kernel
