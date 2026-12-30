module

public import PeakReview.Proofs.MixM1.Part0045

/-! Mixed root 1, leaves 903391 through 923142 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M1

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_rlrllrrllllrllrrrlr : start.r.l.r.l.l.r.r.l.l.l.l.r.l.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x7726c6b1b64dc8d9a83d8763b3681e8dd06b2d9a683c786b33669a1bb0de0ec786c3d86ec1d8ead0ec7a036a0e786e1ad6475c398d9b0e9c6c31f0e39b0e7c1f0d838d9b646d936d21d8cda8d9b6410ed4db362366ac366e51b4da06b59b1ac6b4d68d681adb49ad1cb346d69b1356d623659b03766e0766e0ecc75cc07a3a76701acd366c6c07669a6cd8d83c5ad60fa1ba781cf606ad661d8e3ad1c399b0eb1c7383a02
  decide +kernel

theorem part_rlrllrrllllrllrrrl : start.r.l.r.l.l.r.r.l.l.l.l.r.l.l.r.r.r.l.ok :=
  Work.join start.r.l.r.l.l.r.r.l.l.l.l.r.l.l.r.r.r.l (by decide +kernel) part_rlrllrrllllrllrrrll part_rlrllrrllllrllrrrlr

theorem part_rlrllrrllllrllrrrr : start.r.l.r.l.l.r.r.l.l.l.l.r.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1db1b61b360ecd8d9b0d9b03b36c8d9b0d9b51b360759b1ac6d3636680ed8d3668765b07599b3635835ad03b363366d1b360766c66b4d8d9b01d9b19b34d9b03b34766c03a8ecccd871ad5acc39b1987339b15b338876638ed33587439c7304
  decide +kernel

theorem part_rlrllrrllllrllrrr : start.r.l.r.l.l.r.r.l.l.l.l.r.l.l.r.r.r.ok :=
  Work.join start.r.l.r.l.l.r.r.l.l.l.l.r.l.l.r.r.r (by decide +kernel) part_rlrllrrllllrllrrrl part_rlrllrrllllrllrrrr

theorem part_rlrllrrllllrllrr : start.r.l.r.l.l.r.r.l.l.l.l.r.l.l.r.r.ok :=
  Work.join start.r.l.r.l.l.r.r.l.l.l.l.r.l.l.r.r (by decide +kernel) part_rlrllrrllllrllrrl part_rlrllrrllllrllrrr

theorem part_rlrllrrllllrllr : start.r.l.r.l.l.r.r.l.l.l.l.r.l.l.r.ok :=
  Work.join start.r.l.r.l.l.r.r.l.l.l.l.r.l.l.r (by decide +kernel) part_rlrllrrllllrllrl part_rlrllrrllllrllrr

theorem part_rlrllrrllllrll : start.r.l.r.l.l.r.r.l.l.l.l.r.l.l.ok :=
  Work.join start.r.l.r.l.l.r.r.l.l.l.l.r.l.l (by decide +kernel) part_rlrllrrllllrlll part_rlrllrrllllrllr

theorem part_rlrllrrllllrlr : start.r.l.r.l.l.r.r.l.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1d99b1ba4d360f9e1b06f38e639c73806f38e703a79b1b473639b006f63b0e7037b1b1ce01acba5a668399ab58763b36358e6c6cd03cd8e707599b34d40f38d875a66cd8d60799a6e360eb590379b1cd8738e6c0771b0ecd8d6366c6cd80798ecd8d9a366c6cd80ee3639b81d9a69b3635a00ea0d6d47a3ad1da8398dd5c86c27370e70bae471e3991b53738dc21d98ead660ead986ba0f19b99043b4d8d98d9b46cc1d3d0b56ac9b1ac6d35a8d981b669b3437b1b61ce0763b36366c366c6cd8074f3636c366c0f38e70769b1b361b4da366c01d3ce31e6c6cc73603cc766c66d368d9b006cd36681d66c8d6b6436671d3b33660f38e707596cd340eba1cc3b31d9b1a6cd0763c0e02
  decide +kernel

theorem part_rlrllrrllllrl : start.r.l.r.l.l.r.r.l.l.l.l.r.l.ok :=
  Work.join start.r.l.r.l.l.r.r.l.l.l.l.r.l (by decide +kernel) part_rlrllrrllllrll part_rlrllrrllllrlr

theorem part_rlrllrrllllrr : start.r.l.r.l.l.r.r.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x766c6ce0ed8d8d9b03b36b48d9b0d9b51b3606b6969d4b1a6cd65b236680ead35a87383b636366c1d9b51b1b360758eb40bb34b6475a874f88e9d42d5b3530eccc75a1d8e1986ce55b362876666b34d9a0ead356c83984
  decide +kernel

theorem part_rlrllrrllllr : start.r.l.r.l.l.r.r.l.l.l.l.r.ok :=
  Work.join start.r.l.r.l.l.r.r.l.l.l.l.r (by decide +kernel) part_rlrllrrllllrl part_rlrllrrllllrr

theorem part_rlrllrrllll : start.r.l.r.l.l.r.r.l.l.l.l.ok :=
  Work.join start.r.l.r.l.l.r.r.l.l.l.l (by decide +kernel) part_rlrllrrlllll part_rlrllrrllllr

theorem part_rlrllrrlllrl : start.r.l.r.l.l.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1b669936cd8d6366c6c2369b4366d9b1c91b642d5a969ab5a4a69b4da5b25ad2344f1b1ce16b4b669a27334e71b0b5ac91ad1ce362d9b91ad1b3636684e71cc6e3705b34cdb26c6b08dd26c174acb565acd4c5a752988
  decide +kernel

theorem part_rlrllrrlllrrlll : start.r.l.r.l.l.r.r.l.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_rlrllrrlllrrllrll : start.r.l.r.l.l.r.r.l.l.l.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x738dc2db1ad1b36139c731ce39c16b4d366c6b08e67316ad26ada62e4378a73b0e70b66c6cd1b3611ab593a6c7316ad20b596cc5d26d4a69accb5935a66cc5a356a13669a73635a16ad649ab598b91d4ac73639b0e71cd82d9a69b3635a13669ac6cd8d9a16ad5988d65b34d175275285aad6c9672988
  decide +kernel

theorem part_rlrllrrlllrrllrlrl : start.r.l.r.l.l.r.r.l.l.l.r.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x770f0e366c6cd86cd8d9b04e7386e705b36366c366c6cd8239c7361ce39b05b3635a369b46d3609cd8d9a39c6cd82d666cd3584399ab669a1f0d8f19b0f61bb0763b0f1c0e879c3b83a366c6cd86e36366c11ce39c39c7382d9b51b4dc87336366d904e71b361ce366c16d363668db26e46d935820b726c6b9346d9372356c9cb905cad34e65c9b2c6ac26cd35366c6cd0b56b311acb659a68ba4da961e336c8d6a6cb643ac787a351b356c82d5b26ce2e91ab346ce65ac8dc6cb04dc9b1cb9361b64d6c8d96cd89cb6416cb34d4da6c59b62c6b423569b2c6b46cd96366c16ab666272b33659ca6b0ba904
  decide +kernel

theorem part_rlrllrrlllrrllrlrr : start.r.l.r.l.l.r.r.l.l.l.r.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1d9a69b363583c6e19ad6435ab59878d8d9b0f4e1b8e60e0e6746cd8e6c2738e70f1ce0b66c6cda1b36366d043b368d9a366c6cd81d9a69b3636681d9a6a6d937236683d874ec1f41ab59a07596cd3435d4371c6d47336c399b082e99b1cd85b36366c366c26cda36a6b643b19e31b36a0b569b2e46cd1b356a366b046d8d9b0d9b0b669a6cc4d66cb1ac6cd58d9a16ad6621ad5acc3c58ecd8747361d3a398746cd8d9b0d9b08f15b3326cd8d9b0d9b0b669b1b36104
  decide +kernel

theorem part_rlrllrrlllrrllrlr : start.r.l.r.l.l.r.r.l.l.l.r.r.l.l.r.l.r.ok :=
  Work.join start.r.l.r.l.l.r.r.l.l.l.r.r.l.l.r.l.r (by decide +kernel) part_rlrllrrlllrrllrlrl part_rlrllrrlllrrllrlrr

theorem part_rlrllrrlllrrllrl : start.r.l.r.l.l.r.r.l.l.l.r.r.l.l.r.l.ok :=
  Work.join start.r.l.r.l.l.r.r.l.l.l.r.r.l.l.r.l (by decide +kernel) part_rlrllrrlllrrllrll part_rlrllrrlllrrllrlr

theorem part_rlrllrrlllrrllrrl : start.r.l.r.l.l.r.r.l.l.l.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b34e66c2da9356c9635639c731ce39c16b33669a89cd34e71b0b5aa46ad92ce942d5d4ac93565ab598b394d1748
  decide +kernel

theorem part_rlrllrrlllrrllrrr : start.r.l.r.l.l.r.r.l.l.l.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1ccb9b1b361ce366c13b87705b363668d9b1b3608e71ce1b8e705b34d6366c6cd09ce368e71cd0b596cd34436b54738d9b0f473609e38e366c6cd8736366c11b8e70de0b66c6cd86cd8d9b04e71ce1ce39c16cd8d6366c6cd082d9b1b346cd8da6c16b2d669a26b4d366c6b0b6a46ad662ce946cd8d9b4399b1b360b66cb1ad1b3636684d9b1b346d368d6c9b05caccd96729ac2366a6a6cd8d685ad649aad5a68b904db1b985b335366c6b426d36c2d5b3446cce66b0ba935a961e70ee0b66c6cd86cd8d9b04d731b9c16ccd6366c6cd08e71ad1ce366c16b33669a26cd399ac2da905ad64b35353669a6cd8d685ad526ad662c74ad08
  decide +kernel

theorem part_rlrllrrlllrrllrr : start.r.l.r.l.l.r.r.l.l.l.r.r.l.l.r.r.ok :=
  Work.join start.r.l.r.l.l.r.r.l.l.l.r.r.l.l.r.r (by decide +kernel) part_rlrllrrlllrrllrrl part_rlrllrrlllrrllrrr

theorem part_rlrllrrlllrrllr : start.r.l.r.l.l.r.r.l.l.l.r.r.l.l.r.ok :=
  Work.join start.r.l.r.l.l.r.r.l.l.l.r.r.l.l.r (by decide +kernel) part_rlrllrrlllrrllrl part_rlrllrrlllrrllrr

theorem part_rlrllrrlllrrll : start.r.l.r.l.l.r.r.l.l.l.r.r.l.l.ok :=
  Work.join start.r.l.r.l.l.r.r.l.l.l.r.r.l.l (by decide +kernel) part_rlrllrrlllrrlll part_rlrllrrlllrrllr

theorem part_rlrllrrlllrrlr : start.r.l.r.l.l.r.r.l.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x733a3a787a31e3361bab643b1e83b1e1e8c136e1dc16cd8da9b710ed46731b373208e71ce16cdb236a6e90d9b51b36c82738e70e71ce0b6b989ba46b46d9c4dab6688dd26c10dab6661bccd39c6c0ec756cc0dd5ccd075c3d40de71cc6e39c06f34d39c73406f38d8e71cc0ec7596cd3403a1e3c3a8f2e61ea1d6a387a8cda8771c3aad9a683b3366c1da83cb9876a1da8c11b32e66c6cdb21bd43b18d9b04dc6e1b8dc16e64dcd8e6c2372d89b6a436c9b71b846e64db339a2082
  decide +kernel

theorem part_rlrllrrlllrrl : start.r.l.r.l.l.r.r.l.l.l.r.r.l.ok :=
  Work.join start.r.l.r.l.l.r.r.l.l.l.r.r.l (by decide +kernel) part_rlrllrrlllrrll part_rlrllrrlllrrlr

theorem part_rlrllrrlllrrrll : start.r.l.r.l.l.r.r.l.l.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_rlrllrrlllrrrlrl : start.r.l.r.l.l.r.r.l.l.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1e8f0b5ac8e9d1b193b3639c1db1a6cd0766c6cd1b36366c0eb4d366c6b01d5a8eb43ab598781d9b1b360ecd8cd9a6cd80eccd98759ad019d65b30f43b546a366ae6643b33356cc1d68ed074d82356cca6cda8d5b50e66c2d9aad91b351b63610
  decide +kernel

theorem part_rlrllrrlllrrrlrr : start.r.l.r.l.l.r.r.l.l.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x79a63ab43b36358db1b41d5ad303b1c7a8c3b3631d99b3075a382ec678c6cda8759b43a3613acb669a1ce2ea1da8e71b361cd846ad9b1939b86c5b36366c36c6cd821d9b1ac6cd8d9b03acb669a0eb33669ac1ce336a0eb5919b38d9b1e105b363c2d9b46cd84d9b1b361b36366c16cd6358d9b1b3423669cd16ad49b34d366c6b0b6a43d46a6cd8e70b6c6cd86cd846ad4d9b46cd85ad3366208db1b46cd85b35635a36689ccb66731371b1e3616b2d9a688d6969ad928da9b8e2d9a6cd11b4d696c82d695d299ab4d5a968d610
  decide +kernel

theorem part_rlrllrrlllrrrlr : start.r.l.r.l.l.r.r.l.l.l.r.r.r.l.r.ok :=
  Work.join start.r.l.r.l.l.r.r.l.l.l.r.r.r.l.r (by decide +kernel) part_rlrllrrlllrrrlrl part_rlrllrrlllrrrlrr

theorem part_rlrllrrlllrrrl : start.r.l.r.l.l.r.r.l.l.l.r.r.r.l.ok :=
  Work.join start.r.l.r.l.l.r.r.l.l.l.r.r.r.l (by decide +kernel) part_rlrllrrlllrrrll part_rlrllrrlllrrrlr

theorem part_rlrllrrlllrrrr : start.r.l.r.l.l.r.r.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x75a66cd8d60eec1ecd6c073d81ad43ab591ecb9a0dd6a0dd6c86e0f9c706eccd9b01bb34f183756c808e78e3c709b66c6cd86e36366c10ecd8d9a366c6cd81ad9a66cd63581da69a6d93748d683e63e339c06f3361e99d8c07b30de71b01ab95981d5a8cf46ec363761b082
  decide +kernel

theorem part_rlrllrrlllrrr : start.r.l.r.l.l.r.r.l.l.l.r.r.r.ok :=
  Work.join start.r.l.r.l.l.r.r.l.l.l.r.r.r (by decide +kernel) part_rlrllrrlllrrrl part_rlrllrrlllrrrr

theorem part_rlrllrrlllrr : start.r.l.r.l.l.r.r.l.l.l.r.r.ok :=
  Work.join start.r.l.r.l.l.r.r.l.l.l.r.r (by decide +kernel) part_rlrllrrlllrrl part_rlrllrrlllrrr

theorem part_rlrllrrlllr : start.r.l.r.l.l.r.r.l.l.l.r.ok :=
  Work.join start.r.l.r.l.l.r.r.l.l.l.r (by decide +kernel) part_rlrllrrlllrl part_rlrllrrlllrr

theorem part_rlrllrrlll : start.r.l.r.l.l.r.r.l.l.l.ok :=
  Work.join start.r.l.r.l.l.r.r.l.l.l (by decide +kernel) part_rlrllrrllll part_rlrllrrlllr

theorem part_rlrllrrllrl : start.r.l.r.l.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1f88bd174fac2eb19831f89f1b187998ecd818f6670ecd83c9d61d9b0eb40f4793ac01f40fb8c3e71831f9c783cccd9b03b361d6740f91d3a81e9c7319d9c68d639668e71cc076a9b1b360f85b3335a66d3407e388f9900
  decide +kernel

theorem part_rlrllrrllrrlllll : start.r.l.r.l.l.r.r.l.l.r.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1ece1e666ccd981d68e87c8e9c0f638eb46a3672b43ac71b03c5dc6c6e398396b2d9a60ecce71b0739c39c3a83d473389ab9b1b1b63610ee387666cc1e71cc738e703c5b3366075a3d0ead91cce207e23d89d9c0ce6c671b3626cda366366cd82d9b11b362d35b16875b0d639b199b362395a6cd8b403b536366c1e2d9a99b306ee3c0dd99b3603ec836b49ccdc2d691ab46d4d5ad88d9b283b3366c1ce587363999a1e4e39b06acb56a40
  decide +kernel

theorem part_rlrllrrllrrllllrl : start.r.l.r.l.l.r.r.l.l.r.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1f30dd66b603f20dad26ae91ac6d4dad235a0f3366c1cd61d8d399d1a1e4e3ac6c1ab5643771cc6e701b5ce3639c6c06f19ad0dce636c3a06f8e1f1c7380dd9b06ec71ad01ad2b52e65d26ae4a6878cd9b0d9b18e786cd8739b06b51acd88d9b16a6cd8b43b361cb1ce3c359ac366c61cccd366c5a83a0
  decide +kernel

theorem part_rlrllrrllrrllllrr : start.r.l.r.l.l.r.r.l.l.r.r.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x6bcd3706b5ac8765b3439ce1e1c1cd9c4dce3639b08798eccd60ecd8db06b56b483ad19ea39c7840f47c4ece0673632d9b1366c6b46cd9b05b2d988d9b169ad28ed1a9cd8cb66c46ad366c5a037c8f9b86d807e607a8e71ce1ce39c1373635a39c6cd08d5b2e69a26cf0b6a43b2e668739c370e875a8e71cd8738e7046e71b1d8e6139c5ad33669a207718f4e366c39b03cf439b0e73701e2f1a9b591b35876339a8d9b00ed8d9b0e6c1e2d9b078e366c6cd1b36366c0dc6ce61e3986ad603bc3c1ec71b361e3981f13b383cd8d9b0f1b078b59b00d9a69b363585ad26ad698b472b1b363668d9b360b66c4da69ac6d368d616b48d6c59d280
  decide +kernel

theorem part_rlrllrrllrrllllr : start.r.l.r.l.l.r.r.l.l.r.r.l.l.l.l.r.ok :=
  Work.join start.r.l.r.l.l.r.r.l.l.r.r.l.l.l.l.r (by decide +kernel) part_rlrllrrllrrllllrl part_rlrllrrllrrllllrr

theorem part_rlrllrrllrrllll : start.r.l.r.l.l.r.r.l.l.r.r.l.l.l.l.ok :=
  Work.join start.r.l.r.l.l.r.r.l.l.r.r.l.l.l.l (by decide +kernel) part_rlrllrrllrrlllll part_rlrllrrllrrllllr

theorem part_rlrllrrllrrlllr : start.r.l.r.l.l.r.r.l.l.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x7e2779c1e6c70ece1cb541f2700c
  decide +kernel

theorem part_rlrllrrllrrlll : start.r.l.r.l.l.r.r.l.l.r.r.l.l.l.ok :=
  Work.join start.r.l.r.l.l.r.r.l.l.r.r.l.l.l (by decide +kernel) part_rlrllrrllrrllll part_rlrllrrllrrlllr

theorem part_rlrllrrllrrllr : start.r.l.r.l.l.r.r.l.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1f9b86e07ce39c39c73807ce39c39c0f9c731ce39c01ecc7c761e3b00f9c738738f1c00
  decide +kernel

theorem part_rlrllrrllrrll : start.r.l.r.l.l.r.r.l.l.r.r.l.l.ok :=
  Work.join start.r.l.r.l.l.r.r.l.l.r.r.l.l (by decide +kernel) part_rlrllrrllrrlll part_rlrllrrllrrllr

theorem part_rlrllrrllrrlr : start.r.l.r.l.l.r.r.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x79ecc18fa75687631e8e0f33633cc66ad1d8e3603b534e61e2d59ab640fc47a80
  decide +kernel

theorem part_rlrllrrllrrl : start.r.l.r.l.l.r.r.l.l.r.r.l.ok :=
  Work.join start.r.l.r.l.l.r.r.l.l.r.r.l (by decide +kernel) part_rlrllrrllrrll part_rlrllrrllrrlr

theorem part_rlrllrrllrrrllll : start.r.l.r.l.l.r.r.l.l.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x7a79b187671b63607d07671b3366c0ead875b1b40f4796b00d7b878738da3c7303b3639cc3672d1ccd7880ecd8e66c359a6d36077878366c6cd86ad980f2766c61f38783ccd8d9b439d1b3601e671b360f33639b0d99b300e9b936399b0d99b306f60ceb61d3878e83569a72dc4d86b641cb6635a63a791b91d8e1b3361d21e671b360e9b6c4d8e71b0e666e303b3635a1e2d98d6c7400
  decide +kernel

theorem part_rlrllrrllrrrlllr : start.r.l.r.l.l.r.r.l.l.r.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1f22d73ad831f1d19d339818f7b1e07d80ecf30dc7b1c01ef63b03ec01e70f0f31e71b361b8d6c078f3399b3600dc7478e70763b8da36703e31e6c6cd86e36803a771c3cb0ed8759b20e69ad276672383b1cc9f18e9a1b63c2d9c724db1a6cd9c203b87873ad9833b61d9c7361b3635b01b8f3366c01f1d619d638f03db0f83b2743b61d9b03c9cc6d691d9a39800
  decide +kernel

theorem part_rlrllrrllrrrlll : start.r.l.r.l.l.r.r.l.l.r.r.r.l.l.l.ok :=
  Work.join start.r.l.r.l.l.r.r.l.l.r.r.r.l.l.l (by decide +kernel) part_rlrllrrllrrrllll part_rlrllrrllrrrlllr

theorem part_rlrllrrllrrrllrll : start.r.l.r.l.l.r.r.l.l.r.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x79379eb067cce7039d6983e46eb35b000ff420ecd8d9b0d9a6cd681b66c6cd86ad981e731b70356cc70ecd8d9b07521e6c73986cd68e66e40ecd8d9b0d9ac6cd680f8e1b36366c355ad30767386e70365b347501b39c378f039c74bb11e8e8e9d20d5ac936731b8e706b4f168e6c762f1072399cb474e37486b2e5336b26c16b4d6369ad0d56cad308fa19db0eb0f41ab4d396e26ad0d5b21b3e1c37a780f3871d33b11db0f383b274c0d5ad31d0758e63c70d9b1cc3a4e99d2f11d63c8dd886b2d94cdad26180
  decide +kernel

theorem part_rlrllrrllrrrllrlr : start.r.l.r.l.l.r.r.l.l.r.r.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x7d8e366c736079b1b61b35a366d01d9b1b361b4cd9b03ce1b34d9b0d5ac81d73383d8e399b1cd80ece36c6c1d9b1cd86d34d9b0074da6c6cda1b2d983c678ec3c1ad33969ac36a0e5b31b5273639c366c7360c3b363666c1dc9ad1b3686b336981d99b1b43c5b31ad300
  decide +kernel

theorem part_rlrllrrllrrrllrl : start.r.l.r.l.l.r.r.l.l.r.r.r.l.l.r.l.ok :=
  Work.join start.r.l.r.l.l.r.r.l.l.r.r.r.l.l.r.l (by decide +kernel) part_rlrllrrllrrrllrll part_rlrllrrllrrrllrlr

theorem part_rlrllrrllrrrllrr : start.r.l.r.l.l.r.r.l.l.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1fb0f076761cf300fdc1f00ec78738ecd8d9c0e766cd807363730ec76668738ecda3670079c6c78ec1b4da8e66c0f27335a39c6d0e5a6ad1ae4d9728079c3c39d6c19e3b3636c7039d9b3803ce3399c1f1c731e8eb06d36a39c6c00de706d9d1b3b03c71b367407c8ecec39f181b6761b3b00766c6ce60f19ccd4d9c6cd03ad8d9b0763b8365ccd40fc3879d87cc06d93a6c8d96a78cb964369ad46ab65a036731ce70763b3a390f1c76c6b61b3a01d9cc6cd9c0ee1c6ccd6366c6cd01f9c1f03b1b27c636874f0b671c93b1a6cd9c21ad9369cc8d96a6e38b65a400
  decide +kernel

theorem part_rlrllrrllrrrllr : start.r.l.r.l.l.r.r.l.l.r.r.r.l.l.r.ok :=
  Work.join start.r.l.r.l.l.r.r.l.l.r.r.r.l.l.r (by decide +kernel) part_rlrllrrllrrrllrl part_rlrllrrllrrrllrr

theorem part_rlrllrrllrrrll : start.r.l.r.l.l.r.r.l.l.r.r.r.l.l.ok :=
  Work.join start.r.l.r.l.l.r.r.l.l.r.r.r.l.l (by decide +kernel) part_rlrllrrllrrrlll part_rlrllrrllrrrllr

theorem part_rlrllrrllrrrlr : start.r.l.r.l.l.r.r.l.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1edc3c1e9d87b3c0f56cc06ec3d87cd37000fc673ec0fa00
  decide +kernel

theorem part_rlrllrrllrrrl : start.r.l.r.l.l.r.r.l.l.r.r.r.l.ok :=
  Work.join start.r.l.r.l.l.r.r.l.l.r.r.r.l (by decide +kernel) part_rlrllrrllrrrll part_rlrllrrllrrrlr

theorem part_rlrllrrllrrrr : start.r.l.r.l.l.r.r.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x7e22f916bda13cccd9c0c7a79b1e0771c3ad336607d03d9ac730eb35b03b1c768c3a74763a01f40
  decide +kernel

theorem part_rlrllrrllrrr : start.r.l.r.l.l.r.r.l.l.r.r.r.ok :=
  Work.join start.r.l.r.l.l.r.r.l.l.r.r.r (by decide +kernel) part_rlrllrrllrrrl part_rlrllrrllrrrr

theorem part_rlrllrrllrr : start.r.l.r.l.l.r.r.l.l.r.r.ok :=
  Work.join start.r.l.r.l.l.r.r.l.l.r.r (by decide +kernel) part_rlrllrrllrrl part_rlrllrrllrrr

theorem part_rlrllrrllr : start.r.l.r.l.l.r.r.l.l.r.ok :=
  Work.join start.r.l.r.l.l.r.r.l.l.r (by decide +kernel) part_rlrllrrllrl part_rlrllrrllrr

theorem part_rlrllrrll : start.r.l.r.l.l.r.r.l.l.ok :=
  Work.join start.r.l.r.l.l.r.r.l.l (by decide +kernel) part_rlrllrrlll part_rlrllrrllr

theorem part_rlrllrrlr : start.r.l.r.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1acd8d66c39c738738e7075a8738e639c730e1cb3356c98738e70e71d83b3366839c731ce39876835c6cb9304d9b1b361b34d9a33698e670d9a733466b531ad33823666cd1ce39c39c7609b336639c738738e704359b1ad361ce398eb439c738738e7075a835ad1b0e71cc75686b09b36366c399b1ccd866ad631ad4ce1ce3639c730f0d66cd18d5a66c11b334e71c93666cc738e70e71d820
  decide +kernel

theorem part_rlrllrrl : start.r.l.r.l.l.r.r.l.ok :=
  Work.join start.r.l.r.l.l.r.r.l (by decide +kernel) part_rlrllrrll part_rlrllrrlr

theorem part_rlrllrrr : start.r.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6e4cd8cd69b1ad361ae71cc3b2d91d56b4c0f0d676668708d99a738c8da66c6a6ac35b53b34d91d9b1a9b36360765b23aad9a607631d9b1c8eccd983a6176335d1ccd8a36e543ab51c6c2366c65b2d923574e2a6c0
  decide +kernel

theorem part_rlrllrr : start.r.l.r.l.l.r.r.ok :=
  Work.join start.r.l.r.l.l.r.r (by decide +kernel) part_rlrllrrl part_rlrllrrr

theorem part_rlrllr : start.r.l.r.l.l.r.ok :=
  Work.join start.r.l.r.l.l.r (by decide +kernel) part_rlrllrl part_rlrllrr

theorem part_rlrll : start.r.l.r.l.l.ok :=
  Work.join start.r.l.r.l.l (by decide +kernel) part_rlrlll part_rlrllr

theorem part_rlrlr : start.r.l.r.l.r.ok := by
  apply Work.checked _ 0x76668db36366c0ea35b33918
  decide +kernel

theorem part_rlrl : start.r.l.r.l.ok :=
  Work.join start.r.l.r.l (by decide +kernel) part_rlrll part_rlrlr

theorem part_rlrrlllllll : start.r.l.r.r.l.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1b63635c366c6cd86b4d9b0366c6b61b34d8d66cd80b666cd86ccd984d9b1c6b6316b65236c66b61ad3361ad3366366b05b3363666c26b335cc2d5a90d6cd86d9a1ad9b0db341b5a3b0dad1d81b35a366c366c6d8366b466cd8c35a6b46b97309b36366b41ad35a39731d33b1d04d9b1b481d8ceb18e99d38366c6b86b4d8d9b3606ccd6c35a66cc05ad9b0dad0d6cd1b5836b4761b53a0da59b3631b4b361b3a674ce703a2d69b33670da1b5843b19d31d38e61b3358d9ac36699acc6cd808da9b36364d9b1b360d9b1b26ccd9b03cb475a66a0d9c5b3631c2d99b26ccd986cd9366c1d9b1b61b343acb59a06cce4d99b23a610
  decide +kernel

theorem part_rlrrllllllrllll : start.r.l.r.r.l.l.l.l.l.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_rlrrllllllrlllrl : start.r.l.r.r.l.l.l.l.l.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1b363ab4e43670e7586ce0d5a9b99ce0d8db0b66c6c6cd84738b66c6346cd5aa3a1b3639c3666cc2d73a2635a5c0ed8d8d9c1d9b46c6cd81d95b326b362d651ab54d69686cd95a366ad03ad355a35a6b4366b46cd600
  decide +kernel

theorem part_rlrrllllllrlllrrl : start.r.l.r.r.l.l.l.l.l.l.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x756ca6cd8d3662d69b11b54d9b16cd886ce656cc8d9b540eb4d99a56cb4d235a6ad0d9ad1b35a035e8f426bac761866d36364da6d1a2d996c9b2d13569b2d45ab365a88d66c5ab3589ad8b50da69b316cb4d89b2d4e5a2e65a9b4b446cd8b66c4d66c5aca07b266c63b3639b03ccd8f0766cc0fa0d99b1b36386ce16b336698d5a89ab668ad6a51ab4ad35a1b33362d654d99a6ccc6c5b34a355a9ad2b500
  decide +kernel

theorem part_rlrrllllllrlllrrrl : start.r.l.r.r.l.l.l.l.l.l.r.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6b63a6cd9b066d9a39c6c6c3a6b6399b1b3600f31b19b9c738366c3b3986d81d3ac3ac70f836768c766c70ec1b3b1e0eb368738036db30c74d8cdd1d3860d5b345acd9a272c72da4c6ccd366730b569ad135ac58d6b16cd89cb0399c6e361e66c3b36074f41d99b360e70ec760e99ce06f30d8ecce661d9b0766c35839c6cd86c7670ecc3b361c0ecd86766c351e8e39c1d98cd8e71ce01db46c7360ed36d0da6c366c0f36c36c366d86db039a6da1b366d807731b986d8da1b9c3635ce1aac1acd6369b46e6360072d9c3c9c3a6c36c763a1b360e71d874ce7076c3b0ec7601acd6359ac0
  decide +kernel

theorem part_rlrrllllllrlllrrrr : start.r.l.r.r.l.l.l.l.l.l.r.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6b5b1c6cc5b36366366c26cd399a2d9a6ccd846b4b66c4da5ad886ad94d69c6cc5acd6362356a6b4b669035a74f885aab36359a359a6b340
  decide +kernel

theorem part_rlrrllllllrlllrrr : start.r.l.r.r.l.l.l.l.l.l.r.l.l.l.r.r.r.ok :=
  Work.join start.r.l.r.r.l.l.l.l.l.l.r.l.l.l.r.r.r (by decide +kernel) part_rlrrllllllrlllrrrl part_rlrrllllllrlllrrrr

theorem part_rlrrllllllrlllrr : start.r.l.r.r.l.l.l.l.l.l.r.l.l.l.r.r.ok :=
  Work.join start.r.l.r.r.l.l.l.l.l.l.r.l.l.l.r.r (by decide +kernel) part_rlrrllllllrlllrrl part_rlrrllllllrlllrrr

theorem part_rlrrllllllrlllr : start.r.l.r.r.l.l.l.l.l.l.r.l.l.l.r.ok :=
  Work.join start.r.l.r.r.l.l.l.l.l.l.r.l.l.l.r (by decide +kernel) part_rlrrllllllrlllrl part_rlrrllllllrlllrr

theorem part_rlrrllllllrlll : start.r.l.r.r.l.l.l.l.l.l.r.l.l.l.ok :=
  Work.join start.r.l.r.r.l.l.l.l.l.l.r.l.l.l (by decide +kernel) part_rlrrllllllrllll part_rlrrllllllrlllr

theorem part_rlrrllllllrllr : start.r.l.r.r.l.l.l.l.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x6cda8d9b50d9b46cd836a732db3986d874d846cd5b36286cd5a8d9b0369b46e7136c86d368dcc9ba710738b9c6cd873366c135b366c366cd823d871b36366c366c1d8ec366c6cd86cd8d9b0139975b0d9b0e6c26cb66cd86cd9b0478ad9b193ce1e16cd8d9b0db1b080ecd8d8d9b1c1da6d1cc6cda35a07669b3360f6730db0e9b06e3c367686ce074e87334d7266c0366c6cd86c6c6cd86cd8d8d9b06d368d9b64366d1b360d5aa6cbb1ad86d846ce56cd8c86cd5b8a366c06ccd936a66cc3b3638d986b5a66cd8d802
  decide +kernel

theorem part_rlrrllllllrll : start.r.l.r.r.l.l.l.l.l.l.r.l.l.ok :=
  Work.join start.r.l.r.r.l.l.l.l.l.l.r.l.l (by decide +kernel) part_rlrrllllllrlll part_rlrrllllllrllr
