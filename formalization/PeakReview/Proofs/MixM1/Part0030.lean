module

public import PeakReview.Proofs.MixM1.Part0029

/-! Mixed root 1, leaves 589231 through 608999 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M1

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrlrrrlrlllllrrrll : start.l.l.r.l.r.l.r.r.r.l.r.l.l.l.l.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6b4b394d3999b3a345d29ad8b1ab0
  decide +kernel

theorem part_llrlrlrrrlrlllllrrrlrl : start.l.l.r.l.r.l.r.r.r.l.r.l.l.l.l.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1f66c1bb36079c358e738c1f383766c0f31c7670e580e6e1f072cd8d9c670d9b3439a72cd873366c03e1c7638dac39b3626c371d8e1ce718e681f383766c0f3871ce7183e67381d38f386b036c6d1b51b38ce36c366cd00e78dc1f0734e658d939a7347321cce68d9399c8d96ccd1ae81f383c371cd839f381b8e7035c71ad350e69e4d1ccd6c1cd398e6d1b41d4e80
  decide +kernel

theorem part_llrlrlrrrlrlllllrrrlrr : start.l.l.r.l.r.l.r.r.r.l.r.l.l.l.l.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1e2dc6c739c4da1bb360dc3b61ce31cd9c40f986ecd81e638f3873307ce0dc79c381b362e3a36a39c671b362e1b35a03ce1dc1b9363668d9b91b4d81b8ec70e6c7343766c1b87670e718e6c0e999b4e8e03d1f381b8e9c1cf98371b81ce2cccd59a6a1cd3999a8d9b0e69cd1ce8e0ea7078dc39b1cc3e70787358e6c0d99b30db1b46b5874d36c366cd060
  decide +kernel

theorem part_llrlrlrrrlrlllllrrrlr : start.l.l.r.l.r.l.r.r.r.l.r.l.l.l.l.l.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.l.l.l.l.l.r.r.r.l.r (by decide +kernel) part_llrlrlrrrlrlllllrrrlrl part_llrlrlrrrlrlllllrrrlrr

theorem part_llrlrlrrrlrlllllrrrl : start.l.l.r.l.r.l.r.r.r.l.r.l.l.l.l.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.l.l.l.l.l.r.r.r.l (by decide +kernel) part_llrlrlrrrlrlllllrrrll part_llrlrlrrrlrlllllrrrlr

theorem part_llrlrlrrrlrlllllrrrr : start.l.l.r.l.r.l.r.r.r.l.r.l.l.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x7dc3c0f9ce1b9c0379c6cda1e3c366c079c3c71b363668e6c6d3600f8e1f9c3b806fa3c371b0e7878dc037c6c6d361e3c366c00dc738739c16cd35369b1ad09b36399cc2d5acc46cce69a2e936a58739c373836a366d1b361e336a366c139c7386e39c16cd358dc9b1b34239c6d1ce39b05ad626b33669ac2da40
  decide +kernel

theorem part_llrlrlrrrlrlllllrrr : start.l.l.r.l.r.l.r.r.r.l.r.l.l.l.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.l.l.l.l.l.r.r.r (by decide +kernel) part_llrlrlrrrlrlllllrrrl part_llrlrlrrrlrlllllrrrr

theorem part_llrlrlrrrlrlllllrr : start.l.l.r.l.r.l.r.r.r.l.r.l.l.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.l.l.l.l.l.r.r (by decide +kernel) part_llrlrlrrrlrlllllrrl part_llrlrlrrrlrlllllrrr

theorem part_llrlrlrrrlrlllllr : start.l.l.r.l.r.l.r.r.r.l.r.l.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.l.l.l.l.l.r (by decide +kernel) part_llrlrlrrrlrlllllrl part_llrlrlrrrlrlllllrr

theorem part_llrlrlrrrlrlllll : start.l.l.r.l.r.l.r.r.r.l.r.l.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.l.l.l.l.l (by decide +kernel) part_llrlrlrrrlrllllll part_llrlrlrrrlrlllllr

theorem part_llrlrlrrrlrllllrl : start.l.l.r.l.r.l.r.r.r.l.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1fc787c02fe1c1dce1e36d643c760f4737321e39b5ad1006bf1d9b507c00ff87031f89d9c1e638f16b9361b69c738681e8f31c0771bb8e70e7380dcb9c734738e7006fce1e06ee39c371ce003d1f1c3ce1cb726d01f981ec6cda1cf1b039e1cb9b51c39720f178f0e69c8f1e1b4e681e3c393c7236ce26d1e4c6d6b436c36a6d06d9a3b4039b471cf0e70f1ce09e38f0d369b46c6d368da1d3c073c39c4e78788ec9b46c78da39c139b1cc6d3706e398db1b06b2da6a686b5b403e31dc9c1e786cda1ce6c0e71bb1b0e6d0f1b83b1c072e5c9b90db4d8e70e439b46c73b0e70ee1ce09b371b0e6c369ac6c6d3636683b58ec000
  decide +kernel

theorem part_llrlrlrrrlrllllrrllll : start.l.l.r.l.r.l.r.r.r.l.r.l.l.l.l.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x770ec3c6e1cd39878f0e69cd0371b4738c78dc39721ba4cd8dad89b46c36a6d680e73c1b9e06d6368d70dc6d86b41cd39a399b4369cd1cda360d96cc6ab6603c6e1cb91cf0e5c87334ec9d1b09b4da3636c6d1cc36b4760ea706d368d98da6d1ccc356c9b0d969a9a6ad358d585b883978f0da73439e1b3681cf0d7239ce436c9b474c7ac368e6d0768ec079c3b8371b8734d1e370e69c8371b4738e1e368e7186d336369b46c366a6d68073c397239c6b90e6d646c73b239c1371b61cda1b6c39c1d8e1acb69a9a35c0f1b47389e38e711ccd36b2746c3987634d70da6a3b1b1ce1b4d60ea39c700
  decide +kernel

theorem part_llrlrlrrrlrllllrrlllr : start.l.l.r.l.r.l.r.r.r.l.r.l.l.l.l.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x7dc38379e386e7803e70ee0798f0d9c9ce31cd39c6079cf06e780dc6e2736878f0e6d0e7873683b1d803ee1e079397393983e70ee0768e35c9ce386d39c600
  decide +kernel

theorem part_llrlrlrrrlrllllrrlll : start.l.l.r.l.r.l.r.r.r.l.r.l.l.l.l.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.l.l.l.l.r.r.l.l.l (by decide +kernel) part_llrlrlrrrlrllllrrllll part_llrlrlrrrlrllllrrlllr

theorem part_llrlrlrrrlrllllrrllr : start.l.l.r.l.r.l.r.r.r.l.r.l.l.l.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1af9c1f63b01bc71cf0e6c39c7360379c3b839c6c78e36601cfc70379c7386e39c06ec7873c3668e7873400
  decide +kernel

theorem part_llrlrlrrrlrllllrrll : start.l.l.r.l.r.l.r.r.r.l.r.l.l.l.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.l.l.l.l.r.r.l.l (by decide +kernel) part_llrlrlrrrlrllllrrlll part_llrlrlrrrlrllllrrllr

theorem part_llrlrlrrrlrllllrrlr : start.l.l.r.l.r.l.r.r.r.l.r.l.l.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1d9f39c3b80ddc7386e39c01bf1c1f39c373800f939738e727301f9079e3c1bc0f173393b13720e5cf0d9b439e1b8da0770d9c8e7360e7471ccd8738ce791c03738786b9371372788738cb69a69b368d8730738d9c8f1cd0e65b2738b990e6d87386f0e7078e1b2d698d80f89d9c1f1e361cee03c66e4e718e5c81ada6c39c6ce388e73878738b9c4dc9e21ce3c2da6d1b1b368d873800
  decide +kernel

theorem part_llrlrlrrrlrllllrrl : start.l.l.r.l.r.l.r.r.r.l.r.l.l.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.l.l.l.l.r.r.l (by decide +kernel) part_llrlrlrrrlrllllrrll part_llrlrlrrrlrllllrrlr

theorem part_llrlrlrrrlrllllrrr : start.l.l.r.l.r.l.r.r.r.l.r.l.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1f91bcdb0f072f386e35a1e70dc6d007f1b61e00f16ee7b03b80ddc7b0dc1e3e706e00df8781bb83dc0e6b4738d61b9a39c6b40ec6da1e3cd0763b0dc367437706b87339c00fc61bbd1ee03cf9006f8e0f19b98e71ad0f386e3681cf30f703746b4734d5c1cd68e66b5000
  decide +kernel

theorem part_llrlrlrrrlrllllrr : start.l.l.r.l.r.l.r.r.r.l.r.l.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.l.l.l.l.r.r (by decide +kernel) part_llrlrlrrrlrllllrrl part_llrlrlrrrlrllllrrr

theorem part_llrlrlrrrlrllllr : start.l.l.r.l.r.l.r.r.r.l.r.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.l.l.l.l.r (by decide +kernel) part_llrlrlrrrlrllllrl part_llrlrlrrrlrllllrr

theorem part_llrlrlrrrlrllll : start.l.l.r.l.r.l.r.r.r.l.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.l.l.l.l (by decide +kernel) part_llrlrlrrrlrlllll part_llrlrlrrrlrllllr

theorem part_llrlrlrrrlrlllr : start.l.l.r.l.r.l.r.r.r.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1f7a1b1b36e21ead9a0de8366d901ecd8db26c366c6e784db48077386dc1b64da358d9b5a46cd03ce39c39c7383596d34d01fb34dc6c0dd5b303ea1b50f9b873607ccd8e71cc07b2d9a0dea00f7a878c6f1e136b6886ecce6683a76a0dce26db1d8403dc3c366d9c46d4da1bc36c8d9b5901dc73878e706d5cc4dd2358dcd39c26d5b3446e93400
  decide +kernel

theorem part_llrlrlrrrlrlll : start.l.l.r.l.r.l.r.r.r.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.l.l.l (by decide +kernel) part_llrlrlrrrlrllll part_llrlrlrrrlrlllr

theorem part_llrlrlrrrlrllrlll : start.l.l.r.l.r.l.r.r.r.l.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1f34e61d99ad3607666cd835ad35b01d3c8ec9d980f38ec9cb0e66cd0e71ce03f885e6c6b473635a0ee16cb4e5a0e66cd8d8d9b1ac1e370dc73583c739c0d9ab0399ab586cce631b8e70e73835a3969b26e4e443cd39875a6c1d9b1ad1b3639720f1b866cb539681d66c35a371c6acd61b4d8e407c8f338799a83e0e6671d49ab1cd39668e4e6734723366b1a9b36161aab658d96cc574a1d64e5a3999c6b649b3632c366c732ad69600f63658d5a3a71b07c2da6b46b46d3606f33983b8c72d9c6cd80f46ecc0d9b16b3626ccd98b56946b4ba4d6946b5a365366c5aa8d5b26cd8b40e71e6536b21ccda6ac1ce39a1acd4cd69ab1ab00
  decide +kernel

theorem part_llrlrlrrrlrllrllrl : start.l.l.r.l.r.l.r.r.r.l.r.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6f338372d9c6cd80fb20d996cd89ccd8d9cc2d691ad2ba51cd94d9b16cd88d5a6b4b40f271d9b0e5a1cd8da6c1e4e39b06ad4b5a6a6836b9c69ce307c70db8786cd8d366c720771c399b1b360ecd371b0738ce718d6a06f3383cc72e6c72736340e9cb66c1e6c738399cc6cd806cb668ba4d6a534d9b1b3616ad626ccd98b4752b07338d99b31395c8d9cd1c9b391ab649b36363662c39659ad2c73339c2ba943b29b647338d99a6cc4e57486d36399966b4b035ab20
  decide +kernel

theorem part_llrlrlrrrlrllrllrrll : start.l.l.r.l.r.l.r.r.r.l.r.l.l.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1f91bb07c0f39c399a39c60fce0dd9b03ce1c770e7183e61ece074e3ce1c0770ce69ce3386cd68738d668e5b403ce39a35a399b41cb666cc4737383e0e66c6c9cd39a36439c734727331b2d663603f383c9ce0ee07c66734e639c607c670ecd83cce68e4e6721ccd9a6cc72039c59ad8b1a6ce7163645ad4e26ccd9b16662d474acd473359a34e6d1a33666cc6c4d9c59a6a72cd34d916ad5a98b0d9695a9d4ac0
  decide +kernel

theorem part_llrlrlrrrlrllrllrrlr : start.l.l.r.l.r.l.r.r.r.l.r.l.l.r.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x77383e7386e06f3d0f1b0e71e3c00dbb8ce7873c00f1e1aad9a686e36366d90f1b86cda83a1e70f383a8d9b1b3478cd8da6c11b8e70dc7382d999b34d44e71b1ce3985ab6621cb66c6c6cd8d60f1b86e39878dc1ad60ee1d86b2d9a686e3c636c9b0dc74e1cce60e839b86dc1d1b3634d9cc689ce39c39c7382d666b4d440
  decide +kernel

theorem part_llrlrlrrrlrllrllrrl : start.l.l.r.l.r.l.r.r.r.l.r.l.l.r.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.l.l.r.l.l.r.r.l (by decide +kernel) part_llrlrlrrrlrllrllrrll part_llrlrlrrrlrllrllrrlr

theorem part_llrlrlrrrlrllrllrrr : start.l.l.r.l.r.l.r.r.r.l.r.l.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x7d0bce398e71ce078b599b4c1e69ac7363660f4e1b8d878dc1ad81d5b2399c636c71d1b3634d9b1a21e71ce0ecd83ce398e71cd07c2d59ad03b361d686b5b0d99cc7403f11f198ecd81f41ccce3366c4e66c6b47336866ccd62366c5a6ad2b43a6b1ccce39366c61cb34d55a80
  decide +kernel

theorem part_llrlrlrrrlrllrllrr : start.l.l.r.l.r.l.r.r.r.l.r.l.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.l.l.r.l.l.r.r (by decide +kernel) part_llrlrlrrrlrllrllrrl part_llrlrlrrrlrllrllrrr

theorem part_llrlrlrrrlrllrllr : start.l.l.r.l.r.l.r.r.r.l.r.l.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.l.l.r.l.l.r (by decide +kernel) part_llrlrlrrrlrllrllrl part_llrlrlrrrlrllrllrr

theorem part_llrlrlrrrlrllrll : start.l.l.r.l.r.l.r.r.r.l.r.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.l.l.r.l.l (by decide +kernel) part_llrlrlrrrlrllrlll part_llrlrlrrrlrllrllr

theorem part_llrlrlrrrlrllrlr : start.l.l.r.l.r.l.r.r.r.l.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x6bf9831f89e6707938ecd398738d99c41f2700fa0
  decide +kernel

theorem part_llrlrlrrrlrllrl : start.l.l.r.l.r.l.r.r.r.l.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.l.l.r.l (by decide +kernel) part_llrlrlrrrlrllrll part_llrlrlrrrlrllrlr

theorem part_llrlrlrrrlrllrr : start.l.l.r.l.r.l.r.r.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x7e7a1cf81d8ee807ecf03d6c839c3e61f34e6c07ad0f801fc38e70ef07603e38e6c6cd873639b007cf439c1f63b381ec75a07760f4ecd800fd871ce0ef4639b0dd63ad06d800
  decide +kernel

theorem part_llrlrlrrrlrllr : start.l.l.r.l.r.l.r.r.r.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.l.l.r (by decide +kernel) part_llrlrlrrrlrllrl part_llrlrlrrrlrllrr

theorem part_llrlrlrrrlrll : start.l.l.r.l.r.l.r.r.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.l.l (by decide +kernel) part_llrlrlrrrlrlll part_llrlrlrrrlrllr

theorem part_llrlrlrrrlrlrlllllll : start.l.l.r.l.r.l.r.r.r.l.r.l.r.l.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x738f19b0f871d36c3c7039b1a78c6cec2e646cd9b436639b868e6d1b39d066cec20d6c6366b1ccd9a1ad398f19a74e07236c6727386b9b0d39b18db1970754cd5b2b946d066b4ce5a743a708ed878767360ee1cc1ed83b60ecda35c6cc1b673601e6c6d839b1d8371b35b06cc36c6d86cf0d9c1e46cd68dc73a0c3cc6b8d9c3b4d6c0766c6d8366b1dc0738d9b0eb366c3a8366c7361cec367076901ccce9c743aa70738f1c6c3b871dc39c3b1c0d9b869b631b8ec33a1b8da6b60dc70d9b61b0d9ad879d066e3b0c0d6c61db1b60e6367361a366c666b0f6386cd8eb07667360ec61ce33c8d9cc660d69ad991ab586d68ba35a35a6d034e6c6789ce1b8d9ac3a39b86359c1aad698d55ad35060
  decide +kernel

theorem part_llrlrlrrrlrlrllllllr : start.l.l.r.l.r.l.r.r.r.l.r.l.r.l.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1ec798366c6cd86cd359ac0f63b06ccd9b0d6a0ec761cce668e71b3981ab668e86cd8e6c366b1ccd683a43d8ee06cd6399b3435a72c78cd39b17207b1e60d9b1b361b34d66c0770ec3d8787663707ce83d83b8c7660359b1cb4d86ba60e6c79c1ce3c668f871d8d8f181ab598c0
  decide +kernel

theorem part_llrlrlrrrlrlrllllll : start.l.l.r.l.r.l.r.r.r.l.r.l.r.l.l.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.l.r.l.l.l.l.l.l (by decide +kernel) part_llrlrlrrrlrlrlllllll part_llrlrlrrrlrlrllllllr

theorem part_llrlrlrrrlrlrlllllr : start.l.l.r.l.r.l.r.r.r.l.r.l.r.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1df383d81e7b803770e3cd8f0379c1f360f3600f17b0f701ddc1e6c74d83b39c0771b83b360f1e1e70738e70ed01cf63639c1e6c763580ee3e0771ce06bcc371e1d9c00f61e1d8f0e71dc1b363c0ed86cc6e39b0cf310f387706b71ce0e787701d9b0f360e6c73875a1cce6c3003f30787d1f383b607e47b801bd87c0eee3c1e6c73603e31dc6e073c67980f71e07c70ec078bcc77079c74c39c79c0767383b360e71b875d0733b18f406f383d8d639b079c6d380f38dc1d9cd81e33ce0f1c6e1d9b4000
  decide +kernel

theorem part_llrlrlrrrlrlrlllll : start.l.l.r.l.r.l.r.r.r.l.r.l.r.l.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.l.r.l.l.l.l.l (by decide +kernel) part_llrlrlrrrlrlrllllll part_llrlrlrrrlrlrlllllr

theorem part_llrlrlrrrlrlrllllrlll : start.l.l.r.l.r.l.r.r.r.l.r.l.r.l.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6f67033ccd9c1d9b1ba07ac0db1b1b8d866b366c39d1cec0c6b35872d98ed48d9b1b1b8d870e59e2c1ad355b28d69a8e5e89b546b4da03d86ec1f19b3360f3a359b301f60f6707c71b336601d9b1b1ce3703c9ae3670ed36c03a7b1c3ad0738d9b0eb687a03b33670766c6d8738e701d9b1d0f27b1c3ab6007363b82e8da359b361d3a3c76067358ee826b360d697a2d351ab56680ece361d8e1d63b073d9837439b81e8b4cdad173a26b0d5b3435aa9d06d99b318f6386cd8ec0ece19ce33c83b3631b666cc7981cd6ce1d40e59da4762e1ad361eb30e66756c437274c0d6b27460
  decide +kernel

theorem part_llrlrlrrrlrlrllllrllr : start.l.l.r.l.r.l.r.r.r.l.r.l.r.l.l.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1cf60eb666d81dc6cd603d1ece0f33666c03b3636371b074da6b61ce3a74074d9b1d8396cd8770c1e5b383b363639c6e03b363a1d3cc7600dc6b61732746d35b0e746f0336c761356c1b4cd5cac683e1c766e0de07b0f83b8d9ac1d9b601da70dc7835cda1b30da761b33661e47368d9b830f26cd9b0f4ec076c70db1d81ccd9b0ee87836c761b38d987901b33665c63a43b3398c79366b187663399b361876718eccd98c3b1d9c3072cf2366c6635a6c3d472cf21b4e60754cc769d83718ed868e7199b8c8f8c6cd63876c760dc61e38d9b0e367198359ad1b46cd8e8cd635a6c0d0
  decide +kernel

theorem part_llrlrlrrrlrlrllllrll : start.l.l.r.l.r.l.r.r.r.l.r.l.r.l.l.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.l.r.l.l.l.l.r.l.l (by decide +kernel) part_llrlrlrrrlrlrllllrlll part_llrlrlrrrlrlrllllrllr

theorem part_llrlrlrrrlrlrllllrlr : start.l.l.r.l.r.l.r.r.r.l.r.l.r.l.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1e2e6731ce3e1c1e334e6c5e23b1cc7631ae6b0ce6c40f63b81b36366c359ac72d3c5a03cf60f66c1d9cd80fa1f383d9b006b4e5a3672770b90e666b38d81d8f0f871e6387b83d83b31e60359a6b4d61ad980fc38f61e0f47b07b360f3700e9b31d8e61d66c34d9cd861b66b18f31b8e0ece1b1ad99b0c07b878399cd1e38f1c1e334e70ee1b31d8d1b8d9ac338077ccd9c07e40ec6c79c2e4763b0f319e70c1b38cb58d64e6666b1ad20e5ec3dc0eb66c1dc60e7cc1ece0ecd9b00762d396369d89cb0e666b3635a00
  decide +kernel

theorem part_llrlrlrrrlrlrllllrl : start.l.l.r.l.r.l.r.r.r.l.r.l.r.l.l.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.l.r.l.l.l.l.r.l (by decide +kernel) part_llrlrlrrrlrlrllllrll part_llrlrlrrrlrlrllllrlr

theorem part_llrlrlrrrlrlrllllrr : start.l.l.r.l.r.l.r.r.r.l.r.l.r.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1e2df46e19be38d9b80f339e073360fc61e63b003fc20
  decide +kernel

theorem part_llrlrlrrrlrlrllllr : start.l.l.r.l.r.l.r.r.r.l.r.l.r.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.l.r.l.l.l.l.r (by decide +kernel) part_llrlrlrrrlrlrllllrl part_llrlrlrrrlrlrllllrr

theorem part_llrlrlrrrlrlrllll : start.l.l.r.l.r.l.r.r.r.l.r.l.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.l.r.l.l.l.l (by decide +kernel) part_llrlrlrrrlrlrlllll part_llrlrlrrrlrlrllllr

theorem part_llrlrlrrrlrlrlllrl : start.l.l.r.l.r.l.r.r.r.l.r.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1ec760dd8ec0ee86d69b360770dad680f63b06ec760763cd8366e61ccdcd8e03ce86d69b39803763ce06cd8d9b0d9b1acd606ec79b0366c6cd86b36681bb1c7c38763b0f361f00e71b36c39b1bc60365b27334f191ccb39b87173321ad356a359b2c07671b361b36366c0db9c361dce1b9c06cd8d98d9b1b8d80f33670d9b1b360766c3b9c360d9a6c6cd8e603979d0dce0ece6d079b03cc79d0799b4d6c0ecdb00763b0d9b1b8e6c781b9c363b36c1ce6c01e33639b1e18db86e1ccc6e366c39b834367361ce16b46cd8d9b8371b360d365cac0d5b27334f191ccb39c717400
  decide +kernel

theorem part_llrlrlrrrlrlrlllrrlll : start.l.l.r.l.r.l.r.r.r.l.r.l.r.l.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1ef213a7368d9b3a079d0d9cd81adb1b0d9ce1c39c6b4d9b073075b1b361b3b0d9c0f31b35b0dc73a03a73a370eada07336c6c3ba1e806cd8d9c6c3b518d69b361b3a367070dc5ad26b6710f27669b60ead81b6363671b0eb58706cccf5236b45ad880f179c36cd83d38d9b1b079b46d366c03ce1d6cc738dc6c01d8e63c636736869cd88ecec1b8d9b06dc39873a35b1b360f18d9cda1a0e6d1b367066cdb09ad94ea1ad8d9b0d9d1b3b03c8d9ad1b8d9d0639738e26b6500
  decide +kernel

theorem part_llrlrlrrrlrlrlllrrllr : start.l.l.r.l.r.l.r.r.r.l.r.l.r.l.l.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1b9d0dce0f1d873c0f4e1ba741d8ed83c7700e7368da6b60798d9b606e6738366c79d81b363b80769ad86cd8d9b03a6d8d9ad80f26cdc3b1d8738371ba1e6d800dce1b1f0e1b9c37383cd86f01d8d9b60ec7360dce1b9c1b363b0e703b1b6366b076366d81e70db360d9b1e706cd8ec00
  decide +kernel

theorem part_llrlrlrrrlrlrlllrrll : start.l.l.r.l.r.l.r.r.r.l.r.l.r.l.l.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.l.r.l.l.l.r.r.l.l (by decide +kernel) part_llrlrlrrrlrlrlllrrlll part_llrlrlrrrlrlrlllrrllr

theorem part_llrlrlrrrlrlrlllrrlr : start.l.l.r.l.r.l.r.r.r.l.r.l.r.l.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6d8d8f1c37386dc1dc3c0e7361e3c1e70dce0d9b1e1cd8c1d367360ec7360f386e706cd8ee0d9b1e00ece3670d9b1b36077386c3b9c37380d9b1b346cd8d9b00f5ce0f9c1d9cda036f301d8e70f18d9b6869cd88f386e39b0770e61ccd6c6cd83c63673686839b46cd7066cdb09b35c3d0b86b636c36746cd83639b46b8d9c18d9d1b3875a6c19b36743b4207c38f386c7673683cd81e70dce0f38da6b60766d803669cb478cd8e6c5e21cd8b93a36736173626d500
  decide +kernel

theorem part_llrlrlrrrlrlrlllrrl : start.l.l.r.l.r.l.r.r.r.l.r.l.r.l.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.l.r.l.l.l.r.r.l (by decide +kernel) part_llrlrlrrrlrlrlllrrll part_llrlrlrrrlrlrlllrrlr

theorem part_llrlrlrrrlrlrlllrrr : start.l.l.r.l.r.l.r.r.r.l.r.l.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x7b1d83d8ec0f38770733b638366c766e1b601d8f38366e61ccde300f8787b1e6078e39b1dc6cd60ecdc079c370f38d9b1b360771b35803ce1e70738f370f0366c767361cd800
  decide +kernel

theorem part_llrlrlrrrlrlrlllrr : start.l.l.r.l.r.l.r.r.r.l.r.l.r.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.l.r.l.l.l.r.r (by decide +kernel) part_llrlrlrrrlrlrlllrrl part_llrlrlrrrlrlrlllrrr

theorem part_llrlrlrrrlrlrlllr : start.l.l.r.l.r.l.r.r.r.l.r.l.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.l.r.l.l.l.r (by decide +kernel) part_llrlrlrrrlrlrlllrl part_llrlrlrrrlrlrlllrr

theorem part_llrlrlrrrlrlrlll : start.l.l.r.l.r.l.r.r.r.l.r.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.l.r.l.l.l (by decide +kernel) part_llrlrlrrrlrlrllll part_llrlrlrrrlrlrlllr

theorem part_llrlrlrrrlrlrllrll : start.l.l.r.l.r.l.r.r.r.l.r.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6d761b9c0db3b0dc7603e1e1ec3d81cb6763661e3366c66d886cf361d83b1e1b3c3c366c603dd81dc1b396366cb4366cce46cdb16c803ee1d81eec06d9d873c701e2f61ec0ececd87703b61d878f0ec366c60e767383b36079c3cd8399e61e3c3b007b0f0d9b8e3647339b16c8733b86e30ec71b363366c400f63b06b64e1e9d831d8ec366c6cd8339d1b3366847b1d83669b361ab660f63b06ad98e0ec761b358e67341d49d8ec366c6cd8306cd8d9b0d66b1ad35a0cd9a6cd86ad9a13666b3586b45b528d9b31cce66c1ccd3c5a36c6731b370b90749b36366c359ac6b4d6831ad35a3c669ccb4399b54c2d99ad358640
  decide +kernel

theorem part_llrlrlrrrlrlrllrlrll : start.l.l.r.l.r.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1cce70e71dc383b1c78c6cdb0ce6c479366e0ec6c396b4d9b069b39b0c0d5acc636731cce6c1ad3968f19a7362f10723b19c9b370bc474e63b18ecd619b37086e32d94e366cc745b63c26d819ad35a3c5a6cb435666ccb5308e71d9b60ed81ce3d69cd81d9cd8076c6cd703ce1b36c0ed8e1b3631ce359b360d0eb636c36746ce06e6d1b3701e4dc6c75a0ed8d876301b2d3366d85b27435cc1ce3c6c39c79b0f03b86c6d8c6e39b0ce6c479c36783b61cc39c6b3661a6e366b0c0d5acc61b718f31b30f33619cb59b30c3ace631b6c61e70d8ecce61c0e66c666b3663b09ad361ce366c3d23666c7463969b034ec6789b36c2d91e70d98ee1a39c6cd9866cc87363c2d993a359b31dc19cd8f09ab6060
  decide +kernel

theorem part_llrlrlrrrlrlrllrlrlr : start.l.l.r.l.r.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1f1e0d9b1b361b34d66b03d8ec1b34d9b0d5b303c71cce70e71f0e06ad9a3a8763b0d9b1cce683a43e26cd8d9b0d66b46b4f1681ec760d9b1b361b34d66b01e71ee0f81bc3d9b07b80359ac6b4f1686b2e56983b1e1ce39c3c71dc381b2d9a3680
  decide +kernel

theorem part_llrlrlrrrlrlrllrlrl : start.l.l.r.l.r.l.r.r.r.l.r.l.r.l.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.r.r.r.l.r.l.r.l.l.r.l.r.l (by decide +kernel) part_llrlrlrrrlrlrllrlrll part_llrlrlrrrlrlrllrlrlr
