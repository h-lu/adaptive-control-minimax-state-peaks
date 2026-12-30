module

public import PeakReview.Proofs.BoxHigh.Part039

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7696 leaves, numbered 309854 through 317549 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrlrrlrrlrllrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.l.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x74ed0ecd86ce38376707c70e66d03659a9ad8b4da5836c59cb1ce38d935b45a1b43c71b51b626d39b0e391ada73439a73870e71b86d61ab5a21ab95a1ad3659a8c3e61d3b4e701cddc78078e36369369cd19c8d6d39a1b4e70e1ce370da8d6b441ad6d0d6c4e66e1c6d23ccdc1b8f0d878e356b435a73460d69cb341e71b8371e1ab5a0f1c6cd366c1b34e6c360f8e1ccd9a73606ce6c7360e6c7361acd680da9672c6b4d9b0e39356b458359b346726d4b1cd8e6c368da935a6cd19c86d40
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrlrllrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.l.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x7c70e66eb83ce1ccd83e61d3b398035f30e9e69ce039bb8f0073771e039bcc0d6b686ce631ce370d8da91e66e0dc786d43c71ad36686b4e68e00ec739bb8f01cde601ce6f3073780dc6f07c70e66b4e6835cd8e6c1cd8dc36b03a6e6c6e06dc6e0f1e1b34d9b000
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrlrllrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.l.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.l.r.r.r.r.r pass_llllrrrrrrllrlrlrrlrrlrllrrrrrl pass_llllrrrrrrllrlrlrrlrrlrllrrrrrr

theorem pass_llllrrrrrrllrlrlrrlrrlrllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.l.r.r.r.r pass_llllrrrrrrllrlrlrrlrrlrllrrrrl pass_llllrrrrrrllrlrlrrlrrlrllrrrrr

theorem pass_llllrrrrrrllrlrlrrlrrlrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.l.r.r.r pass_llllrrrrrrllrlrlrrlrrlrllrrrl pass_llllrrrrrrllrlrlrrlrrlrllrrrr

theorem pass_llllrrrrrrllrlrlrrlrrlrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.l.r.r pass_llllrrrrrrllrlrlrrlrrlrllrrl pass_llllrrrrrrllrlrlrrlrrlrllrrr

theorem pass_llllrrrrrrllrlrlrrlrrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.l.r pass_llllrrrrrrllrlrlrrlrrlrllrl pass_llllrrrrrrllrlrlrrlrrlrllrr

theorem pass_llllrrrrrrllrlrlrrlrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.l pass_llllrrrrrrllrlrlrrlrrlrlll pass_llllrrrrrrllrlrlrrlrrlrllr

theorem pass_llllrrrrrrllrlrlrrlrrlrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x6cb353572b45a6cb0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrlrlrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x6ad36966a38e4dac58e719c9b52c6e370da8dac4d69a9c721b51ab5a272cd3566b0e390da8
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrlrlrlrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1ab568b4d9636966a6b4d9a33936961c6d26ad5a2d0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrlrlrlrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1cde0e6ec0ee1b3686cda734369cd8706f1e0dc6b4d9a0e71b36366873639a36a03c6d6c1b9b83c786c1d8e73639b03673639a1b8e68d66a06b68b39639a7361c6c9ab52d03c6f1b81b71cd0f1c6cd3507636734d0d9ac6b341cd8e6c36a35ad135a6a71c8e69a9ab1ab31acd078f0d5ad0d69b3463669a9b1b236726ac6acd1acd835a6acd40
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrlrlrlrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1cde60e6e0ec6c9ce3391e70e670d9b46d20ee1b26b8d91d36c36b61ae306b4e59a0e9db0766c367870736cf0378f0738d5ad01b4b394d9b19c9b52c1ad8b4d9639c6c6d26b68b436a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrlrlrlrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.r.r pass_llllrrrrrrllrlrlrrlrrlrlrlrllrrl pass_llllrrrrrrllrlrlrrlrrlrlrlrllrrr

theorem pass_llllrrrrrrllrlrlrrlrrlrlrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.r pass_llllrrrrrrllrlrlrrlrrlrlrlrllrl pass_llllrrrrrrllrlrlrrlrrlrlrlrllrr

theorem pass_llllrrrrrrllrlrlrrlrrlrlrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.l pass_llllrrrrrrllrlrlrrlrrlrlrlrlll pass_llllrrrrrrllrlrlrrlrrlrlrlrllr

theorem pass_llllrrrrrrllrlrlrrlrrlrlrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1b8f1b23d86e0d69cb34359a6ace5870da6cb1d8d9366721b51ad6239bb0737606d3658db1b26e3341e393658ec6c9ce390dac1d8d636d1b23b1cda1cda73439b1c0d5a6d2cd439669ad8b3961c0d5a6d4b350
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrlrlrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1dc70f19d339c8de1d8d40d9bb0e9ac3d1bb01e8de0e6ec0d9672c78e4dc580f8f06e37473c1b8e6dc01b8dc73ce06e39bc78039bb07376076364d9c6c8dcf06e386e35ad0d6d100f1b26c6cf1b21ad61ab5689cb34d969b2c38d91bb0ec6b0dd87639b40e59a6e2d3960d96729cce4da586c36c6d26e2d1cd6d0e6c63c6e1b1b521ab5a1ace59a20
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrlrlrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.r pass_llllrrrrrrllrlrlrrlrrlrlrlrlrl pass_llllrrrrrrllrlrlrrlrrlrlrlrlrr

theorem pass_llllrrrrrrllrlrlrrlrrlrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.r.l.r.l pass_llllrrrrrrllrlrlrrlrrlrlrlrll pass_llllrrrrrrllrlrlrrlrrlrlrlrlr

theorem pass_llllrrrrrrllrlrlrrlrrlrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1ad9b1b39a0e6d1e361ab5a0f1b1cf81acd3672c1b3539a6ac360f3639ec07378370d9a9ce4d581b8e3c6c9b46e3c6c83a67391bc3b1a86ad5a036a59cb1acd3672c38d935ad160d66b346726d4b1b39639a9b436a36a4d69cb346721b50f1c9ab46e3c6c86ad686ad5a31cb3536669b4b0d8da46ec3a6b0f46ec0e59a6ad36583659cb1e3937161b43b1b2738ce479c399c35b46d886ad5a1ad39668c1ad3966872cd36a59cb0e0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrlrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.r.l.r pass_llllrrrrrrllrlrlrrlrrlrlrlrl pass_llllrrrrrrllrlrlrrlrrlrlrlrr

theorem pass_llllrrrrrrllrlrlrrlrrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.r.l pass_llllrrrrrrllrlrlrrlrrlrlrll pass_llllrrrrrrllrlrlrrlrrlrlrlr

theorem pass_llllrrrrrrllrlrlrrlrrlrlrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1b4b3535a6cb345c9b52c38
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrlrlrrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.r.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1ab4da96728
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrlrlrrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.r.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x76370eb61ae239b5b06d9e0e71b0395a6d8b3960da59a9ce33936961c39c71b49ab68b473c356b4369cd18e6c6cd86c6d486b5a1ab95a23c6e6e06dc7360f1e1acd9a07639cd8e6c0e73639b06e39b0d9b1b340734e6c38e4d5ad1639b1b3986d61ab5a26cd3668e3641e3c36a36b135a6cd19c8f1b86b4d9a1b34d9b0e1b36366c36a356a4356ad078f0d9a73360d9b1b361b50d9b1b361acd46b4d4c371cd86cd3646cd8d93561b2d34d9839669ab2d35836b1672c6accd3586c0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrlrlrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.r.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.r.r.l.l.l.r pass_llllrrrrrrllrlrlrrlrrlrlrrlllrl pass_llllrrrrrrllrlrlrrlrrlrlrrlllrr

theorem pass_llllrrrrrrllrlrlrrlrrlrlrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.r.r.l.l.l pass_llllrrrrrrllrlrlrrlrrlrlrrllll pass_llllrrrrrrllrlrlrrlrrlrlrrlllr

theorem pass_llllrrrrrrllrlrlrrlrrlrlrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1b394e726cb0e36a4d5cb345a3b1a9b8e476370db46d886ad5a1ad36966a31ae2ce58e6e1c6c9ab5a2d0d8da90da8
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrlrlrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x6cdc76351ec3703c6c7376072cd3672c0e6ee073741ce4d963b1b89ccce41e364d968ec6b1d8da435ad036739d8371cdcf00737439bb03c6c9b2d1b70dc4dc71b481cde0e6ec0f386ce1b36a35b446f1e0dc6d60e786b4d9a1cd39b0e039b686d9b0e71c1d8e6d39a0e73639b078dc36a072cd35b45a6d2c0359cb345c9b52c6ad3658e71b49b39a2d0d8da93569b52cd46720
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrlrlrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.r.r.l.l.r pass_llllrrrrrrllrlrlrrlrrlrlrrllrl pass_llllrrrrrrllrlrlrrlrrlrlrrllrr

theorem pass_llllrrrrrrllrlrlrrlrrlrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.r.r.l.l pass_llllrrrrrrllrlrlrrlrrlrlrrlll pass_llllrrrrrrllrlrlrrlrrlrlrrllr

theorem pass_llllrrrrrrllrlrlrrlrrlrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x73639e0d66cd0d69b35870da6c6ce721b51b588f1c6cd8e66d073363678d436a1b8ec6a3d1bc0d69b2cd439669b4d961c0d69b2cd439669ab568b4d961c3569b2ce51c726d62c73937163b1b26b8d90da8d5ab44e59a6b62d365871b21b51ab5688
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrlrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.r.r.l pass_llllrrrrrrllrlrlrrlrrlrlrrll pass_llllrrrrrrllrlrlrrlrrlrlrrlr

theorem pass_llllrrrrrrllrlrlrrlrrlrlrrrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.r.r.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x6f0f1bc6e03761d8e73639b00d9ada1b4e68c73639b0d8da91b8d9a6cd839b1cd86d439b1cd86b3646b4d9303737073c3878f0d6b4356b44739b1cd83c6e1ab5a0f1b86cd3661b363668d81cad36b1672c0de37078f0d69b36078f0d9b1b30d9b1b346b0739b1cd0dc7346ccd43669ab1ab341ad3668ce4d96365a69b26b341b34d9b0e369356968d9a6a6c6b31acd0d6b40
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrlrlrrrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.r.r.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x1bcc3a768371cdb380dc5a6cb1ae36935b16835c726d8b1b68d7139c71b21b50ecd86ce3878e36a36c46f1e0e71b50e71ad3668734e6c381ab4da59a872cd35b45a6cb0e0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrlrlrrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.r.r.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.r.r.r.l.l.l.l pass_llllrrrrrrllrlrlrrlrrlrlrrrlllll pass_llllrrrrrrllrlrlrrlrrlrlrrrllllr

theorem pass_llllrrrrrrllrlrlrrlrrlrlrrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.r.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1dc367375c0e6f300d9cde60e6ec07370e6e0f3873361ad6d0d9cc61d8e6ce6839cd39b06e370da803e3c1b8dc73b81b8e6f1e006e371cf3c06e39b980e6ec1cdd81dc3673639b036736366873639a359a8378e1ce3669a873356359a00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrlrlrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.r.r.r.l.l.l pass_llllrrrrrrllrlrlrrlrrlrlrrrllll pass_llllrrrrrrllrlrlrrlrrlrlrrrlllr

theorem pass_llllrrrrrrllrlrlrrlrrlrlrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1e39dc0f1cf8f00de3c1cf0dd879c399c1bcc3b1cd6d0073c37987636d39a06ec3b1ce6c73600f1cecf01b8e6f1e01ada35b1399b871b239b4e6c1b370e1b8db0d6b4356b4406de1cdc0f1b873b83b86ce69cd80e6f1e06f1e0e71b36366c00f1b873cf03cf06ce6c6cd80e6f1e06f1c39c6ccd406f0f1b71cd80dd87636734d036736366c1cd8e6c356b41cd8e6c3669b2366c6c9b073c366c6cc39b1b346cb0e69a9b1acc00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrrlrlrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.r.l.r.l.r.r.r.l.l pass_llllrrrrrrllrlrlrrlrrlrlrrrlll pass_llllrrrrrrllrlrlrrlrrlrlrrrllr
