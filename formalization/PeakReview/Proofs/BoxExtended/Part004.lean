module

public import PeakReview.Proofs.BoxExtended.Part003

/-! Appendix B, extended tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7347 leaves, numbered 30893 through 38239 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.ExtendedProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllllrlrlrrllrlrrrrr : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x738d8e9c6c39c6e38356a791b675a0e37870db3561c6e383a71ce1b566370da6c06d9ad35a0733c66c6ccd8738d8dc7036d5a81cb4e5a365b3839ad1c6ce1b38d86b4d8d6c36c439b35a6b40d9c6cb351b6ac07c786e37070d72e4e672366c6cd80f8e39386d69a9b3639039725d2c9b536a399a6c9e21ad4d9ad00dad35a1cb4e5c8d99b31b8cdc60366c6b659cb0de0e9c3669b1b0eb1b5a1b86b621b635a6b4733936640
  decide +kernel

theorem pass_llllllrlrlrrllrlrrrr : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.r pass_llllllrlrlrrllrlrrrrl pass_llllllrlrlrrllrlrrrrr

theorem pass_llllllrlrlrrllrlrrr : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r pass_llllllrlrlrrllrlrrrl pass_llllllrlrlrrllrlrrrr

theorem pass_llllllrlrlrrllrlrr : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.l.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.l.r.r pass_llllllrlrlrrllrlrrl pass_llllllrlrlrrllrlrrr

theorem pass_llllllrlrlrrllrlr : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.l.r pass_llllllrlrlrrllrlrl pass_llllllrlrlrrllrlrr

theorem pass_llllllrlrlrrllrl : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.l pass_llllllrlrlrrllrll pass_llllllrlrlrrllrlr

theorem pass_llllllrlrlrrllrrll : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1ad3972399cc6f50cf1839b35a6b419bb0c736ad438d986ad4d69cb90e5c9b3391acd98d66cc0dc36ad46acd961c35a6a7334d91b334d9367186f06ccd80
  decide +kernel

theorem pass_llllllrlrlrrllrrlrll : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x738dd1c2eac598f531c74e1b5a38d9c1b8dc3a746e06cb93963964ec6ad4c3669cd8359a6d351d83a9d61d20e596b1ce2e4dc58e96683a59a6a6cd8e3936c58ec5986b3660
  decide +kernel

theorem pass_llllllrlrlrrllrrlrlrl : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1ad34da6b0d68d69356cd198ea59a399a7326d8e363591b34e38e4d6c5a0d69a6b30
  decide +kernel

theorem pass_llllllrlrlrrllrrlrlrr : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x6ba761b86e386e8e390d9cb93968e669ccd80dacd1b566c0d99d2cd1b8d5a9b2c1ad35b03cb26e66c6c9ce39074ecd074d72cd0db40dacd19d274b1b3473638d98d9c70d66c6c6b630d5a71d27306b3359a6b06b33659cb1cb343a86acd6c71c9d2c74b343acc3acc4399c9cce46db0cdc636d866cc1b56a35a6a74c38e6b470dab1ab361c6ce0d69a9cb4d46ccd8d9366721b86b4d6361b34d68dc35b00e746c6c9b8cd1d2cd872d353996c8d9966b2c0
  decide +kernel

theorem pass_llllllrlrlrrllrrlrlr : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.l.r.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.l.r.l.r pass_llllllrlrlrrllrrlrlrl pass_llllllrlrlrrllrrlrlrr

theorem pass_llllllrlrlrrllrrlrl : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.l.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.l.r.l pass_llllllrlrlrrllrrlrll pass_llllllrlrlrrllrrlrlr

theorem pass_llllllrlrlrrllrrlrr : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1e5b2790db356a0ec760d6e2e718d96e21b6a6ad41b670ec0dea61ba1f24db2d939720e9d80
  decide +kernel

theorem pass_llllllrlrlrrllrrlr : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.l.r pass_llllllrlrlrrllrrlrl pass_llllllrlrlrrllrrlrr

theorem pass_llllllrlrlrrllrrl : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.l pass_llllllrlrlrrllrrll pass_llllllrlrlrrllrrlr

theorem pass_llllllrlrlrrllrrrl : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1cb93972399e31b7a0e36d5ad060e6b4d686b4d68e9d06c78d69ad1cb4e5c8386ad4d69ad0d726b91d3b03636ad46b4d68e6726cce41c1d3a2b4d69ad1d3c87663b309b0e9d15a6b4e5c8f31d60ecc7584d80
  decide +kernel

theorem pass_llllllrlrlrrllrrrrll : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x78ec2bb1d68539c6f38f08de5905dce328f5427a6b44e3b5a31c36b635b09b1b5a6c9b38e4360ee1dc0ece6359b30f13c53674e887671c95cb410fe147a857d15a3d2ad0a6f385a372d0f2a9d0ccdad19b363b09b1ccd9668dc1ab334da35a6d0768f41d56a8f420
  decide +kernel

theorem pass_llllllrlrlrrllrrrrlrlll : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1b6ad433718db56a19b8c39ad35a397273341c73566ac387635a6a6cb90e39b1c0d69ad1cb939721accd663666cc6ccd981b86b4d5a8ecb0d86b4d4e5a6a3599b26b38e4370d671b06ccd98d99ac366b1ce0d9ac7384d9ba235672c72cd1cda0d671c9a6a6cd46cce680
  decide +kernel

theorem pass_llllllrlrlrrllrrrrlrllr : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x6b3a70d69b4e0dc6e1cf0dc0ecec743b0f310d69ad1ad39686cce36670dacd5871b8e1cd638d9c039c6c6c9b8e391d8b361b35a6a399b1b26ccce40d5a6b1ad26b638e4746b4d4e5a6a36671b326ce38e41ad34d69ad039c78e17568b347334e66c366c6cd8366cd1b86ce1b4d8e1ad8ec3a41cb2d4d59b2c72cd072cd34e66c726cb1d8b34356b340f62c674ba4f2c747366ac1cce61cce6c3b03ae63a3a41ab3c674b18733a5d2762c743ab06ab55b334761d499a3acd0ea90
  decide +kernel

theorem pass_llllllrlrlrrllrrrrlrll : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.l.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.l.l pass_llllllrlrlrrllrrrrlrlll pass_llllllrlrlrrllrrrrlrllr

theorem pass_llllllrlrlrrllrrrrlrlrl : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1b5a6b46b4d6838db535a6b41c39ad35a35a6b41c6d5a9ad35a0e0d59b8d69ae474ec0e1ab4dad35a1ae4d723b1e06c0d6cc6cd98569cb939723666cc6ccd983666cc6ccd98758eb036c1b366366cc2b4e5c9cb46ccd98d99b306ccd98d99b30eb1e06d81eb1d615a3d63c2b40
  decide +kernel

theorem pass_llllllrlrlrrllrrrrlrlrrll : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x7f1574a8f428f50
  decide +kernel

theorem pass_llllllrlrlrrllrrrrlrlrrlrl : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x6b4d68e9ad0af1e15a738e70eb1d60cd9ce21e3c2b4e71ce1d63c19b39c414e9749d4b19d671ace0ce75a6b40d6ec0ecb19ce86b7039c73856cb1acd369a86ad53b03a7474e860
  decide +kernel

theorem pass_llllllrlrlrrllrrrrlrlrrlrr : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1ad35a35a6b42bc78569ce39c3ac758336738878f0ad39c738758eb066ce71053a5d26ba7474e86635e9630f4e8ca79819d671ace0ce75a6b40d6ec0eb38d670673ad35a06b760359b386b3670758f07a3d09b33a7446b38d670d71b386b383a5d2788dab51ad35a3a7406b3670d66b83c4f14d99d28d671c9cb91d2e49b56a35a6a603a7474e875a3d00
  decide +kernel

theorem pass_llllllrlrlrrllrrrrlrlrrlr : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.l.r.r.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.l.r.r.l.r pass_llllllrlrlrrllrrrrlrlrrlrl pass_llllllrlrlrrllrrrrlrlrrlrr

theorem pass_llllllrlrlrrllrrrrlrlrrl : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.l.r.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.l.r.r.l pass_llllllrlrlrrllrrrrlrlrrll pass_llllllrlrlrrllrrrrlrlrrlr

theorem pass_llllllrlrlrrllrrrrlrlrrrl : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x738e782b6731b398539c7a3c16e71b36168dce392e9643ce329d668273398e6730d9b1b3703a6b46763c26c6cea366c6c98da1ad3a2d363669cb26d075a3d00d9be2874dad056b366359b30a6f2cc3743b4743963a964dc6731b4e3661b39c359c1aad8d69b435a760c0
  decide +kernel

theorem pass_llllllrlrlrrllrrrrlrlrrrrll : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x6cdd836c366ec1b60d72e4d1b5a6a6ac1b36b06b3539ad0d6c0de5c8f2e41d1bcb1d43a1acd36671c9cb1d8b30eb343b334435a72d1cce4e67306d69ad35a0e375870e6b4d5871b8e0dab51ccd364e7186c6cd68e1cd36598dc36700
  decide +kernel

theorem pass_llllllrlrlrrllrrrrlrlrrrrlrl : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x7339399c8d99cc6ccd98366b4d68e9d06c7359ac72e4e6720e1b635a6b474e83639acd6399c9b341c1ab4da9d3a1d8ec26c3569ab533b14d80
  decide +kernel

theorem pass_llllllrlrlrrllrrrrlrlrrrrlrrl : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x769d86d3b0336671b3386b366359b3074e8e9d0eb475a03cb919cb93666c6ccd83ad8ec35b1d803b4ec3a7419b338d99c359b31acd9c0e9d1d3a1d68f01e58ce5c9b3363666c1d6c761d3803d455d63ac29ad94ec3a92b69c6d386ce3670763c1d68f421ec785355ace39c3340
  decide +kernel

theorem pass_llllllrlrlrrllrrrrlrlrrrrlrrr : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x6cd8e5b360e5c9b3635c366c6b6036ad68d69ad03b5879721b66b4d680d9b1b36399cc1cb9399b1adc1d33635b01cd69ad1ad35a07666cc3cb90db35a6b40396cdc3673a0f11ad69ae474e81adc6e1ce8f0738e435ad35a3669b340738d9b0f3835a6b61d3a13675a1ae4d723b10e71b2791d8e34d1ba8e5a6a6ce3900
  decide +kernel

theorem pass_llllllrlrlrrllrrrrlrlrrrrlrr : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.l.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.l.r.r pass_llllllrlrlrrllrrrrlrlrrrrlrrl pass_llllllrlrlrrllrrrrlrlrrrrlrrr

theorem pass_llllllrlrlrrllrrrrlrlrrrrlr : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.l.r pass_llllllrlrlrrllrrrrlrlrrrrlrl pass_llllllrlrlrrllrrrrlrlrrrrlrr

theorem pass_llllllrlrlrrllrrrrlrlrrrrl : extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.l.r.r.r.r.l pass_llllllrlrlrrllrrrrlrlrrrrll pass_llllllrlrlrrllrrrrlrlrrrrlr
