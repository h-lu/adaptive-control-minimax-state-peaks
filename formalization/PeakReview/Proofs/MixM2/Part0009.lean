module

public import PeakReview.Proofs.MixM2.Part0008

/-! Mixed root 2, leaves 158298 through 175643 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M2

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llllllrlrlrrlll : start.l.l.l.l.l.l.r.l.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x74e357512d69369b2d6a19ae63ac31d5aa7339690f0d3a6ad4690e5a6ac763393c696a1caab5b475465aa6a8755269b54a9d54aa73ce0f0f863b86cc69e323a769c1ee0763b83c1da6d8366ad983b18ee1b31a0db1ad86acd35a69ab06ad4c6b4a6da3a8a6b54cac6cd98d9b360d69ad1ab94c6b4d68d95b3a26d40d99a6ccd61b0da9b5a1aab5a6a6aa1d48da6b61acd9a1d27528d69a6cd39586ab9566875274a6d4ca0e7456a66cd5ad0cd3654d54750d572d31e5544d66a7334e561aab695661d49366565b8d6a392e54d51d5519752a0dcad3547550
  decide +kernel

theorem part_llllllrlrlrrllrl : start.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1acd99a36c3ac4da5a359cb33951ab4dc669b2b41b8749b5635cad3438d0d9a6b4d1b33669ac1ad359ac1ab58d6b0e1ad359ac3636b446cb569ab4d546b4d69a839ad0dab518f271d31b9a69a86b58d6b06e27320d59b1ab3361d16b529ad2a6b58ab546d2b53358d65729a9acc356a335a6acd14d5ac568d69ad15a9aa0
  decide +kernel

theorem part_llllllrlrlrrllrrlll : start.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x7b360ecd83b34c7746a7074e8da9b541ba3740e766c1d9b07a74789cd0f4e8e936683a746d64dac83a7474e80d56cd89b469cccdc4dc8d1ccd9b1368d366753a89b64683b636c1cd6c1cd68e61d68d98e47558ecb33436b43663664e74669a1b36c6b60d9b360d9ad35b06cda83b4da1b31cd68e43ba339394e547a71c6c9b389b2d3506b4d9b074eab0da1ba3634758eab0d8d93941ba53535366ae668b46b1b3072acd4d9c5ca672ac35a835a6b46cda366d06b34e55a35a69ba2ad435a8da90
  decide +kernel

theorem part_llllllrlrlrrllrrllrl : start.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6d3723a69d347534e9a0e71b1ccf135a1f0f8398f19d8c6b41ce2ccd4e716674a86acd356668ea0
  decide +kernel

theorem part_llllllrlrlrrllrrllrr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x78be7079c0f619f383ce036d35a1cf0d69b306e71c1ccc738d66b0e66c6b436d362346e666c3c786b38e703c7370d6835a998d9b361cce70d686d9b11a0f7073b81f0f607639cd83b1b35b039d9b0763c074ece0ec769c0f7078ee03b61b366b41e6d0d9ad36681d8e6cd83b1b36806cd66b4366d1b34d9a1ad3668c39c7385b90dc6b46cd366b0e3a91e8b0dc6cd399b06b6366cc36729acd960d9b1b33611ce39c33a6b521b368d5ac399b31b38d9c1ab51acd9a239ab51606cd69b360dc6366b35a1b239b45ca39c6ad469b4e26ac366ccd63669b306cda1b359a6b34351b8d5a8d371c473356b4364d66b518da56a0d6a5ca66b1aad5a2d5a94d3580
  decide +kernel

theorem part_llllllrlrlrrllrrllr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.l.l.r (by decide +kernel) part_llllllrlrlrrllrrllrl part_llllllrlrlrrllrrllrr

theorem part_llllllrlrlrrllrrll : start.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.l.l (by decide +kernel) part_llllllrlrlrrllrrlll part_llllllrlrlrrllrrllr

theorem part_llllllrlrlrrllrrlr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1be18dee0c3e1db0c74759ac366c636d48d1e9d0dc6cd68378c398e71acd61cce63a1b66c4683786c7b838f18763b0de0f1e70763c1eb4381d68e71723963729a39b361ce35a8d6b11b362e1ccd5b314d60736334e53558db3687273a346b46ce8b5350d65cb4cd40dd1d2e4e9a74d06b5a36673343572ccd0d5ab443d687a1d3a366c361ecd83ad83a76986e3706cd81d2e936335a6935a5ad26d1a6ce393621da34d3537195ca8ecda1ba1e2734d1d3ac3639353654356b34356a91ad35a35a6cd0d569ab35519a0
  decide +kernel

theorem part_llllllrlrlrrllrrl : start.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.l (by decide +kernel) part_llllllrlrlrrllrrll part_llllllrlrlrrllrrlr

theorem part_llllllrlrlrrllrrrlll : start.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x7f0e3cf00f5cc75a03f41f2eb00f63e3c39e0e71ce8079f1c738738e7003674f23b6638676cc70c3ad8799cc1d3b307568ed34d43a740dc753a8758ecc337441ce3e27b11db31c33ad5861f19ce0ee38d9c0ecc7660ecd361d9a6c1d8ec06cea750ecc76619d3a203d8e8f3839706e6731b35a1ad81d71c3ad8c1b375a3b0ec741b99b06e71ce0da06b4d3b31d986c7389ba331d3a2d350d69a7663b30d8e713a74663a7166a039c67e9b03e06cdc6e86cc69b8cd235b1d68eb43a9d560e751b0e668e9d61b1c9a81d38cdb4cc356a6b35580
  decide +kernel

theorem part_llllllrlrlrrllrrrllrl : start.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6d9f333c6479c7631b40dd3ab03b870dd5a3cad41ce8d878d06f0fb1dc1ce1cc3e70ec3981ea9d41b3e334d47b1c6cd1ac0e9d1cea07a743c3b8680dcb4d4dc65aa3a67276334e6640
  decide +kernel

theorem part_llllllrlrlrrllrrrllrr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6d9f661e0de6cd1b65a0ee636b00fd3a1dc1e70ec1e363b1c0fa70f383b1b60f38761dc3c01be34e4d969a87b1c731b2d3500fc387d8781dc74738e683b3a703b4c7a60793b0f38d93636879c6e27346d3580ee36361f1d1b07558f2b53401b35eda687a07a8f0f39876c1d3a07e63b0f31b0f3879c1d8ec079d1e70f300f9a6c78d343b3980f31e61e71ce26c6d8d9365a0f38d4cdb86c9ce2d40799b0ecd0eacd58759ab000dd3a398ec6762375a6c3ad3606bb1d06eb1d5a0dc1d9a6cd0ecd0ec760ea71b0ea751b86c83ac6c74d1ed1e0f30f538743ad1d8763b073361d38e9d0d00
  decide +kernel

theorem part_llllllrlrlrrllrrrllr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.l.l.r (by decide +kernel) part_llllllrlrlrrllrrrllrl part_llllllrlrlrrllrrrllrr

theorem part_llllllrlrlrrllrrrll : start.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.l.l (by decide +kernel) part_llllllrlrlrrllrrrlll part_llllllrlrlrrllrrrllr

theorem part_llllllrlrlrrllrrrlr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x739d878ec1b8d874e3746e0366cd8d9a366ce6039b3639c399b1b4e4da06d8d999b335980
  decide +kernel

theorem part_llllllrlrlrrllrrrl : start.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.l (by decide +kernel) part_llllllrlrlrrllrrrll part_llllllrlrlrrllrrrlr

theorem part_llllllrlrlrrllrrrrl : start.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b666cd8e60f9c5e3c3c1d07ace6686b58e81e3e8c1e3cf0dc3e3c3980f99c9e6680f9741eae80eb4d5ca39c5d38d1ab506ea606b999d33987468f28dd2c70dd8e8e98e9c738d835a6b41b56d186d99cccd1d43c86d5b263a366039b5879a33a4f86731d6a933a43572d340
  decide +kernel

theorem part_llllllrlrlrrllrrrrrl : start.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6cd69b34d983b969cce4741e87c6ad623878cf99a3cce90d5ad07647a9b58743a074b93a5b4b40
  decide +kernel

theorem part_llllllrlrlrrllrrrrrr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1cf36871cc73b3839e0f1e1b03f1c7c3c0f1c78e1e8f239d0ed1db1873a807d1e8f0f1c3e47878f03a6749d33a601fc3c3c783eb07e078f01cb93a674c0f5c9e33c60e71b1d38e61ace5807f60f83ec3d803e5e603f83c3ec1f03b66c1dc6cc1d8e1ec3b360ecc701e5d9b0f383a741cbb361dc6c1da63b20768e3a668ec71e4e39807978c78f23c34f1d98761a0f2e6399c399ce1ce383a669b1e4ce635801ce3cc747a3c1cb9874e398ea7474c35ac0dad335a90d99d8e8ea63d1e1d63a0d672d0d66cc61b56b46683ec3d0f663a0e6741e5d1c1b363b334751ccd1d98e8e71b06b4d68396b35a8c365ccd8d39c6c68d5a86b5a900
  decide +kernel

theorem part_llllllrlrlrrllrrrrr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.r (by decide +kernel) part_llllllrlrlrrllrrrrrl part_llllllrlrlrrllrrrrrr

theorem part_llllllrlrlrrllrrrr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.r (by decide +kernel) part_llllllrlrlrrllrrrrl part_llllllrlrlrrllrrrrr

theorem part_llllllrlrlrrllrrr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.r (by decide +kernel) part_llllllrlrlrrllrrrl part_llllllrlrlrrllrrrr

theorem part_llllllrlrlrrllrr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.r (by decide +kernel) part_llllllrlrlrrllrrl part_llllllrlrlrrllrrr

theorem part_llllllrlrlrrllr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.l.r (by decide +kernel) part_llllllrlrlrrllrl part_llllllrlrlrrllrr

theorem part_llllllrlrlrrll : start.l.l.l.l.l.l.r.l.r.l.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.l (by decide +kernel) part_llllllrlrlrrlll part_llllllrlrlrrllr

theorem part_llllllrlrlrrlrll : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1ab95a8ea55a5ab4d6ac8b4d6b254d50
  decide +kernel

theorem part_llllllrlrlrrlrlrlll : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x793c393b193d8c8e969ca7946b38ea2dd44d6cc56a3954eb6175a26cce3a2d9d446caba541b26ceaa275a334d745354f3866d6c31cb478ad50ea5596cb5a68ad4e95343a4e51d4cad47b38d6cc17671ad8278bc4d6568792f24ec5d8834f4ab95a18f38672763371346ceb19a1ad33663b22d6a75135ab5315d4a3a55a3a5ad34d6616b5a69b309ad34d69b0d68b55aa6ad911ad2b53a541b26d3e2b230d566aab56a91a69ab553a8a0d56a6b5a90e75513ad36a1b8726cd5a8d26ab51da9d0ec35acd9a86e8399c8db465cca1aaad9d15aa4ea2b54b6ada19a6ce8a6aa7670cec635ad866c8dd15ca8752acb65ad334575529d2a6a1d2754a6aab67456a93a8a6aa1ad54c728
  decide +kernel

theorem part_llllllrlrlrrlrlrllrll : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1ad4d6a36754572a5d9a6a9b356a0d3c4dd1d514e6543a98
  decide +kernel

theorem part_llllllrlrlrrlrlrllrlrl : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1d9c38ead6863968f15aa3b361d1cc7633744d435a5b34c569d4a9a6cb2e4d94d56b315a8d55a0
  decide +kernel

theorem part_llllllrlrlrrlrlrllrlrrlll : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.l.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1d33a4ec6762770cec60d9e633cc60db1d86cd8d9b305b63a366c6cd9826cd8d6cc2da6d86ad9a11b363666cc3a8b56ccd1d44d6cc574a1cb66cd86db02e5cd9b0db604db1d86cd4d9ad816d8ec366c6cd982366b4d86cd686ccd366c6c16cd5a366b0d996cd8d826ccd69ad0e8b65b3351d440d9c6b46b984d9cac6ce51ae356c8ae952e5cd4db416e89ae8d5b22d46cea8a86b23c5e26c762d39474bb13c5e23b19d8c762d07363a8b5a64e54d56369b61b2d9a16d36c356cd09cd8ada646ad9a2ba94d506b2d9a6a272ab59ca6a8f4aa88
  decide +kernel

theorem part_llllllrlrlrrlrlrllrlrrllr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.l.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x762d9ad1e70bce1367385b3c7086b4e9749e70bce10366c744d6cd68f317626b70b43674b4f385d881b2366cd86e61ad35a3674ec16ce9d826ce8b674435a6b46cf1c2d9e384d9ae16ce9d8206cd8d9b0d9b1b360d1ad9a3b0d69ad1b38ad51ad35a367385c9b38a0d696b10
  decide +kernel

theorem part_llllllrlrlrrlrlrllrlrrll : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.l.r.l.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.l.r.l.r.r.l.l (by decide +kernel) part_llllllrlrlrrlrlrllrlrrlll part_llllllrlrlrrlrlrllrlrrllr

theorem part_llllllrlrlrrlrlrllrlrrlr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.l.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6d9b0ec35a6b46ce9d82d9d3b04d9ad16cd6886b4d68d78e16bc709b39d82d9d3b040d9b1b361b366c1b0eb4761ad35a36715a35a6b46b70b4d9c5074b588d9b31b366c1ad3972395ca6a35a6b46cd68b6744e57281b335366c6cc361b536b43556b4d4d43aa43c5d89b1d8cd3c51cb93c5e23b86762763341b368e8b5a64d953a558da6d86cb6685b4db0d5b3427363a2d6991ab668ad4e541acb669a89aad9a68f4aa89b34d366c78ac355b2ad343a93a50
  decide +kernel

theorem part_llllllrlrlrrlrlrllrlrrl : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.l.r.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.l.r.l.r.r.l (by decide +kernel) part_llllllrlrlrrlrlrllrlrrll part_llllllrlrlrrlrlrllrlrrlr

theorem part_llllllrlrlrrlrlrllrlrrr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x7ce0f43ce1d9b07670dad81d38ec60f471e70ed360f31c0
  decide +kernel

theorem part_llllllrlrlrrlrlrllrlrr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.l.r.l.r.r (by decide +kernel) part_llllllrlrlrrlrlrllrlrrl part_llllllrlrlrrlrlrllrlrrr

theorem part_llllllrlrlrrlrlrllrlr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.l.r.l.r (by decide +kernel) part_llllllrlrlrrlrlrllrlrl part_llllllrlrlrrlrlrllrlrr

theorem part_llllllrlrlrrlrlrllrl : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.l.r.l (by decide +kernel) part_llllllrlrlrrlrlrllrll part_llllllrlrlrrlrlrllrlr

theorem part_llllllrlrlrrlrlrllrrl : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6eb4e867665b354347334768cb5475a9d0cec63ab19b55aa31a835aab5a50
  decide +kernel

theorem part_llllllrlrlrrlrlrllrrrl : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1e52da9b1b2cb93651ad3951b356a366c35a6b40
  decide +kernel

theorem part_llllllrlrlrrlrlrllrrrrll : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1d9ad1d833b35a3b063b3b35a3b05d9ad1d823b06762f6385cb6cd86e7027b1c2e5b66c37304762d9b19b356a0b66cd86d686b66984e96cd8cd9ab505b3536a35ad3087a70bce13b35a3b05d8b66c6b46cd69b409dad1d82e96cd8d366cd810351d9d58b4760ce97a70b5b4da13b1788dd45ca4f3176275d0b5aad44e5a06a0
  decide +kernel

theorem part_llllllrlrlrrlrlrllrrrrlr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1d9ad1d83396d368f316b9c2798b5ce10d9af3135e6206d8cd0ecd68ec19ada6d1e62ee13b1686cd7989aec40d90f98bb9c3b04f3177387608ecd8d9b05d9b1b3609b366c3b0d6b4c2d69d1b2d99a10f317989db1d86ccd9ac0bb63b0d99b36041a9f3175d09cb478ad51e62e4ecea168351acec67631d8bc4367633b10ec71b36366cc17638d9b1b36609b370d6cc2da6d86ad9a11ccd8d69b30ea2d56a9d44d6cc56a1ae6cd86e702d735b0f38136c71b3366b417638d9b1b36608d9b361b61b2d9a685ad4da365b33426ccd69ad0e8b55b327510366b46b44d6a9ad46cea2ba54b5cd3a1789b35a8a6aa1b20
  decide +kernel

theorem part_llllllrlrlrrlrlrllrrrrl : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.l.r.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.l.r.r.r.r.l (by decide +kernel) part_llllllrlrlrrlrlrllrrrrll part_llllllrlrlrrlrlrllrrrrlr

theorem part_llllllrlrlrrlrlrllrrrrr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6
  decide +kernel

theorem part_llllllrlrlrrlrlrllrrrr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.l.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.l.r.r.r.r (by decide +kernel) part_llllllrlrlrrlrlrllrrrrl part_llllllrlrlrrlrlrllrrrrr

theorem part_llllllrlrlrrlrlrllrrr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.l.r.r.r (by decide +kernel) part_llllllrlrlrrlrlrllrrrl part_llllllrlrlrrlrlrllrrrr

theorem part_llllllrlrlrrlrlrllrr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.l.r.r (by decide +kernel) part_llllllrlrlrrlrlrllrrl part_llllllrlrlrrlrlrllrrr

theorem part_llllllrlrlrrlrlrllr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.l.r (by decide +kernel) part_llllllrlrlrrlrlrllrl part_llllllrlrlrrlrlrllrr

theorem part_llllllrlrlrrlrlrll : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.l (by decide +kernel) part_llllllrlrlrrlrlrlll part_llllllrlrlrrlrlrllr

theorem part_llllllrlrlrrlrlrlrl : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x758e3ad18d4d53b361c69cb48d5578ad527456a976334dd14d3ac669cad0ea555b2da2ae95239353555ba2b549d45343a93536656a96d5b232d994d4755464
  decide +kernel

theorem part_llllllrlrlrrlrlrlrrl : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1e70cec63ce1ea1c9d8e48f31e781cf07a70eada0ec63ce1b3a1a0d6c6cd86b4d4d4f1789ad1aad06ad9a386b4c9b368d5aa8d26ad64cad51b366366cd835a78bc46cae5351ad35a366b45b35a26cae503666a6cd8d9a1b0da9d686aad69a9a87548d6c6cd86b4d34f1726b1ab06ad98c6b4c8d9a6a6cd8f1586aab655a9a1d49d29ab5932836a56a675a334dd14d51ea9550d6a9e5544
  decide +kernel

theorem part_llllllrlrlrrlrlrlrrrl : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1ba3d515aa5d95ad4334d754535434
  decide +kernel

theorem part_llllllrlrlrrlrlrlrrrrl : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6ce34ce5a4e9c69ca35a5b315754a99b2cb93535a5b34c54e550
  decide +kernel

theorem part_llllllrlrlrrlrlrlrrrrrll : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1da6d1e62f313ce179c21b35e626bb103a5b0ed363b1789dc2d0d9aec4d7881a8db361d86b4d68d9d3b05b3a7609b35a2d9ad10d69ad1af1c2d78e13673a16ce9d8206cd8d9b0d9b360d8798e8d69ad1ae2b46b4d68ee169b38a0d5d10d9d8ce47a5d21ce366c6cd982e71b34e6cc1366d86b6616d36c356cd08d99b1b35a61d45ab53a89ad98ac3b6c3b05db61d82738d99b35a0b9c6cd8d9b3046d68ec365b3342d66cb66684d699ad356a1d16ab54ea206cd4e89ad3a367456a975d0b4d9d14d50d1cb4da3b19a78a3726e47633c4ec668366d1d45ad326ca9d4ab1b636c365b342da6d86ad9a1366c745ad32365b3456a74a83596cd351355b2c795510
  decide +kernel

theorem part_llllllrlrlrrlrlrlrrrrrlr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1d8ec35a6b46ce9d82d9d3c1366b45b35a21ad35a3e385e709b39c2d9d3c10366cd86b61b0e99ad35a3c568d66b4770b4f141b2366cc6cd9b074b4f1788d996ca72a35a74b46cd68b66b44d95ca06ccd6366c6cd0d8753ad0d55ad35350e90e59b1d8cd3c51d333b19c9d8cd06d36c3a8b5a64db153a95636c6d86cb6685b4ec356cc26cd8e8b5a646cb668aba541acb66689aad4eaa89b34d53726c78ad439556e2ad5343a93a50
  decide +kernel

theorem part_llllllrlrlrrlrlrlrrrrrl : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.r.r.r.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.r.r.r.r.r.l (by decide +kernel) part_llllllrlrlrrlrlrlrrrrrll part_llllllrlrlrrlrlrlrrrrrlr

theorem part_llllllrlrlrrlrlrlrrrrrr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x733ce1d9ad0730f4eb0e0
  decide +kernel

theorem part_llllllrlrlrrlrlrlrrrrr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.r.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.r.r.r.r.r (by decide +kernel) part_llllllrlrlrrlrlrlrrrrrl part_llllllrlrlrrlrlrlrrrrrr

theorem part_llllllrlrlrrlrlrlrrrr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.r.r.r.r (by decide +kernel) part_llllllrlrlrrlrlrlrrrrl part_llllllrlrlrrlrlrlrrrrr

theorem part_llllllrlrlrrlrlrlrrr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.r.r.r (by decide +kernel) part_llllllrlrlrrlrlrlrrrl part_llllllrlrlrrlrlrlrrrr

theorem part_llllllrlrlrrlrlrlrr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.r.r (by decide +kernel) part_llllllrlrlrrlrlrlrrl part_llllllrlrlrrlrlrlrrr

theorem part_llllllrlrlrrlrlrlr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.r (by decide +kernel) part_llllllrlrlrrlrlrlrl part_llllllrlrlrrlrlrlrr

theorem part_llllllrlrlrrlrlrl : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l (by decide +kernel) part_llllllrlrlrrlrlrll part_llllllrlrlrrlrlrlr

theorem part_llllllrlrlrrlrlrr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x7a397463399e98e30
  decide +kernel

theorem part_llllllrlrlrrlrlr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.r (by decide +kernel) part_llllllrlrlrrlrlrl part_llllllrlrlrrlrlrr

theorem part_llllllrlrlrrlrl : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.l (by decide +kernel) part_llllllrlrlrrlrll part_llllllrlrlrrlrlr

theorem part_llllllrlrlrrlrrlll : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1e4e3a63b319d30ec35acd89b59ac46cd86d64db348d9b0356693a669ad1b361b2b5354d635a6ac6b06a3cd361a769b0c6b368d36646b56c3364d95a8766335ad1a3a66d88e99c9ab506ccd8da66c1ab52762d3558d5a3969ad1ad34356a23a5a6b46b4d472d1a6ab5326ad34d58d69aa6b0d5a2d5b250
  decide +kernel

theorem part_llllllrlrlrrlrrllr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x769b4783b343acd387435b4cd8d6c7306cda1ad59a6b4d8343b36361c7568c6cd66cd0d366d460ecd8d8758759b0e1d9c6cd8363b335a1a0d5a9732d93665a26d56a91ba4d1acb659ac4dab356236c9a0d5a69ab4d13ad19a6d6a33472b547668ce4e5a68752acb5695a9a9a8748da6c6b35a1b27335a31b62b946b34e2e5351ccd9a6cd0d4d9ab5868d66c666ca366d19b3272b41b34d99b06ad49b2ad4d4d65a72a6ab0ea23ab619a6ce3351aad51d6336d1396a3969aa1acb6469ad54a6acd4d5a99aac3a8b50
  decide +kernel

theorem part_llllllrlrlrrlrrll : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.l.l (by decide +kernel) part_llllllrlrlrrlrrlll part_llllllrlrlrrlrrllr

theorem part_llllllrlrlrrlrrlr : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1acd9b0d9b1b360d69a356765a31acecb06d36c1b48ec66cd87338766b47583a3ac60
  decide +kernel

theorem part_llllllrlrlrrlrrl : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.l (by decide +kernel) part_llllllrlrlrrlrrll part_llllllrlrlrrlrrlr

theorem part_llllllrlrlrrlrrrllllll : start.l.l.l.l.l.l.r.l.r.l.r.r.l.r.r.r.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1ad9a6cd83743744d9b472728d995ca8ecd87475a31b359b3434d9d461ad5a334d99435a56a66b2d35350
  decide +kernel
