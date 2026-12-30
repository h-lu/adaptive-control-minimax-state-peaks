module

public import PeakReview.Proofs.BoxExtended.Part023

/-! Appendix B, extended tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7953 leaves, numbered 186031 through 193983 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.ExtendedProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrlllllrlrlrlrlllrrl : extended.l.l.r.l.l.l.l.l.r.l.r.l.r.l.r.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1b66f38dc6e086f853a72dc74e86e3a741f0078f075768fc2bd1428fe2ae951e8508f8c9bcb71c237643e49adc71d3a361cb9074ecc0e71e8f40f385ea29e71ce136b4d7230f38e49b5a6a72d903c978a75335a646b5366cd039e87835762a74b2b59b1b26687aa11cb53a9b56686e86b5a387a38c6ad69a3a8cd06cad56accd1ab5a1d499a356b341ea20
  decide +kernel

theorem pass_llrlllllrlrlrlrlllrrr : extended.l.l.r.l.l.l.l.l.r.l.r.l.r.l.r.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x74f385df0a3bc761423f09e70b79c2d9be3b086d4fc279c2f3879b0411bce16f38dc6e08de71ce10f9272e71b8738dc1ce366e01cd78e3c70e71b8e00e71ce01e71ce13c786f5a237a981e706ec7614f8f426cd8d9b0f83b361d6c10f1e15d8ec29ce3670b4e6731b3398763c1d68f0823ce39278f0de46e83ce0f2e4c6cd8d9b0dce0d9b1ad86cd8d6c1cdc3c078d99b2791e38e4e581cb2d4e66c6c9b38e46b638e4c35ad3506cdd43a9d0078f00
  decide +kernel

theorem pass_llrlllllrlrlrlrlllrr : extended.l.l.r.l.l.l.l.l.r.l.r.l.r.l.r.l.l.l.r.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.l.r.l.r.l.r.l.l.l.r.r pass_llrlllllrlrlrlrlllrrl pass_llrlllllrlrlrlrlllrrr

theorem pass_llrlllllrlrlrlrlllr : extended.l.l.r.l.l.l.l.l.r.l.r.l.r.l.r.l.l.l.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.l.r.l.r.l.r.l.l.l.r pass_llrlllllrlrlrlrlllrl pass_llrlllllrlrlrlrlllrr

theorem pass_llrlllllrlrlrlrlll : extended.l.l.r.l.l.l.l.l.r.l.r.l.r.l.r.l.l.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.l.r.l.r.l.r.l.l.l pass_llrlllllrlrlrlrllll pass_llrlllllrlrlrlrlllr

theorem pass_llrlllllrlrlrlrllr : extended.l.l.r.l.l.l.l.l.r.l.r.l.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1f0a
  decide +kernel

theorem pass_llrlllllrlrlrlrll : extended.l.l.r.l.l.l.l.l.r.l.r.l.r.l.r.l.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.l.r.l.r.l.r.l.l pass_llrlllllrlrlrlrlll pass_llrlllllrlrlrlrllr

theorem pass_llrlllllrlrlrlrlr : extended.l.l.r.l.l.l.l.l.r.l.r.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llrlllllrlrlrlrl : extended.l.l.r.l.l.l.l.l.r.l.r.l.r.l.r.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.l.r.l.r.l.r.l pass_llrlllllrlrlrlrll pass_llrlllllrlrlrlrlr

theorem pass_llrlllllrlrlrlrr : extended.l.l.r.l.l.l.l.l.r.l.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x7738df1e11bce3e71ce11f38e70820bbbe3b0879e70bb47684147c78579e3c371bf803e0ed1da10f9c2d39ce39c2c739725f1e01cd9b86d36c1f0639cb93ce0fa3d0078ec1da3b420a10
  decide +kernel

theorem pass_llrlllllrlrlrlr : extended.l.l.r.l.l.l.l.l.r.l.r.l.r.l.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.l.r.l.r.l.r pass_llrlllllrlrlrlrl pass_llrlllllrlrlrlrr

theorem pass_llrlllllrlrlrl : extended.l.l.r.l.l.l.l.l.r.l.r.l.r.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.l.r.l.r.l pass_llrlllllrlrlrll pass_llrlllllrlrlrlr

theorem pass_llrlllllrlrlrr : extended.l.l.r.l.l.l.l.l.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x738de71cfe1046f38fc91f2083e0
  decide +kernel

theorem pass_llrlllllrlrlr : extended.l.l.r.l.l.l.l.l.r.l.r.l.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.l.r.l.r pass_llrlllllrlrlrl pass_llrlllllrlrlrr

theorem pass_llrlllllrlrl : extended.l.l.r.l.l.l.l.l.r.l.r.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.l.r.l pass_llrlllllrlrll pass_llrlllllrlrlr

theorem pass_llrlllllrlrr : extended.l.l.r.l.l.l.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x78f0aed1f1d856a14
  decide +kernel

theorem pass_llrlllllrlr : extended.l.l.r.l.l.l.l.l.r.l.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.l.r pass_llrlllllrlrl pass_llrlllllrlrr

theorem pass_llrlllllrl : extended.l.l.r.l.l.l.l.l.r.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.l pass_llrlllllrll pass_llrlllllrlr

theorem pass_llrlllllrrllllll : extended.l.l.r.l.l.l.l.l.r.r.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1ccd8dc9b1b0d356a738b336684eb4535a6a6b3662758a399c56b3398a74ad1ae54d560
  decide +kernel

theorem pass_llrlllllrrlllllrll : extended.l.l.r.l.l.l.l.l.r.r.l.l.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x6ad4e67273390d99b26cce46cd363ab1ae91c366c73380
  decide +kernel

theorem pass_llrlllllrrlllllrlrl : extended.l.l.r.l.l.l.l.l.r.r.l.l.l.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1b33638d9c70d9b1b3706cd8d9b03671da3d035a6a733935a1ad35a3ac7503ac66d8e36c46cd6686d69a8d66cccd40d9c71c9ad35a31a6b5a63a51b339835a738e70d66b86b35838dad35a1d2ec41ad35a674c1f1574a89d68a6b366359b30eb1d60eb1d8477163d28ec6acd960d9ce0d6c4e955ab334758748d69d19399c9cc9b4e3670d646cd3663593d1074e8ab66c54d5b340
  decide +kernel

theorem pass_llrlllllrrlllllrlrrll : extended.l.l.r.l.l.l.l.l.r.r.l.l.l.l.l.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1b8ce63664db1acc6c734e1ae236a66c73386b626ad35a236ad46b4d4d9a60d5729ad1cda0
  decide +kernel

theorem pass_llrlllllrrlllllrlrrlr : extended.l.l.r.l.l.l.l.l.r.r.l.l.l.l.l.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x6e33663719b30db1ad35a35a6b41c7366b4d68386d8d5a9ad3a0e39ad587035ad35a1d3a3b31d981b1b56a359ac6cce6399c83706d69ad0e9d1d8ec0d8eac6ab9961b06b98d730ad3969cb46ccd98d66c1b3369c359b30f11cd9d20d6c74569cacd39539a036ad46b4d68d9cc6ce40e5c9cb91b6ad438dc639b1c6b074eb30e399c39c71b0d69a9b2c6ccb3961b6ac1acd3706cd3688735672d3940
  decide +kernel

theorem pass_llrlllllrrlllllrlrrl : extended.l.l.r.l.l.l.l.l.r.r.l.l.l.l.l.r.l.r.r.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.l.l.l.l.l.r.l.r.r.l pass_llrlllllrrlllllrlrrll pass_llrlllllrrlllllrlrrlr

theorem pass_llrlllllrrlllllrlrrr : extended.l.l.r.l.l.l.l.l.r.r.l.l.l.l.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1ad69ad0e6672c6da38d98dc66cc0dc36ac6b4d4d9c9b21c36b4d46b35366731b21b874d68e0
  decide +kernel

theorem pass_llrlllllrrlllllrlrr : extended.l.l.r.l.l.l.l.l.r.r.l.l.l.l.l.r.l.r.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.l.l.l.l.l.r.l.r.r pass_llrlllllrrlllllrlrrl pass_llrlllllrrlllllrlrrr

theorem pass_llrlllllrrlllllrlr : extended.l.l.r.l.l.l.l.l.r.r.l.l.l.l.l.r.l.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.l.l.l.l.l.r.l.r pass_llrlllllrrlllllrlrl pass_llrlllllrrlllllrlrr

theorem pass_llrlllllrrlllllrl : extended.l.l.r.l.l.l.l.l.r.r.l.l.l.l.l.r.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.l.l.l.l.l.r.l pass_llrlllllrrlllllrll pass_llrlllllrrlllllrlr

theorem pass_llrlllllrrlllllrr : extended.l.l.r.l.l.l.l.l.r.r.l.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1d3a3a7433635a6a7339399c86cd98d9cc3b3876606dd20e974e19b1ab35a6b435c9b47663b03703ac75856a6ccdc70d99b8c3b3a744d87674e26c0ee9d0cd8774e19b04d9d3a1d3a21d63c2b53666e31b3661d9a6c3ad0799b0f426ba743a7440f5a3ac2ba7451eb156a1399c9ae46b366359b30758eb08
  decide +kernel

theorem pass_llrlllllrrlllllr : extended.l.l.r.l.l.l.l.l.r.r.l.l.l.l.l.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.l.l.l.l.l.r pass_llrlllllrrlllllrl pass_llrlllllrrlllllrr

theorem pass_llrlllllrrlllll : extended.l.l.r.l.l.l.l.l.r.r.l.l.l.l.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.l.l.l.l.l pass_llrlllllrrllllll pass_llrlllllrrlllllr

theorem pass_llrlllllrrllllr : extended.l.l.r.l.l.l.l.l.r.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x6d69a9ad3a0e36d5870db1c78c3674e89b1cd69a9cce4d68386d38e6b5a68703b31d8758ec1e29ad1ccd358d99cc6cd0e719ce39c0e6c1cba70cd8d5acd19b06b4d66ce1acd987670ecc1d68f09ba4d0d69ad363b31e0d36035ad351b2e4d68d66cc6b40f19c9cb46d6ad438db4637467306ad668dca363a99c3a671ac3665a9b7238b6646b62e4d696b4874d6ac1acd3a635e30dc1ad399635ca370d9c6c07355cb4d40e6726c6ce3718e46cd8e66335a6b3611d35ad21aae653595ad28dc0
  decide +kernel

theorem pass_llrlllllrrllll : extended.l.l.r.l.l.l.l.l.r.r.l.l.l.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.l.l.l.l pass_llrlllllrrlllll pass_llrlllllrrllllr

theorem pass_llrlllllrrlllr : extended.l.l.r.l.l.l.l.l.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x6d8d69a9cce4e5c838e6b5a6b418e9ae5a6d071cea8c3969cb4763363b1c68736b4d6838db5618e6d69b071bb0c35a6b46b4d686ce636730eb1d606e1b363969cb46ccd98d99b8c0dc1ad35a366c7360d9cc7361d63c0dc366c72d3968d99e31ace606e01cdad35a06b63719c9b8ce46cd69ad1cce4e67303636ad4d5870d9ad35a3c6731e33606e1d59b0e039d5a81cad4e65a8e71c6e31cd61b2d3c58e70d66d2e711b83cc6b40e6e5a6a0d9b339335aad1b1c986ea80
  decide +kernel

theorem pass_llrlllllrrlll : extended.l.l.r.l.l.l.l.l.r.r.l.l.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.l.l.l pass_llrlllllrrllll pass_llrlllllrrlllr

theorem pass_llrlllllrrllrlll : extended.l.l.r.l.l.l.l.l.r.r.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x6b668f471e8e1b1d98d9a33a9ab4635a0
  decide +kernel

theorem pass_llrlllllrrllrllrlll : extended.l.l.r.l.l.l.l.l.r.r.l.l.r.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x6bbc7831a7631d35c3a781ce2f443a66ba34e66c7235d2c0eb4c733660f4d79630e9d0cd1acd399b8746754b1d2a1d5356a0
  decide +kernel

theorem pass_llrlllllrrllrllrllrll : extended.l.l.r.l.l.l.l.l.r.r.l.l.r.l.l.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x6aecd86ba6c1c9d4eb3431d3a2d0e9a669ac6b4b34d60
  decide +kernel

theorem pass_llrlllllrrllrllrllrlrl : extended.l.l.r.l.l.l.l.l.r.r.l.l.r.l.l.r.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x6b66366cd683b31b3660eb1b6a1d36a0e9b9867a30db19d8eb41b3572c39b5606b633a743667306ce5c9cb0d9b8cd8d64e71c720d6b1ad5a0d9a6b3586ad41cd8d699ad30d9b18e9a6cd8e33a53a5686b5987520
  decide +kernel

theorem pass_llrlllllrrllrllrllrlrr : extended.l.l.r.l.l.l.l.l.r.r.l.l.r.l.l.r.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x7a2cd3c5e26c6d69ad0d69b46b36639ac07972336ad46b4e669ccd01adb4e1b2e71e03a66d5a8d66cd3406ae6731b39873639c1e3670f1e0e9d873b00e59a7a2c6ad4e5c8db1c6e8c6ce3661acd8db1b0ec6b600f363c39c639c586b34d5a72e478d8e4e9601ae6b1ce1d8d6c3b1d81e8f43e61ec03675c786b8f03d8e3b1c03e2f44d86be38c7a503d3b439d829ab59b6874e3741da35b075356cd0e91d994d6b30e921d4f62ccd00
  decide +kernel

theorem pass_llrlllllrrllrllrllrlr : extended.l.l.r.l.l.l.l.l.r.r.l.l.r.l.l.r.l.l.r.l.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.l.l.r.l.l.r.l.l.r.l.r pass_llrlllllrrllrllrllrlrl pass_llrlllllrrllrllrllrlrr

theorem pass_llrlllllrrllrllrllrl : extended.l.l.r.l.l.l.l.l.r.r.l.l.r.l.l.r.l.l.r.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.l.l.r.l.l.r.l.l.r.l pass_llrlllllrrllrllrllrll pass_llrlllllrrllrllrllrlr

theorem pass_llrlllllrrllrllrllrr : extended.l.l.r.l.l.l.l.l.r.r.l.l.r.l.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x6b93639c719b389b363760e8d6e1d06ce6b6702ee135acda6c39c71ce3c06c769b0d80e59e636c3b1d06b9d186ccd6359a3666c6e8e1cce3670366d86c9ad9b0d40d99cb3b1c63b1674e21b63a355aca6b40
  decide +kernel

theorem pass_llrlllllrrllrllrllr : extended.l.l.r.l.l.l.l.l.r.r.l.l.r.l.l.r.l.l.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.l.l.r.l.l.r.l.l.r pass_llrlllllrrllrllrllrl pass_llrlllllrrllrllrllrr

theorem pass_llrlllllrrllrllrll : extended.l.l.r.l.l.l.l.l.r.r.l.l.r.l.l.r.l.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.l.l.r.l.l.r.l.l pass_llrlllllrrllrllrlll pass_llrlllllrrllrllrllr

theorem pass_llrlllllrrllrllrlr : extended.l.l.r.l.l.l.l.l.r.r.l.l.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x73cc3d83d9a1ea0f4718
  decide +kernel

theorem pass_llrlllllrrllrllrl : extended.l.l.r.l.l.l.l.l.r.r.l.l.r.l.l.r.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.l.l.r.l.l.r.l pass_llrlllllrrllrllrll pass_llrlllllrrllrllrlr

theorem pass_llrlllllrrllrllrr : extended.l.l.r.l.l.l.l.l.r.r.l.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x6af8f0f44c6bb1b3878f07635cdc83b1db01d3cd839d83e5c987b00753e2f44d81f454d7972635acda6c3671ce3c03cc7726c0f9b1ce1e3c1e3c21eb340fc5e8f061ecc10fd16681fa3d0a3d08
  decide +kernel

theorem pass_llrlllllrrllrllr : extended.l.l.r.l.l.l.l.l.r.r.l.l.r.l.l.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.l.l.r.l.l.r pass_llrlllllrrllrllrl pass_llrlllllrrllrllrr

theorem pass_llrlllllrrllrll : extended.l.l.r.l.l.l.l.l.r.r.l.l.r.l.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.l.l.r.l.l pass_llrlllllrrllrlll pass_llrlllllrrllrllr

theorem pass_llrlllllrrllrlr : extended.l.l.r.l.l.l.l.l.r.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1b34ecce670e71c9cec3c06cd6b1ae71c81d9b0db81e71e1e3c1e8f08d66cd3639b31ce0ec7878e1d8ec39d803b31d726b01f17898d6b9630e9d83a7a747387b0f4187b300d9ce3c1b61b39d0db0db1c3a71acd9a6b0e719b62f106cdb346e7181b36cc7943674e03cc74749ae59b633a61c35d8c3d31d00d67a2e4d86d8e3999d8d8c6ba580
  decide +kernel

theorem pass_llrlllllrrllrl : extended.l.l.r.l.l.l.l.l.r.r.l.l.r.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.l.l.r.l pass_llrlllllrrllrll pass_llrlllllrrllrlr
