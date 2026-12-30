module

public import PeakReview.Proofs.BoxExtended.Part024

/-! Appendix B, extended tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7676 leaves, numbered 193984 through 201659 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.ExtendedProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrlllllrrllrrll : extended.l.l.r.l.l.l.l.l.r.r.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x78e3c70d8f1b1b1e398da1ecc2f6610dc7386e398738dc7381d35ce0dae60e9b66c1b5b301ab35a6b43666cd6873a37074d46ccd9ad0d9ad1b60d69a80
  decide +kernel

theorem pass_llrlllllrrllrrlrl : extended.l.l.r.l.l.l.l.l.r.r.l.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1ce366c3ce0eb1db60798db3a0738eb1b5e38c035a6b46cd36686ce71e1cf0f80d9cb4e5a3c6731e33980db35b21b66b50366e46cd69b1b398e6c0735cb436cd580d78dc39e0f1e06cec7878e1d8f0f1e074ec370e9d86e01ad96cd1b0d6cb64d81b3c58d9cf0f1e0f1b83d86e1ce0366cd8e68d86d96a6c00
  decide +kernel

theorem pass_llrlllllrrllrrlrr : extended.l.l.r.l.l.l.l.l.r.r.l.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1ce3e0f83c58e786c73c3986ec3639d1b06b59cd8e70738f0e7873a0369b1b636727346b8f1c3c73803bc4d87336c6cb9c603578dc3c7839c7383a79c1cec1e8872d8e5c9b1cce6d9c0db1bb03cd86cdd80eb9474ecc1d68f5801f859a356cd3b1dc1e87c200
  decide +kernel

theorem pass_llrlllllrrllrrlr : extended.l.l.r.l.l.l.l.l.r.r.l.l.r.r.l.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.l.l.r.r.l.r pass_llrlllllrrllrrlrl pass_llrlllllrrllrrlrr

theorem pass_llrlllllrrllrrl : extended.l.l.r.l.l.l.l.l.r.r.l.l.r.r.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.l.l.r.r.l pass_llrlllllrrllrrll pass_llrlllllrrllrrlr

theorem pass_llrlllllrrllrrr : extended.l.l.r.l.l.l.l.l.r.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1cf0f1e0e58e65b2738b711b36c399b83b86b8366d8d99b381b3639ad69b4079b0d9cda00db1b5a1cccf31d874e81b363671b86e361b3ccc36d583747a0e71b86cf003726c6b3963c5ec21b33669b435b8e0d6c733366c6b8680
  decide +kernel

theorem pass_llrlllllrrllrr : extended.l.l.r.l.l.l.l.l.r.r.l.l.r.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.l.l.r.r pass_llrlllllrrllrrl pass_llrlllllrrllrrr

theorem pass_llrlllllrrllr : extended.l.l.r.l.l.l.l.l.r.r.l.l.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.l.l.r pass_llrlllllrrllrl pass_llrlllllrrllrr

theorem pass_llrlllllrrll : extended.l.l.r.l.l.l.l.l.r.r.l.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.l.l pass_llrlllllrrlll pass_llrlllllrrllr

theorem pass_llrlllllrrlr : extended.l.l.r.l.l.l.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x7c5e2636678d8e70f1bc1cf03b1db073b074ecd0f600e9ad9b03e8a9b33b873b0763d81e8dd90e7a81f2f130f983f1e147a8074d78b340fe5987a1e8987a1e88dd3a19b1b5a6b435c9ad1b366366cc0dc1b933636b4c6b4cd7311b0763ac2b4d99c9b33986d33b1c369b1d6381e670f3383d3a2b47a715a06ea3a7474e80ec55a9ccf18e70e71d387c0f3387875688dad35a1d2e9d007b387670758eb0674ba7430f662eb133983ad1d680
  decide +kernel

theorem pass_llrlllllrrl : extended.l.l.r.l.l.l.l.l.r.r.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.l pass_llrlllllrrll pass_llrlllllrrlr

theorem pass_llrlllllrrrlllllll : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1ad35a399c9cce439ba471ba31b8e37186ace9d0e9d13636ad46b4d68e9d070d74e874e89b1b56a356a74e8380
  decide +kernel

theorem pass_llrlllllrrrllllllrlllll : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.l.l.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1ba3398dc6730dd3a271b5ad35a0e1b4e36d51c0dd3a19b1d58eb438733639d1c1d69ad1d274a6c3aaad80
  decide +kernel

theorem pass_llrlllllrrrllllllrllllrl : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.l.l.r.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x6cfa3d06367a5c8c367c7831b3cb183ad6c761ad3b0789875caa0
  decide +kernel

theorem pass_llrlllllrrrllllllrllllrr : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.l.l.r.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1db1c6e383d2e90dad35a1b33663666cc6ccd980d9d8eccd980ee38dc707a5d21b56a359ac6cce63667301b39d6603b3619b61b3760766c336c366ec074e8ad3666cc76278f09ba7443569b2cada06b4d79c30d69ae609cb93968d9cc6ce60d66ce1acd9c11b638db1c359cb1c7356687336c1b339a383b1c76386b54f30c35a6b47339399a1bb0e3663671b30d9c734e1acd80764cda366e0d9b1ad83a6ad18e9ad14e5a6b46cd8ec1acd98d9ac236c59ca74ac6acd58d9967280
  decide +kernel

theorem pass_llrlllllrrrllllllrllllr : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.l.l.r.l.l.l.l.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.l.l.r.l.l.l.l.r pass_llrlllllrrrllllllrllllrl pass_llrlllllrrrllllllrllllrr

theorem pass_llrlllllrrrllllllrllll : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.l.l.r.l.l.l.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.l.l.r.l.l.l.l pass_llrlllllrrrllllllrlllll pass_llrlllllrrrllllllrllllr

theorem pass_llrlllllrrrllllllrlllr : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.l.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1ad39c7386b4d6c35a6b607d1e81ab35a6b43b1d8758eb00d69ce39c35a6b61ad35b03e8f40d6b4d6874e8ec7600f9c568f38ad0ae9d147ce2b47568574e8a0eb475a1359b8e1acd98758eb075a3ad08
  decide +kernel

theorem pass_llrlllllrrrllllllrlll : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.l.l.r.l.l.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.l.l.r.l.l.l pass_llrlllllrrrllllllrllll pass_llrlllllrrrllllllrlllr

theorem pass_llrlllllrrrllllllrllrll : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1b6ad438dc636d8678c36b4d689c6d5a9ad35a0e1b5a6b44e36cd69ad07035a7474e866c6b5a6b43ad0d86ba7433636ad475a1b075c9ad1d3a1d63a26c3ad35a3a743a744d80
  decide +kernel

theorem pass_llrlllllrrrllllllrllrlrl : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x7358e3c4cd768f418d69a6da5d2358359bd1e831b3d2e9183bd1e8335b1d86b63b075a3ad061fa266b63b0d6c760eb475a0c0
  decide +kernel

theorem pass_llrlllllrrrllllllrllrlrrll : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x766c336cc366ead40ecd866d61b375603b1d8569b38d9c3b31d983c784d74e88763a2b4d9c6ce1d98eb078f09ba7440d69af8f061ad35f1c304e67273391b398d9cc1acd9c359b38236c71b6386b4e66c73360ece8d9d039ab535a6b40eb466d6b4d680d69ccd8e66c1e7461cd5a9ad35a0758cdb5601d8e3b1c36738e70ec760c6ceb38d6707c41ae71ce198d9e58c06b4d68e67273390dd9b071b386ecc38d986e9d138e6b358e9d070dd29c73564e00
  decide +kernel

theorem pass_llrlllllrrrllllllrllrlrrlrl : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1b638db1c35a7336399b07671b3a07356a6b4d681d68cdb35a6b406b4e66c73360ece8d9d039ab535a6b40eb466d9ad35a00ec71d8e1b39c738763b0636759c6b383e3c036738e70ec760c6ceb38d6707c7800d69ad1cce4e6721bb360e3670dd9b071b3835d3a271cd66b1d3a0e1ae9d138e6b358e9d0700
  decide +kernel

theorem pass_llrlllllrrrllllllrllrlrrlrr : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1d9b0cdb30d9bab503b3619b661b3756a03a74569b33670f31e60f1e1374e8874ec2b4d9c6ce1e63b3078f09ba7440d69af8f061ad35f1e0c1399c9cce46ce6367306b3670d66ce08
  decide +kernel

theorem pass_llrlllllrrrllllllrllrlrrlr : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.r.r.l.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.r.r.l.r pass_llrlllllrrrllllllrllrlrrlrl pass_llrlllllrrrllllllrllrlrrlrr

theorem pass_llrlllllrrrllllllrllrlrrl : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.r.r.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.r.r.l pass_llrlllllrrrllllllrllrlrrll pass_llrlllllrrrllllllrllrlrrlr

theorem pass_llrlllllrrrllllllrllrlrrr : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x6cdb1b1b6360e66c6cd1b34d9c35a703566b4d686ce3670d9c6ce1b38d9c036c6b961d5a8ece36700db638db1c1b2ce97486cd69ad0d9c6cc6ce3670d99b301ce3ab1d9c6ce00
  decide +kernel

theorem pass_llrlllllrrrllllllrllrlrr : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.r.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.r.r pass_llrlllllrrrllllllrllrlrrl pass_llrlllllrrrllllllrllrlrrr

theorem pass_llrlllllrrrllllllrllrlr : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.r pass_llrlllllrrrllllllrllrlrl pass_llrlllllrrrllllllrllrlrr

theorem pass_llrlllllrrrllllllrllrl : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.l.l.r.l.l.r.l pass_llrlllllrrrllllllrllrll pass_llrlllllrrrllllllrllrlr

theorem pass_llrlllllrrrllllllrllrr : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.l.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x6b4d9b1b386b4d6c35a6b60763b0eb47681ad35a35c9ad0ec761d63ac035a6ce39c35a6b61ad35b03b17a3d035a6b46b4d68763b0eb1d600f9c568f38ad0aec76147ce2b479c5685763a283ad1d684d66d8e1acdc70758eb075a3ad08
  decide +kernel

theorem pass_llrlllllrrrllllllrllr : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.l.l.r.l.l.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.l.l.r.l.l.r pass_llrlllllrrrllllllrllrl pass_llrlllllrrrllllllrllrr

theorem pass_llrlllllrrrllllllrll : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.l.l.r.l.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.l.l.r.l.l pass_llrlllllrrrllllllrlll pass_llrlllllrrrllllllrllr

theorem pass_llrlllllrrrllllllrlrl : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1ad35a3a743363718d74e866c730d9b1cd39e701b363673ce00d66cd8735875a3b40e5a6b473398e67306b358d6b0eb1d60399ac7586cd8e36c706b8b4d6c69ad06ad4e5a72d0d69b338d9980
  decide +kernel

theorem pass_llrlllllrrrllllllrlrr : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x6b935c8ec760d3636d5870d69ad1d8e866c6da30d9cc735a6b474e83b1f1e01b398e6b4ce91d3e38035a6b9c3361ad399b07a55a3ad0399c9cce46cce63667306b358d66b0eb47580dc66cc733661b566b4d43636d1c36b46c6cc1b58cd8e670e66c6b0d69a9acd8e46c731ad368dc1accd8d6c06b4d68e67273390d9727338d8e671b00
  decide +kernel

theorem pass_llrlllllrrrllllllrlr : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.l.l.r.l.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.l.l.r.l.r pass_llrlllllrrrllllllrlrl pass_llrlllllrrrllllllrlrr

theorem pass_llrlllllrrrllllllrl : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.l.l.r.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.l.l.r.l pass_llrlllllrrrllllllrll pass_llrlllllrrrllllllrlr

theorem pass_llrlllllrrrllllllrrlll : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.l.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1cce4e67236da866e31b6ad438dc60ec7666cc1c7338763b335838e6706b4d68e67273390db619b8c6db0cdc61cd69ad1d3a0e39b35a6b41c39ad35a31c7366ac380db5a6b40d5a9cb4e5a1b338e670db561c6e31b638d981bb035a6b47339399c86e33718dc66cc39a9c736386ce3606dad3506ad4e5a6a3999b26b2c374039ab53969cb40
  decide +kernel
