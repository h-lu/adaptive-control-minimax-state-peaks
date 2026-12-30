module

public import PeakReview.Proofs.BoxExtended.Part027

/-! Appendix B, extended tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7896 leaves, numbered 216734 through 224629 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.ExtendedProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrlllllrrrlllrllrllr : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x6b56366731ccd1b38d98d99cc0db0e4d9acd8e669ad071a35a6a6b4d686ccda70d99b30d66b1acd606d748731ab35a6a366731cce61acd6366b036c39835b1d876386b635b0d6c6b606a6ad4d69ad0d69ad11ac72d39c7383369a8e1b36399b0d69ae0356a72ce586ccb653596b20d9c6e8c6ccd9872db270e5b5381b366c366b835c6b46cd681b635a6a74e80
  decide +kernel

theorem pass_llrlllllrrrlllrllrll : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.l.l.r.l.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.l.l.r.l.l pass_llrlllllrrrlllrllrlll pass_llrlllllrrrlllrllrllr

theorem pass_llrlllllrrrlllrllrlr : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1b6a38d98d99cc366cd3669ac1c6b1b5ac38d60e6736a1ad86b63c1caec71c8e36a9ab4d69a838e99cda8436ac6b4d4e56a0e669ac6cce6399a1ce3935b1e1e381b6a8399a6b1b8cd8e66878e3935b1788736ac1acd66c372c360
  decide +kernel

theorem pass_llrlllllrrrlllrllrl : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.l.l.r.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.l.l.r.l pass_llrlllllrrrlllrllrll pass_llrlllllrrrlllrllrlr

theorem pass_llrlllllrrrlllrllrr : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x6d5a9cb4d6838db5618dad58678c39cb4e5a3997321c6d69a9ad35a0e1cd69a9cae50e36b5a6a1c0
  decide +kernel

theorem pass_llrlllllrrrlllrllr : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.l.l.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.l.l.r pass_llrlllllrrrlllrllrl pass_llrlllllrrrlllrllrr

theorem pass_llrlllllrrrlllrll : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.l.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.l.l pass_llrlllllrrrlllrlll pass_llrlllllrrrlllrllr

theorem pass_llrlllllrrrlllrlrl : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1ad3535a6b43666cc6ccd91acd98d66cc0
  decide +kernel

theorem pass_llrlllllrrrlllrlrrll : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1ad3a74569ad3535a6b4359b31b3661d63ac0db06ad366b4c6cd8d68ec7606c1e9d1d3a19b0f4e8e9d0cd81eb478574a8f8ab509ae4d68f31d0eb1d610d69acd9b38e9c1c359b6383b3361d9b03ad1d684d69ad1d3a1d3a20
  decide +kernel

theorem pass_llrlllllrrrlllrlrrlrl : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1da70ece0eb1d60eb475a13a5d274e88db471b31b33986b97238dad61c3671b8c1ad8d6c35b1c35a6cd86b4d6c06b56a35a6a6b4d680
  decide +kernel

theorem pass_llrlllllrrrlllrlrrlrr : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x7a6b474e8763b09b43acec71360eb475a0eb475a13c9d1d3a1d63a2366ad46cd8d9c3666cc6cd81b686cd69b3360e1b4e669b34d838db51c1ad353a743b31d61d63b036c35ab1b3363668d99b31b33606da0d6763a3b1c1b1b359a6cd358381d3a3a70f47a0cd69a9d3a1d388e574e3919ad58d669ad3580d7899ace51cce6d40d69d8e8e9c3a6b61ce8335a6a6b4e86b4da3a7406b4e573899ace5806b4d4e5a6b43666c9b3391acd98d6c80
  decide +kernel

theorem pass_llrlllllrrrlllrlrrlr : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.l.r.r.l.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.l.r.r.l.r pass_llrlllllrrrlllrlrrlrl pass_llrlllllrrrlllrlrrlrr

theorem pass_llrlllllrrrlllrlrrl : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.l.r.r.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.l.r.r.l pass_llrlllllrrrlllrlrrll pass_llrlllllrrrlllrlrrlr

theorem pass_llrlllllrrrlllrlrrr : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1b399cc733986ce6367303b0e72e4e5a399c9cb9070d9cce4d68d731ae41c6d69a9cb4d683835d3a1d8ec26c6d5a8e6731cce46cce63667303b06e93b1d13636c73393968e6731cce60780
  decide +kernel

theorem pass_llrlllllrrrlllrlrr : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.l.r.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.l.r.r pass_llrlllllrrrlllrlrrl pass_llrlllllrrrlllrlrrr

theorem pass_llrlllllrrrlllrlr : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.l.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.l.r pass_llrlllllrrrlllrlrl pass_llrlllllrrrlllrlrr

theorem pass_llrlllllrrrlllrl : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.l pass_llrlllllrrrlllrll pass_llrlllllrrrlllrlr

theorem pass_llrlllllrrrlllrrll : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x6d5a8db19c9b3391b566ad438dc636d19b20
  decide +kernel

theorem pass_llrlllllrrrlllrrlrllll : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x6ce36d39c1c3671b5cc38399b8f44e1cce74e27035c6bc6339b21b3a66d074cd8d9b0d9c6b40d59d3a1ae4d68d6a740
  decide +kernel

theorem pass_llrlllllrrrlllrrlrlllrl : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.l.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x72b94e667330da716cc9acd359a0
  decide +kernel

theorem pass_llrlllllrrrlllrrlrlllrrl : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.l.r.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1b33636c67390d99b61ccdb80d69ad1acd8e5966b039b474e84e67273391b358d99cc1b358d66b08d9b0d99b1b3706b635b06b363566c366c6cd81d3a3a74272d35a35c9ad0d66b1ad11ae0e5ce19b1acd66c3361ccd8dac66c0
  decide +kernel

theorem pass_llrlllllrrrlllrrlrlllrrr : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.l.r.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x6b4d68e5a6b436ce7071b6b0e1b5cc38dc706e7138dab4ea1c3738e9d071b5a6ad4380dab35a6a0e6356a6b4d686db0e366371c730db33a7071b5ad0e1b638dd181b5ab072397272d1cce4e6721b38d670d9c73a938366b46b35a06d69ad1ad35a06da31cb4d68e67272e43671b56a4e1b38dac9c1acd6359ac0dad3535a6b40dc60
  decide +kernel

theorem pass_llrlllllrrrlllrrlrlllrr : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.l.r.l.l.l.r.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.l.r.l.l.l.r.r pass_llrlllllrrrlllrrlrlllrrl pass_llrlllllrrrlllrrlrlllrrr

theorem pass_llrlllllrrrlllrrlrlllr : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.l.r.l.l.l.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.l.r.l.l.l.r pass_llrlllllrrrlllrrlrlllrl pass_llrlllllrrrlllrrlrlllrr

theorem pass_llrlllllrrrlllrrlrlll : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.l.r.l.l.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.l.r.l.l.l pass_llrlllllrrrlllrrlrllll pass_llrlllllrrrlllrrlrlllr

theorem pass_llrlllllrrrlllrrlrllrl : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x7339e89c399ce71e8383c66ce1e3359c0d9c6cd86ce3966b06cd66c372c370ec66c36b4746c733603a6a74e8793c8d6c6b580
  decide +kernel

theorem pass_llrlllllrrrlllrrlrllrr : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x6b4d68d69ad0d66ce1b38d9c1b358d66b036b4d68d69ad03c635a6b46b4e5a1bc4e36b49c3738f071b59ab4383671b386ce399c06d69a9ad35a0730d69ae46b4d686c6c6dab0e1ae4e5c8e5c9cce4366b46b3587a0dad35a236d8703d8667b0b1b58e361ad35a366c72cd60f60cd9ac733987b063a66c1ad359ac6b4d686f1e06c39c59b1b34d69ac3788d80e5729ccce661b38d3671a36726b340
  decide +kernel

theorem pass_llrlllllrrrlllrrlrllr : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.l.r.l.l.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.l.r.l.l.r pass_llrlllllrrrlllrrlrllrl pass_llrlllllrrrlllrrlrllrr

theorem pass_llrlllllrrrlllrrlrll : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.l.r.l.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.l.r.l.l pass_llrlllllrrrlllrrlrlll pass_llrlllllrrrlllrrlrllr

theorem pass_llrlllllrrrlllrrlrlrl : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x6cd99a6cd3660f0d639acd66871b38366ad46cce6399b0db1c6cc6e38e606da1c9b63669b31b3398e66c0f0d839727638e9c1d1ab356a359ac6ccd35a06c6b968cda6b359b0366c1ad8ec35b1d8366e1adc1b370d6c0e9d1d274ec3a740d69ad1cb4e5a1b3366366723666cc6ccd980d70ec71d386b70db0d6c706ba747486ad4d69a8e669ac6cce4e5a070356a6ad46ccd3968db196cc83719cc6ccd1b4e3718db61c6cc1adc35b0d6c70d66c6cdc1b368d6c06cd5a9cb4d680
  decide +kernel

theorem pass_llrlllllrrrlllrrlrlrrl : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x6ce3718d9c6cc3666d9cc386ce36d870366c6cdc1b368d6c1ae3719ce435a74cdb600dab1cb4d68d726b40
  decide +kernel

theorem pass_llrlllllrrrlllrrlrlrrrl : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.l.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x6ad4e5728db196e326d38b6c710
  decide +kernel

theorem pass_llrlllllrrrlllrrlrlrrrrl : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.l.r.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x6b63b0ec760d6c6b61ad8d6c0e9749d3a3a740e5a6b4733939686ccd98d99b30d66b1b33660370ec71d386b63b0db1d81ae9c7486b4d4e5a6b436669b3346ccd98d99c81c366c6cd61b36399cd06cd68d69b3607a74272e4e67235ac6b983acd611b386cd8d6e0d9b1ad8366c6cce61b36399b603a761d3a1e3a740e5a72d1cce4e6721b33663666cc3b1acd6035c0
  decide +kernel

theorem pass_llrlllllrrrlllrrlrlrrrrr : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.l.r.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1b39c6c73361b38e63671cc0ed0d366cd8d98d99b1ccd81d86c366ad46e38dc70dc71b383671b9386d8e36b5a1c06d59ab50726cd5a8dc71b31b38e61b638db470db1c6e380dad58390
  decide +kernel

theorem pass_llrlllllrrrlllrrlrlrrrr : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.l.r.l.r.r.r.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.l.r.l.r.r.r.r pass_llrlllllrrrlllrrlrlrrrrl pass_llrlllllrrrlllrrlrlrrrrr

theorem pass_llrlllllrrrlllrrlrlrrr : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.l.r.l.r.r.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.l.r.l.r.r.r pass_llrlllllrrrlllrrlrlrrrl pass_llrlllllrrrlllrrlrlrrrr

theorem pass_llrlllllrrrlllrrlrlrr : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.l.r.l.r.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.l.r.l.r.r pass_llrlllllrrrlllrrlrlrrl pass_llrlllllrrrlllrrlrlrrr

theorem pass_llrlllllrrrlllrrlrlr : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.l.r.l.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.l.r.l.r pass_llrlllllrrrlllrrlrlrl pass_llrlllllrrrlllrrlrlrr

theorem pass_llrlllllrrrlllrrlrl : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.l.r.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.l.r.l pass_llrlllllrrrlllrrlrll pass_llrlllllrrrlllrrlrlr

theorem pass_llrlllllrrrlllrrlrr : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1b56b472b9438db35a6a18dad35a3969cb41c6d9ab50c3672b94f1978c871cd69ad1ae4d720e1b395cb478cbc643c39ad35a35c9ae41c0
  decide +kernel

theorem pass_llrlllllrrrlllrrlr : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.l.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.l.r pass_llrlllllrrrlllrrlrl pass_llrlllllrrrlllrrlrr

theorem pass_llrlllllrrrlllrrl : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.l pass_llrlllllrrrlllrrll pass_llrlllllrrrlllrrlr

theorem pass_llrlllllrrrlllrrrl : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x6b4d68d69cb43671b6386d38db186cda70d66d380
  decide +kernel

theorem pass_llrlllllrrrlllrrrrll : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1b3d3a3d0cd86ce9ad1d3a1eb09bd1075a3e8b3607ad09e636730ec7983d610d69ad35a6b474d721d9c3b383b1d606e9d1d3a03d15a6b4d68d726b4359b6386b3670758eb036b4ce903d3c8f43361f27474e866c0fad0af451eb475a15d3a284d9cc6ce61e63cc1d63ac20
  decide +kernel

theorem pass_llrlllllrrrlllrrrrlrlll : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.r.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x72d3968e67273390d99b631b337186b36c70d66cc0
  decide +kernel

theorem pass_llrlllllrrrlllrrrrlrllrl : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.r.r.r.r.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1f42cf458ec761d8e86b4d6c35b1d81b3d1ce81ad35a35c9ad0d66cc6b361d98d66cc03d874ec1da3b6069d35a3a743b1d611d8e3935b1d8763a0dcb0d5a9ad35a1acd358d99b31acd00d69d6c35a6b60eb4766c0f47a1f03a6b91d3a1d63b30f601ad35b1ad86b63b06cd9b0d69ad81ce8e3d1e06b4d68d726b4366cc6b661d63a00
  decide +kernel
