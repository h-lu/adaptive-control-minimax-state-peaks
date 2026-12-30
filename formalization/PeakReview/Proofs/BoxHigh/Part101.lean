module

public import PeakReview.Proofs.BoxHigh.Part100

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7714 leaves, numbered 782585 through 790298 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1ef43c0f8e1e33770770e6707cc3a769b003e61d35cdf1c0de8039e86e1e364d968e9ae1db0dc41d8d935c72378770dc60d5cb3581d3d0f1b88de61e635b680d5b8ce4e9437169a9ccd8d9367319c8741ccddc1e6399b07a3766c03761d35b41cdd9c06e334d9635b1b49b38e39039bb8f01cf41ad9b0d9b1c399e1d46d623b8e1e38dac1ccd69cd839a7361b01da6c3671c3c71b5a1b5a30f31ccd6d06b9a7360e69b86d03966a6da334d9600
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.r.r pass_llllrrrrrrllrlrrrrrllllllrrlrrlrrl pass_llllrrrrrrllrlrrrrrllllllrrlrrlrrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.r pass_llllrrrrrrllrlrrrrrllllllrrlrrlrl pass_llllrrrrrrllrlrrrrrllllllrrlrrlrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.l pass_llllrrrrrrllrlrrrrrllllllrrlrrll pass_llllrrrrrrllrlrrrrrllllllrrlrrlr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1ef983c0fd0f078e3a6b9be381bd01e6e86e0de1e1e635cd8e6e035cdd839e81cdd8370e69b2c7635371c80dde1e0771e0f1c6f0ee1b30dd874d6d0006ee383e31ccde61e635cdd9c0e6e807a37c6000
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrrrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x771c3c71bb3c0f8e1e335a7340de61d3cd8dc00e66f30e9ae6c73d00e6f8e01e8de71b80e6f30399b3639b073639b0d6b41cd8dc3669b360d9a6cd86d0771e0dc71b36366c0f1c6cf1c8f1ce06cf1a39b835a6b35800
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrrrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x6b9bb8e073d039be306e1d9b0d9c70f1c6d686b68c3cc7335b41ae69ce0e69b86d00e7a1e1f18e66ae6c0d6b9b0734e70ea0de71b81dc70f1c6cd3673401e635cd39b03cd8dc1ce370d5b340ddc707c6399b3639b00d9a7361d1b49b668b46e3c35a6cd0d69b3470d9b1cd86d686b5a300
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.r.r.l.l.l pass_llllrrrrrrllrlrrrrrllllllrrlrrrrllll pass_llllrrrrrrllrlrrrrrllllllrrlrrrrlllr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x6f71e03ec0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.r.r.l.l pass_llllrrrrrrllrlrrrrrllllllrrlrrrrlll pass_llllrrrrrrllrlrrrrrllllllrrlrrrrllr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x7d1d3cde60dc06f980
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.r.r.l pass_llllrrrrrrllrlrrrrrllllllrrlrrrrll pass_llllrrrrrrllrlrrrrrllllllrrlrrrrlr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x7f8e0f31add874d6d07379c00f47cf43c00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.r.r pass_llllrrrrrrllrlrrrrrllllllrrlrrrrl pass_llllrrrrrrllrlrrrrrllllllrrlrrrrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.r pass_llllrrrrrrllrlrrrrrllllllrrlrrrl pass_llllrrrrrrllrlrrrrrllllllrrlrrrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.r pass_llllrrrrrrllrlrrrrrllllllrrlrrl pass_llllrrrrrrllrlrrrrrllllllrrlrrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.r pass_llllrrrrrrllrlrrrrrllllllrrlrl pass_llllrrrrrrllrlrrrrrllllllrrlrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l pass_llllrrrrrrllrlrrrrrllllllrrll pass_llllrrrrrrllrlrrrrrllllllrrlr

theorem pass_llllrrrrrrllrlrrrrrllllllrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1d52ae55ae8d6c4d717219e952754a7c6399ab9a0d6b9a1cd39c383a79c6e0771c371c6cd3673403a59a736370ecd0d5b344d5b345d4835a7361c6c9d4b1ce3c35a6cd0d66cd1c366c6ce61d686d6887950d6e19d49d4a733669e360d9b1cd8750e69ce1d46ada6a21e546ad5b3945c9ca21e546ad5cb351727289b6d9a2d345c9ca2e438
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1b6da68b4d169a8
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1e69ce0e6c6f0750e66e1d46ad9a23b8e1e38d9b46ec3a6b8073366d1e3780de1cd1cddc06abc789e2d00e55b4d37878e43a3cb344eb345a0d5cd345d49ca6f0f1b23d1bae03956ba3cc4e960dc5d2729ad6e0e69b8750d9e1d1d988750d5a6a75c39c7439c7479a21d46f345a6a21d50
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1f8c3cc6b9a736037cf0f00f1c76686ad9b09ab9a2ea46b9b1cde039b1cf41aaf1b26cb40e6c6e1ab9a6c1b93537a1e3c43a80d6cd3e1cc1e3723d1bc0dab4d41cd8e6f03b34355e37139611e6ec1b839f306e1d70e71c366748e9ae69ce0799b8371e1d40371e1e3535748dd70770e674074d6d83e1af08df1c1e635ae6c03a55ce3a8d5cd137345a01d52ae72729e6399d0d746b621e546ad7345d49ca26dc5a68b40
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.r.l.r.r.l pass_llllrrrrrrllrlrrrrrllllllrrrlrrll pass_llllrrrrrrllrlrrrrrllllllrrrlrrlr

theorem pass_llllrrrrrrllrlrrrrrllllllrrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x6cf70770dc703cb3435b8e8ec4e96135b33a4e945d48
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.r.l.r.r pass_llllrrrrrrllrlrrrrrllllllrrrlrrl pass_llllrrrrrrllrlrrrrrllllllrrrlrrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.r.l.r pass_llllrrrrrrllrlrrrrrllllllrrrlrl pass_llllrrrrrrllrlrrrrrllllllrrrlrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.r.l pass_llllrrrrrrllrlrrrrrllllllrrrll pass_llllrrrrrrllrlrrrrrllllllrrrlr

theorem pass_llllrrrrrrllrlrrrrrllllllrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x6ad5b58b3945d2728
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrrrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.r.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x6b4e59b0e364ea58d99a6cb1d8d939c71c86b35a1acd68e1cb358db19a6cb0eb0dac43ca8
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrrrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.r.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x7d0e3c7272c74d70ee1b8839e391f0ec6c86ae59a0fa1e391f30f31aec06adc5c9d2872cd399b1b26b62e43835ee0f31ccd83d1bb3807b0e9ad839bb380d99a6cb1d8d93671c72073771c0de835ad86cd8e1b3c3a8dac47c70f19b68399b34e6c1b4e6c3603b361b38e1b8e36b0dac61e6399b6835b4e706d370d81cb3536d19a6cb00f2a59a6e334d9635b1b26cd8e390eb0d5ad1355b5a334e517520
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.r.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.r.r.l.r.l.l pass_llllrrrrrrllrlrrrrrllllllrrrrlrlll pass_llllrrrrrrllrlrrrrrllllllrrrrlrllr

theorem pass_llllrrrrrrllrlrrrrrllllllrrrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1ee0ee3ec0738da6cd603f870798d74cf1c8f876358039b86b5a1ada386cd366cb0ea36a47c3c366b1cd3560d9ac734d86d60e9a9e391bc3b1b306b4e59ac1ad3966b0d80d9b61b8e1b36c36a36a47336c7360e6d86d60e78e47c3a6b06b4e59ac1ad3966b0d81cb34dac669b2c0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.r.r.l.r.l pass_llllrrrrrrllrlrrrrrllllllrrrrlrll pass_llllrrrrrrllrlrrrrrllllllrrrrlrlr

theorem pass_llllrrrrrrllrlrrrrrllllllrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x6cf8770d9d80d78b939439a7639371721c35b8e8db136c5c867a548
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.r.r.l.r pass_llllrrrrrrllrlrrrrrllllllrrrrlrl pass_llllrrrrrrllrlrrrrrllllllrrrrlrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.r.r.l pass_llllrrrrrrllrlrrrrrllllllrrrrll pass_llllrrrrrrllrlrrrrrllllllrrrrlr

theorem pass_llllrrrrrrllrlrrrrrllllllrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1af1c9cb433ca93a94f387335b341ad734367361c1d3e398e6ec03cd8e781cde0dc369a76358dd201d4b3366c73707546ab67289ab726a2e41b39cd0e8eb44ea963c6e1cf606b34e69b2c1b358e69ab0da878d9365a3a78770dc60f2cc3572cd610f52a1ae6c33a93a94dc786ccd9b90734d8ddc1e3643ca86cd3c730ea8d6ae939443aa35ab719c9d28ba4e510
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x77e03b3c7386e3c40ecf1b878f106cf70770dc740de2d340f31e9db1ce681e6c7360dc6f606ab67281ef0fa03bd0f07d0e3b1b26b8e46f0ee1b8c007e69b81e6783c786d9a07e383e31ccde1cd1e8de003fc1e07e1c399cd34fc1e36407cc3a7d1bad81cde6006e3e0d5b9350d9a78d63574870d5b368679523c71bd0f1e2379874d6e601bb83b873383d874ecd80dc5a69ccd8d935b19c81bb0e9ae0e6f380e599ec35e135c5d20d7476274b1d9e0dc71b5a0f19e686ae6c21ea5400
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.r.r.r pass_llllrrrrrrllrlrrrrrllllllrrrrrl pass_llllrrrrrrllrlrrrrrllllllrrrrrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.r.r pass_llllrrrrrrllrlrrrrrllllllrrrrl pass_llllrrrrrrllrlrrrrrllllllrrrrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.r pass_llllrrrrrrllrlrrrrrllllllrrrl pass_llllrrrrrrllrlrrrrrllllllrrrr

theorem pass_llllrrrrrrllrlrrrrrllllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r pass_llllrrrrrrllrlrrrrrllllllrrl pass_llllrrrrrrllrlrrrrrllllllrrr

theorem pass_llllrrrrrrllrlrrrrrllllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r pass_llllrrrrrrllrlrrrrrllllllrl pass_llllrrrrrrllrlrrrrrllllllrr

theorem pass_llllrrrrrrllrlrrrrrllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l pass_llllrrrrrrllrlrrrrrlllllll pass_llllrrrrrrllrlrrrrrllllllr

theorem pass_llllrrrrrrllrlrrrrrlllllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x758b4d3569b2ce5871b26ad68b90
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllllrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x6b3668e3936b19a3659cb1b368e3936a586d61b5a31ad3659cb0d8d90d66ad0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllllrlrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.r.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x6b35a38e4da963659cb1ab5a38e4da961b51b589ad3966b0d8d90
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllllrlrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.r.l.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x6f71e03f8e035b4e6c1b36c361cd8dc35ad0d5ad1c1e6c6e0dc786b35a0f1c6cd8d9b06cd8d9b0da80f386e361cf0d6b435b4707c78399b35a0e66cd8e6c1cd8e6c36a06cb396359ad1c726d4b03e3c1e38d9a6cd81ccd9cd1e3a60d9cd1e361ad359a0798d73639b03cde0dc1cdc370d9cb1d353c7201b34d9b0da36935a6b3471c8d9cd1cd86b4d9a1ad3668d86ce58ec6a78e435ad0d6b4606cd39b0da36935a6cd1c7239b1ce1ad36686b4d9a361b358d9e390d6b435ad1835a6cb3580
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllllrlrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.r.l.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x6f1d83e1d3ce036726cb1b368d9366d1c6c8399cb1d8e4dc6c6c86b35a0dce1b8e1cdb0dad0db461db1ce0e786b5a0dc786cd366b06cd366c3681cb358d6b4669b4b072cd635b4669b4b0dac0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllllrlrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.r.l.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.r.l.r.l.l.r.r pass_llllrrrrrrllrlrrrrrlllllrlrllrrl pass_llllrrrrrrllrlrrrrrlllllrlrllrrr

theorem pass_llllrrrrrrllrlrrrrrlllllrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.r.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.r.l.r.l.l.r pass_llllrrrrrrllrlrrrrrlllllrlrllrl pass_llllrrrrrrllrlrrrrrlllllrlrllrr

theorem pass_llllrrrrrrllrlrrrrrlllllrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.r.l.r.l.l pass_llllrrrrrrllrlrrrrrlllllrlrlll pass_llllrrrrrrllrlrrrrrlllllrlrllr
