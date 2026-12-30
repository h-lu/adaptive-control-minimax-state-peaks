module

public import PeakReview.Proofs.BoxHigh.Part034

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7415 leaves, numbered 271625 through 279039 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrlrllrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.r.l.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x6e3c3cc6b686da7360e69b87073b4dc0ee3c1e38d5ad00dd9b0771e0f1c6d41be383cc6b69cd806b62cd96367871b49ad3668ce40df1c1e70d9b3639b01ec3a79b1b806e3c35ad0d66b44d9b1b361b1b52399b34d9b06cd8e6c36873639c35a6cd0d69b361c07335a6cd0da7361c39b1cd86d686ad688f3639b0736370d6b41b8e3669b360d9b1b361b0395a6d62ce580
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrlrllrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.r.l.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1cde7037a0f1b49b38ce475c39c6399b51b6883b1b27338d91e635b0eb61b36306b4e59a0f31ad6d06e69cd839b1b86c1cf34dc0ee3c1e38d69b3406d62ce58da7361c6c9ab5a2d06cd8ce4da96371e1b46d626b4d9b0e390dac0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrlrllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.r.l.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.r.l.l.r.l.l.l pass_llllrrrrrrllrlrlrrlrlrrrrrrlrllrllll pass_llllrrrrrrllrlrlrrlrlrrrrrrlrllrlllr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrlrllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.r.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1bbd0f03b8f078e3766c1dc783c71b5a06f8e0f31ae69cd800df1c1e635e8e79b1b80e6f8c00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrlrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.r.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.r.l.l.r.l.l pass_llllrrrrrrllrlrlrrlrlrrrrrrlrllrlll pass_llllrrrrrrllrlrlrrlrlrrrrrrlrllrllr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrlrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1e3c3cc6bd1bad81cdf1c01e6ee3c0737980e7b06e1d9e0f1c6d0e71ad36686b4e6c383ce1b35a7341ae6c7360e6c6e1b5a006f3d83703b8f078e3a79b1b81e71b8371e1b34d9b01bb8f03e31ad9cd1e36000
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrlrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.r.l.l.r.l pass_llllrrrrrrllrlrlrrlrlrrrrrrlrllrll pass_llllrrrrrrllrlrlrrlrlrrrrrrlrllrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrlrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1e6f306f40dc787c70e66cd8d9cc0d6f0ec6a3d1bb01cde0e6ec0d66a6d36580e9e6e1cdd8079bce06f40de87876364e671c8f31ae1db0d6c400
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.r.l.l.r pass_llllrrrrrrllrlrlrrlrlrrrrrrlrllrl pass_llllrrrrrrllrlrlrrlrlrrrrrrlrllrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.r.l.l pass_llllrrrrrrllrlrlrrlrlrrrrrrlrlll pass_llllrrrrrrllrlrlrrlrlrrrrrrlrllr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x6f9c0dec0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.r.l pass_llllrrrrrrllrlrlrrlrlrrrrrrlrll pass_llllrrrrrrllrlrlrrlrlrrrrrrlrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x6e6ef43701e39f1e00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.r pass_llllrrrrrrllrlrlrrlrlrrrrrrlrl pass_llllrrrrrrllrlrlrrlrlrrrrrrlrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l pass_llllrrrrrrllrlrlrrlrlrrrrrrll pass_llllrrrrrrllrlrlrrlrlrrrrrrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrlllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x6ab59cad1727528
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrllllllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x798d734e6c0f363706e38d69b340ddc61d35ab03669cd871b26b35a3391ce38d5a8d69a98d59a6c839b1b86d46d626b4d9a38d91ccd69a8d69a70d66c6cc1ace59a0e5b34d1b34d361cb363661d8d9a359b06cb358d669ac1ab2d358d669ac36b03c6e86e1ad8d98d66c39b1b341d8d98d66c39b1cd0d66b1acd81cd8e68d9b0d66c6cd0d66c6cd1ad350356b45a6d2c6b358d66c3636a4d66a71c835a6cb351c726b5a2d1b34d6359b0dac356b13669a9b1b21b5a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrllllllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1e39365a3b1a9ad8da435ad0d5ab44d9672c6cd8ce4dad161b1b523a761d9c39c706f383a6b6072cd4d7169b2c1b2ce58e671c9acb436878cda8da4d666a3b1b31acd835a6b3435a6b3587035a6cb350
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrllllllrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.l.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x6cb39635c726b62d0da36b13569b4b3961c723b61ae278e363691e6399b0d6cd1b4d381ad3966a1ab4da59cb0e1ad39a38e4d658d9a6a6b3436b4356ad10
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrllllllrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.l.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x6b761d3b07376700e6ee0737981ab4da58ec6c9ce38e40e6f306f0766c3671c3c71b51b5a23e387336c1ad69cd839a738701e70e670d6b686d398c3a75b079b1b8371c6d40e59a6b68b36580f37983706e3c3cc6ce1adb0d6c474ed83ccc733601e33a769cc1e66399ab06e8e740ddc61d35ab078dd07338d8da4d599a35b1b31acd00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrllllllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.l.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.l.l.r.l.r.r pass_llllrrrrrrllrlrlrrlrlrrrrrrrllllllrlrrl pass_llllrrrrrrllrlrlrrlrlrrrrrrrllllllrlrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrllllllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.l.l.r.l.r pass_llllrrrrrrllrlrlrrlrlrrrrrrrllllllrlrl pass_llllrrrrrrllrlrlrrlrlrrrrrrrllllllrlrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrllllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.l.l.r.l pass_llllrrrrrrllrlrlrrlrlrrrrrrrllllllrll pass_llllrrrrrrllrlrlrrlrlrrrrrrrllllllrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrllllllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x738ce4e96366d1b626d39c38e43a8d6b44d5ab5a2d3a945d23b4d86cf0e1b8f0d6b4356b461f1c399ad68399b34e6c1cd8e6c3681cb34dac59b2c1b2ce5359b46726d4b0d86cd8e6c3636a4d69b35871c8e6c7386b4d9a1ad366c386d363668da8d5a90d5cad0d69cb351c0f2a355b52ce584
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrllllllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1cdc370d9a6d3560d9ac73361b43a678d91bc3b873306ae59a1ad3659cb0e0f1c74cf1c8de1dc3641b3b1b23d874f035a72cd41bb0ec6da0e6ecf00dc59b2c6b6369369b19c8359c9b62c768dc4e71c6c86d680e59a6b3568ce4da960da9672c6ad359cb0e39356b45a1d0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrllllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.l.l.r.r pass_llllrrrrrrllrlrlrrlrlrrrrrrrllllllrrl pass_llllrrrrrrllrlrlrrlrlrrrrrrrllllllrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrllllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.l.l.r pass_llllrrrrrrllrlrlrrlrlrrrrrrrllllllrl pass_llllrrrrrrllrlrlrrlrlrrrrrrrllllllrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.l.l pass_llllrrrrrrllrlrlrrlrlrrrrrrrlllllll pass_llllrrrrrrllrlrlrrlrlrrrrrrrllllllr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrlllllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1b8f0d69b360d9a6cd870d9b46e39875a1ab59a2396cd8e6c1b3639b0d5ad0738f0d9a6a3669a9b03956d68b3960d96729ad3668ce4d961c355b25d49a9ab363663668751b59a88f331ccd586b6366874da39b06accd4d9a359b1ac1ab34d4d668d66c6b0d69acd06b363668d9a6c359a6cd0d66c6cd1b40dab5a2d39436a59a9ad359b0e3935a5a18
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrlllllrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1ab4da59cb0e364d5ab45a39c71c9ab68b46cd6d0d6d139b1c6c6d21ad686b35689b52ce58d599a6b43636a435ad0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrlllllrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.l.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1acd5a2e4ea5369672c6d39b0e39356b1686d1b589ab4d966b0e390
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrlllllrllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.l.r.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x6e3c3cc6b5b41e69cd839c6e1b06f33703b8e1e335a6cd00dd9c1dc783c71b5a06f30e9ae69cc06b62d36a58dc786d1b526b4e68e39037c61d37363981e37606e3c359b3435a6cd1c366c7346d1ad48d6cd34734d361acd8d981cb669cd839a7361b0e6c71acd46b4d4e0f331ccd61ad8d983966a6b2d3580
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrlllllrllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.l.r.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x7379c0e7a0ed1b26cf0e391d9c39c70e66da1ada20ee1b273363691d8d6d0ed3986cf0e06b4e59a83cc6b67341ae6c7360e6c6e1b581cf363703b8f078e35a6cd806ad68b4da58e69cd86c6d49ad3668e3906d398e3935ad16371e1b586ad689b34d9b0d8da436b40
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrlllllrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.l.r.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.l.r.l.l.r.r.r pass_llllrrrrrrllrlrlrrlrlrrrrrrrlllllrllrrrl pass_llllrrrrrrllrlrlrrlrlrrrrrrrlllllrllrrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrlllllrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.l.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.l.r.l.l.r.r pass_llllrrrrrrllrlrlrrlrlrrrrrrrlllllrllrrl pass_llllrrrrrrllrlrlrrlrlrrrrrrrlllllrllrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrlllllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.l.r.l.l.r pass_llllrrrrrrllrlrlrrlrlrrrrrrrlllllrllrl pass_llllrrrrrrllrlrlrrlrlrrrrrrrlllllrllrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrlllllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.l.r.l.l pass_llllrrrrrrllrlrlrrlrlrrrrrrrlllllrlll pass_llllrrrrrrllrlrlrrlrlrrrrrrrlllllrllr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrlllllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1ab66e42ea93ca94dd87635c1e8ddb01cacd969b4b06ace58f1c9b8b43a1e8db137168ecf0738d87335ad0d69cd1c0f2a355b4b39610ea8db58b3944daae69cd871d689d9a2c2ea4ea5168
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrlllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.l.r.l pass_llllrrrrrrllrlrlrrlrlrrrrrrrlllllrll pass_llllrrrrrrllrlrlrrlrlrrrrrrrlllllrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrlllllrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.l.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1e6c7360e71b86ad68371c6cd6366c1b36366c36a0f8c72d9b1cd06e69c8e699ab036b459b2c6cd3668e364d599a0d69b346726d62c6cd8e68da8da935666a1b5a0d9b1ce1ad351ad35386acd8d91ccd8d9a359b072b4d66b06cb35359a6b0e0e7587635a1e8dc1acd8d98d668d66c6b06cd8d98d66c366c6b4359a6b3607363668e69b0d66c6cd0d66c6cd1acd40
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrlllllrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.l.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x79be306e0e7a1e1dc783c66b4d9b035b3639b073639c35ad03a6e6c6c1d98f19ab00f19d37363703b8c78cd5837473a06f8c3a6e5a0f1ba0e71e1b34d46cd35361ab363661ad8d9a359b00f26b7473a1cdc079e1e0dc67363668d9b00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrrrlllllrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.l.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.l.l.r.r.l.l.l pass_llllrrrrrrllrlrlrrlrlrrrrrrrlllllrrllll pass_llllrrrrrrllrlrlrrlrlrrrrrrrlllllrrlllr
