module

public import PeakReview.Proofs.BoxHigh.Part026

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7860 leaves, numbered 210169 through 218028 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1d3c3b46e23761e70e6703569b4b3960e59a6e2cd961b0e71c6c9acda3391b356d0d9b4639b1b86d1b5886ad686b4e59a30de61d36b681cddc780738e3935b45a35b686b62734dc3636906b6364da6c6723b361b38e1e38da8db44356ad079b1b8371e1b50dc66b4d9a1ad366c383e31cb5a7341b9a68e666b03659cb1ad3668e39365836b166cb1b34e68e364d599a1b5039669ad68b4d960d9672c6b4e59a38e4dad161b0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1ae731cd839b1ce1acd9a0e6ec1b86ce58f1c9ab41b4d58e99e390dac0f3c3706e3c366b1b39c81e38e99d8d91bb0f3873380de1dc3647b0e9d81ab4d9672c0356b45a6d4b1b39639a6b0d8da935a6cb351c720d69b3471c9ad68b46cd8d9e3436b435ad13966a6b4d961b1b486b5a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.l.l.r.l.r pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrllrlrl pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrllrlrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.l.l.r.l pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrllrll pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrllrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1de1e0f1c74f37839e80f3760dc1b8f0ec6a6b63646ec3ac733803771c1e635bb0e9b0e6e00396ee383c9add1ce873700f1be301bc8e79e8780e6e83c674eb60f331ccd83747381bce0e9ad60f1b836719c9b2c6b4d4d9a078dd0dc35b1b31acd1cd8d60ec6cc6b361cd8d86b35359b01e6e1e0e71c736358d9b035b3639b06cd8e70d9a6a00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrllrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1e635cdd839bcc03cdf1c0e7a073d0dc3ce1cce1ccda36d11d8d6d83b4dc1b3c3803771e07718f19bb3c0f8c73356b037473ac00dd874dc1cddc06cb396359c9b62c1ab3963c726e2d0da876c35c4d9e1b1b48f3873361ccd6734369cd1c0d69cb350d5a6d2ce587073798370ed1b89ce38d91e70e670d6b686cd8c0ee1b31ada3691d3b43b361b3c381ad3659cb03b1ada7341e6c6e0dc786d606ee30e9ad581ab68ce4da9639c71b46d26accd06d3638e4d6b168f19b46ad26b34d435ad00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrllrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x73d0dc3e38738de1dc39986ec3a6da01ccde61e635b4e681e8ddc6e00f46ecdc0737c701b368da4da6e1c723b4d86cf0e1b8f0dad0d5ad101e635cdd9c0e6f300f37c60e7073d0f0f8e1ccd6b41ad9a7360e6c7386d074dcd3983b31ccd5800
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrllrrrll pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrllrrrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x6b9bb8f01cde6039bcc1bc1e71b8371e1ad366c0f1c73363678d906ce723c74c356b40f8e1ccd9b473606bd1d387376039bc1cdd81ace58f1c9b2c00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.l.l.r.r.r pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrllrrrl pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrllrrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.l.l.r.r pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrllrrl pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrllrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.l.l.r pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrllrl pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrllrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.l.l pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrlll pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrllr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x6e2cd96399c6c9b363390da8dad139669b52ce5871b23ad86cd8c6e3c36a36b11dc783c71b50e66b4e6c1cd39b0e06ad369672c1cb34db459b2c386b4d9b0e364d5ad168e6c7361ad686ad68c6cd6399b0d8da90d5ad0d672b460
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1e6f8e073d039e86e1d9e0e71c399ada1ada30f31ad6d06e69ce0e71b86d00dc78798d9b34e6c0d73639b0736370d66cd03a79b1b81de1e0f1c6cd8d9ce401d3cd8dc0ee3c1e38d69b36037c70798d9b368e6c039b1cd86c6d49ad3668e391b8f0d69b3435a6cd870d9b1b3986d61ad6880
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x733770798d6d07a3766c03d1ced81cde701ccce4da58ed1b626cf0e3640e6f8f01cde606b69cd0da6c70dc786d61ad688ee3c1e38dad078e3669b360d9a7361b01d9e0e71b0f1c6ad686b4e68e0f31b359b41ae6c7360e6c6e1b503966a6ad68b4da580
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.l.r.l.r pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrlrlrl pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrlrlrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.l.r.l pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrlrll pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrlrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1ccdf1c1e635b4e6c07a39e6c6e00f473cd3701cdf1c07336c35b44e69cd871b23b4e7073370d86e3c356b435a6cd180e6f8f01cde606b9b1cd839b1b86ad683786e1b35369b06cd8d9b43683bc3c1e38d9a6cd81e38d9e391bc3b1a83676351e3781ad3966a01dc783c71ad36683c71b363678d06cd8e6c36b40f31b366c73606bc6c7376039b86f06cd369ab00d66b46726d4b1b36366c36a36b13569b3961c6c80
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x6e3c3cc6b61d6d0d9b186ecd83b8f078e36a037687670e71c1bce0f31ad6d01b4b3963671c726da2c0df1c1f1c399b34e6c07b0e9e6c6e01b8f0da8dac4d69b361c6c8e66b4d9a1ad39b0e1cd8e6c35ad0d5ad181ccd6b4356d18e6c7361b1b5235cd39b0736370da1b8f0d69b3435a6cd87035a6cb3940
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.l.r.r.l pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrlrrll pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrlrrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x6f8e0f31af61d3cd8dc0737c7003d1cf37983700
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.l.r.r pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrlrrl pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrlrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.l.r pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrlrl pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrlrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.l pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrll pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1ad8ce4da963c71b46d89ad39b0e3643ad0d5ad18e55ab5a334da9619d235b4e686d39c38736370d6b4356b461e71b8371e1ab5a0f1c6cd366c1b36366c3681cb34dad166cb06cb396359ad19c9b58b0d86cd8d9b0da36a4d69b2cd471c8d9e351cdc1ad359a86b4d9cb0e1ce4d963b1b27338d90dad0d5ad10d69cb3435a72cd47036cb350
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x6ad7345c9d4a2e93a539c6e1b586b5a26cd366c38da478e3669b360d9a7361b0e731cd86b35686b4d9a381ab966a1ab4da59cb0e1ab59a2e4ea5366cb1e364d99c86d46d689cb34db166cb0e3643a8dad10
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrrlrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1e6c6f40de1e1b34d9b0371e1e3539c8dc7637106cf1c8de1d8d60d69cb340f8e1ce3678e46f0e9a0733761e635c1e8dd6c03d1bb41cde701b2cd963b1b26ce33900d69b3961c6c9ab568ce473368dc76364356b4359ab463659cb1b38e4d6c5a1b46d620
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrrlrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1e8de7a1b80e6f8e0399b3c68e6e073639bc0d69b3507377039e8369ca76364e671c83c726cb1d8d4ec6c86d681e6ec1bd037a1e1ce4d963a678d90371e1e635c3b61ad88dd7076783c71b01bb0ece1ce383798798d6d80e59a9b8cd369600
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrrlrrlll pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrrlrrllr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x733771e07c70e66cd8e6c06f30e9b9b1cdc00de61d35cd8e6c073771e01e38d5ad0d69cd1c39b1cd86d46d6235cd8e6c1cd8e70dac1cd8dc35a6cd60d9a6cd8700
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.r.l.r.r.l pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrrlrrll pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrrlrrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1bd0f0ee1cce86ba35cd11d3b4e703cd8dc1b8f0d5ad00e9ad6d079a6e0dc78741bb3c0f8e1ccd69cd01b62cd4e66e1c6c9acd68ce40dd9e076783c71d41bce0f31ae6c737801b62e4e53c71ab6686cd366d0e86cd3c6c3a3b3441e38ea356cd84d5cd85d48e66cd8e6c1cd8e6c36b41cd8e7a0d5b3658366a734d61c0f58b340
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.r.l.r.r pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrrlrrl pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrrlrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.r.l.r pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrrlrl pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrrlrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.r.l pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrrll pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrrlr
