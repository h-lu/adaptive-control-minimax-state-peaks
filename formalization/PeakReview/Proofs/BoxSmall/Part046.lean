module

public import PeakReview.Proofs.BoxSmall.Part045

/-! Appendix B, small tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7960 leaves, numbered 356371 through 364330 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.SmallProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x7a2cceb475a1d68eb418ea5d274ba466b4ec3a70e9d873a0cd69ad1ae4d6874bb10e59cb1ad1ab535a6a365b26ce390396699ad3535a6b4361b335b1b3603a747a1e899acd98d9ac3ac75831b34d3666c6c9b38d8d9c1ace3939c7206ad9b1d8758f06356cb396396680e9ad789874ea1ea3d00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrllrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1ad3d1666b366366b0eb475a0c35a6b9b1e1e8f060ebad1e87a3d061d78f0cc0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrllrrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.l.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x7c787899d3a3a7430d69ab660eae9d1d8f061d6cc0cecc6b3661d98ecc18e59b1a6acd58d9b06b66c1b335a6c3b06b4cd5a9b38d91af10d6b4d6835b396347981d3b30e9d0e9d4721b33663666cc39ba471b68c73638dc60d9c73386ce36706b4d699b0d69b33600e9ad874d6c1d6c3d066b366359b30ecc7660c798e8ec4ecc74748e9668d99b31b3361cce3663671b306b3670d66c35a6cd86b4ec00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrllrrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.l.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1ab4d5a9ad31b1b0d69ad3360d69cd8ce71e0ce686b4d699cc0eb47a1e8f40d69ad1ad98d730763b0eb1d60369b46e1b361b370ec1ad8d68e6b60d6e0d99cd87606b663b0d6c7435b1e61d3a06b4d68e5c9cb90d99cc6cce46ccd98d99b300d69b3361ad366c1ad35730d69ad81e8b1ad35a35cc6b90e9d1d63b01ad8e3b1c35b1e1d88e9749d2c35a6b472d39686ccd359a3666cc6b3600
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrllrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.l.r.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.l.r.r.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrllrrllrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrllrrllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrllrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.l.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.l.r.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrllrrlll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrllrrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrllrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x6ba7669874ea1d3a8f418f4b3635835b34c7660d7a3d0f44c7669a1d4ea0f458
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.l.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrllrrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrllrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1d68f43c7a0ceb475a1d8eb418
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrllrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrllrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrllrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrllllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1cb34cd59ad31e2c3666d3672c0d666b4d1e6d0359ad33b1e0d1ad9b1cb3606b598ecd80e9d47a1e8f40dc71b6c31b38db461b4e36acd5a870d9c6d6c381ad35a66c35a6b360eccd86cd6c03b871d2798ba474b361b8ce6399b0db471b386ce39c0d9b1b1b361b363b06b4d39b0d6c399cc7600d6cc761d89d63a3a46b1b38d98d9c6cc3671b6386ce367035a6b61ad35b06d35b0e9ad806b4d8e66c6c9b38e36706b638e4ec71d880
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlllllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x1ad8d9a36cd0da6d83669b61ad83672c69ce97621b339ad06d339b0d6d80d6c6b69874f3074eb4c3a750397272e473398e67306ccd98d99b30d66d3361acd99c035b1c789d8e3c474b3a586b4d68e67273343666c6ccd86e38d9c3671b00d9b1e1d8e1ae63b0ec7074e8e4d872d3968e6731cce60d66cc6b3661acd9c359b38072cd8d6356a6b4d46cb935c71c80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.l.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.l.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrllllll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlllllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrllllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x1b399cc73361d8e398f1c73036d836ad4d9c6c878371ccd8d93671b1ce381bb07366c3c0dc766c38f1c36c71ce0ece5c86db0763c1b5a36d839c06d69ad1cb4d681b9c71c9b8e3c7036cd69ad01b36c8d9c6e1b8e1b4db0f0d6c7036b4d4d69ad03672ce586d9ab500
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlllll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrllllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x74d9bb0f0f13d871e20dd683733966c1d839bd871c9e2e41eb06d9ad0f035d98b3a58d1d475989e966c63a3b310
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrllll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x6b4d68e9ad0ec76136366d46ccf18d99e30d9c6d9b0e1b38db1c06dab5035a6b46b4d68763b09b1b356b436678c6cce61b38d9c3671b380db5603b1d8763b066c6ad4d96ce0d9c6e9d18e1b38e6c706b4db1b835a6b63700e6b4d68d726b901d8e8ec760cd8e5a72d1ccd8e66c1b38e670d9c6ce0d69b3361ad366c0735a6b46b935c803d99b0ecd83b3361d6c0cf31e61e63cc187ad875b075b0eb419e63c8f31e60c1eb475a1d68eb419d63ac3ac75830f5a3d0f47a0ceb1d61d63ac180
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1ad3c73878f0768ed08dcb3961b3639b474db3606b636d681b639d9836c6da00d99cd8d9b839c73703d1e846cd6397272f1c1ad8ec3b1d0d6c761d3a00d9f0cc758e71b8e74369d8366e1cec01b3c761e3c18d672f13788e9d98749d3a300ebd47a1e8f061d7a2cc1d6b0f40
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrllrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlrllllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.r.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1b34db1b2ce5c835b60d6cd68760d99b36397278b90766b06b69ad0ec0d72ce58d68751d6627a59b1a3a3b310dc678c6e33986d5a9ad350e36b470db3561c6e381ab5356a356a6ce364370da6d1b0d6c6cd86e1b8d836669b26ccd8d9c1b38e4e71ce0736b4e81ad8d6c36d81b2ce58d9a39b60d9b1b600
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlrlllllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.r.l.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x6e38db61c371c6db0e0dd3a271cd69ad1ae4d68386e9d138dad35a35a6b41c0d69ad35a35a6b434d86b4d699ad3a19b07ac758758eb066c3d8ec3b1e0cd80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlrlllllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.r.l.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x6ce70d9b8366e1b3703d1e1e88d69ad1ad35a1d8ec3ac760397272e474b3a586cd69a8d99b1ccd86ce39c3671b00d9c738738e7069ad3535a6b43b1d8763c06cd8d6366ac6ce393671c80e6e1cf0738e7069ae4d7236731b3983ac7611e2e4e5c8e9668e5a72d1ccd8e66c1b38d9c35c7835b1ad86b4f00738f0f1335a6b46cd8d9b078f08d69a6ad4d9c6c8d671c9d38e4035a6ae9ad1ce1ce8f41874d78cd3075e8f43d130ed40
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlrlllllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.r.l.l.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.r.l.l.l.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlrlllllrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlrlllllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlrlllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.r.l.l.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.r.l.l.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlrllllll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlrlllllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlrllllrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.r.l.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1bb0cf18dc678c36b4d4d69ad071b66b4d68386d5a9ad35a0e36cd587035a6b472d396872e4e5c8d99b31b336606e1b35a6a35a6a6ccd364361ad35a35a6b435a6b46b366359b0370d9ab1b36586c1b3398d99c8d99b8c6ccdc60d99cce1acd9c1ad3666c35a6cd80e6cd69ad03969ad1b3363666c1b336399c3671b86ce381cdab50366726ccd1b33663666cc1acd9c359b0d66b61cd681cd6b4d681ab365b2365c9ce390db600
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlrllllrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.r.l.l.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1d2ce96358d9b46c6cd86cd8d6c1ad8d636d0d9b0d9a6d87606b63b0d6c760d6c761d3a035738e4ec71c8e59d2c0d99ad8e39c35b1c76383a5d274b07669b036699b396336ac6c356cd83666d31d8396699ab53669a8d86b69b41ab66c63ce03a7661d3a1d3a8f406bb172762e91b341acd731d87627663a3b11b343ad340
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlrllllrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.r.l.l.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x6f1c789e2e43673398e66c3b1c731ce3980ec6d5a9b2e40d9b361b399b1b2733636701cdad80f8b939721b3b1c7387638e7079c3b839e0ed1da1ce01d8db38e4f1c73806cd68e6c6ce36371c366e1e1ad8e039ce59cb00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlrllllrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.r.l.l.l.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.r.l.l.l.l.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlrllllrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlrllllrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlrllllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.r.l.l.l.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.l.r.l.l.l.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlrllllrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrlrllllrlr
