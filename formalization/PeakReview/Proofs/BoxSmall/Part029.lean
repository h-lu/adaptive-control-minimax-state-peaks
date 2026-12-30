module

public import PeakReview.Proofs.BoxSmall.Part028

/-! Appendix B, small tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7885 leaves, numbered 223826 through 231710 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.SmallProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllllrlrrrrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.l.r.l.r.r.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1ad36699ab35a63435a6ad69835a6ae6c78763c1874d6b303d14d66cc6b3661ace66c359cce0758eb08d6b4d68761e70e86b672c6cd0f30ecd11d2e93a586e33663719b30e6cd871b8e1cd8e3670366c6ce1b3636706cd8e66c35b1ad803a7661d3a1d3a3d066b366359b30d66ce1acd9c0eb1e11d2ce9635a3666c6ccd86ce3663671c1ad8e35a70d69d874e00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllllrlrrrrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.l.r.l.r.r.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1b33635b1b1b60d9b1b3360d99cc72ce58cdab1b06b635a66d303ad87a1e8f40d726b46ccd98d99b307663ac3ac7580d9b8761ad8e1b3366c3b0ec70798e8ec4ecc747486b4d68e5c9cb43666cc6ccd86ccd98d99b300d6c6b61ad8ec1ad8d730e9d81e8b1ad35a3666cc6b3983ac758758ec078b93b163668d69a9cb4d46ccd8d93666c6ce00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllllrlrrrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.l.r.l.r.r.r.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.l.r.l.r.r.r.r.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllllrlrrrrlrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllllrlrrrrlrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllllrlrrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.l.r.l.r.r.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.l.r.l.r.r.r.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllllrlrrrrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllllrlrrrrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllllrlrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.l.r.l.r.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.l.r.l.r.r.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllllrlrrrrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllllrlrrrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllllrlrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.l.r.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x75a3ad0eb475a0ceb1d61d63ac18
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllllrlrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.l.r.l.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.l.r.l.r.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllllrlrrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllllrlrrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllllrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.l.r.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.l.r.l.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllllrlrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllllrlrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllllrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.l.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.l.r.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllllrlrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllllrlrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllllrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.l.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllllrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllllrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllllrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllllrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x6b4
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllllrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlllll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlllrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x6ccd98d99b30d99b631b33718359b386b3661dd3a19b0eccd80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlllrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x6b4f1999ad8d68d9ac760d0d69ab678983aeb1e1e3c1875e2cc0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlllrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1b38e99c366733835a6b3361ad359b03ad1da1e8f40d9ad35a1d3a3a740d9c6c6ce386e3635b0d9b1c1ad8e3b1c35b1d87486cd69a8d69ad1cb935a0359b386b361ad366c3a6b41e3c31b35a6b43a7474872e4e71c8e59cb0dab51ab535a6a035a6ccd86b4d6c1d5ac3ad819ad35a3b31d9831b34db0ec35b1c3666d34761e63a0e9d1d274e8c3969ad1b339366721b3366359b0d66ce1acd98074d6c39d0f47a0cd69ad1d63ac18ec5c9d8b1b31ad3536669ad0d66c6c9b3639c00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlllrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.r.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlllrllrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlllrllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlllrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlllrlll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlllrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlllrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x75a3ad0eb475a0ceb1d61d63ac18
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlllrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlllrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlllrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1b33663666cc366736c386ccdb61c0d673386b399c1dd3a19b0ee9d0cd80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlllrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x6b4d69accd986b4d6b075b30e6b607a29b366366cc3b31b3660eb1d610d69d3b0e9d0e9d1e83366cc6b661acd98d66b0763c20f5ac3d0f47a0cece1d9875a3ad061f4599d98eb0eb475a0c0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlllrrlrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.r.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1ad35ac6b61d63b066c35a74cec4cd83d63c3c783374e861f1666e930335c9ad1d98ecc18d59b2e472e4e718736c1b4da3741ad8d68db4366c1ae38e4d69c72366366b4d686b4ce9d035a6c6d8d6c0e59cb1a6b563586ad9b01ad98d5b4d835b1e60d6c6b5b1874ecc072d3968d99b31b33983666cc6ccd986cce670d99cce00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlllrrlrrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.r.r.l.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1cb4e5a3666cc6ccd983666cc6ccd986b39b1c359ce380
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlllrrlrrlrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.r.r.l.r.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1d68f0f1e0ce9d1d3a18e71c9d38e46b1ab535a6a35a66b63c03c599d2e931b34cd9ab1ad03c55d3a29d2e93a58cd669b346b366359b0763c3c7806b53599ab53671c8d80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlllrrlrrlrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.r.r.l.r.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1cce4e5c8d99b31b33660d99b31acd986b366c359b380e6d69d0356a6ccd3646ce364d9c71c86db03969ad1b3363666c1acd8d9c359b87381cdb06cd963672c36d80e671cd8e1cce36706ba4cd8da6d1b0d99b1ce3606b4d9b0d69ad83ad874d6c06cd69ad0d69ad1d35a06ccd8d9c366c6c6b8e0d6c71e386b638ec436ad46b4d68e5a72d01b38d9c3671b0d9b1b361ad8ec0e7473873a3d0366b4d686b4d68d69ad039672e472ce586d8d59ab500
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlllrrlrrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.r.r.l.r.r.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.r.r.l.r.r.l.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlllrrlrrlrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlllrrlrrlrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlllrrlrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.r.r.l.r.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.r.r.l.r.r.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlllrrlrrlrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlllrrlrrlrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlllrrlrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.r.r.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x7b31ad987663b3066c35a6b6635ac3b31d60cd83d63ac3ad1d683374e861eb1d61d68eb419ba743033cc6b91d98ecc18
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlllrrlrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.r.r.l.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.r.r.l.r.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlllrrlrrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlllrrlrrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlllrrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.r.r.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.r.r.l.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlllrrlrrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlllrrlrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlllrrlrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.r.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1b38db1ae91c3671b6363835a6b4d68d69ad0d8d86b4d59d31a6c0eb475a1d68eb40d69a9ad35a1d3a3a740e6b61c6cc73638d986cd58d9b2c3639b1b0da6d1b1b3606b4cd8d9b0d99b1ad8366731b339b06b63b01b35a6b435a6b47339399c80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlllrrlrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.r.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1ad36c74e8e9d06c359b63a7474e8360d69ad35a35a6b43a74763b0361ad35a6b46b4d6874e8ec741b03ad1d6875a3ad035a6b46b4d6874e8e9d039b35a6b41c736c387366ad438db1c1ab535a6b4397272d1b3366359b0370d9ab1ab356a1b0d5a9ad351ad35359b1b21b1ad35a3606b4d68d69ad0ec58d8d9ab1b3961b83566ac69b1b4da370366b1b361d63b069cd1b2ce5c8e59cb0e9b356078cf1e0ce635b1ac735a01b35a6b435a6b46cce4d99c80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlllrrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.r.r.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.r.r.l.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlllrrlrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlllrrlrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlllrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.r.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.r.r.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlllrrlrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlllrrlrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlllrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.r.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlllrrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlllrrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlllrrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlllrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1d68eb43b1d6833ac758763ac18
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlllrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlllrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlllrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x6b4d68e5c9cb90dc66e31b8cd986d8d9d3a0e39b35a6b41c36c6e9d071cd6b4d68380
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlllrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1b3639c39c73834db1d2e90d9cb1ad1d3566ad40d9b19b6346cce6b40e71e1e3c19ad35a3a743472ce58d63566ad46ce3939c7206b33a5d263666b4d9b00e9ad661d3a1d6a3d0366731b33986ccdb618d99b6306b3670d66cc3b3361d9b00e67361d876386b66b43b0ec61d9a2e93acc5d21cce4e5a3719b31b8cd9839b1c6cc6ce361ad3636366c399b1ae00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlllrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.l.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1b2ce58e59cb0e6ad4d69a8366c6da0d69ac7366c1adc0e5c9e2e474b361b35a6a3666c6c9b336366701accda6cd81ad36366ac6cb39720d736035a69ab536671b2365c9ce3906b69b41ad9b1b343cc1accd9c71c9ad8e3a70738cd0ecd8d60d72ce58d1d40e67273391b8cdc63719b30735ad350e36d18e6d871b8c366b4d686b4d68d69d06c6d8d9ab0d86cd5a8d68d8d9b1b00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlllrllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.l.l.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1b3398d99cc3666db0e1b336d870359cce1acd9c1dd3a19b0ee9d0cd80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlllrllrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.l.l.r.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1ad3a7467a266cd98d6b0d66b1b3583c50d69ab5b19d8f060eaeb1d61d68f41875e3c3c4c0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlllrllrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.l.l.r.l.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x6b399b0d66ce0eb361d9b03d1e84d69ad1d3a1d63ac236c71b386ce3706cd36c366c366c781ad8f30e9d0d69d9874e81ad35a3969cb43666cc6ccd986cce670d99b380359ae1cd7075b0eb41a6b4d68e9d0ec7611b8e3935b1c788e966c35a6b472d39686b398d66c359b386b3600
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlllrllrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.l.l.r.l.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x6ccd98d99b30d66ce1acd9c0eb475a1d68f40dd31d3a3a740e66c73361b8e39c3671b06ccd8d6c35b1c356c761ad8ec06d8d69ad1cce4e6720359b31ace61acd9c366e07a3c3d11b63a7474e81b2e4dc71c8ec71c9d2e436c6b4d4e669ad00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlllrllrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.l.l.r.l.l.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.l.l.r.l.l.r.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlllrllrrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlllrllrrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlllrllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.l.l.r.l.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.l.l.r.l.l.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlllrllrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlllrllrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlllrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.l.l.r.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.l.l.r.l.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlllrllrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlllrllrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlllrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.l.l.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.l.l.r.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlllrllrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlllrllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlllrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.l.l.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.l.r.l.l.l.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlllrlll pass_llrlllllrrrlrllrlllrrrlrlrllrlrllrlllrllr
