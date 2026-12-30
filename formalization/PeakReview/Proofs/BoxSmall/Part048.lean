module

public import PeakReview.Proofs.BoxSmall.Part047

/-! Appendix B, small tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7970 leaves, numbered 372072 through 380041 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.SmallProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x6d9d3a0e36cd69ad070dae9d071b66b4d6838369d3a3b1d81b1ce5a72d1cce6399c8386ce9d1d8ec0e39ad35a399c9cce41c0d69cce6399cc3666e386ccd983b38767075a3ad036c6e9d01d8ec2b4e6731cce61b3366359b30758eb0eb47a06cdd3a01ad359b6386b36706b3699b0d66ccd81d68eb43b1e81ad35a35a6b43a74763a035a6b3670d66ce0d66cd86b35b03d1e1e88d69ad1ad35a1d3a3a7400
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x6b4e96699acd8d99cd835b1ad835b1b335a6c1ad8f303d1e87a20d78f0a6b35b1d874e1d3b0e9d06835a6ad69ad69874ecc1d35ad30e9d41a1ad35d3a33d18c0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x6ce366e1cdb0770f40da9ab51b3670d66ce0ece1d9c035ec38f13c71c86cec71cc6d8e3987638ec70da71ce00e5ce1cb91d3a3d0f446ad68d69ad0d66ce1b36707670eb8073366c366c6ce3639c70d9c6e1b38e00e678f0f11cb670e71ce0ecd8766c1da3ad01bc5c9cb90e6c6d8dc3b1e0d9b1ce0e6d8763b606cd8e6d801b938d366c6cd86cd8d9cc1d6c3ad83ad1da0366b46d93972366c6b61ad8f06b63b0d6c7800
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrlrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrlrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrrlllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x6d5a9ad350e36b61c36cd5871b63836c6cd3668d9cc6cd81b87366cb0e1b6365a9b38e43c39b47035a67363c1a6c6cd8d9b0db606b4cd8d9b1b60763c3c783374e8639672c6b1b356a366c0f1666cc6b4cdb1b00d5a9ad35a1cb939723666cc6ccd980d9c731ccd86d8e39c3671c1ccdc3b0d6c70d99b361d8763a06b5a6a35a6b47339399c80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrrllllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.r.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1db0e3c636c71cc36acd5a871d8e1b5b0e39c0d9b2c72ce586db06cd8dc1b4da374366c1b2e4e71c8e59cb0db1ab535a6a0da6c7368366c6b1b6366c1ae700d9ad35a1ad35a366726cce40
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrrllllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.r.l.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x6ad4d69ad0e5c9cb91b33663666cc0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrrllllrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.r.l.l.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1ad98d6cc359b31acd983b1d84e63969cb46ccd98d99b06b36359c35a6b86b381cdab5035cc6b61b358d9ac1e29b1ab53671b2365c9ce390e6d5a80ecc7661d68eb419ba7431cce3663671b0d99b1b361b3635b035a6b61d3874ec3a740d9ad35a1ad35a35c9ad01d63ac3ad1d683374e863671c6c9b3638ec70738cf186cd69ad0d69ad1ad35a00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrrllllrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.r.l.l.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1b5a6b46b4d6838db35a6b41c36b4d68d69ad071b66ad438371cce6399c8e6731b33981b873969cb473398e66c0f06d8e67273391cce6399cc0dc39ad35399b1b21c0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrrllllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.r.l.l.l.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.r.l.l.l.l.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrrllllrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrrllllrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrrllllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.r.l.l.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.r.l.l.l.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrrllllrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrrllllrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrrllllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.r.l.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.r.l.l.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrrllllrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrrllllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrrllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.r.l.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.r.l.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrrlllll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrrllllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrrlllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1cce6399c8db619e31b6c33c60db1b3a741c7366ad4386d8d9d3a0e39ad8706b4d68d69ad0e9d1d63b0363566b4d472d353666c6cd81b0d69ad1ad35a1d2ec46c6cd58d59b2c36039ab535a6b40e5c9cb473398e67306da38d98d9c6cc36c6b61b1b386cd8d8d9c0735ad350399c9cce46e33c63719cc1b63638e6c70e99c6ce0d5a9ad31b1b1b4d68d86cd33639c6c07366b4d681cb4d4e66c73360d99b1b386cd8d8d6c7036d5a80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.r.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrrllll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrrlllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x6db50e3c636d871e30dab53572d071dc386d69ad1cb4e5a0e3b36a1c0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrrlll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrrlrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1ad34d99b3658e71c9ce390766b06b5a6cd0ec1b3397272e474b93a583b360ece58d61d07598e8e93a747483d2ce9635a0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrrlrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1e2e4f163668de2e4e5c86ce71ce1ce39c1ce3a7839b1ce01d8db8e39371c78e01b35a39b1b38dc371c35b1e1ad8e039ce59cb01e59b0e71cd8e760db1b8371ce86d8dc03b1bc71e278e3c40d6b1b37235b1e1ad8f06d3b0e9d01b672ce5806ad69ad874ec1d35b0e9d068d7638e93b1748e966835d3a33d18c75a6c0d7a3d0f44c6bb316752c686b663acc03666ecd83c3b61c375a1e1e23acc5d27662c0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.r.l.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.r.l.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrrlrlll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrrlrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrrlrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1b34d8d9ac6d9ab06b706cdb0ec1acd8db1b2ce5c835b60d6cd6c1d81ae59cb1a3b30eb4c7435cb3631d987598835e2e4ec58d9a0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrrlrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.r.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1acce761e1e386ed0f0ee1c1d9b0e8e93ad345d20
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrrlrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.r.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1ec38e4f45c8e966c36e38f1c3c71e381b5a6b472d39681d9a36cd581b39672c36ad4e5a6a0da6da06f1c789e2f10d9cce6399b0e71cc738e603ac6d96a6cb640d9cb361b399b1b38738d8e71c0736cd8074ba4e9748d3666cc6ccd86ccd9c359ce07358e70eb4780d99b2cd97239672e40d699b36364d671b383c678875b1ad03a59a66cd8d9b0d69ad835a73361ad35b03d1e1e886ae71c9d8e391d8b3a581ab5a71ce1d3b0e7068f2cd8d600
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrrlrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.r.l.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.r.l.r.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrrlrlrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrrlrlrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.r.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.r.l.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrrlrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrrlrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.r.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrrlrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrrlrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x74ee4dc83d83cc6e5b3872dc701cf36039dc9b907b076378e371c3c5e380de700
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1ba7474e838db35a6b41c374e8e9d071b66b4d68383674e8ec7606c73969cb473398e67303c1b63a74763b03639cb4e5a399cc733981c0d69cce6399cc3666e386ccdc703ccd8799c1d68eb40db1d3a3a7406b4e6731cce61b3371c3666e381d9c3b383ad1d681b63a7474e806b4d66e9d1d3a0e1acdd3a3a741c1acde874e89b0d66e9d0e9d136075a3ad09ad35a35a6b43a74435a6b374e8e9d070d66e9748e0d66e9d0e9d1361acdd3a1a6c0eb475a135a6b46b4d6874e880
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1ad366e1cec1cdc39c19ad35e3c3c46cd8ec761d8ec035a7334d5ad1e366c1d63ac3ad1e00d69b4e7c1d8ec21ad359e39b0f1ce0f1e103ad1da10d69d3a33d1335a72e4d8cd69ad1b36366c1e3c3c7806b4d666acd9b18f1606b4d99b36366c39b1cd83c50d69ae71e1ce3c181e8f420
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrrrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x6b4d6a7661d3a1d3b30e91a763b0ec783363659cb91ce334735a6b46b4d680f1666c6b6358e6cd80f1e1e266e9d0c72e4e5c8d366b4d686cd8ec3b1d806ccd98e59cb19b3563c67880eb661d6875a3d00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrrrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1ad36c73b306d8db341b8dd0da7607a2c6ccd8dc6ce70d9ce0d9b86cdc0735a6b46b98d7300f61f066c6cdc8d9b873c1cec39c0e6b4d68d726b40359ac7339b8736c1e3c0d9b1b398d9cc3cc79806ccd98dc9b91ce8f43d11b356a36731b361d98eb003e8f0cceb1d61d63ac1875763b0ec783075a3ad00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.r.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.r.r.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrrrrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrrrrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.r.r.r.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrrrrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlrrrrrlr
