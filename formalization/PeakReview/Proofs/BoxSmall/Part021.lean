module

public import PeakReview.Proofs.BoxSmall.Part020

/-! Appendix B, small tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7530 leaves, numbered 162244 through 169773 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.SmallProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrllrlrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.l.l.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x6ce36cd69ad070d9c6d9ad35a0e0e671b635a6b4798f30386ce36c6b4d68ec760703d3a3a743361e9d1d266c1d68eb40
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrllrlrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.l.l.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x766c3ad83ad875a0ce9d1d3a18d9c786b8e1b363b0d6c781d3a3a4e9d186b4d68e5c9cb90d99b386b36706b3670d66ce00eb4787a3c19d3a3a7431e38e4f172358d69a9cb4d686ce70d9c366e1ce00eb47a1e8f419d8ec3ac75831ad8ec3b1c35b1d874e83d16399cc733986ccdb18d99b306b4d9b0d69ad83ad875b007a2ccec761d8ec18e9674b19ccd8d9b0d99cc6b360e6b61ce1e8f400ebd1e1e89875ac1d68f40
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrllrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.l.l.r.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.l.l.r.l.r.r.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrllrlrrll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrllrlrrlr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrllrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.l.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x6b4
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrllrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.l.l.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.l.l.r.l.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrllrlrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrllrlrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrllrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.l.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.l.l.r.l.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrllrlrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrllrlrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.l.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.l.l.r.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrllrll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrllrlr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1ce39c39c7382ecce61d99cc135a6b45d98f308e71ce385b36367386ce70770ed80db1ad35a3cc7980d9ce3c371e0dc786e3c073969ad1cce6399c80dc9cb91b36c39ad0ed87a06d8d69ad1e63b01b3c71c9e38e439ad35a399a7334026cb99cc73398439c7386ce3b1c17b1d878f066c3b33609ad352f31e611ce3639c730b65b26ce3670738f0f11b635a6b4763b01cd8d9a39ab365b2072ce5c8d36c74cec4366735b01365cce6399cc20
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrllrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1cce6399cc399cc6ccf18359ba743a5361acdd269b07a7474e866c3d2e933603a6b4d68f31e6035a72d1ccd8e66c1b6365b26ce390dc39ad1c369b361b86e38356a6ad46ce39c39c7381b66b4d681b3672c36d581ad8d9a36cd839b1b680735a6b472e4e5c80
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrllrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1ccd8e6730e6731cce60d66ce9d1361acde874e89b07666c3e8f433603b1ad35a3cc7980d5a9b2d9c1b399c9cce473398e6730370dab5399b1b36078371b34d9a36731b3606e1b566cb0e0dc6ce70e6738367386ce701b66b4d681b9c71ce38738e39c7036cd69ad01b36367386cdc1b370d9b80db35a6b40d9b38e4f1c721b66b4d401cd69ad1cce4e5c80
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.l.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.l.l.r.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrllrrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrllrrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.l.l.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrllrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrllrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.l.l.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrllrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrllrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.l.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrlll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrllr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x7b1d8763b066c3d8ec3b1d83360eb475a0cf31e61d63ac18
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrlr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x73398e6730d9c6d386ce369c0d69ad35a35a6b43a74758eb0361ad35a6a6b4d6874e8eb1d606c1ad35c9ae45d63ac26c35a6b935c8bac7584d80
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrrlrllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x6b4e6c74dce39c3c73806cd8e6ce71ce1ce3c01b639be1836c73678f0f101d7a2cc3d0f47a06ce36b4d68d69ad070d9c735a6b46b4d6838366c6cd6c6b61d8ec0dc1b36366b635b0ec7606e03d63b0eb1d833661ec7878f0673075a3ad00d69ad98d9b366835b31da6835ac6e71a1ad4ecd303d163671b5a66b4c386ce36b1c1ccd8e6c763b0ec781b0e66c6d8d8d81d99cc3ad83ad1d6802eb475a135a6b4d68d69ad0ecc7661d63ac0dba41ad35a6b46b4d687663b30eb1d606d8175a3ad08
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrrlrlllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x6b4
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrrlrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.l.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrrlrllll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrrlrlllr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrrlrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1ad35a73c371e0e71cf03b358767c330768eb40e71ce1b38ec706ce70da763701f1d878f066e9d0c3d8ec3b1d83374e860eb475a01ad371bb06d8e76606e370dc73b01d9e3b0f1e0c3aec7a1e3c183ad1d681b38dce1c3671b6b474e838366c6e63706cd8dd8ec3c7606e03d8ec3b1d83374987b1d61d8eb066cc1d68eb40175a3ad09ad35a6b46b935c87663b30eb1d606dd3a035a6b4d68d726b90ecc7661d63ac0dba7402eb475a10
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrrlrlll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrrlrllr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrrlrlrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x6ce36cd69ad070d9c6d9ad35a0e0e66c6d8d69ad1e63cc0d8733636c6b4d68f31e60703d3a3b1d0cd87a7474e866c1d68eb40
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrrlrlrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x7d1e87a2675a3ad0eb475a0c3abad1d6875a3d060eb475a0
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrrlrlrllrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.r.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1d68eb43ad1d6833b1d8758eb063667361b4db3606cce635b606b3668d9b39672c0d6cc6b66b4074d6b30e9d0f47a073398e6730d99b6c386ccdb460d69ad3361ad359b07666c3b3600
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrrlrlrllrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.r.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x768eb43b476833b1d8758eb0636c6f47a07670db5365b206bc58dd3a3a43cb361b56a6cd3640737c23cc6d96ce1ce36700d9bb14758db36364d9c73801ad359b35c39b0e6b473583435a6b9c7878f060ebad1e1e8f061d78b301cce6399cc3666db0e1b336d87035a74e8d69ad0ec761361ad366b4e869b07a74763b066c3d3a3b1d833600
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrrlrlrllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.r.l.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.r.l.l.r.r.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrrlrlrllrrll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrrlrlrllrrlr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrrlrlrllrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.r.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x766c3b360ecd8766c0ce9d1d3a18d9b1c6d8e1cce36706cd8db0db1b683666c6cdc06b6356b4d0d69e60d69ad69874ecc06b4d68e5c9cb90d99b6386ccd9c1ace69c359cce00
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrrlrlrllrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.r.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1d9b0ecd83ad1d6833a7474e8636cde06c79c386d699d8c38eb61c1bc787c0dba740ecd876d40e78f0f1e06dd3a06d9cb0db5601e3c3c4ce9d1d3a18e71c9d38e469ad3535a6b439b1d8763c0356cc6cd33566ac78bc40d69cb34cd9b1b361b398d9b078f0f106b4d66cb39c63406b4d68e5c9cb90d99b74e8386ccdba4706b39d3a3a741c359ce9748e00
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrrlrlrllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.r.l.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.r.l.l.r.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrrlrlrllrrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrrlrlrllrrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrrlrlrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.r.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.r.l.l.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrrlrlrllrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrrlrlrllrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrrlrlrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.r.l.l.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrrlrlrllrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrrlrlrllrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrrlrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.r.l.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrrlrlrlll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrrlrlrllr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrrlrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x6b4
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrrlrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.r.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrrlrlrll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrrlrlrlr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrrlrlrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x6ce374e8d69ad070d9c6d9ad35a0e0e66c6d8d726b91e63cc0d8733636c6b4d68f31e606c0f4e8eb1d60cd87a74763b066c1d68eb40
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrrlrlrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x7ad1d6875a3ad0675a3ad0eb475a0c3d68eb43ad1e833ad1d6875a3ad060eb475a0
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrrlrlrrlrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.r.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x763b43b1da0cec761d8eb0639b473b81cdb0ec766c073639e7039b474ee4dc806b4f1ce1f069b39c36738366e1b39c0eb475a10d69ce3c3c63367386cd9c1b39c366b607a3c20eccee1dc1d8ec187c599dc3b60ec768301cce6399cc3671dc386ce36d87035a74e8d69ad0ec761361ad3a746b4d68763b09b07a74763b066c3d3a3b1d833600
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrrlrlrrlrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.r.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x763b0f1d833b1d8763b06371e1ce37606e3c371ec06b4d7c2738e70f1e0f68435a6cf1e139b1b370763b81d68eb420ecf8661d678ec3c78301cce6399cc39c76386ce3b1c0d69d3a3a743d84d86b4e9d1d3a1d8ec26c1ec74763b066c3d3a3b1d833600
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrrlrlrrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.r.r.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.r.r.l.r.l.r.r.l.r.r.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrrlrlrrlrrll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrrrrrrlrlrrlrrlr
