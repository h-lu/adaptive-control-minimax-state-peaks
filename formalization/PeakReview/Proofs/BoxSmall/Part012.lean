module

public import PeakReview.Proofs.BoxSmall.Part011

/-! Appendix B, small tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7991 leaves, numbered 92224 through 100214 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.SmallProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1cb4e5a3666cc6ccd983719b31b8cd986d8d9ab0e39b1c369b471b380e6d5a835a6a72d35a1b336364d9c6c6ce06e83969cb46ccd98d99b06ccd8d99b0dc71b386ce381b6c1ab35639672c37039b56a1c6da31cdb0e36616ad4d69a8d96c9b38e4370da6d1b0d6c6cd86e1b8d826cb5a6b446ccd8d99b0b66c71ad8e135ad3521b638d98d9c6c2d9b1b86b61b363b04d96b4d688d9725cb926b56a40
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.r.r.l.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrlll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrllr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x6cd3635a6b1cd686b61cce70ec1ad36366ac6cd960d73835b4da1d81ad69ad83b0ecd87435b39635a1d987698835e2e4ec58d9a0d5d8e3b13b1d1d23a59d2c1d6983569ad33566cb91cb399c83b4da0d6b635a1d82f2ce58d6874766247a596a1aecd17496c8eb035d662e93b3163587661d6989e9658e8eb10
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.r.r.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrlr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1ad35a74ba4cd86b4d99b07a5e266c3acd819ad35a3a7430d69ad366c35a6b60eb61d6c0cd69ad1d3a183d5a3ad0b3ac758587ad1e859d63ac2c0
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x774e866c366e93360b3a7458dab1ad35a35a6b41b1cd9ad35a0e1b635a6b46b4d683639b35a6b41c174e8e9d0cd8d69ad1b339366721acd6366c366b1b3581b83a7474e866c6b4d4d669b34366c67363c0dc09ab52d69ad10d66ccd86b3666c1674e8b1b635a6a6b4d683639b3561c36c6acd69871cd68e0ba5d266c6acd972358dc1b33635a66c1356a5ad35a20
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1acd98d66cc359b31acd983ac75875a3ad039ba740d99cc6cce46db0cdc636d866e306e38db561c371c6db0e0dd3a19b1b35a6b435a6b46b935a0d86e9d0cd8dad351ab35a61b01cd9ad35a0359b31acd986b366359b30758eb0eb1d607374e81b3393667237466e31b8cdc60d9c6da386ce37186e933636c6b46c3666c6cd8d80e6cd69ad00
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.r.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.r.r.r.l.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrrlrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrrlrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.r.r.r.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrrll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrrlr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x6b4d74d78b30e9d0f47a0c3a6bd1660ebd1587a0
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1d3a3d0b35a74e8f43d1e83359b31acd61d98eb061ad3d1666cd639ac3ac760c16365a74b3a58d3666c6ccd86ce3670d9c6c1ad38e70e9d87380d5cb39639672c0d99b2e4d71c723966c1d69b02d6a75a61d3a10
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrrrrlrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1abad1d6875a3d0635a66cd8ec35b1c35b1d8763a0f467a20d7a3c3d131aec5c9d2c682
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrrrrlrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrrrrlrllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x6b5a6c3b0f31d0d6ce58d1d9876988e966c3719b31b33661d3638e6c70e671b381b36366c35a6ce0d69b3361ad35b00d9a6c6ccd8d93666c6ce0d71c726b638e40
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrrrrlrllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1d8e393b1c72358d69a9cb4e5a1b34d4d9b1ce03599b36366c0d9a66acd5a8d9b06b66c0ec5d274b19b33663666c3666cc6ccd839ac738735a3c06ccd966cb91cb39606b4cd9c6c9ace391e33c43ad35a035b31d9b1874ecc1d3b34c3a740dc66cc6e33661b6366b4d6838e6cd5a870db1ba471cdb0e0733636c6c6c366c6ccd83569ab35636361ad35a66c03ce1d1d89d9b0e8e91d2ce961b3398d99b0db19b31b33660e71c6ce1b38d86cd8dc366c366c7600
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrrrrlrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.l.l.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrrrrlrllrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrrrrlrllrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrrrrlrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.l.l.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrrrrlrllrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrrrrlrllrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrrrrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.l.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrrrrlrlll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrrrrlrllr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrrrrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x7a59d2c68e8ecc4b64
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrrrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrrrrlrll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrrrrlrlr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrrrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1d7a3d0f44c39ad42cfad1e87a3d0674e8e9d0c3e3c3c4ce9d1d3a183e8f43d133ac758758eb061d5d8ec3b1e0c0cecc7661e670ece061b3aba59874d6c1d6cc3b419d98d66cc3b3876703058
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrrrrlrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrrrrlrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrrrrll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrrrrlr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1d4f4b34c3a750e9d473a0cf615a9acd9c359b0d69b361ad3b03c78788d9ad35a1d3a3a74078ab4d671c9ce391a6cd69ad0d81ad35a6b61d3b074d6c3a741a6b4d68d6cc6b660ec761d8f00d69ce33d18cd69ad1ad635b06c075a3d0f47a03a59d2c6b472ce5c8e59cb0dab51ab356a0da674da0d69b1b635b06b60ec5c9d8b1b346b4d4e5a6b4359b1b26b3636701b335b1ad81ad34d59ab1cb3960ecd80d5b3c631da6c1ad98ec1af19e263ad343a9d00
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrrrrrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x74ec3a743a747a0cd726b91acd98d66b0763c3c43966c6b1ad353666c6c8d9c726b38e40d9a66b4d68d9b1cd8361b33672c6ce580f467a266b366366b0eb61d6831ad34d9c6c6e386cd8dc35b1c1d38e4e9d181ab9ac7361d68f0635cb939c7236680
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrrrrrrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x6cd963672c3760d9b1b8369b46e1b360d972738e472ce586d8d5a9ad3506d3639b41ad8d636c6cd835ce03599acc6b66c1ad8ec1ad98d6d360d6c7980d69ad1b339399c86ccd98d99b30d99b8c6ccd980d6c71ce1ad8e3b11d8b93b161ad35a3969cb4399a6b46ccd8d99b00e66e1d86b6386ccd9b0ec3b1d0763a3a4e9d1d21ad35a399c9cce43666cc6ccd86ccd98d66cc072ce58d68d59ab51ab365c80
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrrrrrrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x6d8cd98d99b30db1ad86c6ce1b363636703666c6cd86cd8ec1ad3398d6c359cc76036ad46b4d68e5c9cb40d9726b8e391ce393b1721b6356a6b4d40d99b1b386cd8d8d6c706b638e4db1c7621b56a35a6b472d39681b39635a36c6cd580
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrrrrrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrrrrrrllrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrrrrrrllrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrrrrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrrrrrrlll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrrrrrrllr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrrrrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x6bb361d1d275a68ba474b360eb30eb4d87435d662e93b31635a1d9875a623a5d274b0
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrrrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrrrrrrll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrrrrrrlr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrrrrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1ad3671cdb0e1b339b1c1ba74336366b4d474ce91b0d99b1b35636360766c3ad83ad1d681b35a6b43a7474e80d69b3399c3666ce0d9b1b4cd86cd8e66c0eb475a1d68f40d9ad35a1d3a3a74035a6b4d69ad1acd98d9b078bc46e0d69ab36718d8dc0d69acd98d9b0d66b4735a0f14dd3a1d286b4e719ce3c19ba74303ad1d6875a3d035c9ad1b366366cc1d63ac3ac75806b4d69ad3361ad3666c1ad35a66d30d69ad981e8f43d11ad35a366cc6b660eb1d61d63ac00eb475a1d68eb40
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrrrrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x6b4e96699abb1d8763c18d99ab365c8d9a0d6cc75b1a0d78f0f131ab9c7274e391a1ad4ecd8c0f45835a6ad69d9874e874ecc3a460d69ab5a6ba71c9d2c61d3acc1d35acc3a741874d74e8cf44c0f458
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrrrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrrrrrrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrrrrrrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrrrrrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrrrrrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.r.r.r.r.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrrrrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrrrrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.r.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.r.r.r.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrrrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrrrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.r.r.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.r.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrlr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x766c36d839e0da6d86e0ea6d591ce86cda8ec0d99b2cd972397272c1da6c1d6c6b43a1acdc71c9762c8ead0f2cb51d03969cb473398e673073566b4d438e6d1c39b361c6e38356a5cb4d49b1ab64d86acb564d8d69b00
  decide +kernel
