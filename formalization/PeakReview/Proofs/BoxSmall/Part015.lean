module

public import PeakReview.Proofs.BoxSmall.Part014

/-! Appendix B, small tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7837 leaves, numbered 115634 through 123470 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.SmallProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrllrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.l.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x7334d9a3666c73360d9b1c6b386b63b0d69c0e6ad4d69ad03672c72ce587366ac0d966cb91cb939721cd5a9ad3506d358dad0371c7386ce386cd8d70d9b1e06b63b0e9c3a761d3a06ad4d69ad0e6726b91b3366359b301cb39723966c366ad46ad4d99a6c81b8e393c71c8e966c356a6b4d686b4d68d66c6cd80d69b1ad8d9cb00e719e899ad3a35ac760d1ad34d59ab1cb39606ad762635ad35a06aeb1d8758f063599b2e4d671c8e59a0d78bc4c6b672c680
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrllrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.l.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1e59d2c6b43a8eb313d2cd8d61d1d988e9674b0
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrllrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.l.l.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.l.l.r.l.l.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrllrllrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrllrllrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrllrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.l.l.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.l.l.r.l.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrllrlll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrllrllr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrllrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1d69a2e93b31748d9a3566cb91cb39721b6c1b368dc1ad35a36d8366c1b38e4dc71c8ec5c9d8b90db1ad353969ad035a6c735b03672c6b46d8d59ab06b9b01cb39635a3566ad46ad4d9c720d6d3683666b635b0760d9a6c6ccd8d93666c6ce0d71c726b638e41ad6c6b41ab659cb1cb3960ecd00
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrllrlrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.l.l.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x6b4d99b0d69ad83ab9875b03d14d69ad1d98ecc1d8e88e66e1d86b6386ccd9a3b0ec741d3a3a4e9d186b4d68e67273390d99b31acd86b366359b300e9ad873a1d35a39d066b4d68d6cc6b583a51d8b93b163668d69a9cb4d686b36364d66c6ce00eb5875b075a3d067663b30eb1d60c6ad6c63b0ecc7435b3631d987663a0e59a3666cc6ccd987338e6c70e671b381acd9b0d66ce0d69b361ad35b007a3d0f44cecc758758eb063a59d2c69b3363666c3671b386ce360d9c73873a39c00
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrllrlrrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.l.l.r.l.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1b566ac38db1c36d1c6ce0db1b2ce7186e1cda3c1b4d68dc371e0366731b4ce6c1ad8d6c1ad98d666b63435b1ad980d5a9ad35a1cce4e6723666cc6ccd980d9c6c6ce1b38e371c1ad8e3b13b1d1d886cd69ad0e5a72d1b3398d99b00
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrllrlrrlrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.l.l.r.l.r.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1d8e398e71cc3b871ce1d8e39c0d69ad1cda1ad87336c3b06cd8d6366ac6cd5835cd83666d368760366b4d6872d3968d99b31b33980
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrllrlrrlrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.l.l.r.l.r.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1b5a6b46b4d6838db36a1c36b4d4d69ad071b5b0e0d9b398d9cc36731b3981b86d5a9b2d9c0f06cd9b1b361b36366c0dc36ace58780eb1d8758ec19cc6cb64d99c6c8e719ce30e6cd6981d8f0f13398d9cb1ac735a0758f0f47833a5d3a18d6c71ce1ad8e3a7078b1ab535a6b435a74763b00f1666e931cb39633566ad46bc4035a6a6b4d686cce4e6723666cc6ccd980
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrllrlrrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.l.l.r.l.r.r.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.l.l.r.l.r.r.l.r.l.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrllrlrrlrlrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrllrlrrlrlrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrllrlrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.l.l.r.l.r.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.l.l.r.l.r.r.l.r.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrllrlrrlrll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrllrlrrlrlr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrllrlrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.l.l.r.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1cce6399cc36d871e31b6c3371836c6c6c6d8d6c386d8cd8e6c706b4d68d69ad0d363566ac6acd961b83674c66c6b4d68dc039ab535a6b40e5a72d1cce6399b06e38d98d9c6c366c6c6cd86cd8ec07366b4d680e6731cce61b6c336636c67306ccd8d9c366c6ce0d99b1ce3706cd8d6c07356a6b4d681ad35399b1b235c71c9ad8e39c0e6cd69ad00
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrllrlrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.l.l.r.l.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.l.l.r.l.r.r.l.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrllrlrrlrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrllrlrrlrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrllrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.l.l.r.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.l.l.r.l.r.r.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrllrlrrll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrllrlrrlr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrllrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.l.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x72ce58d68ece1b6a6ad41cec1d8db3560de0798db2d9c3671b380e79b03a6e59cb9076c06b33671c9ce39c1a3ad8d6835b3631d9835ce39c39d18c7669b07598ea03578e3c4f871c8e9674b03666b6c3b0ec70d6cd6c1d8768e83b31749d2e907669b03966c69d8dce3670e71cf00dd9b039b39c7272c1eb03a6e5ce1b9c06f381cd9cb343d80d7a2cc75a61d3a1d3acc3a7406bd1c7278b91b3606ad6cd68761e6279c68e8ecc474b360eb4d035e8cf44c75a61d4e8753b30e90
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrllrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.l.l.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.l.l.r.l.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrllrlrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrllrlrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrllrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.l.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.l.l.r.l.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrllrlrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrllrlrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.l.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.l.l.r.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrllrll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrllrlr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x6b9672c72ce583b30eb4d87435cb93c58d9a1d9875a688eb4c5d2752c3b1ab356a1c7368e1cd6c38d9c1ab535a6a36669b26ccd8d9c0dc35a6b61b0d9ab1cb3961b87363606acd9723639c369b46da0d6c6731b360e71c9ce319b35a6b4361ad3636c6b606cd335b18d5b3600d9a6c6ce363671c366c6b86b63835b1c76386b63b0ec40
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrllrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x769ac3a3b13ad361d1d48e9674b0db471b31b8e3661b6366cb0d8e71c366d1b1b381ad35a370d9b0e71b86b60d9cb1ad1b6366ac1cce6c1b4ce9b43b00
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrllrrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.l.l.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x733939723666cc6ccd983ac758758eb039b0d5a9b3363646ce3935c71c86db035a6b46b36359b0763c3c781ce1b3658d9cb0db6036673386ccd9c1ad3666c35a6cd81d68f0f4781b35a6b43a7474e81b3363670d9b1b1ad8e0d6c71ce1ad8e3a436ad46b4d68d69ad01acd9c359b0d69ad873a0f16366b4d6874ba439672e472ce586d5a8d5a9ad3500
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrllrrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.l.l.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1b635a6b472d396838e6cd69a870db1ad35a3969ad071cd9ab0e0d69ad1cb4e5a1b3366366730dc66e31b337181b86cd69ad0e5a6b46ccd8d99b03706b4d68e5a72d0d99cc6ccd1b33663666cc0dc366ad46acd9721b80
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrllrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.l.l.r.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.l.l.r.r.r.r.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrllrrrrll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrllrrrrlr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrllrrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.l.l.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x6b335b1d8763a1ad8ec3a741e8b0f2cd8d60d74b3a58c7660d74ecc3a743a7518c75a6c1d9a63a0
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrllrrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.l.l.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x7c38e4f471c8e966c399cc73361d8e398e71cc1b3636366c366c760d69ad1cda1ad87336c3b00d666cb64d9c723972762e40d9a6c7336364d9c6c6ce0d6c71ce1ad8e3b106b5b1ad03c5c9e2c6cd1dc38e70ec71ce0ecd876c1d8f06da36d0dc0d9b1a6cd58d686b9b06ccda68ec1ad33566cb646c35b4da0d6b631d806ccdc71c9b8e391d8b93b1606b4cd9c71b8e1b370f0ec70763a3b13b31d1d20f2ce58d680
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrllrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.l.l.r.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.l.l.r.r.r.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrllrrrrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrllrrrrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrllrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.l.l.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.l.l.r.r.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrllrrrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrllrrrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.l.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.l.l.r.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrllrrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrllrrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.l.l.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrllrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrllrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.l.l.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrllrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrllrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.l.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrlll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrllr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1e9674b1ad0e8ecc4ecd361d1d48e9674b0
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrlr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1d68eb42
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x6b4d69ab5b1ad874ec1d3b0e9d0686d35d38cd8c1ad35d3a3d0f47a0c3a6b5981a6b4e6731b3986b3670d66cc1d63ac3ad1e06cdd3a035a6ce6366c359b31b360f1e1e2366e9d00d69acd9c359b383b361d6c0f84d69ad1d3a1e886b4d9ae1cd875b0eb41a74e8e9d0e940eb475a10
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrllrrrlrrrlrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.l.r.r.r.l.r.r.r.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x6b4e6731cce61acdc70d66e381d68eb0eb475a06d8e9d1d3a035a73398e6730d66e386b36703ac75875a3ad0369d3a3a74035a6b374e89c359ba5383b361d99b0335a6b474e861ad359b4e1acd9c1d99b0eccd819ad35a3a74303ad1d684
  decide +kernel
