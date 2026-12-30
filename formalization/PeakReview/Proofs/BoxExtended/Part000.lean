module

public import PeakReview.Proofs.FastLow

/-! Appendix B, extended tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7828 leaves, numbered 1 through 7828 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.ExtendedProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_lllllllllll : extended.l.l.l.l.l.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllllllllrl : extended.l.l.l.l.l.l.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllllllllrrl : extended.l.l.l.l.l.l.l.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllllllllrrrl : extended.l.l.l.l.l.l.l.l.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1e62e93b37831e61d7318e838d5cc6731a9aa74e39c35cc36356a64d69d146ad6c5aa0b56b4b4653c787638674e8e9d0e71ce072d34d56ac4d5a539b1a6c8d9c74c9b326ad485e2ae9528
  decide +kernel

theorem pass_llllllllllrrrr : extended.l.l.l.l.l.l.l.l.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1f25cf4371e0e0f43cb4b6c66b1ca1e839723d3b0da7439e1cf0397273a3981d9875a669b33586ad9a0f307978f0c3d0eb669870366da1b4dac1e39c1b396cc6c366b8d835b86b681aad535a1aad5a89cd2d94e5a3596a9b2d4349f1e135ac34d6b49a46b668d6a36cc6d983669b58d835a6b4356a751355ad1ab51936c6d86c74e8e741ad346ab56a26b3359a282daad585a729b3a98b4dad516853cb9272d92e9b1a6cd27285d28
  decide +kernel

theorem pass_llllllllllrrr : extended.l.l.l.l.l.l.l.l.l.l.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.l.l.l.l.r.r.r pass_llllllllllrrrl pass_llllllllllrrrr

theorem pass_llllllllllrr : extended.l.l.l.l.l.l.l.l.l.l.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.l.l.l.l.r.r pass_llllllllllrrl pass_llllllllllrrr

theorem pass_llllllllllr : extended.l.l.l.l.l.l.l.l.l.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.l.l.l.l.r pass_llllllllllrl pass_llllllllllrr

theorem pass_llllllllll : extended.l.l.l.l.l.l.l.l.l.l.ok :=
  Task.join extended.l.l.l.l.l.l.l.l.l.l pass_lllllllllll pass_llllllllllr

theorem pass_lllllllllrl : extended.l.l.l.l.l.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_lllllllllrrl : extended.l.l.l.l.l.l.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_lllllllllrrrl : extended.l.l.l.l.l.l.l.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_lllllllllrrrrl : extended.l.l.l.l.l.l.l.l.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x6b4b54dd2d19ab55317328
  decide +kernel

theorem pass_lllllllllrrrrrll : extended.l.l.l.l.l.l.l.l.l.r.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x6b4b4d9c6ad4ea168d5ad28a
  decide +kernel

theorem pass_lllllllllrrrrrlrl : extended.l.l.l.l.l.l.l.l.l.r.r.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_lllllllllrrrrrlrrl : extended.l.l.l.l.l.l.l.l.l.r.r.r.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x6b535365b4cd1ab0d669acd43a70ea64d5aa994e66c73398d730e987334e6686cd365ccd86ccd8359b1ad8d981b33a668d58d99ad8e8d86ccd681aad535a1ab53a89b34b4d99b17328d5acb432356a6695acd35a9ac356ad0d698d4ea650
  decide +kernel

theorem pass_lllllllllrrrrrlrrr : extended.l.l.l.l.l.l.l.l.l.r.r.r.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1ec746b631d9c3b630e6731ea6074ba4ec5d883cc3ad334e67319aa356a1d0f666cd83b4d35b40dc6cdc36c1d59d40f1e873723d03d31e61ae63a1d963b4ce0d9b31e601d9c1d99c6b63a19ccb1d396cc33586b4cd366cc66ac0ece03cc5d27a5d2763a3b1870e8ead68c740
  decide +kernel

theorem pass_lllllllllrrrrrlrr : extended.l.l.l.l.l.l.l.l.l.r.r.r.r.r.l.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.l.l.l.r.r.r.r.r.l.r.r pass_lllllllllrrrrrlrrl pass_lllllllllrrrrrlrrr

theorem pass_lllllllllrrrrrlr : extended.l.l.l.l.l.l.l.l.l.r.r.r.r.r.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.l.l.l.r.r.r.r.r.l.r pass_lllllllllrrrrrlrl pass_lllllllllrrrrrlrr

theorem pass_lllllllllrrrrrl : extended.l.l.l.l.l.l.l.l.l.r.r.r.r.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.l.l.l.r.r.r.r.r.l pass_lllllllllrrrrrll pass_lllllllllrrrrrlr

theorem pass_lllllllllrrrrrr : extended.l.l.l.l.l.l.l.l.l.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x76a62e93cba4ec5d88dca1d1d5a988dd2d0e9956b668d5a8d2d51ab550b56a7514
  decide +kernel

theorem pass_lllllllllrrrrr : extended.l.l.l.l.l.l.l.l.l.r.r.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.l.l.l.r.r.r.r.r pass_lllllllllrrrrrl pass_lllllllllrrrrrr

theorem pass_lllllllllrrrr : extended.l.l.l.l.l.l.l.l.l.r.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.l.l.l.r.r.r.r pass_lllllllllrrrrl pass_lllllllllrrrrr

theorem pass_lllllllllrrr : extended.l.l.l.l.l.l.l.l.l.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.l.l.l.r.r.r pass_lllllllllrrrl pass_lllllllllrrrr

theorem pass_lllllllllrr : extended.l.l.l.l.l.l.l.l.l.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.l.l.l.r.r pass_lllllllllrrl pass_lllllllllrrr

theorem pass_lllllllllr : extended.l.l.l.l.l.l.l.l.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.l.l.l.r pass_lllllllllrl pass_lllllllllrr

theorem pass_lllllllll : extended.l.l.l.l.l.l.l.l.l.ok :=
  Task.join extended.l.l.l.l.l.l.l.l.l pass_llllllllll pass_lllllllllr

theorem pass_llllllllrl : extended.l.l.l.l.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x6bcb92764bce36709d4b5a6a61a6b716a636278b6416b958a72d42a
  decide +kernel

theorem pass_llllllllrrl : extended.l.l.l.l.l.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllllllrrrl : extended.l.l.l.l.l.l.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllllllrrrrl : extended.l.l.l.l.l.l.l.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllllllrrrrrlll : extended.l.l.l.l.l.l.l.l.r.r.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x6eac2d394d9b1ab5356a169d3566ad42d0a
  decide +kernel

theorem pass_llllllllrrrrrllrl : extended.l.l.l.l.l.l.l.l.r.r.r.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllllllrrrrrllrrl : extended.l.l.l.l.l.l.l.l.r.r.r.r.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1ad6e1cce61ce36703b0eac4d72b537172864f927469e56388d738d86cce718733b386e0d9b1ad8e606b9c6356a3666cd8d9b0e61b3366681ad535a1ab5356a26cad4d9b17328d56ccb54326e379839b86ec0e71b38371b1b2e66c36c6d81b38d8d9b1b381b636b6439ac6d6c03969a9cb4d46ad353569a8355ab513b1ae17629ba2d46d8e398b66535a6cc5ad8a1b10
  decide +kernel

theorem pass_llllllllrrrrrllrrr : extended.l.l.l.l.l.l.l.l.r.r.r.r.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x7b9238fc5b1870f23e3ae7039b8756b40f1e873a3d03b879c6d81b398eb4c1d6c3b38d9b0366e36c1d5a9ab500766c1e5ce1b3866b62c74dce0ce961ce38e6339963666cd86d8db066ce2c0ecd81f25da3d90e6d987aa0e5c83d0f2d2e9b2d9b0674b1cb41e80
  decide +kernel

theorem pass_llllllllrrrrrllrr : extended.l.l.l.l.l.l.l.l.r.r.r.r.r.l.l.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.l.l.r.r.r.r.r.l.l.r.r pass_llllllllrrrrrllrrl pass_llllllllrrrrrllrrr

theorem pass_llllllllrrrrrllr : extended.l.l.l.l.l.l.l.l.r.r.r.r.r.l.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.l.l.r.r.r.r.r.l.l.r pass_llllllllrrrrrllrl pass_llllllllrrrrrllrr

theorem pass_llllllllrrrrrll : extended.l.l.l.l.l.l.l.l.r.r.r.r.r.l.l.ok :=
  Task.join extended.l.l.l.l.l.l.l.l.r.r.r.r.r.l.l pass_llllllllrrrrrlll pass_llllllllrrrrrllr

theorem pass_llllllllrrrrrlr : extended.l.l.l.l.l.l.l.l.r.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1d9b61b4dc6c0ec3ab668d5acd070f2de1cec1cf0dc7807b0796a66cccd4e719cb03b80ecd371cc35a72e41d1d5b3346ad431e761b3b078f37039b1e9d01ce8dc63b1e61b363a03b383b38cd4dc6e1b19b2c35669ccd3341e6036c6d8669b29b8e39c6e4da0e3d44d6a6b5451b398d730cd4d53a71b64d687336c9b0731d4c9ad53a8a0b67169ad8e750b46b4ad99d4c5a14
  decide +kernel

theorem pass_llllllllrrrrrl : extended.l.l.l.l.l.l.l.l.r.r.r.r.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.l.l.r.r.r.r.r.l pass_llllllllrrrrrll pass_llllllllrrrrrlr

theorem pass_llllllllrrrrrr : extended.l.l.l.l.l.l.l.l.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x7c71e8e1e43cab542f32d396853745d28
  decide +kernel

theorem pass_llllllllrrrrr : extended.l.l.l.l.l.l.l.l.r.r.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.l.l.r.r.r.r.r pass_llllllllrrrrrl pass_llllllllrrrrrr

theorem pass_llllllllrrrr : extended.l.l.l.l.l.l.l.l.r.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.l.l.r.r.r.r pass_llllllllrrrrl pass_llllllllrrrrr

theorem pass_llllllllrrr : extended.l.l.l.l.l.l.l.l.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.l.l.r.r.r pass_llllllllrrrl pass_llllllllrrrr

theorem pass_llllllllrr : extended.l.l.l.l.l.l.l.l.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.l.l.r.r pass_llllllllrrl pass_llllllllrrr

theorem pass_llllllllr : extended.l.l.l.l.l.l.l.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.l.l.r pass_llllllllrl pass_llllllllrr

theorem pass_llllllll : extended.l.l.l.l.l.l.l.l.ok :=
  Task.join extended.l.l.l.l.l.l.l.l pass_lllllllll pass_llllllllr

theorem pass_lllllllr : extended.l.l.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x766c2d6c7a2b94ece15d6c284f45bca88ece16ba5798a709d9b0b9e2ae95ca10
  decide +kernel

theorem pass_lllllll : extended.l.l.l.l.l.l.l.ok :=
  Task.join extended.l.l.l.l.l.l.l pass_llllllll pass_lllllllr

theorem pass_llllllrllll : extended.l.l.l.l.l.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1ab7199ab0eacd0eb475a0ec7613a975274a39ad8735b078db41d8e361d2e93586cb535a70cd36c5a36699a6d3343661b2e4d68a78f0b3a5ce2639572a6aae0d6691b2cd58d5b266c3593cab447553550
  decide +kernel

theorem pass_llllllrlllrll : extended.l.l.l.l.l.l.r.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x6ad33a63668d698d56ad4c6b44d69a5a8eb4751b4db0da736066b56c9ab50c6cd364d96a371a7388ea5b34d9365c826b5a6cd1ad0cd3aa75510d5b3ca7943673826d726b4474b4f51c6a732794ce4e5a09b66c533d511f5274a4ea0
  decide +kernel

theorem pass_llllllrlllrlrl : extended.l.l.l.l.l.l.r.l.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1ce2e787384e716ce794367382366b6586cd6ac1b6c36b6074e8e939d1ce81b369b0d9b360db31d983671ad86e3a1ce366c39c6b8039c5ce362732d9b1ce11b35a36636b61b5a0d5ccd0d9a9a9d931cad9a9a80f8ec3e0f1e13a74768ed0763b087b1d8678e274ba4e940
  decide +kernel

theorem pass_llllllrlllrlrrl : extended.l.l.l.l.l.l.r.l.l.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1cf1d858f8f09e3c371b82d9cd86b66c1e3c3c78039da3b0e71ce0c7c7384db1b1b34729ad935a366c6c80
  decide +kernel

theorem pass_llllllrlllrlrrrl : extended.l.l.l.l.l.l.r.l.l.l.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x6da36d0f1e0e786c356b31ad4753a874cd0d9b2d1af19371b1b1b63639c06b4d99b0d6a9ad34d5b01cf436c7a06cd8da6c67339c358366c6ce9836735a1b36ac06cd8d634da69b4c733984d665b2359a6b64c6b2d90d96b4c9ab46ad664d680
  decide +kernel

theorem pass_llllllrlllrlrrrr : extended.l.l.l.l.l.l.r.l.l.l.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1e36c3639c635a6b3586b4d99a1d368d6b41d8e8d836c6e5ce21cd68f278f0ba6d8701ce39c1cd359ce8e39c6c0d9b1b333a746e1ce36039b61b36d01b336366366c6c738dc1b363583671b31b1b4da39b0e6c73835a6839b1d396c1b36396cc6ac0d9a738d8d8d61b3366c6c6c1ace59b0d5b334d00
  decide +kernel

theorem pass_llllllrlllrlrrr : extended.l.l.l.l.l.l.r.l.l.l.r.l.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.l.l.r.l.r.r.r pass_llllllrlllrlrrrl pass_llllllrlllrlrrrr

theorem pass_llllllrlllrlrr : extended.l.l.l.l.l.l.r.l.l.l.r.l.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.l.l.r.l.r.r pass_llllllrlllrlrrl pass_llllllrlllrlrrr

theorem pass_llllllrlllrlr : extended.l.l.l.l.l.l.r.l.l.l.r.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.l.l.r.l.r pass_llllllrlllrlrl pass_llllllrlllrlrr

theorem pass_llllllrlllrl : extended.l.l.l.l.l.l.r.l.l.l.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.l.l.r.l pass_llllllrlllrll pass_llllllrlllrlr

theorem pass_llllllrlllrrll : extended.l.l.l.l.l.l.r.l.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1de8a8ec2
  decide +kernel

theorem pass_llllllrlllrrlrl : extended.l.l.l.l.l.l.r.l.l.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x75ea2a3ad0
  decide +kernel

theorem pass_llllllrlllrrlrrl : extended.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x7ab515355ad62d28caeb1d15a6ccd353c4f14d86b4d5a14d6666cd8ae94e950
  decide +kernel

theorem pass_llllllrlllrrlrrrl : extended.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1ad8ea3a4e963a5935cc6b4d63706b98d6c1e38e4e963356a6b4d46b353b10d5b360d666b4d4741ccd5acd68366743a7518359a72ce535a0d669ad8b3b14e5468d5d53a8ca6b598748d74ea8ca75193969cb46cce4d99c86b3718d66cc359cd386b36701bab06ab56355b2c361ab53665b23596c9ce2374386b3670d66ce0f13c5374e874e88d9672c74b2756a356a60e7195cb1d81b359a9b0d9ae0f44f4535a6a74e874e88d95d29d2a756a35660e7156ac760f510
  decide +kernel

theorem pass_llllllrlllrrlrrrr : extended.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1d68eb42be3c2ba7451f1e15d3a285366c6ce1ad8d6c1f4b28f507a3d09b59ad86b35b03356a6b4d6863cb919b56a3b3603acd6c359ad819ab535a6b431e5c8cdab51d9b00ecd8e66c35a6cd83c4cd69ad1d3a1d3a21d69c7256b4d68ce940ecd1d6843d1e857c7856a3e3c2b50a6b63b0e92bacd68e7419b35a6b431e58cec75074cd7498d730755aaa3d075a3d082bac758569b339366723b31d983b31d984da1d63ac2b4d99c9b3391d98eb07663ac26c14
  decide +kernel

theorem pass_llllllrlllrrlrrr : extended.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.r pass_llllllrlllrrlrrrl pass_llllllrlllrrlrrrr

theorem pass_llllllrlllrrlrr : extended.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.l.l.r.r.l.r.r pass_llllllrlllrrlrrl pass_llllllrlllrrlrrr

theorem pass_llllllrlllrrlr : extended.l.l.l.l.l.l.r.l.l.l.r.r.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.l.l.r.r.l.r pass_llllllrlllrrlrl pass_llllllrlllrrlrr

theorem pass_llllllrlllrrl : extended.l.l.l.l.l.l.r.l.l.l.r.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.l.l.r.r.l pass_llllllrlllrrll pass_llllllrlllrrlr

theorem pass_llllllrlllrrr : extended.l.l.l.l.l.l.r.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1fa2a7a9d1d49475b2853576668eb0d6a6b4398d90fa2a6cb3a66683b47683b1d84
  decide +kernel

theorem pass_llllllrlllrr : extended.l.l.l.l.l.l.r.l.l.l.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.l.l.r.r pass_llllllrlllrrl pass_llllllrlllrrr

theorem pass_llllllrlllr : extended.l.l.l.l.l.l.r.l.l.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.l.l.r pass_llllllrlllrl pass_llllllrlllrr

theorem pass_llllllrlll : extended.l.l.l.l.l.l.r.l.l.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.l.l pass_llllllrllll pass_llllllrlllr
