module

public import PeakReview.Proofs.BoxExtended.Part013

/-! Appendix B, extended tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7661 leaves, numbered 108486 through 116146 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.ExtendedProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllllrlrrrrrllrrlllrllrllrllrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.l.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1b4e9d90d69d935e3c20ec760cd69b3c76136c86b4d9d8ec26d90768ead063761c74ecc3741cb74706ae59b18ea3acc4d87726c36cd83b1d836cb6639721b66ad41d98ec0e9e46e8764db23a76035a6e1ad3b078c66ce636723b1d831cb36358d69a9b2c6b8e39396074ce4d8cd9a6cd1d8c63599b34d9a0756b36350f6600
  decide +kernel

theorem pass_llllllrlrrrrrllrrlllrllrllrllr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.l.l.r.l.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.l.l.r.l.l.r pass_llllllrlrrrrrllrrlllrllrllrllrl pass_llllllrlrrrrrllrrlllrllrllrllrr

theorem pass_llllllrlrrrrrllrrlllrllrllrll : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.l.l.r.l.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.l.l.r.l.l pass_llllllrlrrrrrllrrlllrllrllrlll pass_llllllrlrrrrrllrrlllrllrllrllr

theorem pass_llllllrlrrrrrllrrlllrllrllrlr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1dc936cce66c396c83a767035e2dd870dc86ce66c7633986ce366c076636b64da03e47a1bbc237980
  decide +kernel

theorem pass_llllllrlrrrrrllrrlllrllrllrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.l.l.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.l.l.r.l pass_llllllrlrrrrrllrrlllrllrllrll pass_llllllrlrrrrrllrrlllrllrllrlr

theorem pass_llllllrlrrrrrllrrlllrllrllrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1ce3e47a0bce366e82c7725b306da71d26c63b3341e3c0
  decide +kernel

theorem pass_llllllrlrrrrrllrrlllrllrllr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.l.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.l.l.r pass_llllllrlrrrrrllrrlllrllrllrl pass_llllllrlrrrrrllrrlllrllrllrr

theorem pass_llllllrlrrrrrllrrlllrllrll : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.l.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.l.l pass_llllllrlrrrrrllrrlllrllrlll pass_llllllrlrrrrrllrrlllrllrllr

theorem pass_llllllrlrrrrrllrrlllrllrlrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x7d91e875ac3c1ce390e5e271add1c73cc3c1cbc4366798dcb71c39720e9e60f2f13686ce71b1d8e39c1b8e3a71c0763ae4da03a76706e8798dcb71c3720e79803b386b74673b0e1cbc40e66e8e3a93961cb9368d72cd1cce71b1ae386e38e41d36b341ccd4d9b1cb4d60d6cd074d9cb360dd0d5ccd61d01ad6399ba33a4e580ec9add1c73c8f072e41d3b381d6399ba38ea4e5836d600
  decide +kernel

theorem pass_llllllrlrrrrrllrrlllrllrlrrlll : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1ef09cbb1da10fc64e5ce1c768eb420
  decide +kernel

theorem pass_llllllrlrrrrrllrrlllrllrlrrllrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.l.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1b374369cf20f1e0cd69d936c86b4dbc26d90763b418e5e8c6c6b369c63a6b96683999cb670d8c6ae66a0ee87a81d3b0dc3cc79874e8371c74e8f03671b3c1bc19b398d9cc3b1d831b938e6cc6e1adc63a1b38e90d5a9b646cce36b470dc671b8e0d69d4e86b4d9b006ce70da7383c760cd9cc6ce61d8ec18f16e386e47662e4d61cb4e5a365ccd836671b386ce361ad3c35a700766c9b38ec7843b335396c9b1e3200
  decide +kernel

theorem pass_llllllrlrrrrrllrrlllrllrlrrllrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.l.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1cb670b3674e86d3a79078ec18d973639e60e6cc763af13603e877901e3371c39788e666b64d8c6bc5b8e1b90d9ce39c39c78e0d9e1b370072e4d8cd9b1b361bc18d9ce370e6c73b03671b3d01b36366c76386cd8dcd8706ce9d0d69e4e801ec9af1e10edc4d9d8ec200
  decide +kernel

theorem pass_llllllrlrrrrrllrrlllrllrlrrllr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.l.r.r.l.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.l.r.r.l.l.r pass_llllllrlrrrrrllrrlllrllrlrrllrl pass_llllllrlrrrrrllrrlllrllrlrrllrr

theorem pass_llllllrlrrrrrllrrlllrllrlrrll : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.l.r.r.l.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.l.r.r.l.l pass_llllllrlrrrrrllrrlllrllrlrrlll pass_llllllrlrrrrrllrrlllrllrlrrllr

theorem pass_llllllrlrrrrrllrrlllrllrlrrlr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x6f237437726c1bb03ce0
  decide +kernel

theorem pass_llllllrlrrrrrllrrlllrllrlrrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.l.r.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.l.r.r.l pass_llllllrlrrrrrllrrlllrllrlrrll pass_llllllrlrrrrrllrrlllrllrlrrlr

theorem pass_llllllrlrrrrrllrrlllrllrlrrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1f1f2f1c21f258f2f1c749b01e3c0
  decide +kernel

theorem pass_llllllrlrrrrrllrrlllrllrlrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.l.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.l.r.r pass_llllllrlrrrrrllrrlllrllrlrrl pass_llllllrlrrrrrllrrlllrllrlrrr

theorem pass_llllllrlrrrrrllrrlllrllrlr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.l.r pass_llllllrlrrrrrllrrlllrllrlrl pass_llllllrlrrrrrllrrlllrllrlrr

theorem pass_llllllrlrrrrrllrrlllrllrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.l pass_llllllrlrrrrrllrrlllrllrll pass_llllllrlrrrrrllrrlllrllrlr

theorem pass_llllllrlrrrrrllrrlllrllrrll : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1cb718e5b8e0ec761d8c79c6c3cc3b31d039c71d8f0dc1cf0dc3b1d87381b37235ac356a6cb646b8e364d9b1c6e20d9c6e35a0d69c6cd58d672c1ae60d7272e46b3961ccce66c39c71ce360e66e1d86d89b3366d0ec35b181b36366c6b606cd8d8d966e38e472ce960d9b4e00
  decide +kernel

theorem pass_llllllrlrrrrrllrrlllrllrrlrllll : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.r.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1ad371b366c0d69ccda6b40d69b639c6cd81ad3666cd8d680eb47a1d68f40d66d9b0e1acdad1c1ad371d33b1e06e0d69b6366c3701d68eb43ad1d680e6d871d89cdb0e36cc474b3a586da38e63671b0e6b61c6e386cd8e3670369b1cd686b61ad8e1ad34d6c6c8d730d6cd1d00
  decide +kernel

theorem pass_llllllrlrrrrrllrrlllrllrrlrlllrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.r.l.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1cec370f1d9b06ec0e761b8763b360dd80e672ce58d686d986b5a63a1b33672c6a35b30d6b4c740ee1c7386d9b0e3b1c1b66c370ec70db5365b21c76381b36364d9b1b383c678c3a74ce9d0366c6b47366ac0e59cb1b361cd9b06cce6c0ee1e1ad370d69c1e3274e8d69ad0ec7611cb39635a366ac6cb365c81b3a5c8d9366b4d473235a66d35a00
  decide +kernel

theorem pass_llllllrlrrrrrllrrlllrllrrlrlllrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.r.l.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1ad3b1b66c0d69ec39e3c3c78035a7636cd81ad3b361b3c7878f003ad1d6875a3ad0359b66c386b39d33a741c1ad39ba3c7606e0d69b3a74763b03701d68eb43ad1d680
  decide +kernel

theorem pass_llllllrlrrrrrllrrlllrllrrlrlllr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.r.l.r.l.l.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.r.l.r.l.l.l.r pass_llllllrlrrrrrllrrlllrllrrlrlllrl pass_llllllrlrrrrrllrrlllrllrrlrlllrr

theorem pass_llllllrlrrrrrllrrlllrllrrlrlll : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.r.l.r.l.l.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.r.l.r.l.l.l pass_llllllrlrrrrrllrrlllrllrrlrllll pass_llllllrlrrrrrllrrlllrllrrlrlllr

theorem pass_llllllrlrrrrrllrrlllrllrrlrllr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1b636c36c760d9ac736b606cd639bb00e9d1d3875e630ee980e6731cce61b38db618d99b8c1ad3b1d86da0d69ce3703ce3b1d0cd8799d3a19b00f1c73873c3c37a1b81cce4dd31d8763a072e4e5c8f19cc78ce60e66e1b386ce36706b4d69a8e5a6ce390db35a6a0d69b46da0d6c6b586db07337003b1d1d8e1b358d73b035b1b9c074e393b61ec07339399c8d99b8c6ccdc60d69b3706b4d9c1d9b19b0ed33601cce4db1c76235d2c3969cb478ce6399b06ce35c35c70d9c6d86b61ad8e00
  decide +kernel

theorem pass_llllllrlrrrrrllrrlllrllrrlrll : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.r.l.r.l.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.r.l.r.l.l pass_llllllrlrrrrrllrrlllrllrrlrlll pass_llllllrlrrrrrllrrlllrllrrlrllr

theorem pass_llllllrlrrrrrllrrlllrllrrlrlr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x6dc9b90db36a0ec760e6cb71c366738e06d9ab5a0766c3b6036e4dc86d5a9b3399b01d8dcd81b371c738e1b8e39d8780d9cb4e5a399b1cce603b361b66b500
  decide +kernel

theorem pass_llllllrlrrrrrllrrlllrllrrlrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.r.l.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.r.l.r.l pass_llllllrlrrrrrllrrlllrllrrlrll pass_llllllrlrrrrrllrrlllrllrrlrlr

theorem pass_llllllrlrrrrrllrrlllrllrrlrr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x73b0dc39b6c1bc0dd86e1d36cda0e760379c723a1e986ec63b06d9e1b3c1b370d9bc07a3c3d1e80f2e4e5c8e59d2c0d9d38e9c369e1ad3a0d9b06d9ac6d00
  decide +kernel

theorem pass_llllllrlrrrrrllrrlllrllrrlr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.r.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.r.l.r pass_llllllrlrrrrrllrrlllrllrrlrl pass_llllllrlrrrrrllrrlllrllrrlrr

theorem pass_llllllrlrrrrrllrrlllrllrrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.r.l pass_llllllrlrrrrrllrrlllrllrrll pass_llllllrlrrrrrllrrlllrllrrlr

theorem pass_llllllrlrrrrrllrrlllrllrrrllll : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1b37871cec3706ec38e761b80d9b479c36cda839d836b9397886d5a9ab9681d8f380f386d6c9cb660763b81b9789cbc439b38e66c39c6c733603b1b66d0036e4dc86cdc71cf0f06e38e761e00e6c6db0e3b136d871d98872d9396ce0d9cb3961cd59ab507636c1b3636b435b06ce59cb0d9ccd8d9399b1b20ec6d6c0e71b1cd8d9cb06ce6c01b366c371b8e39371c7480
  decide +kernel

theorem pass_llllllrlrrrrrllrrlllrllrrrlllr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1b39c731b8e371e0371e38e70d9c7383ce1dc1cf06da6b90db60ec7600db3687365ce386e339c700e71cb371c7621b36c8d9c7386ce35c1b5cb0db60f1e0d9b1b61ad806cda366cb93719c80
  decide +kernel

theorem pass_llllllrlrrrrrllrrlllrllrrrlll : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.r.r.l.l.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.r.r.l.l.l pass_llllllrlrrrrrllrrlllrllrrrllll pass_llllllrlrrrrrllrrlllrllrrrlllr

theorem pass_llllllrlrrrrrllrrlllrllrrrllr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x72dc63c5b8e0
  decide +kernel

theorem pass_llllllrlrrrrrllrrlllrllrrrll : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.r.r.l.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.r.r.l.l pass_llllllrlrrrrrllrrlllrllrrrlll pass_llllllrlrrrrrllrrlllrllrrrllr

theorem pass_llllllrlrrrrrllrrlllrllrrrlr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x6cd8ee1e1e63b076e4dc83d83b366c1db00
  decide +kernel

theorem pass_llllllrlrrrrrllrrlllrllrrrl : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.r.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.r.r.l pass_llllllrlrrrrrllrrlllrllrrrll pass_llllllrlrrrrrllrrlllrllrrrlr

theorem pass_llllllrlrrrrrllrrlllrllrrrrllllll : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.r.r.r.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x738d8ec71ce0ec786e1dc3c39c0d96ce1b38d9c1d9b0ecd83ad1d681b63c9e4763b01b363c761b86b63874db4370d6c7039ad35a397272d01b3636730d9cc6ce703b361d6c1d68eb40db1d3a3b1d036c9cb6478b93b1721cd69a9cb4d4078f0d9c6cf03b1d84e9d1ad35a1d8ec2369b4736370d731d0e731b86b98e81b36a366731b33986ce36c70d9c6ce00ee1e706cdc367381d8ec274e8d69ad0ec7611cb66396e383b172762e43566ad686ccd8e670d9c7386ce3800
  decide +kernel

theorem pass_llllllrlrrrrrllrrlllrllrrrrlllllr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.r.r.r.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x1cb71c396f0e0d9d86d368f87a1d8f406cd9cb396078e3973872d9c1b360e6738d681b364d9b4763c236c6ce59cb039c69bc396ce0d91b339c6d00
  decide +kernel

theorem pass_llllllrlrrrrrllrrlllrllrrrrlllll : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.r.r.r.l.l.l.l.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.r.r.r.l.l.l.l.l pass_llllllrlrrrrrllrrlllrllrrrrllllll pass_llllllrlrrrrrllrrlllrllrrrrlllllr

theorem pass_llllllrlrrrrrllrrlllrllrrrrllllr : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.r.r.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x6cdd8369cf380d9bb06d39e700eb475a1d68eb40d6770e1acdb361c1ad3cd86e0d69b66c3701d68eb43ad1d680
  decide +kernel

theorem pass_llllllrlrrrrrllrrlllrllrrrrllll : extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.r.r.r.l.l.l.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.r.l.l.r.r.r.r.l.l.l.l pass_llllllrlrrrrrllrrlllrllrrrrlllll pass_llllllrlrrrrrllrrlllrllrrrrllllr
