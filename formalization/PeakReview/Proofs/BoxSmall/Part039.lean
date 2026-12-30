module

public import PeakReview.Proofs.BoxSmall.Part038

/-! Appendix B, small tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7767 leaves, numbered 301488 through 309254 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.SmallProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x6b4d666bad1e87a3d063666ba74749d3a318eb4c3b34c7435acc7661d48d60d7a2cc6ba9674b1835a6ae9d4749d3a31874ecd303d160d69ae9d98749d3a8c60
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1aeb47a1e8f418d699aba769874e874ea3d063b34d835d2cd31d435e8ccc75a6874e83d160
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrlrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x74d6b30e9d0f47a0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrlrrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.l.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1e8b33e8b33ace61b35b075ac3ad8186b4d74d6c39d0f47a0c1d75a3d0f47a0c3af459818d699accd99b361d86b63b06b35b18ec3b31d074e8e93a7460f2cd8d60d762e4ec58d61d983666b66c63b30ecc7435acc7661d23587669b07a59d2c63a0e9d1d274e8c0d74d7a2cc3a750f47a0c6bad345d27662e46cc0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrlrrllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.l.r.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x6cccd763c2c6b33671b26b38e478b06b6635b396341ad35ce39c39c630e9d9a607a2c3575b1ad0e8ecc4ecd361d1d48ea59d2c0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrlrrllrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.l.r.r.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1b34d8e966c6b1b336364d99b1b3383671c7386b638ec701ad9b1b3606ccd966cb91cb3960ecd81ad36366c6b86b638734dc3b0d6c706b63b0ec70db1d1d20d72ce58d6835ce393b1c7239674b075981ae9c7272c63acc3acc7435acc7661d20
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrlrrllrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.l.r.r.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x74eb30e9d0e9d18cf47a15d63ac29ad63cc3b1d0da7661d3a0f458d99b31b33661b3399c3666ce075b0eb43ad1d6807a2aeb1d853a5d274b19b3366359b0d99b386b360e6b47878f006b4e9d61d3873a319ad35a66c35a6ccd835a6ccd86b4d9b03d1e87a3d00d69accd69b361ad35b06b4d6c3a76078b01d68f43d1e80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrlrrllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.l.r.r.l.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.l.r.r.l.l.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrlrrllrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrlrrllrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrlrrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.l.r.r.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.l.r.r.l.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrlrrllrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrlrrllrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrlrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.l.r.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.l.r.r.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrlrrllrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrlrrllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrlrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.l.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.l.r.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrlrrlll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrlrrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrlrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x74b93a58c
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.l.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrlrrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrlrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x7a2cceb475a1d8eb418
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrlrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrlrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrllllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1ad33599ad8d6cc35a760d69ad9874ec0d1aec59d2c6b41ae9d1d274e8c63acc1ae9d61d3a1e8f418f4b3a58d60d6b31d981e8cf4435d98b3a58d6835d663a3a4e9748d1d660
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlllllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x1d2cd8d3b1674b1a6ce39c3671b0d9c6ce1b38dc0d6c6b61d3b074ec3a7406ccd972738e4762ce9606b339c71c9ae38f1c1d38cd0eb63581d2ce58cd9b1b3706b63b06b635b435b1d81d3a3d0f4435e38e4ec5c8e966c0d99ad8f0e4d69c748d1d69b01ad4eb4c3a743a751e80d769a38e93acc5d23a59b03666b9672c6a3b30eb313cb3631d1d988d9a1d69a0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.l.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.l.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrllllll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlllllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrllllrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1b36358f1e1b8738f074ec3c39d8781b3366c72ce583cd83b35a1d0d5cb397239674b07661d69b0e80d72e4e5c8e966c0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrllllrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x733b1674b0f1c738e1e38de1e06e4dc8f31749d98b0d5a9b2d686d8e3670d9c7383669b1b8f06cd8d700d9b1b8d9c726e38e40e59cb1ad1ab53969a8d9c71b8e1b363c3c701ada6ce580d9c74b3a586ce399b0dc71ce360d666c6cdb06cd8d6c1b3398d99cd6835b1db006b4d9b1d8e3c4ec71c81b34d8e66c6c9ce36371c1ad8f0ec70d6c761d20d6ce58d9a00db1b93636d68761d89d9ad0e3cc40
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrllllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.l.l.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.l.l.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrllllrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrllllrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrllllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1ce3b361c749d62e90d973386e38e71c1cd8dc71c9d8e3c436b4d68e5a72d0366b46d9ab035b1cb361b566ad41b36c0dc9b91d8e3a4ed1c7486da8e6731ccd86d8cd98d99b01b358d9ab365c81cb39635a36ac6cd364e66c6c8366735b0036b1b36366e1e1d8e1b6c3c3b1c03966c6b47336399b0e71b1ce360d9b1b5b06b61adb0f06d3369b3960ed835cda1d806ccd9cb1e2ce580
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrllllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.l.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrllllrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrllllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlllll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrllllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x78ba4f163668
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrllll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrllrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1f47a1e899f47a1e899d98ecc3ac75830eaeb1d8758f060eaeb475a1d68f41875e8f0f13030eaebc78789875a875a8f4183abad1d6875a3d061d7a3d0f44c0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrllrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1dc3b60ec7833b361d9b075a3ad06374786e386e3c3c7074e8cd1b7878f0370f361e0de33c781b86d6c37037c31ba747a07670db36a06cf16374e8e90ecd1b566ac03c55d3a29cb93a58cd69a9b36366c1d8f0f1e01ad4d666acd963c581ad3599b398d9b0d9b87383c5835a6b9c6738c600
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrllrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1e3b0f1e0cf361d9b0768ed063978e1cbc46d4dccc3a75983a75874e81d8ec3a783b1b8763c0e6d873b074db0ec79b00f1d8574e8a6e3c371e0e71b8f03ad87a1e8f40d726b91b398e67307670ece0ecd8766c01d8f0ae9d14dc786e3c1b8f0e707a2c6b4d68e6731b3983b3875875b0eb401ad39c73c1b9c1e8b1b398e6730d9ce1b39c0eb475a1d68eb4035a73c39c39c63399cc6ce61b39c367381d68f43d1e000
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrllrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.l.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.l.r.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrllrlrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrllrlrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrllrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x6ce6d8369cdb0366d86cdb03d1e84d66e386b371c1acd9c359b381d68eb4239d9b07b06ece583c1bcc3d0dd61e06b598ecc3a4e9d474876c38ec636d5871e30db5361c76386d59ab0e3b47035b1d8763b069ba51ab3658e5c9cb0e6b4d4d69a81af1336369ac7366c0763c3c783374e863972738e46b1b35a6a366c6cd86cd8f00d99b31b34cd9b1b3400
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrllrlrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1d8e398ee1c730ec71ce1e70e3b1c0d6c6b98763b07b09cf446cb968d9c73360d9b1b386b635c1ad8e66c35b1ad80e6b4d68d726b901ae635b0f31d83c784e74e88e5a6a733636706b63c35a70d69d87381cd69ad1ae4d680763b0ec760cdd3a18e71c738d86e38e71e06b4d5cc369ad83a6b61d3b01b35a6b436731b3986b366359b300ec761d8ec19ba7431ce3639c70e71b86e383a761ce1d3a30d9ad35a1b398d9cc359b31b35800
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrllrlrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x78b761e0f17a383678e70f1e0d1b3726c74b3606b9c73878f063cb3963581af86636ce35835e2cc766980
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrllrlrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrllrlrrrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrllrlrrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrllrlrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1cdc366e839b873703ad1d684d9ce1b36706cd9c366ce075a3ad08
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrllrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrllrlrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrllrlrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrllrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.l.r.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrllrlrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrllrlrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrllrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.l.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrllrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrllrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrllrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrllrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1ae668db3966835e3c34c7669a0dac6d9a1ad4ecc0f458
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrllrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrllllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x6b33666b6c3c3b13cda1d1d88ecc59d2c1d69b07966c6b0e86bb361d1d275a68e8e91d2cd83acc3ad361d075a68e8e93acc5d20
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllllrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1d35d3a33d130e9d43ad47a0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllllrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.l.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1accd69acd9b1ce1cd8e70686b4d6cf13075d8f0f1e0c3af1581a3666b672c72cd83b30ed347435cb396351d9875988e9749d2c0
  decide +kernel
