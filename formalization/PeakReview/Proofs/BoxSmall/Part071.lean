module

public import PeakReview.Proofs.BoxSmall.Part070

/-! Appendix B, small tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7656 leaves, numbered 549877 through 557532 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.SmallProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrlllllrrrlrlrrllrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x72cf1c78e0d9b8f039c731ce361db0f0f1c3b61c78e06cd6b472cdc71ce0367372c0d9b6372e41b9c0d67638e706ba71c86b4d68e5c9cb90d9c6e1b38dc1d38d8dc78366c6ce01e58e8d5a6b4d686e38e70d9c6ce1b38dc01b9723a359a9cb4e5a1b8e371c3671b386ce3700e66cd69a8e5c9b8d8dc60036e46e586cb64d9738c36e1d876387335ab472cd9c720d9b368366d3686b600
  decide +kernel

theorem pass_llrlllllrrrlrlrrllrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x738d738e70369ae46ce6e5c836e0d73a1b60d9e586cd9c6ce1b38e70d9c738078dcb9366c6ce01d8e8d9b1ce39c3671b86e360366cd9b2e400
  decide +kernel

theorem pass_llrlllllrrrlrlrrllrlrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.l.l.r.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1e38e70de1e1bc3c0e9c738763b0ec7603969ad1cce4e6721ce38dc70d9c6ce0dd3a1e3c26c6b568e6726cf0d9c0db6073a70de3c0dc36b472ce71ce06db00366e46cec71d381ab5356a3671ce1b38dc1d8dce390f0e7470e6e58786e38039c726e3c3b1e072cec761d8e81ad35a397272e43671b386ce36706e6c378f0370db1b9c721b60db31f11b1d3cb0f006b9c738373390d5a9cb4d68738dc371b0e7471b386e38d9c00
  decide +kernel

theorem pass_llrlllllrrrlrlrrllrlrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.l.l.r.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x763a366b4d686e38dc70d9c7386ce3700d9b639726ce36700e66cd5a8e71ce1ce370dc701b36c6b9c7300
  decide +kernel

theorem pass_llrlllllrrrlrlrrllrlrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.l.l.r.l.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.l.l.r.l.r.r.l.l pass_llrlllllrrrlrlrrllrlrrlll pass_llrlllllrrrlrlrrllrlrrllr

theorem pass_llrlllllrrrlrlrrllrlrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.l.l.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1ce363c71ce0f1e1b8763c39c0
  decide +kernel

theorem pass_llrlllllrrrlrlrrllrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.l.l.r.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.l.l.r.l.r.r.l pass_llrlllllrrrlrlrrllrlrrll pass_llrlllllrrrlrlrrllrlrrlr

theorem pass_llrlllllrrrlrlrrllrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.l.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x6e4de2397274ec3a740
  decide +kernel

theorem pass_llrlllllrrrlrlrrllrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.l.l.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.l.l.r.l.r.r pass_llrlllllrrrlrlrrllrlrrl pass_llrlllllrrrlrlrrllrlrrr

theorem pass_llrlllllrrrlrlrrllrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.l.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.l.l.r.l.r pass_llrlllllrrrlrlrrllrlrl pass_llrlllllrrrlrlrrllrlrr

theorem pass_llrlllllrrrlrlrrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.l.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.l.l.r.l pass_llrlllllrrrlrlrrllrll pass_llrlllllrrrlrlrrllrlr

theorem pass_llrlllllrrrlrlrrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1ce3969cce366c1d8f0ec70d9cdcb906dc1b9d836c0366d8e5a7638f1c0399acd9c6ce0f1c726dc3b0ec7806cdad1ae71c80
  decide +kernel

theorem pass_llrlllllrrrlrlrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.l.l.r pass_llrlllllrrrlrlrrllrl pass_llrlllllrrrlrlrrllrr

theorem pass_llrlllllrrrlrlrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.l.l pass_llrlllllrrrlrlrrlll pass_llrlllllrrrlrlrrllr

theorem pass_llrlllllrrrlrlrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x6d36370
  decide +kernel

theorem pass_llrlllllrrrlrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.l pass_llrlllllrrrlrlrrll pass_llrlllllrrrlrlrrlr

theorem pass_llrlllllrrrlrlrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1d35d3a3a7439be261d3cc0e0fd0a6ba74749d3cc3a74183aebd1e85875e3c3d1e83075a3ad061d75e2f47a0c3e60eb475a0c0
  decide +kernel

theorem pass_llrlllllrrrlrlrrrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1aece1d9c1d68eb418d9b1ce38dc70e71c6ce0dbc46e1b97272e703706cd8d8db39c781b80e6738e9d0c74cd69ad35a1ce39c366e1b37006ce71d3878a366cd668e71c9cf0e7006b4e71ce1d3b0e76078bd1e06b9397236731b3983b38767075a3ac035a72cf87838d69ad1ae4d721d70ee0eb1d6000
  decide +kernel

theorem pass_llrlllllrrrlrlrrrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1aec7670763ad063c7878f06c6d8e3b1c371c7b0e0db1b1e6c3b606f87c0dc3b93721da035a6e71ce0e35a6b46b4d68770d9b83b38767006cf16372e471ab535a6b4366e1b3c1d9c366b801ad39e1cf073c39d81e3c3d1e81ae4d7235cc6ce60eb1d61d68eb4035a73c39c3a761d3b03c787a3d035c9ae46ce6367307670ece0eb475a000
  decide +kernel

theorem pass_llrlllllrrrlrlrrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.r.l.r.l pass_llrlllllrrrlrlrrrlrll pass_llrlllllrrrlrlrrrlrlr

theorem pass_llrlllllrrrlrlrrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x6cec6cd879c3b381d8ed08db1b1ccd8d9b0e71ce1b38e7035b1b741b636e06cd98d9b639c72738e700d9b346cdb1cb39c7380035b36366e0ece1b36703b61db075a3ad01d38d9c6ce1b38e639c6c1b63b0ec760d9b37886ce9b97206cd9b0dce800
  decide +kernel

theorem pass_llrlllllrrrlrlrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.r.l.r pass_llrlllllrrrlrlrrrlrl pass_llrlllllrrrlrlrrrlrr

theorem pass_llrlllllrrrlrlrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.r.l pass_llrlllllrrrlrlrrrll pass_llrlllllrrrlrlrrrlr

theorem pass_llrlllllrrrlrlrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x6cc
  decide +kernel

theorem pass_llrlllllrrrlrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.r pass_llrlllllrrrlrlrrrl pass_llrlllllrrrlrlrrrr

theorem pass_llrlllllrrrlrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r pass_llrlllllrrrlrlrrl pass_llrlllllrrrlrlrrr

theorem pass_llrlllllrrrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r pass_llrlllllrrrlrlrl pass_llrlllllrrrlrlrr

theorem pass_llrlllllrrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l pass_llrlllllrrrlrll pass_llrlllllrrrlrlr

theorem pass_llrlllllrrrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x74e5b78e6c39c7380db672e40e6cd9b1b361cdc366e01e70dcb9396e38039c6e8de5c9803e709add86e1d8ed839e0738dd86e00ec6cd8d9b39ce1cf0739c39b806da39b2e71c371c738e01adb1cf0f0e7873c036c7371b1cd86f0dc3e1b801d78f08e9e5cc60ebc7846f38f1c3007c7878f81e70399d8f360f1d83cd8766d0763b03a79873a1d8ecc3a7400
  decide +kernel

theorem pass_llrlllllrrrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1ad8db1d8f383b1d83b1b59ab5a07c3b80ec6e6ec0763b81b4dad35a366c6ce603ce1d9b6400db9c3978e073719e3c361cf0e3b1d86e00dc6c736366d9b4d81e3b606b6d839da06cd9b4d8e6c73603ac6d5a9b2d9036cd99ce3c07636b4d5b4006ce6678f0e780d9cf0e70e786e0ec761ce1e3b0f1c00
  decide +kernel

theorem pass_llrlllllrrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.r pass_llrlllllrrrlrrl pass_llrlllllrrrlrrr

theorem pass_llrlllllrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r pass_llrlllllrrrlrl pass_llrlllllrrrlrr

theorem pass_llrlllllrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l pass_llrlllllrrrll pass_llrlllllrrrlr

theorem pass_llrlllllrrrr : small.l.l.r.l.l.l.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x7635b9397383b61cdb41db0f600f8f0b1ae5ce1ce39c1d3b720e9db03d87b3003f0a6f385db0ee6087c785378f0f1b833d987b3040fc7a161fa3d0b04d9c6dad0f26b91e63b30386b3636b4d686b935c8ecc7660707a2b4d69ad1ec1d98ece09b43a7615a72e4e6723b1d83b38799c1374e881ec75a1674e8b0f5a3ac2ce9d1608
  decide +kernel

theorem pass_llrlllllrrr : small.l.l.r.l.l.l.l.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r pass_llrlllllrrrl pass_llrlllllrrrr

theorem pass_llrlllllrr : small.l.l.r.l.l.l.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r pass_llrlllllrrl pass_llrlllllrrr

theorem pass_llrlllllr : small.l.l.r.l.l.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r pass_llrlllllrl pass_llrlllllrr

theorem pass_llrlllll : small.l.l.r.l.l.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l pass_llrllllll pass_llrlllllr

theorem pass_llrllllr : small.l.l.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x6d63f09e39e0f3839e1b80d9b31e70bc7686f03a6d876373073c3a6d681e8db43c7a00f877c2c0eb371763b08771678e2ec76104
  decide +kernel

theorem pass_llrllll : small.l.l.r.l.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l pass_llrlllll pass_llrllllr

theorem pass_llrlllr : small.l.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x6aeb475a14
  decide +kernel

theorem pass_llrlll : small.l.l.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l pass_llrllll pass_llrlllr

theorem pass_llrllrlllll : small.l.l.r.l.l.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x78bd13b1d135a6b45d5a8eb418d6c6d1d368d873354d4e6765c8e1b3606b5d3a25b4c72d1ad23ad20
  decide +kernel

theorem pass_llrllrllllrll : small.l.l.r.l.l.r.l.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1d72747922d95b3353591e50e5c8e5d24d9e8b1ccd59ad3587c606ce99d35a1c35b59a381ad37a3d066b6635a3b31b3660f1ce1d8ec035e8a6d335a6b1ae4d68738cf101af47a06ccdc63666c8d66d8e1acd9835a6b472759b0eb01aeb18e8f24e99acd36669ac39726b8e39c06b6b1d06b56b346e50f303f38c4e8e90e5a6a6e33939686eb4d466c6b1ac81ad6c98f23a635ca9ad5b261d3b03365a6a6ad935a1ec4356e63a3a466d53a035a66d398d9a0
  decide +kernel

theorem pass_llrllrllllrlr : small.l.l.r.l.l.r.l.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1ae4d9a369b30d6ce74631ada61b635b03b19cb6b53a831e3356ea618738ece636730ec76076763a039c75b1b4763a0ee900
  decide +kernel

theorem pass_llrllrllllrl : small.l.l.r.l.l.r.l.l.l.l.r.l.ok :=
  Task.join small.l.l.r.l.l.r.l.l.l.l.r.l pass_llrllrllllrll pass_llrllrllllrlr

theorem pass_llrllrllllrr : small.l.l.r.l.l.r.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x74dc8e9b43d47a0f31d84d69bb1d6833ac6cd8763b307c41aec54f4e896cad66b1a887d6857ac28f5a3d0aeb1d141d28
  decide +kernel

theorem pass_llrllrllllr : small.l.l.r.l.l.r.l.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.r.l.l.l.l.r pass_llrllrllllrl pass_llrllrllllrr

theorem pass_llrllrllll : small.l.l.r.l.l.r.l.l.l.l.ok :=
  Task.join small.l.l.r.l.l.r.l.l.l.l pass_llrllrlllll pass_llrllrllllr

theorem pass_llrllrlllr : small.l.l.r.l.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x739635ad35a0eb4de52372470e9ae46b4d6c8794cd5bd0a6add3141c8d69b469ad2d72743aa30
  decide +kernel

theorem pass_llrllrlll : small.l.l.r.l.l.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.r.l.l.l pass_llrllrllll pass_llrllrlllr

theorem pass_llrllrllrlll : small.l.l.r.l.l.r.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1b39b4366c36c6c39c6b39678e3981ce366e581b39c36730366d31b361ad35a1b396763b0d86e50e66e58c35cc6b6039726b91b68ce4e5c86ab598ea38e53568e5a6a6d8ce4e5c86b334d9b1ac6b306e86ab958d6a386b54da8e340
  decide +kernel

theorem pass_llrllrllrllr : small.l.l.r.l.l.r.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x7673c2f84366d395e38c0ddc0ecd1b5729e3c339e107ac0f4ec2f44d46e59d8e31b41ec1d3d3b0bd84d83836b4d4d69871da31d3391ba538dab35a6a1c3666d8c1bc4e36ad470d99cc3b4c79835a6b453559ad28f19c9ac6d6339396872b5b1ac6b21b68365c99b1ad4e3835a6ccdb18e6723b31d983b361d61d68eb0366c1ad365c9cb1b00
  decide +kernel

theorem pass_llrllrllrll : small.l.l.r.l.l.r.l.l.r.l.l.ok :=
  Task.join small.l.l.r.l.l.r.l.l.r.l.l pass_llrllrllrlll pass_llrllrllrllr
