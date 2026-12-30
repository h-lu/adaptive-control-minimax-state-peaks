module

public import PeakReview.Proofs.BoxSmall.Part058

/-! Appendix B, small tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7494 leaves, numbered 457620 through 465113 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.SmallProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x6b70f0ec70d7361d87623b345d27662e4397272d1b3398e67306d8cd98d99b0d9b471b386ce35c03669b1ab356a3659b2e40e59d2c6b472d35399b1b236671b26ce38d9c06ad6c6b603b35a1d1d89d69b0e8eb11d4b3a586da38d98db1c6cc369b3561c6e387368e367035b1ad86e1b361b36370d6c1b3963668e6cd83667360da69cd87601ad34d9c6c9ce38e478e393b1c72072cd8d63666c73386ce370d9c706cd8e3b1c35b8761d8e035b39636680
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrllllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x1b399b1b2738d8dc7036d836cd86e0d6c72ce5c86db06d8f039b1b38f0dc70d9b61e1d8e06d69ad1cb4e5a0739672c36acd5a81b36397278b90dad353969a8366c6d680
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlllll pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrllllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1b66cd0f0ecd136cd6871d988ecc5d2758b0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrllll pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrllrllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x75ac3ad83ad1e833b38767075a3ad063666ace58d1d9b07698e86b966c63b30eb31d074e8cd1cd8e36d1c39a71b38374c6c6c6d35b0d86ccd8db1c0d69b3361ad366c1ad359cc35a6b600
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrllrlllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.l.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x74e3a4e9d1d234e6726cd1b398d9b0758eb0eb4780d69a6acd97239c727638e40e59a66cd35366c6c8f1e1e21ad6c6cd80e719a66b3670d9ce0d66ce1b35c0f47861b33671c9b8e391d8b93a5d206b366c738738e7068d6ce58d680e9ae59a61d3ac1d3a8f40e74e8e9d071b66b4d43873a7474e838db3561c1b35a6b43a74763b03636ad472d35a359b1acd81b8366b4d6874bb11b1b563566cb643606b4d69a9ad351b1b0d69b363360d69b363c3b1e0d39a1ad35e267300
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrllrlllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.l.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x7c78574e8a3aba560eb475a0ceb1d9c1d68eb418
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrllrlllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.l.r.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.l.r.l.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrllrlllrl pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrllrlllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrllrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.l.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.l.r.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrllrllll pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrllrlllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrllrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x6b4d9e2673435a6cce60eb3661d6b03d1e84d9b31b3987663b30758eb08da6c735b06b61adb0ec1accd6c6cd0ed835b361d81ad63b0e93a747487339399c8dc66e31b8cd983666cc6ccd986cd8d99b0d9b1b3600
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrllrllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.l.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x6ce364e71c723a71c9d38e436c6b4d68d69ad035a6b47366ac0d9cb1cb3473566ad41b339b035c71ce1ad8e391cb346b4d4d69ad0d66cc6cd86cd6366c06cd36366ac6cb365c81cb39634d59ab51b36339c60d66cd6c035763b0ec7831acd9cb1b341ad98ed3606bc598d72ce5c8d0d6a75a60399cc73391b8cdc63719b8c1b339b470d99b6383666c6cd5a8d6361b33635b1b1b00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrllrllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.l.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x6b4d9b31b361d63b078f09b3a74435a6cd8f0ec7834e683d63b0f1e0ce9d1d3a187c787899d3a3a74303e84d9b31b3661d98ecc1eb08
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrllrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.l.r.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.l.r.l.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrllrllrrl pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrllrllrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrllrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.l.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.l.r.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrllrllrl pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrllrllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrllrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.l.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.l.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrllrlll pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrllrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrllrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x73398e6730db1c7631b638ec60d99b1b35636788db41b36369b1b606b4d59cb1a73a5835a6b4ce6c036c6b935c8d9cc6ce60399a73347336399b06cd68db43670d9b878369ac6d9b06b706cdb0ec0735a6b47339399c80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrllrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1cce6399cc39c738738f1c0e9d1e866c6ad4d5ad0d9b31b35875c3ac0dba74074e8e9d0cd8d69a9ad351b3639c3b1e06dd3a01ad3669b346cd8d9b0758ec3b4781ce9d1d3a035a6cd35a366c6cd83c78788e74e8e9d0036c6b935c8d9cc6ce60365b346ce399b0738e671b2738e367036d839ad86e0d69cb3961b6c1b6370366e46b8e3c70d6c7876381b5a6b472e4e5a06cd9a36acd581b39639672c36ad4d69a839a6da01ce5a6b47339399c80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrllrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.l.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.l.r.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrllrlrll pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrllrlrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrllrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1ad35a397272e436e9d071b56a6b4d68386dd238db35a6a1c1ccd8db1ae4d68d9cc6ce6070e66c6d8d69a9b36366c0e036ad4d69ad036a6ad46d6ac38db18db471b30e6ad4d96c871b68e1cd6c38d9c06d9ad35a035a6b472e4e5c86d8e36cd870d9c6d8e0e66c73566c38733639ac701b56a6b4d681ab535a6b4371c731b38d86d8e3670d9c6c0dad69a80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrllrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.l.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrllrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrllrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrllrll pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrllrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x6ae9af46789874ea1ea3d0635d69a2e93b31748e59a0d74e8cf44c75a6835e8f0cc6ba9674b1a1b53acc0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrllrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x6cd9a3c71bb0f078e371e06be198d99cb939723d19e8835e3c3c4c6b9c7272e46835a6b7271a1d35cb34c036c6ce3b35a1d1d989d9b0e3b310366c69cec3760e6d61f039d87b0736c3d80d6a75a61d3a1d3acc3a7406bc5c9cb91d2cd80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrllrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1ce3a5d274ba4371c73c3c1e38e761e06ccce9ad1d8d6c1d8f0f1e0366b46cd8d71c6ce1ad3c36700e719a66b4d68d6c743c787886ccd9ab1cb939720359e3b0f1e0c6cd37272e474f0e70e9d1ce01abb1d8763c18d99b2ce5c8e59a00db1b937236cd9cb076879b0e86d9b343b0ecd103966c6b4763c39c3b1e1b83b1d86e1d8eb4370359b36346b66b41ad98ec1af17898eb6360d6cc76601b3397278b91d8b3a580
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.l.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrllrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrllrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrllrrl pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrllrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrllrl pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlll pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrllllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x762e93b163668d99cc6ccd86d8e3670d9c6c1ce3635c366c70d9b1b61ad86b6380
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrlllllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.l.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x6d9ad35a0e36d8636b56a1c6d8c36c6b4d68d99c9ccd071cd59ab0e1b6356a7334d90e39ad1c0d69a9cb4e5a1b336366c3666c6b381b86cd8d9cb0dc1ab356a3659b2e4370d9b1b06ccd98d99b0e671b31b38d835a6b86b4e1ad35b0e9c0db1ab535a6b40d966cb91cb3961cd9ab503671b26ce38e4738e4e71c86d8d5a9ad3506b4d68e6b600
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrlllllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.l.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x72cd8d6356a6cd351b38e364d6c71e380d6d35b03666cd8e59cb079b035a6c7336364d9c71b8e0d6c71d8e1adc3b0ec41ad6c6b41ab9672e472ce960ecc0d7638e4ec71d23a59d2c1d661d9a6c3a1aec5d27662c6cc3b30eb4d10
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrlllllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.l.l.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.l.l.l.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrlllllrl pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrlllllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrlllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.l.l.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.l.l.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrllllll pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrlllllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrrlrrlrllllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.r.l.r.r.l.r.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1acd9b3960ee0db3687435b8e59cb0768769ac3a0ecd361d1d6275a68ba43719b8c6e33661cd59ab50e36c70e6b61c6ce06cd58d59b2c36366c6c369b46c6cd8356a6cb646cb939c721cdab506d368dd06b6366c36d8366e00
  decide +kernel
