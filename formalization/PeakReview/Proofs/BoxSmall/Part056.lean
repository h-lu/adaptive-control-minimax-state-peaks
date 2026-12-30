module

public import PeakReview.Proofs.BoxSmall.Part055

/-! Appendix B, small tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7970 leaves, numbered 434419 through 442388 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.SmallProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrllrrlrrrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.r.l.r.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1d8eb42ba745366c766c36d81b3636b1b606cd8ec6d9d30366c6cdb01d6cc3ad83ad87a072e4d72399cc733983b31d987663b300eb475a15d3a29b36366d835b1ad835b1cce61ad8ec0f47a1e88d726b91cce6399cc1d98eb0ecc758035a6d39bc5835a6cd9b0369cdb06d36c0f47a1e88d66cc6b3661acdb1c359b4e075a3ad0eb475a01ad35a6b661d3b074d6cc3a741a6b366359b30d66ce1acd9c0eb475a1d68f400
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrllrrlrrrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.r.l.r.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x6ec6cd878ec0db0ee4e5c86db0366cd8d9cc3b1b3981b61b65b361b38e71c0db60378f0f81ba7474e81e5c9b90dab5356b406cec761e3b0374e8e9d0378e39c70f1c6e3c06d69ad1ad35a00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrllrrlrrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.r.l.r.r.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.r.l.r.r.r.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrllrrlrrrrlll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrllrrlrrrrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrllrrlrrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.r.l.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1cec3d839b7387c06f380dc7a1cec37980d78f0a6adc78749ce391a1b53d2cd8c1d35ce33c4c3a7580
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrllrrlrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.r.l.r.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.r.l.r.r.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrllrrlrrrrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrllrrlrrrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrllrrlrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.r.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x770f360ec760cecd8766c1d68eb418
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrllrrlrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.r.l.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.r.l.r.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrllrrlrrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrllrrlrrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrllrrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.r.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.r.l.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrllrrlrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrllrrlrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrllrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.r.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrllrrlrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrllrrlrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrllrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrllrrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrllrrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrllrrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrllrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x6b4
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrllrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrllrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrllrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrlll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrlrllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1ad3968e66c73360db1e63cc3cc7981b1b397272e473398e67303c1b63c9e4798f303639cb4e5a399cc733981e06cd8ec761d8ec0dba740dc738ec6371c7630d9c76386ce3ce1c06d9ad35a035a6b46b4d68758eb0eb1d606d86cd8dc71e8c6ccdc61b38db361c3671b6380db35a6b400
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrlrlllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x72f1372378f0f81b363ce1e6c1dc3cd807726c36738f0e9d873839c7873b0dd801b3c78788e5b272e70766c3b360f361d6c03cb361b8ec761b86cd8f0736c3760e6c7801b6399d8ec3c7603ce1b371e873b0dd81b8f0dc7b0035a6e70de0ed1da1d8f4075a39c736c376836c760db1eb06d8f000
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrlrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.r.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrlrllll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrlrlllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrlrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1b3c371b839e1b3c0eb51d7c28768eb40e6731cce61b398d9cc1d68eb43ad1d680
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrlrlll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrlrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1cb9c37383b4768763b40d9b1b3986ce63673075a3ad0eb475a039c735e3c3e039dc9b903b1ccee1dc1e3b8076378e371e0f16e3c00e6d873b9360735e3c3e03b1e5e3872e7001ab5365b3836763b0ec7606c6d69cb47336399b03c1b3cc798798f303639cb4e5c8e6731cce60781b3b1d878ec0dba740db38e71ce0d9c6e3701b66b4d680d9d8ec3b1d81b74e81b39c731ce398738e70e71ce036cd69ad000
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrlrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrlrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrlrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x6ad4d5ad0db619b8c6da33c61b5a6b46b4d6838db35a6b41c36b4d68d69ad071b66b4d68380
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrlrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1cb939788d9b8f0dc6ec0e786e37406ce6731cce61cce70e67301e5e272f10dccd399a399b1cce601ce36c6ec1b63c1b6374369d80d9b1cce6399cc366731b33660378b93c586ce669cb473398e66c01b39e1cf078e7039b1b39c36738367386ce6c03b93721ce71b87638e7078f0dc3b1e1ce00e673c3a7839e1ce06d4db2359b386b36706cd9b0d66cd806e59cb0d9d8e39c39c6c3b4787386ce37000
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrlrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.r.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrlrrlll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrlrrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrlrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x6e3c39c738371e1b8dc0d69b33661ad3787c1d8f09ba743b1d841d9b30eccf47a180d69ad1ad35a1acd98d66cc3b3876700
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrlrrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrlrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x738d9c396cf0366cd86b4d9b3079b0ecd80d69ad1ad35a1b366359b30ece1d9c03671dc9c36cd8d9b0d9c6ce700ec7726e40dcb9e0e5ce06cd9cc733986ce70e6738079c36cb64d9733803b1ce71b361ce39b01d8f2e4e5c81dce1c366ce70d9ce0d9b86ce700f31b71c738e1e38dc7001b36a36d871b8c6db0e37186d69ad1ad35a0e36ad4d5ad070dad35a35a6b41c6d5a9ad35a0e00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrlrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrlrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x76367370d9b83c7700ec6f17b0e1e2f1c0378b1b936367361b4db0770ed80758d9cece0f60dd9a1e0dd8786e8e00e6bc787c0763cbc6397206ce6763c3c780ec6b71e1e3878e3c70035a6b335f0cc6b671ac1af1663ad306d4dce30e9d6607a2c1ad3574ea3a4e9d18c1ad35d3ac3a743a747a0c3a6b66980
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1f361d9ac1da3b419f1e1674e8b0f63b0b3a74583ad1d6830f678f0f830eaec761e3c183ad1d6833d8ec3b1d833a7474e861ec758763ac19d3a3a743075a3ad060f63b42bad1d6851ed1e8575a3ad0a0cf670ece0eb1d60cdd3a187b31d98758eb066e9d0c1eb475a15d3a28f5a3ad0ae9d1418
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrll pass_llrlllllrrrlrllrlllrrrlrlrllrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrlllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x6b4d69d1d3a1a6c35a74b3360f4e8ec4cd87666c0cd69ad1d3a18d59ab1ab361b1b36361ad358d8d9b06cb53671b235e239b0da6d1b6835b1a731b3606ad8d99cc35b1d835a6ad661d3b01ad35a3969cb4399c9ae46b366359b300d69acd86b4d6c1d6c3ad066b4d68e9d0c6cd8d70d6c70d99b1d86b6383a761d274e8c35a6a6b4d686b935a359b31b3600
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrllllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x6ccdc63666e30d66d8d8d86b369a6c0ecd8766c1d68eb40dd3a1d3a3a740dc66cc6e33661cd9ab0e371c39b1c6cc1ccd8d9c366c6b83599b1ce3706cd8d6c06d8d5a9ad35a03666cc6ccd986b36670d66ce075a3ac3ad1e06d8e974e81b336364d9c6c6ce383671c6c9ad8e3a703a6acd69ad00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.l.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.l.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrrlllll pass_llrlllllrrrlrllrlllrrrlrlrllrrllllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrlllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1cb93972399cc7339839a71cd9ad350e1cce39b56a1c1ba74336366b4d686b4d68d726b41b0dd3a19b1b35a6b435a6a6b4e836039ab35a6b40d69ad1cce4e5c86db0cdc636d19b30dab1ab535a6a1b1cda386d8d6c3636701b6ad40e5a72d1cce6399cc1b38db61c3666d8c37499b1ad58d68d86b36369a6c07366b4d681ad35a3969cb43666cc6ccd86cd8e3670d9c7036d80
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrlllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x6acd69ad0d99c9b3391b33718d99b30370dab51cb4e5a366726cce41b0d9ad35a1cce4e5c8d99b31b336606e1b5635a6a6ccd3968360
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrlllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.l.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrrlllrl pass_llrlllllrrrlrllrlllrrrlrlrllrrlllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrrllll pass_llrlllllrrrlrllrlllrrrlrlrllrrlllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1d335e4c6b5cce461ae63796306b4e66cd8d9c39c7383c5835a6b966c606f44399e98ec3cc70d6cd8d68761d988d74b035d8f30e9d83a759874e831e9674b1d03574d73a3c3c4c3a6b543d47a0c6af2cd8d4747589d698ba474b341af46663ad340
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrrllrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.r.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1d668ba4ecc58d9a366ac72e4e5c86d9ad35073636d06cd68dad8366c1b2ce58e59a39ad3535a6a0d9b1b5b035a6a736686b6c06acd6c67363c1a35ad8d6835acc766835e3c3c4c6b9672c68753b300d99ad8e3c4ec71e23b16752c0
  decide +kernel
