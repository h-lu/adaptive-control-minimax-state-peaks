module

public import PeakReview.Proofs.BoxSmall.Part018

/-! Appendix B, small tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7503 leaves, numbered 146923 through 154425 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.SmallProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrllrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.l.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1abad1d6875a3d0635a66b3366e86d3c1b370e781a35e8e393c5c8e966c0d74ec3a4e9d18c75a6835cdc39c3c7831af1672c6b06bd1663acc0f47a1e8835e8f43d131aeb31d1d274e8e91a0
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrllrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.l.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1e8f43d133e3c3c4cec758763b061d5d63b0eb4783075763b0a3af4785063a59b19e2e4e58d39c738738e70738ec78366c6e06b4d6c3a760e9ad874e80d99b8e39371c723b172762c0d699b38e371c35b1e1d8e0e7467a21e59cb1ad03966c673639d836c6e0db1cec1b636c0f47a1e886af1c789f0e391d2ce9606ccd6c761d386d3b0e9d068ecd8d80e9d9a61d3a1d3a8f403575e3c3c4c3ad43ad47a0c6ccd72e4e5c8d1d9875a626ba59d2c63a8eb311b340
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrllrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.l.l.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.l.l.r.r.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrllrrrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrllrrrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.l.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.l.l.r.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrllrrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrllrrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.l.l.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrllrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrllrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.l.l.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrllrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrllrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.l.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrlll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrllr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1d662e93b31635a366ac6ce586e1ce361b368dc366c1b2ce5c8e59cb0e6cd5a8366c736835b1ac735b06b606cd8d8d9ab1b3560d7383666d361d835a66acd96c8d9b06b69b41ad6c6c3b00
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrlrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1ae4d72359b31acd983ac761d63b0370d69ad1ccd399a1b3363670d9c6c6b381b6c0d726b46b366366c1d8f0f11b86acd96c8d9672e436d80d66cc6b3661acd9b0d66cd81d63c26e9d0e9d11b33663666c39a71b386ce360d6c6b61ad386b63b0e9e036ac6b4d68d69ad01acd98d9ac359ae1b3583c5374e868d9c6c9b38e391ce393a71c86d8d69a9ad35a00d69ce3c39c783366b4e8686b4d666b4c1f4599d3a3b1d830eba5980
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrlrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x6b335b1b361ad8ec1ad35b30e9d81e8b0d7638e4ec5d23a59b035d3b0e93a74631d69b035d35b30e9d0e9d47a0c6bb1674b1ad06bd19e898eb303a747a1e88
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.l.r.l.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrlrlrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrlrlrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.l.r.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrlrll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrlrlr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrlrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1b38d8d9c70e66c6b61ad8e0d69c74e1d3b0e90d9ad35a1ad35a35c9ad039672c6cd1b63566ad40e5c9d8e391cb3961b35a6a35a6a6b4d41ad34da6b40d99cc6b61ad8ec1accd698ec35b31d81d3a3a4e9d1872d3968d99b31b33660d66cc6b3661acd9c359b38072ce9635a356a72d351b38d936671b207638e4ec5d2358e5a6b46ccd8d99b06cd8d9c366c7380d666cd58d9cb00
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrlrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1ad35a397272d0d99a6ccd1b8cd98d99b0370d59ab1ab36586c356a6b4d46cb64d99c6c86e1b4d68d83666cc6cce61b68e366371c6cc1b3638d9c3671ae0d69ad1b86cd8736370d6c06d8d5a9ad35a06ad4e671b2365c9d8e390e6cd69a81b3363670d9c6c6ce383671c7386b638ec703b1ab35a6b40d9cb1b361cdab00
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrlrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.l.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.l.r.r.l.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrlrrlll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrlrrllr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrlrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x6ccd6c71d8e1ad8ec3b1c1d8ba4ec5d20ecd8d835cb39635a1d4359ad9b0ec3b13b4d61d1d88ecc59d2c1d69a1e966c6b0e83b34d87475275a62e90
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.l.r.r.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrlrrll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrlrrlr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrlrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1ad359cce1acd9c1ad366c35a6b607a3c274cd69ad0e9d10d69acd70d9ac35a6b61cd6834d9ad35a1d283d9b0eb60eb475a0ce9d1d63ac187ad1e87a3d0674e8eb1d60c0
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrlrrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.l.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x6b366359b30d673361ace66c0eb475a1374e874e88db619b8c6db0cdc61b635a6b46b4d6838e6cd69a870db1ad35a35a6b41c7366ac381ba74336366ac6acd86c37499b1ad36360e9d1d8ec19b1ab5359a6c8f19e30dc1d2ccd8d9b2c6c6e01b56a35a6b46b4d680d66cc6b3661ace66c359ccd81d68eb09ba743a7446e8cdc63719b30ec6acd5871cda38735a38d9c0d99b1ccd86cd8d9b06cd8da66c35b1b36036ad46b4d68d69ad00
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrlrrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.l.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x6b935c8d66cc6b3660eb1d61d63ac0e70e5a72d1b3398d99c86ccd98d99b30e71c736c386ce36c701b6c0d726b91acd98d66cc1d63ac3ac7581b86b4d68e67273390d99b31b33661b38d9c3671b3036d80
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrlrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.l.r.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.l.r.r.r.l.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrlrrrlrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrlrrrlrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrlrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.l.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.l.r.r.r.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrlrrrll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrlrrrlr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrlrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x6b4d74ea3d0f47a0c3a75983af45987a0
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrlrrrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.l.r.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x7a2d335a6cd335a66b4e86c1ad356b4c1ad356cd8ec3b1e0c3a6b5e2607a28d666ccd6c6ce583b83b368743572ce58e59a1d9875a68e83a74749d2c0
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrlrrrrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.l.r.r.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x7662ce96358dc71c9e38f11d2ce961ad35a3969cb43666c6b361b3366359b01ad36366ac6cb396072ce58d6356a6b4d46cb9359c720d6d35a078e3c4f1c723668e6731ccd8738e639c7306b6366c35a6b60d69ad86b4ec035a66cb53671c8e5c9d8e3903669a7336364d9c6c6ce0e9c738738e41ad6c6cd01ae6c787a3c18d72ce58d60d6b31d660d78b31e59d2c61d3b300
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrlrrrrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.l.r.r.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x74d6cd30e9d0e9d47a0cd69b39c366e0d9b873703d1635a6b46b98d730758ec3ac7601ad39e1ce1ce8f066b4d68d726b43b17881ad39b87368763c19b398d9cc3cc7660c35a7a3d0f44cd9cc6cd8758eb06075a3d08
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrlrrrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.l.r.r.r.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.l.r.r.r.r.r.l.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrlrrrrrlrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrlrrrrrlrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrlrrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.l.r.r.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.l.r.r.r.r.r.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrlrrrrrll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrlrrrrrlr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrlrrrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.l.r.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x74ecc3a4e9d18cd99b1b3963636c1b363699b06ad397272c66b5a6a360d69ad336981d68f43d1e80d69a6cd8db0d6c35b1c3666d35a1d86b70ec0d6cc747627663a3a40
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrlrrrrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.l.r.r.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x75a68ba4eb31748d9a3566cb51cb39721b6c1b368dc1ad35b0db60d9b06ce39371c723b1c72762e436c6b4d4e5a6b40d69ac735b03672c6b46d8d59ab06cce6c072cd8cd59ad351b0d5b4da0d99ad8c7703599ad3366c78346b5b1ad81ad698ecd00
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrlrrrrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.l.r.r.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1aec7878f063578e3c4f1c7235835e2cc7966c60d78a9ae71c9cb1874eb303d163a74763b066c72d3968e6731ccd8366b1cd8735a39ad039ba74074e8ec760cd8d69a9b3636478cf1e07374e80763b0ad399cc6ce61ce39c367381d68f43d1e06cd69ad0e9d1d3a03b1e15a6b363670d9c7383c58d9ad35a1d3a3a7401d5a8eb43ad1d680
  decide +kernel

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrlrrrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.l.r.r.r.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.l.r.r.r.r.r.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrlrrrrrrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrlrrrrrrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrlrrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.l.r.r.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.l.r.r.r.r.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrlrrrrrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrlrrrrrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrlrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.l.r.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.l.r.r.r.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrlrrrrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrlrrrrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrlrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.l.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.l.r.r.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrlrrrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrlrrrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.l.r.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrlrrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrlrrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.l.r.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrlrrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrlrrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.l.r pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrlrl pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrlrr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.l pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrll pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrlr

theorem pass_llrlllllrrrlrllrllllrrlrrrllrrrllrrrlrlrrlrrrrrrlrrrrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.l.r.r.l.r.r.r.l.l.r.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.r.r.r.r.l.r.r.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1b38ecd6871d989d9b0e3a90d5a9b2e66c1b3566cb90f0db470e6b61e1b3839c6e38e4dc71c86d9ad35a0735a36d81ad39672c36cd58369b600
  decide +kernel
