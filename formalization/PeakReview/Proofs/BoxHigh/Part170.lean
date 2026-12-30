module

public import PeakReview.Proofs.BoxHigh.Part169

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7484 leaves, numbered 1317021 through 1324504 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x7e3c1e66c734d60765b239b1cd861f1e0f34d639a6b03b2d91cd8e6c303dc1dc3cd8e6c07e3e03e3c1d9b1ccd8078e63c730d65ac8e6c6b1cd8d61ab50d96c99b23c731e3986b2d64736358e6c6b0d5a86cb64cd980
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrlrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1ff1b1e3603f8d8f1b007f0e63d87381b726a78d935a0769a6d343c6c78da1d41f61ce1ec39c0e763663668ec72e4c6cd039b4d369a1e368f1b4365b201f2e4756a1cd98797239ab50e66cc0fc781d8ec1f8f03b1d81cb93356a4d68e5c99ab531ad01fe363c6c07e6c73403f61ce1e39c0f1e1d358d9a39a6b03c786d34da686e368d9b0d96c83e3639b078f0d9b1b21e3c3669a8d9b1b2680f97239e1ab0d99ac3cb91e38d86ccd81f8f03b1d83f18763b0365b266ad4c6b46cb5336635a00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrlrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1ff0f807f87c00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.l.r.l.l.r pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrlrllrl pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrlrllrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.l.r.l.l pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrlrlll pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrlrllr

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x7ee07f1f003dc336b9a23e3eb9a01d9a75cd0cdae6881d9a75c8cdc83e1e31f8f03b1d81d725403dc336b9a23e3c1d9a73360765b239b1cd8607375cd03c73cd8e6c035cd1578e63c730ea8da6a734d61365b25c80
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.l.r.l pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrlrll pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrlrlr

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.l.r pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrlrl pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrlrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.l pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrll pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrlr

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrllllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.r.l.l.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x7e3876587639661d8e39b039bac1cdc1cd34d3566359a359a6b039b8739c1accd8d68d69b074d98d668e69ac359b1b20f38da399b07398f1b0d66c6cd078d8e6c3669a8d9b1b346c0d969ad1ad3619b526cd352d1b34d4d364d6683cb1ccd1b335874d6359a1acd4d6686accd35a35a6c386cd358d668d58d9a6a4734d6366c356359a6a68d9666b06ad5a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrlllllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.r.l.l.l.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1ee19da8da73611f1e0ed43ab1cd39303eda073799a06d2b94e69cd1726acb036f34d073741cd8e6c2da93565a39699a9acd079a7343c7870f1c6ac6cb23ac73346ccd60d5ab40f98e8e9ac3a71cd0737439b83599a9ad1b34d607370f1cc359a6b1acd839ac6b4734d61b34d40da95ca6acd4d66c2e4d5960
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrlllllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.r.l.l.l.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1ff1e03f8e00ff1e03ec07e3c1d69b341d9a6a39b1cd1b0798eac3a6b300fec1f01fa1f03d38e68e71b403db41da7360e78707cd39b03cd8e6878f0d581ab56b459ca1bc2e4d6b458f1e1d46b4d9a26cd352d909e3c356b43669b361366c6cd1c6ac8f1c6ac6cb31ab3360da8ea569ab4d611f2d0eb1ccd0f473583565a9ad1ad360f19a6acc6b346ccd35a1b50d99ac6b46b4d86cd351acd8d9a380
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrlllllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.r.l.l.l.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.r.l.l.l.l.l.l.l.r pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrlllllllrl pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrlllllllrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrlllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.r.l.l.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.r.l.l.l.l.l.l.l pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrllllllll pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrlllllllr

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrllllllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.r.l.l.l.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x6d3714f1b89cf0ba90b6a4e569ab668b36a5163ae6878f09e3c36a35a6cd8479b1cd83c786d43c786ac6cd35306d51b52b94d9a6cd1726cb09b363668e36a4d5968d599a9b3438d5ab442
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrllllllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.r.l.l.l.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1f19b91dc33b51cdc20f1f5b406ad95ca0fae6c07e6c73601b8b3a94f1cd866d689b35369ac2e41da39e13c7871ab5a23cd39b078f0e1e3c356cd0d9b1ccd843a83f1e0ed683ad366c1cd8e6c383e3c1d9a6cd0766c6c8e6c7346ac07e6c736036f3639a0367361726ad9a2c73639b0ea35a6c93669a96c81be6c7340e6eb039b1cd86ad46cd36689b34d93356473639363566366683cd8e6c1e3c35a6c878f0d9a6a366c6c9a1e69a3c71b0e669b30752b4d5a6b00e55ab56a59a8b36a50
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrllllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.r.l.l.l.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.r.l.l.l.l.l.l.r.l pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrllllllrll pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrllllllrlr

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrllllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.r.l.l.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1f8f03e3f01d9a6cd80fc7dc01fcf01fc7803d8cf1b688f3c1e1d5ad0e6c736100da73459b568a7368e768d90e3572b944e59b4a6e2db44da73617217520ed6873c278f0e356ce511d9a78cdc83c78750fc1f69cd8072b4d73459b5286e4e7163b473c278f0e356b4421b50
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrllllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.r.l.l.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.r.l.l.l.l.l.l.r pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrllllllrl pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrllllllrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.r.l.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.r.l.l.l.l.l.l pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrlllllll pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrllllllr

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrlllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.r.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x7b0ec7e78c7c3ce181f7079e0f507e3c0f8f075a6cd803c786da4da73458ed46d39b09cd8e6c38d5ad101fcf03e3c1d5ad03f1e07c70ecb00fe3c0f8e1d9a6a0f98763a07c3e0ecd36473639a387363936356475639663599b000f9e07c783fb0ec70f47380fa39c3c7307d0f839ac6b46d36037c731cd81e6c7360f1e1b34d400
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.r.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.r.l.l.l.l.l pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrllllll pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrlllllr

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrllllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.r.l.l.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x7f8f03e387669a83e61d8e81b8ecd8d91b639a3561cd8e4d35661d8e598d666c06f0eac734d346b33587358d9a0f58763661e39b06ccd358d69b01f473878e60f1e1cd8d68da6c0f1e1cd358d9a1b8da366c3669a80ff307d01fb07c0f63a39ac39c73407f0f03e3c1e66c6cd807cd8e43cd3478e360f5874d983669a9a6c9acd1acd3583c786ac6cd35346accd61b3358d9a1ab4d668399a6cc6b346b34d61acd8d91b34d6359a360f1cd1b361acd8d91acd358d668d586b36364d8d5980
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrllllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.r.l.l.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1ffc3c0f8f0799b1b340fc781f1c3ab007f61d8e1e8e7003f9e07c783ab6681f8f03e3c1d9b1b34039ea39c4f1e16d48eb4d9b078db0e1b8e6c363669a9036766c6cd83c6e1b50f1cd86b4d46cd8d930ecd351cd8e68d8734d34d5981f3639b03cd8e6878f0d9a6a0f9a68796399a0d69b345c9b2c6cb33535a03f8e0f31d583d874e06e3b2c734e4d1cb335874d6359a073c3a6b31acd1cd3583d1d3586e39a1b34d6359a00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrllllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.r.l.l.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.r.l.l.l.l.r.l.l pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrllllrlll pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrllllrllr

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrllllrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.r.l.l.l.l.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1cf468f6d0769cd839c0ea35729ae4d6d16135d274a6ceb50e69cda139a78da1759a885ea548f9a736079b1e398371ad366a07ce639b03cd8e6c1e3c366c6c81ab5a2ce5369ac6d3616d49ab52d06cea369cd139b1cda16d5a239e1ad36687368d9b0e1b363668d8d9a6a43873c369ac6cd839cd1b361b50d9b1b361ab1acd3530f1e1b34d46cd8d9346cd3534d60d5ab350d5a6cd1726acb1ab33535a10
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrllllrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.r.l.l.l.l.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1fdc0fe3c00fde03f8f801ef0787a8de11f1e0eb4d9a0ecd399b41cd8e6c3ab400ff8f01fc7801fe3c07f180fe1e0f336366c0ecd8d9a1cd8e6c365a83e387669a875639a69a00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrllllrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.r.l.l.l.l.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.r.l.r.r.l.l.r.r.l.l.l.l.r.l.r.l.l pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrllllrlrlll pass_llllrrrrrrllrrllrrrlrrlrrrlrrllrrllllrlrllr
