module

public import PeakReview.Proofs.BoxHigh.Part134

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7608 leaves, numbered 1046678 through 1054285 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrllrlrrrrrlrlrllrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.r.l.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1bf0f80fc3f01b8e71da3711e3b683b4e6c1e3c38039fb06de7801dee0737980f1e1d8f34e6c0dcd8e61e363560f386e586d58d668039b1e39e06ae5686cd4dc9b8b09e364e71723ada1cf09e3c38d5ad10d8d5cad11f0f1d7340f61dc3cd8e680e7169b52c78f0e36b44d69a9720ed1b89cf0b91da7343c7870f1b1b1ad3521b50f3639b078f0da878f0d66a3669a986e69a39c9b0d69a6b072b4d59a86ad9a2cd9635666a6b4380
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlrlrllrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.r.l.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1e3e0f8f81cd9b91cced1b881b37876d0e78473ae683cd8e6c1e3c36a03c73b681e39e69cd806e2ce539e16c9ab668b01f87d80dc73b43b4e6878f0e0ec769cd81e6c7343c786ad40371e3cd8e6c0f3639b078f0d69a83b879a686e58e69a07b0ec79b1cd03dc1e636b03c786d61ad36689b36364e36478d8d58d9663599a00
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlrlrllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.r.l.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.r.l.l.r.l.l.r pass_llllrrrrrrllrrllrlrrrrrlrlrllrllrl pass_llllrrrrrrllrrllrlrrrrrlrlrllrllrr

theorem pass_llllrrrrrrllrrllrlrrrrrlrlrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.r.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.r.l.l.r.l.l pass_llllrrrrrrllrrllrlrrrrrlrlrllrlll pass_llllrrrrrrllrrllrlrrrrrlrlrllrllr

theorem pass_llllrrrrrrllrrllrlrrrrrlrlrllrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.r.l.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1b669b36839b1cd86d439b1cdd81ad3659ca1b394e726e2c30d9b3c6e239d875cd0e7841ce783c73ada0395a6e2ce5078e769cd80f1e3cd8e6c03785c9ad68b1e3c36a356b44d9a6cd871b520ed87389e3c38da91e69cd83c7870f1e1ab5a1b34d9b086d680d5a6d5a2ce50
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlrlrllrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.r.l.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1be3c0f8f073673646f0ee1b2037c7c07e1f03673b60f39b073c3839e6c736079b1cd83c786b4d9a0039b1cd86d46b4d9a89b4d58f1c9b2e438da91cdd839cf3680e59a9b8b936d160dc9b2c768dc4e7871b521c3ce1b8c6f0da8d734476c7360f1e1b5a0f1e1ad369ac1b36366c381ab95a1b2b4da6cd1726d62c20
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlrlrllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.r.l.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.r.l.l.r.l.r.l pass_llllrrrrrrllrrllrlrrrrrlrlrllrlrll pass_llllrrrrrrllrrllrlrrrrrlrlrllrlrlr

theorem pass_llllrrrrrrllrrllrlrrrrrlrlrllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.r.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x78f0f3c1b6a1b5a6cd0e69cd861f1e0dad366c0db363678d9073639b836ad00de781f1e0dab5a06f8f03e3e07366c6cdc806b9a2cda9639b1cd871b526b4d9b2c2e40
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlrlrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.r.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.r.l.l.r.l.r pass_llllrrrrrrllrrllrlrrrrrlrlrllrlrl pass_llllrrrrrrllrrllrlrrrrrlrlrllrlrr

theorem pass_llllrrrrrrllrrllrlrrrrrlrlrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.r.l.l.r.l pass_llllrrrrrrllrrllrlrrrrrlrlrllrll pass_llllrrrrrrllrrllrlrrrrrlrlrllrlr

theorem pass_llllrrrrrrllrrllrlrrrrrlrlrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x78f1e6f8f80739f86f6000f61d8de39e6f3c07379803e1e3cdd0f1ce000
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.r.l.l.r pass_llllrrrrrrllrrllrlrrrrrlrlrllrl pass_llllrrrrrrllrrllrlrrrrrlrlrllrr

theorem pass_llllrrrrrrllrrllrlrrrrrlrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.r.l.l pass_llllrrrrrrllrrllrlrrrrrlrlrlll pass_llllrrrrrrllrrllrlrrrrrlrlrllr

theorem pass_llllrrrrrrllrrllrlrrrrrlrlrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x78f0d9ca7364d5a0d9b91b3b1b21b50de1d70e646ee0f8f06da81acda59ca1b8b394d66d26b9a2c30f1e1dc34dc6da23cf06cda86cd5b3439a736106ec3ce1b38379e07c78371ab5a0395a6b68b3941be3c0f8f81b35a6cd80df1f807f06f700e7878cdc8ec66da36c40369cd85c9ad68b1cd8f1e30da8d5ad136729cd939c5a19b520d9b586d39a273639b0e36a46e3669b360e6c73c6870f1d8c6ee0f3c1b81ab95a1b3535c9b62c21b580
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlrlrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x78e79bb607379e003d8763737c780f1cede0e6f38000
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.r.l.r.l pass_llllrrrrrrllrrllrlrrrrrlrlrlrll pass_llllrrrrrrllrrllrlrrrrrlrlrlrlr

theorem pass_llllrrrrrrllrrllrlrrrrrlrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1b379b1cf601e7b81b7c7803c7876364d5c8f386e1b6b0da7344073cde780e6f8f003cdf1f00e6fc3f001e3c3e3c1b56b41cd9a6cd839b1ce61c1f1f0366cd399b90367339b23c7876d0e71078e63d8763b40d69b2ce5000
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.r.l.r pass_llllrrrrrrllrrllrlrrrrrlrlrlrl pass_llllrrrrrrllrrllrlrrrrrlrlrlrr

theorem pass_llllrrrrrrllrrllrlrrrrrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.r.l pass_llllrrrrrrllrrllrlrrrrrlrlrll pass_llllrrrrrrllrrllrlrrrrrlrlrlr

theorem pass_llllrrrrrrllrrllrlrrrrrlrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1e7347c3b1839b1bd81ad3672837b81f981b36963c6c9cf0b9078d4dc8f3878768d6c436a0fa37839bb3601f983c3726e2c768dc4e71c6d2078f0eb61cf09e38da8d5ad11dc78399b50d9ad366873639b0e03a76d0769cd83c78706f34dc0ee3c1e38d5b34072b4d69cd169b52c036a59ca6cb3539c5c9b62c2e4d5cad160
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x7cc3a7d8798f07a375b400f1cf379a6e039be3c003f07d06b4d9cb06cd8f19b90e1d8cf1b88de1d6d0e7843ad0e569b8b394478f0f1b2738b91d70e64d71ada20dc768dc46ed83b3c1cce06ae5683766c1dc78399b581f8f03e3c1b669b3601b62ce539a7361726ad68b0738e369369cd17235ad686d39b09cd8e6c38dad10d80
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.r.r.l pass_llllrrrrrrllrrllrlrrrrrlrlrrll pass_llllrrrrrrllrrllrlrrrrrlrlrrlr

theorem pass_llllrrrrrrllrrllrlrrrrrlrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1bcc769cd079b1cd8371e1b506f3639b03e3639bc07d0f0d9a9b9371600fc781f1c3b34e6d01f30e9e78c7a3700736370e36a4d69b345c8f1f06ad686b4d9b09b363678d90e35ab440
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.r.r pass_llllrrrrrrllrrllrlrrrrrlrlrrl pass_llllrrrrrrllrrllrlrrrrrlrlrrr

theorem pass_llllrrrrrrllrrllrlrrrrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.r pass_llllrrrrrrllrrllrlrrrrrlrlrl pass_llllrrrrrrllrrllrlrrrrrlrlrr

theorem pass_llllrrrrrrllrrllrlrrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.l pass_llllrrrrrrllrrllrlrrrrrlrll pass_llllrrrrrrllrrllrlrrrrrlrlr

theorem pass_llllrrrrrrllrrllrlrrrrrlrrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x72b4d5cad16728
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlrrllllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1dc7360e786d43c786b4d9a86cd8d9b4383cd8e6c1e3c35a6cd81e3c366c6cd0d9b1b346c0e569ad68b39435b3459b52c6cd8d9b0e36b135a6a5c870d9cd1b361b51ab4d9a26b34d4e3646cd8d9358d598d99a1b51ab4d59a88f3639a1e3c365a878e3563659a1d63668d666b06acb5358d9a6b06cd3534d59359a359b1ac36b41b33635a35a6c3669a8d66c6c9c0d5cad0
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlrrllllrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x6d366c2e4dab458d9b46cd871ab5689acd364b6438da9395a6cb3585c8d9b1b346ac6cb31ab3346accd635a1ab5686acd4d66c26b4d8d9a38d590
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlrrllllrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.l.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1b8f1e6c7341e6c723c71ab0770f2c3ac6cc0f61d8f34d07b0ec6d078f0d9a6a366c6c9b0d99a9a6cc39a69b31acd03dc1e63ac1ec3a6c1ccd8d598d66c359b1ac1e58e69a3666b0da6b1b34359a6b1acd80
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlrrllllrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.l.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x739dc736079b1cdc0f1e1ad366b01cf3639b03cd8e6c1e3c39a6c6cd00f1cf3639b01e39e6c73601cf0da8da6cd1366c6cda1c6d48f1e1b35369b06cd8d9b0e1b36366c356a359a6a40f1cf3639b01f0ec79b1c81e3c369ac734d60d9cd1b8d86d68371b46cd86cd351acd8d98e0f1e1b34d91b363668d586cd3534d5981e6e1cd83c786d358da6c0f1e1cd3636686cd8d9b0d69a83cd8e6c1e3c3669a878e3563669a9a0d5a6b361726cb1b2cd3535680
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlrrllllrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.l.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.l.r.l.l.r.r pass_llllrrrrrrllrrllrlrrrrrlrrllllrllrrl pass_llllrrrrrrllrrllrlrrrrrlrrllllrllrrr

theorem pass_llllrrrrrrllrrllrlrrrrrlrrllllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.l.r.l.l.r pass_llllrrrrrrllrrllrlrrrrrlrrllllrllrl pass_llllrrrrrrllrrllrlrrrrrlrrllllrllrr

theorem pass_llllrrrrrrllrrllrlrrrrrlrrllllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.l.r.l.l pass_llllrrrrrrllrrllrlrrrrrlrrllllrlll pass_llllrrrrrrllrrllrlrrrrrlrrllllrllr

theorem pass_llllrrrrrrllrrllrlrrrrrlrrllllrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x6d4b35395a6b4d9a2d36a585c9b568b0
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlrrllllrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1b66d91bc3b68738839b1ce7681ab659ca0e6eda078e79b1cd806e2cda58f1e1c6d626b4d9b0b90768dc4e785c8ed39a1e3c3878f0dac35a6cd10da83673ada0f34e6c1e3c383c79a736079b1cd83c786b4d901e39da73603e1d8f3639b00e785c9ab5a2c78f0da8d5b344d9a6cd19b2078f1e6c73603d8770f34d03c786ad686cd366c26cd8d9a36356a478f0d968d9a6a68d9669ac0f3639b078f0d5ad078f0d9a6c8d9b1b347079b1c8f1c6ac39a6c6acc1cad3565a6b00
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlrrllllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.r.r.l.l.l.l.r.l.r.l pass_llllrrrrrrllrrllrlrrrrrlrrllllrlrll pass_llllrrrrrrllrrllrlrrrrrlrrllllrlrlr
