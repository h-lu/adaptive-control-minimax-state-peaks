module

public import PeakReview.Proofs.BoxHigh.Part172

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7782 leaves, numbered 1340142 through 1347923 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrllrrrrrlllrlrllrrllrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.l.r.r.l.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x7bc0f3c1f61e70d1bcf03e386cda803f1e07c7c0ef343ac6cd0dd1cd600db1cdda06ad95a86cd4db26cb909e39365b48ed39b06e3873c36a369b2436a356da2ce511cde69cd03c73ac0e785c9ad4b1e338d59365a0eda1b89cf0e35a91e69a399c3669a86d43cd3478e3561ccd35661d366359a1ab4d69b06cb2d358d669ac380
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrlrllrrllrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.l.r.r.l.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1b3e3c1d9b91b3b473881de1d73439e11ced39a0f3639b078f0da80e6f3681cde6c73406e2cda94f1e1c6d626b4d9a2e407e1f80f3b683b4e6878f0e0f1e69a1d6399a0373cd390f2d1ccd0ec761d3660739e583c73a0f1c6ac6cb49ab3351b3358d9a00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrlrllrrllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.l.r.r.l.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.l.r.r.l.l.r.r.r.r pass_llllrrrrrrllrrllrrrrrlllrlrllrrllrrrrl pass_llllrrrrrrllrrllrrrrrlllrlrllrrllrrrrr

theorem pass_llllrrrrrrllrrllrrrrrlllrlrllrrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.l.r.r.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.l.r.r.l.l.r.r.r pass_llllrrrrrrllrrllrrrrrlllrlrllrrllrrrl pass_llllrrrrrrllrrllrrrrrlllrlrllrrllrrrr

theorem pass_llllrrrrrrllrrllrrrrrlllrlrllrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.l.r.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.l.r.r.l.l.r.r pass_llllrrrrrrllrrllrrrrrlllrlrllrrllrrl pass_llllrrrrrrllrrllrrrrrlllrlrllrrllrrr

theorem pass_llllrrrrrrllrrllrrrrrlllrlrllrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.l.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.l.r.r.l.l.r pass_llllrrrrrrllrrllrrrrrlllrlrllrrllrl pass_llllrrrrrrllrrllrrrrrlllrlrllrrllrr

theorem pass_llllrrrrrrllrrllrrrrrlllrlrllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.l.r.r.l.l pass_llllrrrrrrllrrllrrrrrlllrlrllrrlll pass_llllrrrrrrllrrllrrrrrlllrlrllrrllr

theorem pass_llllrrrrrrllrrllrrrrrlllrlrllrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.l.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x6d4b394da95ca6b94dc9ab0b9356ad161726ae568b0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrlrllrrlrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.l.r.r.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1f8f03e3e07758763661b8e6c03f87c07e1e0dce368d9b00e6ed078e741cad39969ab06e4dc58ec6c9b3350e1d63993666a3a6b1b3436ad0d95a9ad3611e39c3c730d669ac6b360e6b1b34734d61ab50e69ac6cd86cb1b34d4d03b3b46c8dd874d981b760e6e8395a6cb4d60737439b83666c9ab46b34d60ec731b3351cd636686b5681b9c734738d839b878e61acd358d66c0e731cd86b36364734d63668d581b568b394d669b345c9ab2c0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrlrllrrlrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.l.r.r.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1b3e3c1d69b341d9b1ccdb20e6c739c1b581fc1f603733723b19cd40dd8f0e9b23a71cd078e743c7383659a9ad35803e781f1e0ecd8d9cd901f8f80f8f81dc74d4738e68073639b0cda935a6cd9617239cc78e706ae5686ce53726ac278d9365a39a6b438d5ab440
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrlrllrrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.l.r.r.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.l.r.r.l.r.l.r.l pass_llllrrrrrrllrrllrrrrrlllrlrllrrlrlrll pass_llllrrrrrrllrrllrrrrrlllrlrllrrlrlrlr

theorem pass_llllrrrrrrllrrllrrrrrlllrlrllrrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.l.r.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x6ee19e3711e783c3ab5a1b39b083e1e3c1ec3b875cd01cad36d1675283d8763cd39b01f3c0f8f079e346f0ed1b201cdc2e4d5ad1639b1cd86d46b367289b93658f1b89ce2e4336a41d6d0e784f1e1c6ad688f3639b9078f0da87e0dbb03569cb394366b1e34d721836b40
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrlrllrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.l.r.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.l.r.r.l.r.l.r pass_llllrrrrrrllrrllrrrrrlllrlrllrrlrlrl pass_llllrrrrrrllrrllrrrrrlllrlrllrrlrlrr

theorem pass_llllrrrrrrllrrllrrrrrlllrlrllrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.l.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.l.r.r.l.r.l pass_llllrrrrrrllrrllrrrrrlllrlrllrrlrll pass_llllrrrrrrllrrllrrrrrlllrlrllrrlrlr

theorem pass_llllrrrrrrllrrllrrrrrlllrlrllrrlrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.l.r.r.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x6ee19e35b447c70ec3ab1acc0f61dc3c1f383cc76072b4da6966ac0f9c1e63ac1ec3b1c1cd392e4d9636669ad075a3993669a8e9b31acd0dab40d9d8da366b0e6c6b41ec3a70f1cd0d669ac6b36078e70f1b435a6c6cd0e69ac6b361b2d40da96729acd359a2e4d5960dc9b8b1d8e64d99a871b5689b2b535a6b0b91cd63668e69ac356a359a6cd1359a6a66ac870
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrlrllrrlrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.l.r.r.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1f8f03f83ee01b66c78cdb480dfb07d807ec1f40d9e63c3a6b23b1b1b3600e6c73616d49ad359d28b473b1a3761d8e60dcad0d5a72e4d961366d26b2d1b335366871ad5a20dad366873639b09cf18f8770c36a35a6cd9447366d1d8cd9b20e7631ec3b1c1b95a0f98763a1e8e9c1b4b353569ac1e364d968e6a6b4381b95a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrlrllrrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.l.r.r.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.l.r.r.l.r.r.l.l pass_llllrrrrrrllrrllrrrrrlllrlrllrrlrrlll pass_llllrrrrrrllrrllrrrrrlllrlrllrrlrrllr

theorem pass_llllrrrrrrllrrllrrrrrlllrlrllrrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.l.r.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x7b0f3c1e0f9e07c7836ad680d5a6b68b3943726da2c78d6d139a73617213b5a1b4e6c273639cc38d5ad11b669ccdc839b1e3c61d43c78f07b0ee1d6d01ad36d167286d3658f1b89cf0b9086d472b4d5b39459b5288
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrlrllrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.l.r.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.l.r.r.l.r.r.l pass_llllrrrrrrllrrllrrrrrlllrlrllrrlrrll pass_llllrrrrrrllrrllrrrrrlllrlrllrrlrrlr

theorem pass_llllrrrrrrllrrllrrrrrlllrlrllrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.l.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1fe780fe3c00ff1e03fc3e0073e3c1dad07669b360f1cd8707c7c0ecd366e40ecf1b88e7875b439c41cde0e6eb40d5a6e2ce50037fc3e01fec1f4007fd83e806df8780367e1f603733d1b88f1d8763660378eb0eb1b343b1d1cd6078e760f1ce0e65b26ad1acd3580fd0f81bb1c7361ce3681ce71cd1ccd83c731e361ad36366800
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrlrllrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.l.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.l.r.r.l.r.r pass_llllrrrrrrllrrllrrrrrlllrlrllrrlrrl pass_llllrrrrrrllrrllrrrrrlllrlrllrrlrrr

theorem pass_llllrrrrrrllrrllrrrrrlllrlrllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.l.r.r.l.r pass_llllrrrrrrllrrllrrrrrlllrlrllrrlrl pass_llllrrrrrrllrrllrrrrrlllrlrllrrlrr

theorem pass_llllrrrrrrllrrllrrrrrlllrlrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.l.r.r.l pass_llllrrrrrrllrrllrrrrrlllrlrllrrll pass_llllrrrrrrllrrllrrrrrlllrlrllrrlr

theorem pass_llllrrrrrrllrrllrrrrrlllrlrllrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x772728abb47389cf0b6a4769cd83c7870f1f81ad686cd366c21d46adad167289b668abc66e4770ced46b9a21c6ae5689ada2cce6c73619b526ad2d0ba42ea42
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrlrllrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x76cd0e69f0e6139a78d85dc9ca23763d0f1b88f3c1da6cd81e69b3c6e20f1b781e568078e75cd03d8763cd8e78d00dc59a9e3c38dad135a9b4d6172078e75cd03dc1dc3f0f18f9e076370037165e39bb80ee2cd0da6a770e4e5b9a213669d8e4e5a17c9520eb9a1cf09cf0b6cd11f878c7b83cf06ea03ee07e7806ce535c9ae68b03ee07f1e01ba4e94dd9a1cd39b09cb92e41dc38e6e688f8f06d69b341b65b239b1cd1c0f52a07ca9503eb454a8
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrlrllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.l.r.r.r.l pass_llllrrrrrrllrrllrrrrrlllrlrllrrrll pass_llllrrrrrrllrrllrrrrrlllrlrllrrrlr

theorem pass_llllrrrrrrllrrllrrrrrlllrlrllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x7e3c0f3c1d5b340fc7d807ee07dc0378cdc8f31c768e7100d5cd165cd8e78c38d5ad136729b69369cd17217483b5a1b4e6c2734e78c2eb446d9a6cd839b1ce61c3e1d31e3c76d01ab659ca1b3653c6c9cf0b908750
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrlrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.l.r.r.r pass_llllrrrrrrllrrllrrrrrlllrlrllrrrl pass_llllrrrrrrllrrllrrrrrlllrlrllrrrr

theorem pass_llllrrrrrrllrrllrrrrrlllrlrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.l.r.r pass_llllrrrrrrllrrllrrrrrlllrlrllrrl pass_llllrrrrrrllrrllrrrrrlllrlrllrrr

theorem pass_llllrrrrrrllrrllrrrrrlllrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.l.r pass_llllrrrrrrllrrllrrrrrlllrlrllrl pass_llllrrrrrrllrrllrrrrrlllrlrllrr

theorem pass_llllrrrrrrllrrllrrrrrlllrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.l pass_llllrrrrrrllrrllrrrrrlllrlrlll pass_llllrrrrrrllrrllrrrrrlllrlrllr

theorem pass_llllrrrrrrllrrllrrrrrlllrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x6cdb23e1dc350da8d69b2ce51399726d2c78d6d139a73617219b523d7079e0db507e3c0f8f06d69b34072b4da7345a6d4b06ba4d73458db51b4e689cd8e730e36b44386d5b3439a736139cc7c3b186d46b4d9ca239b363b19e36c41cec63d879e0f0372b41ee0f3c1da0fc781f1e0eb4d9b00da56a6d39b0b936b45836c9ce2d1dad0d9cd84db1cd871b5a21c0dcad0da95a9ad3726d8b0b9372b45843a8
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrlrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1ab659ca2cea539e1726ad68b1e3c3a8d66cd1366c6cdc85b5219b5272b4e569b8b36a51726d68b0b90
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrlrlrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1cf0ee3c1cd5b3506cd9a78d35c839cc7c3b861b5077c1cde7340366d358ed1b26cb690371dc3939d1ae688ee39b06cda86e35a6cd9439b1ce68701ee0f3c1b6a0fc781f1f80dad366c0395a6d39a2e4dab45803f1e07f07dc036cd8f19b901bf83f3803fc780fe3f001b3b8676a369cd11f1e0ed6836b4d9b073639cc3801cd39b0b6a4d69b39458e78c7b0f386c1b586b4d69b4b09ada4d9cd1636d46d39b09cd8e78c38dad10e372b440
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrlrlrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1df33701cdf1b600dc75b0e64d71ada23b8dc1b36a1b35a6ce50e6c7368700
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrlrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.r.r.r.l pass_llllrrrrrrllrrllrrrrrlllrlrlrrrll pass_llllrrrrrrllrrllrrrrrlllrlrlrrrlr

theorem pass_llllrrrrrrllrrllrrrrrlllrlrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x79b1cf6d00e66cd94f1b89ce2e40e6768e713c719b48ed39c1cce1adad0e69cd841ed0ece1ae0f9e07c7836ad680d69b68b3940
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrlrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.r.r.r pass_llllrrrrrrllrrllrrrrrlllrlrlrrrl pass_llllrrrrrrllrrllrrrrrlllrlrlrrrr

theorem pass_llllrrrrrrllrrllrrrrrlllrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.r.r pass_llllrrrrrrllrrllrrrrrlllrlrlrrl pass_llllrrrrrrllrrllrrrrrlllrlrlrrr

theorem pass_llllrrrrrrllrrllrrrrrlllrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.r pass_llllrrrrrrllrrllrrrrrlllrlrlrl pass_llllrrrrrrllrrllrrrrrlllrlrlrr

theorem pass_llllrrrrrrllrrllrrrrrlllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l pass_llllrrrrrrllrrllrrrrrlllrlrll pass_llllrrrrrrllrrllrrrrrlllrlrlr

theorem pass_llllrrrrrrllrrllrrrrrlllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x7a3784de17523cd8e6c1e3c36b41e38d5b93943669b3c6e210ea3a956cd366c2e4d72b4513a956cd3e87a3642ecba4e944eae93a51458
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r pass_llllrrrrrrllrrllrrrrrlllrlrl pass_llllrrrrrrllrrllrrrrrlllrlrr

theorem pass_llllrrrrrrllrrllrrrrrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l pass_llllrrrrrrllrrllrrrrrlllrll pass_llllrrrrrrllrrllrrrrrlllrlr
