module

public import PeakReview.Proofs.BoxHigh.Part152

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7863 leaves, numbered 1185618 through 1193480 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrllrrrlrllrrrlrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x7cf03e3c1e6c6c83f18798e83c6c7361b34d46cd8d9346cd3534d61cd34d358d6683cd8d9a1e3c3669a878e3563666a68756399a3666b06accd635a3669b03b2d1ccd1b34d61d358d6686b34d6359a1ab3358d68d69b0d9a6a0f474e1e3986b34d6359a1cd635a39a6c359a6a1cd358d9a3563669a9a0d669ac6b361c6ad49ab2d1b2ccd4d68366c6c9a6acc6b346b363586b34d9a1acd358d668e1acd8d93635646b4d8d935636598d99b06ad50
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrlrrrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1b95a2ce5359a6cd1726acb0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrlrrrrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x7e3c0f8e1d960f61d8e0e6c7346ac6cb31ab3361accd635a0ecd351e38d587334d59874d66359a1acd358d66c0eac6cc6ccd873635a1ad3636686b34d6359b0d960
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrlrrrrlrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x7c7347360f8786cd358d6683c786b3636473363668d583cd8d9878e3561e33635660d66c6c9c6ac9b2d1accd35a0e71b46cd86cd351acd8d9386cd3534d46cd3534d98d6686ad5a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrlrrrrlrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1ec3b1f474d878e680f9e079e0f36366c039bb0737072b4d969ac1b64d968e9b26b343874d98d668e69ac36a3566a6b34478e70f1b0d69b1b3439a6b1b361ab0da6c6cd1ab1b2cc0fc3b1a3d1cd81f60f8366a6b4d607d0f8366a6b46b4d83a71cd1ccd86ad41f1cd1b360f8786b4d8d9a0f1e1acd351b363668d581b568b394d669a9726ac0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrlrrrrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.l.r.l.r.r pass_llllrrrrrrllrrllrrrlrllrrrlrrrrlrlrrl pass_llllrrrrrrllrrllrrrlrllrrrlrrrrlrlrrr

theorem pass_llllrrrrrrllrrllrrrlrllrrrlrrrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.l.r.l.r pass_llllrrrrrrllrrllrrrlrllrrrlrrrrlrlrl pass_llllrrrrrrllrrllrrrlrllrrrlrrrrlrlrr

theorem pass_llllrrrrrrllrrllrrrlrllrrrlrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.l.r.l pass_llllrrrrrrllrrllrrrlrllrrrlrrrrlrll pass_llllrrrrrrllrrllrrrlrllrrrlrrrrlrlr

theorem pass_llllrrrrrrllrrllrrrlrllrrrlrrrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1bb47389e38b6a4758e663666a0f70798f07b0e9c1aad966a0f61d8e1e8e706acb4d635a6c1d359359a39a6b0da839cd63668e69ac1e39b0f1b435a6c6cd078da39b0d669a8d69b1b346ac0e569ab4d4b93560dc9ad2c7364d5a16d49ab4d668b91cd358d66c36359a6a4d9666a1c39b1ad1b4d86b4d46b36364c6cd3534d91b34d4d3598d6686d5a1b2cd4d69ac2371b34d473639a3561cd3534d5987334d598d6686b34d6359b06cb3358d9a359a6b0d5a86b34d6359b0d96359a6a60
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrlrrrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1ff60f807f1e00ff307d03dc33c6c8ec7473580f63a3a6b0e9c7341cdd0f1ce0d96a6b46b4d80fc3c1e71cd1ccd81e66c6cd83c6c7361acd3500fe1f03d38e68e66c0f38da366c1e398e6c359b1b20f8f0766c6cc1d9a6a39b1c9b01ee0ee1f1b473603f1e07c70ecd35039b878e61b34d6359a1cd8d68da6c35a6a1cd358d9a3563669a9a1cd8e68d58d9a6a68d599ac03fc703ec07e3c1d9a6a1d9639a69a1d8e8e6b01f31d5874d9874e39a0f98763a1e8e7072ccd63668d9a6b00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrlrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.l.r.r pass_llllrrrrrrllrrllrrrlrllrrrlrrrrlrrl pass_llllrrrrrrllrrllrrrlrllrrrlrrrrlrrr

theorem pass_llllrrrrrrllrrllrrrlrllrrrlrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.l.r pass_llllrrrrrrllrrllrrrlrllrrrlrrrrlrl pass_llllrrrrrrllrrllrrrlrllrrrlrrrrlrr

theorem pass_llllrrrrrrllrrllrrrlrllrrrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.l pass_llllrrrrrrllrrllrrrlrllrrrlrrrrll pass_llllrrrrrrllrrllrrrlrllrrrlrrrrlr

theorem pass_llllrrrrrrllrrllrrrlrllrrrlrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1ad366c2e4dcad16399b647638eda1cf0871ab7167289ce2cda94f1c71b526acb42da90b6a4e569cad359a2cda945c8ef075a1d63998763a39ac1cad3566a1ce2e4d9636669ad0c6ccd4d9a3669ac36a3569b34474e39a399b0d669b235a6c6cd1ab0d669a9a6acc1b5686d5a2ce5365a969ab09acd3533593568d669ac38d5ab4438
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrlrrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1cad395a6ad4b3545c9b568b0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrlrrrrrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x7d874e1e39a0fa1f07358d9a3669ac0f878734d6359b0738da399b0d669a83cd8e6c1e3c359a6a1e3c3658d9a6a68359a6b1acd86ac6b34d49b2ccd46cb34d636683b1c7361ce3686b4d8d9a1acd358d66c3561acd8d9a356365986cd8d9a3563659a35666c1b2b535a6c0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrlrrrrrlrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.r.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1fc781f1c3ab07b0ec703f381f6076a369cd139a699ac8e9acc6b340fb07c1d8d663666c39b1ad0798ec3a6cc3a71cd0d5a6b1acd80fa39b0f1b41f0f0e69ac6b4d81f0f0d69b1b34399b1b361b2d0369cd169b2c6b33535a16d49ab4d9a2c6b4d8d668d8d5a935666a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrlrrrrrlrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.r.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1e3c7e61d8e87a39c03d8763e39a39b00df3639a0737581e3c38d5b344d9a6a5b2399a6acc6b341e6c7360d9b50d9ab1cd34c3cb1ccd1b3358356acd41e69a371ac399a6cc3a6cc6b343566a6b360d666a6cd1b34d61b507370e6c359a6b1ad360e9ac6b34734d61acd36439a6b1b361b2d46b34d9340
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrlrrrrrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.r.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.r.l.r.r.l.r pass_llllrrrrrrllrrllrrrlrllrrrlrrrrrlrrlrl pass_llllrrrrrrllrrllrrrlrllrrrlrrrrrlrrlrr

theorem pass_llllrrrrrrllrrllrrrlrllrrrlrrrrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.r.l.r.r.l pass_llllrrrrrrllrrllrrrlrllrrrlrrrrrlrrll pass_llllrrrrrrllrrllrrrlrllrrrlrrrrrlrrlr

theorem pass_llllrrrrrrllrrllrrrlrllrrrlrrrrrlrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.r.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x73c3b6873c239d6d079a7360f1e1d40dcad0dc59ca73c2ea4d66cd1613c7871ab5a26cd366c2e478f0d66a366c6cd13669a9a6c871ab656a23b1e6c7341e69a3c71ab0798eb0e9b306b4d4b354d669ac1e3c3635a6a4d9666a399a6b1acd0da87334d598d668d669ac3569b235a6b1acd10da8
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrlrrrrrlrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.r.l.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1d2b4da7361726d68b0b9372b458e6c7361c6ad49b2cb4734d34d4d66871ab5689ab35359a2da90
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrlrrrrrlrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.r.l.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1f707c783b507e3c0f8f07669b3600f87e06d939b1723b5a1b4e6c273639b0e356b440fc1f6075a6cd0dc7361c39b1cd86d5a1ad4da6c23ccd8d9b073639b0d5a873639b0d58d9a6a6073b4e6c0f3639b078f0d5ad03b1e6c736079b1cd0f1c6ac0dad16729b34d9a2e4d9603f8f03e3c1d9a6a0fc61e63a07dc0fcc0ecd366873639b0e873639a35636591d58e69a68d666b01f983e83b2c734d3472ccd61d358d6683ce1e58758d98763a39ac1ab334d68d69b00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrlrrrrrlrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.r.l.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.r.l.r.r.r.l.r pass_llllrrrrrrllrrllrrrlrllrrrlrrrrrlrrrlrl pass_llllrrrrrrllrrllrrrlrllrrrlrrrrrlrrrlrr

theorem pass_llllrrrrrrllrrllrrrlrllrrrlrrrrrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.r.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.r.l.r.r.r.l pass_llllrrrrrrllrrllrrrlrllrrrlrrrrrlrrrll pass_llllrrrrrrllrrllrrrlrllrrrlrrrrrlrrrlr

theorem pass_llllrrrrrrllrrllrrrlrllrrrlrrrrrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.r.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1e6c7360f1f06d60f1f06b4dc9b68b06cdc8e678dc4383f0ee18f7079e0ed407c3ec0d9ca6da4da7345a07d83ee03c6b689cd39b0ba91d69b239b1cd139b1c9b1ab20f1da1da7343c784770ed390f34d1e3341ab6a59a80d5ab95a2ce50
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrlrrrrrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.r.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x7379e31ec3cf07803c73f3c0f8f0756b40fc781f1c3b34d400f1e1b51ad36689b363c66b690b6a47da0fcd39b00d95a73c2e4dad160da6b91d6d0d39c6b9a21c3b39b06e1b6b439a73611e6c7360e6ad4366cd351cd8e4d81b95a1b68b394e69cd16d49ab2c20
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrlrrrrrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.r.l.r.r.r.r pass_llllrrrrrrllrrllrrrlrllrrrlrrrrrlrrrrl pass_llllrrrrrrllrrllrrrlrllrrrlrrrrrlrrrrr

theorem pass_llllrrrrrrllrrllrrrlrllrrrlrrrrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.r.l.r.r.r pass_llllrrrrrrllrrllrrrlrllrrrlrrrrrlrrrl pass_llllrrrrrrllrrllrrrlrllrrrlrrrrrlrrrr

theorem pass_llllrrrrrrllrrllrrrlrllrrrlrrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.r.l.r.r pass_llllrrrrrrllrrllrrrlrllrrrlrrrrrlrrl pass_llllrrrrrrllrrllrrrlrllrrrlrrrrrlrrr

theorem pass_llllrrrrrrllrrllrrrlrllrrrlrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.r.l.r pass_llllrrrrrrllrrllrrrlrllrrrlrrrrrlrl pass_llllrrrrrrllrrllrrrlrllrrrlrrrrrlrr

theorem pass_llllrrrrrrllrrllrrrlrllrrrlrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.r.l pass_llllrrrrrrllrrllrrrlrllrrrlrrrrrll pass_llllrrrrrrllrrllrrrlrllrrrlrrrrrlr

theorem pass_llllrrrrrrllrrllrrrlrllrrrlrrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x6d4
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrllrrrlrrrrrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.l.l.r.r.r.l.r.r.r.r.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x79b1f0ee183f07dc06ad9ca0fb81f981b936d163c6b49cb4b41d8cf1b88f387a875636436a0fb0f31e0f61d381f983e836d26b2c73536681f43e0e9a9acd1b34d60ec747358738e686ad359a0395a72b4d59a8b936a58366c78cdc85b5272b4d966a8b4798cec6c8ec71cd836ad0d95a9ab4d61359a6b1ad361c6ad4870
  decide +kernel
