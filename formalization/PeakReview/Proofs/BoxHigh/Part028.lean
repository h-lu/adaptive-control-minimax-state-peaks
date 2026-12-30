module

public import PeakReview.Proofs.BoxHigh.Part027

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7705 leaves, numbered 218029 through 225733 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1e8de0e6ec0d66a734d960d9cb1e3935686d43b1b26b8d91d3b0eb61b38c1ad3966a1ad3659cb0e0dc7876364d71c8de1d70dc6074cec6c8dd8798d7035a6cb3581bae0f8e1ccda0f61d3b4dc035c5a6d2c7336369369cd1c720e671c9b62c6b6c36c4d9b86c6c86b5a03659ca6b4e59a33936b160
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1e635bc3a639bb00f375c0e7cc073798370ec6c9ce38e479c399c35b61b620379e86e0771e0f1c74ed83b3c1b3c360de707c70e66b36800dc763647b0e9e06b4d9672c1cb34d59cb0e1ae3935b168ee1ae2738d8da43a8d5ab447377039e839c9b8b1d8dc4e671b20f1b26cce476358ed1b621ab5a0f31ada1ada734369b1c1ced360ee3c1e3c36b406cb35366d19c9b52c1b4b396367871c9ab5a2d0da80
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.r.r pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrrrl pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.r pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrrl pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.r pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrl pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.r pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrl pass_llllrrrrrrllrlrlrrlrlrrrrlrrlrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.l pass_llllrrrrrrllrlrlrrlrlrrrrlrrll pass_llllrrrrrrllrlrlrrlrlrrrrlrrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x72cd4d5ad169b4b0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1e635cd39b03cd8dc1ce370d69b340ddc781f1c399b36367300d9a7361c6c9ab5a3391cd8dc356b4359b346366c6cd86d1b520e6c7386d46d626b4d9b0e391e38d69b3435a6cd870d9b1cd86b5a1ab5a306b4e59a0dc71b36366d06cd8d9e3436b06e3b1a8f46f03569b2ce5839669b36586c1b371d3473780f1b1cdd81acd3672c0e6ee06f41e3937163b86c9ccd8d9078d93999c8ec6b8768db10d5ab406d4b39635a6ace5871c9ad68b41ad68b4d96366a6d36586c6d26b4e59a38e436a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1da734369b870dc786d686b5a23b8f078e35ad0733669cd83669cd86c0e59a6d62cd960d966b1ab68ce4da961b0d9a6cd86c6d26b3668e391cd8e70d66b435a6cd1c366b1cce721b51b5a21acd5a1ad39668e0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.r.l.r pass_llllrrrrrrllrlrlrrlrlrrrrlrrrlrl pass_llllrrrrrrllrlrlrrlrlrrrrlrrrlrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.r.l pass_llllrrrrrrllrlrlrrlrlrrrrlrrrll pass_llllrrrrrrllrlrlrrlrlrrrrlrrrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x79b1b8371e1ab5a0f1c6cd366c1b36366d0da0f8e1ccd9b1cd81ad9cc7360e6c73781ad366a036b459b2c6cd366c38d9359ab45c835a6cd19c9b58b1b3639b0da8dad135a6cd61c6c86d60d9e351e3706b4d6686b4d9cb0e1b4d963b1b27338e436b0d6b4473760de0d9b2c76364d99c839c9ab1d33c6c86d683b1ae1db0d6c46eb83b3c1e38d81cad36c59cb06cb353719c9b4b0d81ab4da9672c1cb35356b45a6d2c360
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1b8f0da36b135a7361c7235ad39a1cd39b0e1cd8dc35ad0d5ad18359cb3435a6cb3961c356b45a6d2c6cd8d9b0d8da935a72cd471c8751ad688
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.r.r.l pass_llllrrrrrrllrlrlrrlrlrrrrlrrrrll pass_llllrrrrrrllrlrlrrlrlrrrrlrrrrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1e6f306e0de8787c70e66b4d9b035b3639b073639b0d6b40e9e6c7381e6c6e0dc786cd4d9b003c71d35e3639bc03cddc0de81bd0f0f1c9b2d1d8d4ec6c80dde1e07c7839c6ec3ce1ce383798798d6da001bcf0f03e3878e3678d91bb0ec6b00de61e635e8dd839bce0039b1bd06cd366ac1b3539a6c361d8d4f1c8de1dc3710d66ad0d69cb351c1e38e67391b8ec6c83678e46f0e9b06b4e59a0dd8798d6c1e8dd9c06cb3963671c9ad8b41b2d36963b1b2738e390dac00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1adf1c1e635cd39b01e8de71e00f46f363701cdf1c07335b4366d18e6c7386d1b523cd39c1ce370da86e3c35a6cd0d69b361c039be381bd079b1ce0e71b86b3668371e1b358e66c1b36367390dac0ee3878e366c6ce681ccd9d8d47a3780f1b1cdd81ab4d9cb00771e0f1c6b4d9b0399b3639cc1b368e6c356b40f31ae6c736079b873d039f06e1b3963c69b00d69b3471c9ad68b46cd8e6c36b4356b44d669b4d961b1b480
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.r.r.r pass_llllrrrrrrllrlrlrrlrlrrrrlrrrrrl pass_llllrrrrrrllrlrlrrlrlrrrrlrrrrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.r.r pass_llllrrrrrrllrlrlrrlrlrrrrlrrrrl pass_llllrrrrrrllrlrlrrlrlrrrrlrrrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.r pass_llllrrrrrrllrlrlrrlrlrrrrlrrrl pass_llllrrrrrrllrlrlrrlrlrrrrlrrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.r pass_llllrrrrrrllrlrlrrlrlrrrrlrrl pass_llllrrrrrrllrlrlrrlrlrrrrlrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.r pass_llllrrrrrrllrlrlrrlrlrrrrlrl pass_llllrrrrrrllrlrlrrlrlrrrrlrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.l pass_llllrrrrrrllrlrlrrlrlrrrrll pass_llllrrrrrrllrlrlrrlrlrrrrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1da59a8
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1e71c3719b2c35ac6b343a6d1cd835669b26b346b36358365a6c6cc6b346b363586b4d6683666c6cd1b34d86b3636686b363668d839c6cd1cd3586b3636686cd363668d99a86cd364d58d59a0d5ab45a6cb1b2d36364d668359a6b361c6c9ab4b46cd3536364d6686d683669a9ac6acd1b3361b33636686ad359b06acd6359b0e0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrllllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1ab4d966b0e3936ad168d669ac6b4d86d61ab589b34d4e3643a8d5ab44
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrllllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1b34d9b0d8da4d69acd467236731cd86b35686b4d9ca386d3658ec6c9cb8e436a36b44356b435a72cd18dad166cb1cb34d966b0e364d66b45c86d1b588e6ec1bc1b3963c6c9ab41ce4d58e99cd0dac1d35c3a6a371cd0d5a6b360e59a9ad361c1cce69cd1b360dc7347361ab4d9a0e6c786cd8d91b3636635606d2ce535a6cd19c9b2c1ad68b3658d669b3471b49ab3390da86cd358d9b0d5a8d69a98d969b1b23669a6c6cd1acd835a6b350e569ab35870356cb350e569b58b365870
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.l.r.r pass_llllrrrrrrllrlrlrrlrlrrrrrllllrrl pass_llllrrrrrrllrlrlrrlrlrrrrrllllrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.l.r pass_llllrrrrrrllrlrlrrlrlrrrrrllllrl pass_llllrrrrrrllrlrlrrlrlrrrrrllllrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.l pass_llllrrrrrrllrlrlrrlrlrrrrrlllll pass_llllrrrrrrllrlrlrrlrlrrrrrllllr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x6ab6a59cb0b93a53569b4b3961c726ad68b1acce4d5a3669ac36b0d5ab44d669b3471b486d61ab5689b4b394d599a6b0e3a42ead13d64a94da6c6cd1b2d1b34d4d86acd3586b34d98d66872b4d66c1b2cd63669ac386cd358d66c356a35a6c986b36358d66c359a6c8d66c6cc6ac3669a9b1b3072b4d966b06d4b394d599a6ac386cb4e364d68d66c6b0ea8d5acd10
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1b39ce1b8e6c0e6e1cdc1d358d9a39a6b039b87398736358d66c1cd8d6366c359b1b3039e1b8d8d9b07398e6c359b1b341b363668d9a6a3669a9ac0da6b1b346cd3586b4d8d9a1b34d8d9a3666a1acd8d9356356686b3636635635668d9a6b039c6cd1cd8d61b34d8d6686cd358d66c3669a86b363663563659a1b363668d96365a6c35669ac1b34d4d8d66359a3666c6b40
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1b37c61d3ccd073740f1bcc1bc1ad9b1c8e6c731ab0e666c6cd0eb1ad1b3603787370758d68d9b0e9b1b341d368e9ac39c6cd0d66c6b46cd36036739c3c7307370e6e0e6c6cd1cd3607370e6c39a6b1acd839a6b1b361b34d40dc71b34d46cd364d586cb4d8d986d8d9a359b06acb4d63669ac1ab33535a359a6b0dad06b36358d66c359a6c8d66c6cc6c1b363668d9a6c359b1b34359b1b346cb0d9a6a6b1ab340
  decide +kernel
