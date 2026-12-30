module

public import PeakReview.Proofs.BoxHigh.Part165

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7746 leaves, numbered 1285939 through 1293684 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrrlrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x6fae683cd8e6876a0f9a68758e81fc703ec0db49b4e4b91d8e593599a07e60fa0eac734d31accd47358d9a0f8c7561d8d987638e6c1b2cd4d69b01f47361e39a0f87c1b3635a35a6c0f8786cd358d668738da366c3669a80fed341f407ec1bc0f58d9a3666b0e6b1b3407b70e6c0f3639b079a6b1b3601e783c3ab51cc8f31d5874d9836ad0dc59ca6cb535a13999b26ad1acd35871ab59a23a71cd1ccd86b34d91acd358d66c361acd8d93635640
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.l.r pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrrlrllrl pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrrlrllrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.l pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrrlrlll pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrrlrllr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x7ff0f01fc7800ff60fa00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.r.r.l.r.l pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrrlrll pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrrlrlr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x7f1cfcd8e43cd34743d874d8078f1f1cd1cd801f1e3e39a3c73407b0ee1e6c734037d61d361e39b03ec1f074d6359a3669ac0f87c1b34d635a6c1d38e68e66c359a6c83e368e6c1e3c359b1b21e3c3669a8d9b1b26c01fb0ee1e6c7340f9c1e63ab00fcf03e387583d876381cf34d478e3561ccd35661d366359a00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.r.r.l.r pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrrlrl pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrrlrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.r.r.l pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrrll pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrrlr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1f1f80ecdc8f1d7341d7343c7840ecdc8e75c873641f83eb40e55ce2d5b24d40fe780fe3c01f3c1de1cd1bb0e6c079b1b360f1e1acb5907e1f03ce8e6c39c6d03ccd8e66c1e3c3596c807b8796c873661e70ecb6439b303eb41cdd681e3c3365b2635a3c7866cb64c6b40356d7344d7345157669cd3583c731e39875439b1cd866cb648f34d639a6b078e63c730d696b21cd8e6c3365b260eca8dc9a9cd93585d52729cd635a39a6b0d5a8d69a6cd1365a135a69ad345d520
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1fc7c03fd83ec00eadb89b8a1cd8f70770c27363d8730b56d693511f34e6878f0ea1ce3356a479a7360f1e1b2d90e719ab5303f1e079c3b2d907e3703cd8765b206cd399b0baa4d4e66c73361b1acb5926b40f61ce1ec39c1ad34d69a1cd698d68e6b4c6b43a80
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.r.r.r.l pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrrrll pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrrrlr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrrrrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.r.r.r.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x7669e8d35b68839e31ee0f3c1e07543e1e31f8f03b1d5a81d734546e4e53ab5a1b4e6c272e68b56423da7360e70d9ab1cd348f34d1b347334d607cf03e387560f98763a0d6d16729acb535a07cc3b1d0f474e0e599a9ad1acd3583ab1cb4c6b33587358d686ad9a03b568a8
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrrrrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.r.r.r.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x1f8fae6803e3e07669d7234d6c80ff3639a07d601f86f03e5a371ab0d99b30e9b31acd00d9a770cdb885dc549d9529f1e0eb36683b2d91e3c383e38765a875636683956acb4d43c785b526b4d4b91ccd3564d6684d99b26b46ccd635a16ab59a20
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrrrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.r.r.r.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.r.r.r.r.l.l.l.l pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrrrrlllll pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrrrrllllr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrrrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.r.r.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x7b4e6c1e3c3878fb80ea3669e337211e6c7c3b6860fc1f9c06b4d9d283f3c07f1e01b935b458f1ae689cd8e68b6a41dc33d47388f8f076a1d69b23c71c0da80f9e07c783ad366a07e3f00fdb40fcd3901e69ae475b4393671b4d201ab5a2cea5366c78cdb885b5272b4e785c9ab52c2e40
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.r.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.r.r.r.r.l.l.l pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrrrrllll pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrrrrlllr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.r.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1d5b71371439b1ee0ee18639b1ee0ee185ab6b9a26b9a288
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.r.r.r.r.l.l pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrrrrlll pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrrrrllr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x7f1f803ff1e03fc3e000
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.r.r.r.r.l pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrrrrll pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrrrrlr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1fc6e07c783ab6e26e281f379a736039bee0f370783da736079b1cd83ab5000f379a73603c6f8e63c73007cd39b078fb80ea1e3e0ea3669d8cda11f9cd81da3c1f3639a0f2d1d80fe3c07e607a8e69cd84e5c9723b2c734e4d1cb4cd40f87c1cd358e6c6b0763c39a3b1d1cd0d56b4d000
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.r.r.r.r pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrrrrl pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrrrrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.r.r.r pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrrrl pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrrrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.r.r pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrrl pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.r pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrl pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.l pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrll pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrlr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x6ada95a2ce535a6cd85c9ab695a2c76336da23cf078756b439a73610e395a6b68b3a944da7361726ad68b1cd8f874c38d5b351369ab1cd3585b5216d485b5272b4e569ab4d92d3545c9b568b0b90
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrlrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x6e4d6d163d46d39a273639b0b6b442da93a95a6b4da6b0b936b4585c8eb5369ac1cd8e730e1e398f1b0dad0d9a9b3611e69ac6cd0f1b1cd86ad439b1cd1ab1b34d4d06e5686ad68b394d9b1b25b26ad09b4d8d9a38d593565a35666a6b438d5acd10
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrlrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x7f8f01fc7c00f70ced47388f8f076b41d69b360f1e1c03f1e0eb4d9a0ecd8d9b641e3e0dcad03f0f81e66e47339a079c734738da0f8786acd4d66c01f9b1ce980df8e70f1b00f1e16d689ad366c2e478f8356ad0d9a733684e66d1ccd61c6ad9a203fe1e03f8f007e3e07669ccda0799b473360f8786acd9a07c783ccd8d9a0ecd8d91e38d5807f0f0799b1b360766c6cd0f1e1b2c1f1c3b34d43ab1cd340e6f3639a0737581e3c359a6a369b1b346c3669a9a6acc3c669ab31acd00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.l.r.l.l.l pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrlrllll pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrlrlllr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrlrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.l.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x6f363c7341f83e8356b3507d0f8369ac6cd3583b19cd1ce3686d41f1cd1cd83e1e1ad36359a0f1e1acd3646cd8d9a35603f1cdc076e1cd83b535a39a6b01f3639b03cd8e6c1d9b1b206cd8e66d0b6a4d5a6b36172399b1b361b51acd3649b2d4cd40f9b8736079b1cd83b4d8d9a07cd8e683cd391b560738e68e66c3569a8d69b1b346359a6a69ab23669b269ab31acd079a6b1b360f1cc7361acd350e6c7361b2c6cd35343b3351cd8e4d1ccd34d60d966a6ad3580
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrlrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.l.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x7b47389e3c2dad11da7360f1e1c3c7d81ab5a1b34d9b9083dc1e783c1f3c0f8f075a6ce501ab4d5ad1675283f1e07c7d80ece536c9b2e407f83780fd0e6e07a6c9acd1cd8d6806b4d9b0b93572b458f19b647638e6a1c6ad966a26cb4d635a6c2da90756b9439a736139e31f0ec61d46b4d9ca23b93658e6c9ab41cf18f473836a1e8e9c3c730d5a6b360da9ad1cd3587036a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrlrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.l.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.l.r.l.l.r.l pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrlrllrll pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrlrllrlr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrlrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x1ff8f807f87c003ff1e03f8c00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.l.r.l.l.r pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrlrllrl pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrlrllrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.l.r.l.l pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrlrlll pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrlrllr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x7e6c736079b1cddb403b3653c6e273c2e407ce783c73b4e6803e39e69cda03c78f39a3c73401bada1cf09e3c3a8d69b34479b1cda0f1f06d43e1f06ad35a6c1b368e66c3800ff83f3c007fe3c07f87800756b9439a736139e31f0ee18751ad366d288ee4dc58ed1ce278f0b6b441cec63db41d9cd83c0daa1f383e37076b40f9b1cd81e6c7360ecd4da6c03a95a6b4d9b0b935ab45839b689b4e6c2e4756b439a736139b1cd871ad36688700
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.r.r.l.r.l pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrlrll pass_llllrrrrrrllrrllrrrlrrlrrllrrrlrrlrlr
