module

public import PeakReview.Proofs.BoxHigh.Part110

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7957 leaves, numbered 859515 through 867471 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrrrrrlllrllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x7ffb0780fcc03fc703e81f433e38733a6b876c37186ee0f31ccda01ccdd9c1e6399ad39a07a379c7803e61e635b3681cddc701ce36364d673471c8d6d361b4d8e1b8f0d6b436b4601d3e8dd9c0e6e80f379837073d0dc3e387335b41ae69cd839a7386d074f34dc0ee386e38d69b34000f98798dee383e387337987635cd8e701cddc7800f61d373790dc000
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.l pass_llllrrrrrrllrlrrrrrlllrllrlll pass_llllrrrrrrllrlrrrrrlllrllrllr

theorem pass_llllrrrrrrllrlrrrrrlllrllrlrlllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.r.l.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x752ad5e3536867527529bc3b1b383d1bb039666b8e4da583966b1ae34d961d4359d2729d9c39c70e6746da21e546b659a887951adac5a6a26dd8b35172728b90
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllrlrllllllrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.r.l.l.l.l.l.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x752adb169ca6ce368d935a73471c8751b5a26dad172728b90
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllrlrllllllrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.r.l.l.l.l.l.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1ba3a7a0e6f30365c9a9d70d71c399c74835c726e2d1dc3670e66d1b486e59a0f1b89cb1d35ad83b61af0c1e951aad9b1c7275288dc7874d6d83b3706cf0e0de70798e66b368074d6d0ecf06ce360de61d35b36036c666cb1ccd8d9366c71c81be383cc7335cd80f46ee3c0371c751ab689ae68b91ae6c73839b1b86d6839c6e1ab66c1ad366c3a0399ab686b68e1cd39c3a8dac479c6e0e71e1b58371c6b4d9b06b4d9b0d81cab6b19a6cb00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllrlrllllllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.r.l.l.l.l.l.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.r.l.l.l.l.l.l.r.l.l.l pass_llllrrrrrrllrlrrrrrlllrllrlrllllllrllll pass_llllrrrrrrllrlrrrrrlllrllrlrllllllrlllr

theorem pass_llllrrrrrrllrlrrrrrlllrllrlrllllllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.r.l.l.l.l.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x798e66f0e6a39bb8035cd8e781cde0e70d9a76366357480de7a1e0771c3c71bb383b8733a0dd874d73637000d9b47a370759872af1c9cb09ab9c9a8ba47374370f1b26cb91d3adc0ebc1b38ea03cc733b41ae8d6c46ecf03e387335734074ab99e1d1b49e68b40de878dc46f30f31ad73601aae71d1e689b9a2e41ae2e4e5399ae6c1cd39b0ea1cd39c3a8db3443ca80
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllrlrllllllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.r.l.l.l.l.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.r.l.l.l.l.l.l.r.l.l pass_llllrrrrrrllrlrrrrrlllrllrlrllllllrlll pass_llllrrrrrrllrlrrrrrlllrllrlrllllllrllr

theorem pass_llllrrrrrrllrlrrrrrlllrllrlrllllllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.r.l.l.l.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x73771c0de835cd8dc1cdd8370d9ca74d4f1c81b8f0da69bc3c720e66e46ec3a6b81b65a681f18e66f0ec6b0e6ec035e8ddc0e6e81cde7039e83b1b26b8ce4798e670d6b61ad8e003cf0dc1b8f0d9ac6cf1a078e371e3646ec3a760371d8d91e8de06b34d59b2c0798e678d8e6ec035cdd837073760dc3b1b26ce391d35c3b86e3006cd63678e435ad0d6b470e55b3339619d48de1d3587376072cd639a6cb06b3639a6cb0dac1d8d9399c723cc6b876c36c60d672cd60d69cb358700
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllrlrllllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.r.l.l.l.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.r.l.l.l.l.l.l.r.l pass_llllrrrrrrllrlrrrrrlllrllrlrllllllrll pass_llllrrrrrrllrlrrrrrlllrllrlrllllllrlr

theorem pass_llllrrrrrrllrlrrrrrlllrllrlrllllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.r.l.l.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1f34dc0ecf06e3c3a83f18798d73639b8035b1752729e38d5b360d9a78d8750e69cd8751d98839c787661ab66c26ad9a2e91ccd9b1cd8366c7361ab66839b1cf41abc726b06cd4f1a7343a81b6b345a6839c746b9a26e68b46b9b1b839c6e1ab99a0dc71ad9a1b3366d0e07a9661cab69a6e3721d1e5989e54b08
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllrlrllllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.r.l.l.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.r.l.l.l.l.l.l.r pass_llllrrrrrrllrlrrrrrlllrllrlrllllllrl pass_llllrrrrrrllrlrrrrrlllrllrlrllllllrr

theorem pass_llllrrrrrrllrlrrrrrlllrllrlrllllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.r.l.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.r.l.l.l.l.l.l pass_llllrrrrrrllrlrrrrrlllrllrlrlllllll pass_llllrrrrrrllrlrrrrrlllrllrlrllllllr

theorem pass_llllrrrrrrllrlrrrrrlllrllrlrlllllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.r.l.l.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x7cc3a6b9a6e039be30399e686b9b09ad8ba91e71e0dc786ad9b40f1c6ad9b06cd3c6c3a80d734e6c1cd8e7836d341ce370ecc356cd84771c3c71bc39c8dd874d740399b368e6f01ba398e6ec0e55e35c4d9680752ae69a6f0f1a87951ad9727289b69a2d03b3c1b8e3a8738e8d5cd11e635cd8e6f00d7363781cd8dc35734da01cab9a7361d476689b66a2e41ab668ba4e539b1cf41abc726b06e4e53a6ba1e8f10ea1b4d4de1e3c43aa378b4d443aa0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllrlrlllllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.r.l.l.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1e364d5a375c1dc39c703d2cd0e55b38ea3b344e961355b33a4e945d48
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllrlrlllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.r.l.l.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.r.l.l.l.l.l.r.l pass_llllrrrrrrllrlrrrrrlllrllrlrlllllrll pass_llllrrrrrrllrlrrrrrlllrllrlrlllllrlr

theorem pass_llllrrrrrrllrlrrrrrlllrllrlrlllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.r.l.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1fa1c399d35d0f46b623dc70798e66ae680399bc3c723d1d3b601ee0ec733a0f46ecf00dc5a69ad730e66e1c35b8675203a7d1bce3c073798079bcc1bc0e7cc1b8771c3c71b34f1b0399b339b073639b0ea0e9ae6f06e077878371e1cd4dc8ddc1d8e674000
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllrlrlllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.r.l.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.r.l.l.l.l.l.r pass_llllrrrrrrllrlrrrrrlllrllrlrlllllrl pass_llllrrrrrrllrlrrrrrlllrllrlrlllllrr

theorem pass_llllrrrrrrllrlrrrrrlllrllrlrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.r.l.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.r.l.l.l.l.l pass_llllrrrrrrllrlrrrrrlllrllrlrllllll pass_llllrrrrrrllrlrrrrrlllrllrlrlllllr

theorem pass_llllrrrrrrllrlrrrrrlllrllrlrllllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1d35b4e703ce3706e3c356b40fc70798e66cd8e6c0369cd86c6c9acd68e391b8e359ad0d66b470d9b1cd86d686d630369b86c6c9ad68e391e38d66d0d5b470e6c7361b586d6306b4e59ac0f1c6cd8d9b06cd8e6c36b06ce68e6e0d5b350d69b358706b9b1cf039b1b86b4d9b0371e1cd35636763641cd363678d0d66b40752cd35a6cd61c6c9ab668b906d63339635a6cd86c6c9acd68e390ea0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllrlrllllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x76d0dc635e1c748ece1ce3687335a73435a73470356d2ce50d669b4b365870ea55cd39c3a8d6b44db345a19e548
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllrlrllllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.r.l.l.l.l.r.l.l pass_llllrrrrrrllrlrrrrrlllrllrlrllllrlll pass_llllrrrrrrllrlrrrrrlllrllrlrllllrllr

theorem pass_llllrrrrrrllrlrrrrrlllrllrlrllllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.r.l.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1df3c07e603ec1c770e6371b1b23cc6cda1ada734369cd1c03e871e70f19b668399e686b9b0c3a79b1b81e71e0dc786ad9b0074ecda0f34e6c1b6370dac0f9c781dc70f1c6b4d9b00d6d19c9d4a736370d6b436b470d9a6cd8746d203cc6ba769b0771e0dc71ad681f30e9ae6c73801afc70798d9cd8e6e01e8ddc700f9874d73639c073f1c0733669cd83669cd86d0e6c7386b4d9b06b4d9a360f36370738f0d69b3606e38e66c6ce68366c6ce61acd6800
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllrlrllllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.r.l.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.r.l.l.l.l.r.l pass_llllrrrrrrllrlrrrrrlllrllrlrllllrll pass_llllrrrrrrllrlrrrrrlllrllrlrllllrlr

theorem pass_llllrrrrrrllrlrrrrrlllrllrlrllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.r.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x7fcc1e03f303ec3a6b0e7b3807a3d6c0df8c0d9c749d29e678367875839c751ab9a206f83e8372729d8e67435d1d883e1ae31b8ba4798d6b9b035adc1ccdc3a81b5cd169a81de8783c71e6399b4e6c0d736370736370d5ad03771e07c70e66cd8e6c00f1c6f33c0ece1e38db340de61d35cd8dc01bb8e0f8c733669cd80f46f3d0dc0371e1ab6686cd366c386ae6c33aa47339b1cde039b1cf06b4d9cb039bc1b86cd39a9b9078e4d63678d90ea800
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllrlrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.r.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.r.l.l.l.l.r pass_llllrrrrrrllrlrrrrrlllrllrlrllllrl pass_llllrrrrrrllrlrrrrrlllrllrlrllllrr

theorem pass_llllrrrrrrllrlrrrrrlllrllrlrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.r.l.l.l.l pass_llllrrrrrrllrlrrrrrlllrllrlrlllll pass_llllrrrrrrllrlrrrrrlllrllrlrllllr

theorem pass_llllrrrrrrllrlrrrrrlllrllrlrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1f0fcdf003a6a6b6e0de39a1d50e78e61d4759a20e6c72e479be039c6bc672d039f81af1c9cb06cf1ce1ce8f10ea81b6b935169a839c9cb479f039f81ae7272839f06b726a1b399b90e07a966872ad9e370d9d21d47a59a27a54b08
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.r.l.l.l pass_llllrrrrrrllrlrrrrrlllrllrlrllll pass_llllrrrrrrllrlrrrrrlllrllrlrlllr

theorem pass_llllrrrrrrllrlrrrrrlllrllrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x7f83f3e003f83f3807c78738e479c3b8f6c1db0dc700e66e3dc1f0dc41b8f707635e680d5bc33a4ea5003fcc1c1fa18f4fe3c0f8e1e33669b39a03e61d3cde0dc00fcc3cc6b5ce039ee3807a3e6c6e037e30399b339b0734e6c3a8734e70ea36d34479e1e0dc78735363761d8d980f1c6cd371cc1bc39c8f46f0356ae939400f7e381f4077a1e0f1c798d7a377039ba035cdd83707374370ee1cce1cce8ec474ecd83b386e38dad003771c1f18e66f30e9ae69b80e6f8c0000
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrlllrllrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.l.r.l.r.l.l pass_llllrrrrrrllrlrrrrrlllrllrlrlll pass_llllrrrrrrllrlrrrrrlllrllrlrllr
