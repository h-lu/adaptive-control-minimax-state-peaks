module

public import PeakReview.Proofs.BoxHigh.Part090

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7339 leaves, numbered 705749 through 713087 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x78cdf1c1e6399e8dd9c0e6f3007a39e78700de61d35cde60de01cdf181ccde1d8d61cdd80f1ce1cdd81cb358e69b2c0e6f381cdd06da3693671c723ce1cce1ccd6d0d6d181d8d939c71c8f31b386b5b0d6c60d69cb3580dcde60dc1cf4370ec6c9ae391d3b0eb1ace01b8ce9ad6c1e66359b06e8e6d037587635b06e8dc1ad334d9635b1a9b3400
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.l.r.r.r.r pass_llllrrrrrrllrlrrrrrllllllrrlllrlrrrrl pass_llllrrrrrrllrlrrrrrllllllrrlllrlrrrrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.l.r.r.r pass_llllrrrrrrllrlrrrrrllllllrrlllrlrrrl pass_llllrrrrrrllrlrrrrrllllllrrlllrlrrrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.l.r.r pass_llllrrrrrrllrlrrrrrllllllrrlllrlrrl pass_llllrrrrrrllrlrrrrrllllllrrlllrlrrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.l.r pass_llllrrrrrrllrlrrrrrllllllrrlllrlrl pass_llllrrrrrrllrlrrrrrllllllrrlllrlrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.l pass_llllrrrrrrllrlrrrrrllllllrrlllrll pass_llllrrrrrrllrlrrrrrllllllrrlllrlr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1e59a2d35356b471c9b52c72cd6359a6b0dac36b135a6cd86c6c86ad686b35a3872cd35671c9acc3a3ac43a8
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1aba959cb358d6669ab0ea36b1356b345c871d49e54b0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x74dcd8dc0ec7336837473b0399ce1b46ad931ccd1ad58d59b0d99b039c786ccd986cd353561ab4e3661ad6366c3669b06d2d353666c6cd0359cc6b47358d9a1acb5a686cd363669ac36c839e1e1d8d6359b0e71cd074d6366c371b0d9b1ac6b3606e398e6c3666c6cd8359b1b346cb50355ccd35871d5272c6b36358d9a6c3596cd0d66c6cd1d4356c99b3035671b26b46b3636686d6686b359b0e1ab668e3a91b34d6359b0d9b1b34366c6cc6b343669a9ab1acd81ab56a6726a0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrrlrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1ab5a3393a963966b1b334d61b586d626b4d66c38d90
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrrlrrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1d35cd8d83b8c733560dd1cdb0366c7386b4d986b35386cb4d8d9873358d66c3669b039b1c6b351acd4e1ab363661ad8d9a359b072cd6359a6b035b1b346ccd874d6366c1b334d9a3669ac1acd3668d9a6c35a6cd80
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrrlrrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1ae6c7360e6c7386d60e6c6e1ad366c1ad366c360ee3c1b8e35a6cd81ccd9b1cd8366c7361acd680dac669b2c6b4d9b0d8d9359ad1c720dac59b2c6b4d9b0d8d9359ac71c86ad6839a6c6cd86b35a1acd68e1b363668da8da61ce38d9a6a3669a9b0d59b1b341cb3536669ab072cd636669ab0dac0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrrlrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.r.l.r.l.r pass_llllrrrrrrllrlrrrrrllllllrrlllrrlrrlrlrl pass_llllrrrrrrllrlrrrrrllllllrrlllrrlrrlrlrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrrlrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.r.l.r.l pass_llllrrrrrrllrlrrrrrllllllrrlllrrlrrlrll pass_llllrrrrrrllrlrrrrrllllllrrlllrrlrrlrlr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrrlrrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x7718f19ccd8e6c0d73639c1cd8d8d9a6a0e79c707935ac0e69cc6cd86b4d9a1ad3668e1b3636635a3598738e3666a36669b0d66c6cc0d9b1cd86b4d9a1ad3668e1b34d4d8d986ccd58d59b0d9a6b072cd636669ac0dc66ccd1ab361acd8d61b63668d66c1b36353668d66c6cc1b34d4d9a366c6b0d69acd80
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrrlrrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x78e366c6cd8366c7361b583673473781ab5672c1ad366b0e0d73639b81cd8e7835a6cd6073c3c39a6cd1ce360e69b346e361ad359a03ac59a9b34d9ac36364d66b3471c836b19a72c6b4d9ac36364d69b3471c875a0da6a7363668751b6689b64b91b8d8e6c359b1b34359b1b346d43669a9b1ab381ba966a1aada99a72c30
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrrlrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.r.l.r.r.l pass_llllrrrrrrllrlrrrrrllllllrrlllrrlrrlrrll pass_llllrrrrrrllrlrrrrrllllllrrlllrrlrrlrrlr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrrlrrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1b9e1e0e71c7935b3639c0dce38738e3666a0de61d35b00e5bcc3a6d839ba06e8e760e78396ac6b361b34d61d358d9b00
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrrlrrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1e337c70798e67398e6e01e8e79c700de61d35cd8de01cdf181ccd9b1cd839b1cd86d60e6c73706b4d9ac1ad366b0d83736370738dc35a6cd81b8ce69b1b360d9b1cd86b366803c6f8c1ce1ae6e1ce0e6e86e1e39358e69cd03c6734d8dc6c1ce368e6c355b340e9ad9b1ce06e71c39c71b34d4079e1e0dc71cd358d9b0396e3639b06e3639c359b1b340e9b9b1b81dc6399ab40f1a6b1cce61ab5a1acd68e1acd366c3a8da91cd8e70d9b1b343669b31b43666a6b1b3600
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrrlrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.r.l.r.r.r pass_llllrrrrrrllrlrrrrrllllllrrlllrrlrrlrrrl pass_llllrrrrrrllrlrrrrrllllllrrlllrrlrrlrrrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrrlrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.r.l.r.r pass_llllrrrrrrllrlrrrrrllllllrrlllrrlrrlrrl pass_llllrrrrrrllrlrrrrrllllllrrlllrrlrrlrrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.r.l.r pass_llllrrrrrrllrlrrrrrllllllrrlllrrlrrlrl pass_llllrrrrrrllrlrrrrrllllllrrlllrrlrrlrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.r.l pass_llllrrrrrrllrlrrrrrllllllrrlllrrlrrll pass_llllrrrrrrllrlrrrrrllllllrrlllrrlrrlr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x7a568b4d4f19d986ae6c31b4ce46e71c39c66ad9a0d6d1ab9306b5b25c9a8752b369a6e361d46ad6689b334386b34e669ac3a3ab10ea37a958b344
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x7a562cd369b1c6c9ad68b91e38d5ad0d6d1c366c7361b586d621b966a1ab9668e1d2b35a6cd61c6c9ad68b90e3ac43a8
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x6f0e68e6f035b93943599e371365d21c359e364d674871e9588e7a1b876399d0d9d1b988e9e71b81dc78371e1ab66c01d8d6b9c0dadc1ccdc3a83771e07c70e71b3639b00dcd172729b8f0d5ad0d66b470d9a6cd8751b5881cecdc0ecf078e3ac0de61d35cd8e78036c5c9d29e38d5b3683669e361d50d9a7361d46da6a20dc787586b6689ab66c2ea473366d1cdc0e6c73706b366b039b87386b39a9ad0734d639a7343ac06db3945c9ca0356ab9a6e1d475a26d9a2e438ea93ca960
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.r.r.r pass_llllrrrrrrllrlrrrrrllllllrrlllrrlrrrrl pass_llllrrrrrrllrlrrrrrllllllrrlllrrlrrrrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.r.r pass_llllrrrrrrllrlrrrrrllllllrrlllrrlrrrl pass_llllrrrrrrllrlrrrrrllllllrrlllrrlrrrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.r pass_llllrrrrrrllrlrrrrrllllllrrlllrrlrrl pass_llllrrrrrrllrlrrrrrllllllrrlllrrlrrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r pass_llllrrrrrrllrlrrrrrllllllrrlllrrlrl pass_llllrrrrrrllrlrrrrrllllllrrlllrrlrr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.r.l pass_llllrrrrrrllrlrrrrrllllllrrlllrrll pass_llllrrrrrrllrlrrrrrllllllrrlllrrlr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x6d68cd36963669b361b46d26b4d9a36390d5ad0d66b470e59a6b5a38e4da58751d6239b1ce1ad36686b4d9a361b3563678e435ad0d6b4706e38d9b1b39a0d9b1ce61ab5a0de1d351cdd81cb358e69b2c1acd8e69b2c36a06cb396356b471c9b52c1b2ce58d6b471c9b52c36b072cd3659b2c36a36935a72cd86c6c8ec6c9ce38e4798e670d9b61b6306b4e59ac1ad3966b0d86d8cd3658da71b1b26b38e4356b4356b47035a6cb3960d69b2ce586c0d5b58cd3960
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1b3c723c6e0d69cb35835a6b3586c3566cb1d8d9399c721ab5a1ab5a3839bb06e1cd3658ec6a6b8e41cd3658e9a78e4356b41d8d70db61b630ddc1e70e71b03966b1b8cd36583966b1b8cd36586d40d96729ab5a38e4da960d9672c6ad68e3936b161b583966b1b6334d961d46d49ab966b0b91b3c36364d69b3471c8e66b4e686d39a3873639c36b436b460d69cb35835a72cd61b0dad19a6d2c6cd366c368da4d69b3471c86b35a1acd68e06d967286b3659cb0e0
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x6d68b4d3669b361b46d26ae59a2e438eb13d4ac58
  decide +kernel

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.r.r.r.l pass_llllrrrrrrllrlrrrrrllllllrrlllrrrrll pass_llllrrrrrrllrlrrrrrllllllrrlllrrrrlr

theorem pass_llllrrrrrrllrlrrrrrllllllrrlllrrrrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.r.r.r.r.l.l.l.l.l.l.r.r.l.l.l.r.r.r.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1cb363719a6cb0da8da935a72cd61c6c8e66c6c9b3638e4766c3671c371c6d686d68c1ad3966b06b4e59ac361b5a334d963669cd86c6c9acd4e390d66b4359ad1c0
  decide +kernel
