module

public import PeakReview.Proofs.BoxHigh.Part029

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7370 leaves, numbered 233710 through 241079 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1af474ed0737980e6ee06f41ce4dc58ec6c9ae3640e78787670e670d6b1ac8e9b47360798d6d0eb1acc37474d83659a9ab4d603cf0e1e33a6c7361b8e681adc731cd83c6c6e1b34d8d9a03659b2c6b8d9359721b46d626ad3566b0e391d8d98d668e71cd0d69acd0d5a6b361c35a6c6cd1b51ab520
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x6f30e9e6f3073c039bc83c71d8f0ed86b88dd70766399b01bb0f387338379874eb03659a9ce2e4d9606f30e9b99a0e6e8371c6c6d49ab4ce46b6366359a0d6d1ad89cccd8d91d63668d66c1ad359a06b7473a1cdc0e6e86e1ad8d9359a39b1ad03719cd8d9a399b0738e68d9b0d66c6cd00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.r.l.l.r pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrrrllrl pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrrrllrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.r.l.l pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrrrlll pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrrrllr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1cce3935b45a3ada1b3626e3c3636a436b43572b44da96729ad366c38e4d6a5871d48ecf078e36878cd69b3435a734707935ad343ac6b341cb35356a5a6ac1b58b396369a71b26cb4361cd34d8d5936668d69ac6cd0d66b343569acd870372cd0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrrrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1d2ada6c6726b5a2c2ea4f2a53c786d61ab5a26cd39b0e3691ad69cd0e69cc6c3999ac6acc1ab96686ad36966b0e1ad35339358d99a6cd0ea35ad10
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrrrlrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.r.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x6b79874dcd8e701e37980e6ee381cf06b69cd0da73870e6c786d61ab5a23ce3878cda1ad58d59a039e1e1e71c3c66b4d435ab1acd0e9b61d3581d35b34d0f2c6b360dd874d83669a71b26ccd1b33636680
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrrrlrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.r.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1e38e9db075b83678706ecf03e3873359ad00de707c70d9b681ec3a79a73806b8b4da963c71b1b49b4e6c38e40de61d8f34e6c078ddc60738ea36cd137345a35b34e6c1cd8e6c36a1cd8f0db23669b34606b69cd839b1ce1c39b1b8751ab6688f363706e38d66cd073366c6cd0d9b1cd1b50355ad68b3940
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrrrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.r.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.r.l.r.l.r.r pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrrrlrlrrl pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrrrlrlrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.r.l.r.l.r pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrrrlrlrl pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrrrlrlrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.r.l.r.l pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrrrlrll pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrrrlrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x6f0f0d9ca734d8366c6ce721b50dc763711bb0f31ae06b4d966a1cb34d966cb0e0e66cf1b2378763581bc3b18f1bc0d69b2ce507a375b039bce0399726d8b1b68db1367871c83c6c9b38b91d70e718e66d46da21ad680d966a6b395a2e4da960
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1d3cdc37a03cf9837078f0ec6a6e391cf0ed86e203771e07c70e66ee0f386cda0f9874ed39800f1d31cde06b4d59a86b4d9b2c3878e4dc5a3b86c9ad8da43ad0d5ab4473760dc3726cb1d8d93671c83c6a6ae474e3b46e21ad683a761da6c3678706ece0f8f07336b4072cd35b169b4b06d2ce58e71c726ada2d0d80
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.r.l.r.r pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrrrlrrl pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrrrlrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.r.l.r pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrrrlrl pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrrrlrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.r.l pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrrrll pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrrrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x74f37c60e780ee3878ce9bd1b873c079e1c3c6734d8d9b01bcc3a79a600
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1f1c399be383cc6b787638737600f474f379c0de800d6f30e9e6ee3c073d00e6f8c0737c7039e835e8dd9b039be3807379837a0ed1b89b3c38e47670e71c399ada1b36881cf4370ee3c1e38dad0733669b360d9b1cd86c1e635b34e6c0dcd8e70738f0d66a03cc6b69cd079b1cd839c6e1b5a06f38f03e31cb669c81ab68b4da9639b1ce1b1b526b4d4e3901e7a1e0f19e635ada0f34e61ce38da0de661d8d6c035bccc3cc6b60f46e06e8e75839e0f19ab1ab31b34d474d6366800
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.r.r pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrrrrl pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrrrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.r pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrrrl pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.r.r pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrrl pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.r pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrl pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.r pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrl pass_llllrrrrrrllrlrlrrlrlrrrrrlllrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.r pass_llllrrrrrrllrlrlrrlrlrrrrrlllrl pass_llllrrrrrrllrlrlrrlrlrrrrrlllrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.l pass_llllrrrrrrllrlrlrrlrlrrrrrllll pass_llllrrrrrrllrlrlrrlrlrrrrrlllr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1b58b394e59a6ad68b365871b26ad5a2d0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrllrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x6e3c36a36b44d9a6cd871b2399ad366c1b34e6c38736370d6a359a90d672b435a6cb3946356b45a6cb1ab34d9359a1b51b5a23cd31cccd586b63661d368e6c1b2cd63669ac1ab334d6359a6b0da86b36358d66c3569b2359a6cc7035a6cb350
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrllrlrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x6b35a2e4da96366c7361b46d626b4d9a38e436a35ad139669ab2cd61c6c8e71c6b351ad35386acd351ad366359b06ad359a1cb3535a6b0e1b34d6359b0d6a359a90
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrllrlrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.l.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x6cdf1874dac1cdd03d1bb073c1ad9a68d9a69b0d669b30ec6cc6b36039e1cdc1d8d9a359b0e6c6cd074da39b0e71b34359a6b1acd80
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrllrlrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.l.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1b8f0f8e1ccd69b341ad9b1cd839b1cd86b5a074f3639c0f38f06e33669b3403a79b1ce079c6e0dc786b4d9a06ee383c9ad9b1cd01cd39b0e364d66b45a39c6e1ab5a1ad3668c6cd8d9a368da903771c1d35b3639c078de607370f0d9a6d360d9ac73361b0e66c7361acd46b4d4c35b34d1cd393561cb36366078cd9b1b360d9b47361b5a0e6c6e1b34d46cd364d83cd8c6e33561ad8d9a0da9672c6accd3580
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrllrlrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.l.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.l.r.l.l.r.r pass_llllrrrrrrllrlrlrrlrlrrrrrllrlrllrrl pass_llllrrrrrrllrlrlrrlrlrrrrrllrlrllrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrllrlrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.l.r.l.l.r pass_llllrrrrrrllrlrlrrlrlrrrrrllrlrllrl pass_llllrrrrrrllrlrlrrlrlrrrrrllrlrllrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrllrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.l.r.l.l pass_llllrrrrrrllrlrlrrlrlrrrrrllrlrlll pass_llllrrrrrrllrlrlrrlrlrrrrrllrlrllr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrllrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1cddc0e7a0e726cb1d8dc4e671c83c6c9ccb91d8d63b46d886b5a0f31ad86d9b4369b1c1ced360ee3c1e38dac072cd35b45a6d2c1b4b396367871c9ab5a2d0d8371e1e635c35b686b623a75b0799b83c71b01bb43b38738e0de70798d6b680d966a6ce2e4da9606f8e0f31ad69cd03d1bac0d9e1b1b526b4d9a3391cb59a35a698d669a8399b5a1ada2734e638da479a68e666c35a6cc1ad396680da9672c6ad369672c38e4d5ad160
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrllrlrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1bb0f387338379874ed80e59a6e2d36960d9672c6b8d935b1686c35b46b62734dc38d91da6e0d9e1c3c71ab5a1ad3668c1ace5686b4da59ca30e6ecf01cde606cd8da4da6c6723b3986cf0e1b8f0da8d6b441d6c36713c71b1b48f3873361ad6734369ce1c0d69cb341f1c399ab5a0d6cd39b073639c36a0e9b9b1cc1e66399ac0dad1672c6cd398e364d96835a7346726d62c738e3635a4d599a86d40
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrllrlrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x798d7a3a760e6f3803cddc780e6f301cf60dc3b361ce3878e36a35b447c70d9b60d6d39b0734e70e00de7cc1b81dc783c674f34e703cd8f06e3356b40df1874dac00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrllrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.l.r.l.r.r pass_llllrrrrrrllrlrlrrlrlrrrrrllrlrlrrl pass_llllrrrrrrllrlrlrrlrlrrrrrllrlrlrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrllrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.l.r.l.r pass_llllrrrrrrllrlrlrrlrlrrrrrllrlrlrl pass_llllrrrrrrllrlrlrrlrlrrrrrllrlrlrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.l.r.l pass_llllrrrrrrllrlrlrrlrlrrrrrllrlrll pass_llllrrrrrrllrlrlrrlrlrrrrrllrlrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrllrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1ab5a2d36963696729b4e68ce4dac586c6d49ad3966a3390da8
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrllrlrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1b4b394d69b2cd46726d68b0
  decide +kernel
