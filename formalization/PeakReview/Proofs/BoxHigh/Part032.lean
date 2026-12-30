module

public import PeakReview.Proofs.BoxHigh.Part031

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7866 leaves, numbered 248607 through 256472 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrllrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x6e6f8f01cde40de86e1de8783c71d3c3b46b88ddc1d9e0e6700e66ecd83b8f078e35ad037c70798d6cd39b006f30ec6da73603d1bb8dc039e1c6c9ace68b91ccd5b4369cd18e6c7361b46d6203e386b79c1e635ada07a379b1b801af474f363701cdd039be306e1e69cd839c6e1b50dc71ad36686b4d9b0e0ee31ccd69b21ad99a39a69b000
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.r.r.l pass_llllrrrrrrllrlrlrrlrlrrrrrllrrrll pass_llllrrrrrrllrlrlrrlrlrrrrrllrrrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrllrrrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.r.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x6ecf03b8f078e35a6cd037c70798d73639b00da73871c9ab5a2d1b8f0dad0d5ad13669b361c6d483c71b46d626b4e6c38e46cd69cd0e69cd870e6c7386d686ad6886ad5a0e66cd8d9b073639b0dac1cd8e6ec0d5a6ce58366a6e4d587079b1cde039e1b86b4d9ab03787878e4d5a3a69cd074cf1c8dc734356ad01b4b394d69b3519c9b5a2c1ab5a2d3696366a73361b1b526b4d59a8ce436a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrllrrrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.r.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1e70e670d6da1ada23b1d6d079a738371e1b03569b4b3960d966a6cd8b936a5870e69b86c6d49ad3668ce46e3c359ad0d69b3470d9b1ce61b51ad6886ad686b4e59a30
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrllrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.r.r.r.l.l.l pass_llllrrrrrrllrlrlrrlrlrrrrrllrrrrllll pass_llllrrrrrrllrlrlrrlrlrrrrrllrrrrlllr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrllrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x771e0f1c74ed0ecd86cf0e0dd9c1f1c399ad680399bb8f03e3c1ccd69b3603798798d73639b006f30e9e6c736039bb8f00f1c6d686ada26cd39b0d8da91ad9a7360e6c7361b0e6c6f06b35a1ad3668e00f31ade61d3cd39b01cddc7801af46f3e0dc0737c6039bcc1bd079b1b8371e1ad36683c786cd8e66e41b363678d436b03b8f073366c6ce681cb71d8d47a3703c6e1cdc1cad366b000
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrllrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.r.r.r.l.l pass_llllrrrrrrllrlrlrrlrlrrrrrllrrrrlll pass_llllrrrrrrllrlrlrrlrlrrrrrllrrrrllr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrllrrrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.r.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x79ec1b83c78798d6d39a0f3639b0736370dac0e79b1b81dc6e0f1c6b4d9b003c71d3cd8e7c03cdd83781b8f0e726ac74cf1b203771e07c70e66f0ec7330dd873a006f8e0f386b676351e8de00f61d3cdd839e00dc786b4d9b06cd366c386ce7237876350d5ad0d69cb34478e399b46cec6c83678d1e361ab5683d1d3c1cdd06cb394d6726ac1b4d963b1b26b3436a00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrllrrrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.r.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x7d1bb4dc0737c700e6f381bd076c35c4d9e1c6d48ecf078e361ccd66b4369cd180de86e1dc783c71ab5a0e71b34d9b06cd8e6c36a0f8e1b366c73606b9cc737039b1cf06b4d9ca01e635b4e6c0f3639b0738dc356b40de71b81de1e0f1c6cd8d9b4035a6cd19c9b5a2c73639b0da8d6b44d9a6d361c6c80
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrllrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.r.r.r.l.r.l pass_llllrrrrrrllrlrlrrlrlrrrrrllrrrrlrll pass_llllrrrrrrllrlrlrrlrlrrrrrllrrrrlrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrllrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x737c780e7cc0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrllrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.r.r.r.l.r pass_llllrrrrrrllrlrlrrlrlrrrrrllrrrrlrl pass_llllrrrrrrllrlrlrrlrlrrrrrllrrrrlrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrllrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.r.r.r.l pass_llllrrrrrrllrlrlrrlrlrrrrrllrrrrll pass_llllrrrrrrllrlrlrrlrlrrrrrllrrrrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrllrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1adf1c1e635ec3b1e0e6eb801e8e79bce06f400f1bcf60dc0737c701b367391f0e9839b1cde06b4d66839bb0737981ab3963c6c9ce2e41ce4dc58ec6c9ae36436b03cde0e6ec073d8370da6cb1d8d9359c81b8f0ee1ccc6cda36c4798db43b4e6873370e03a7875b0d9c61bae0f8e1ccda81cad36c59b2c00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.r.r.r pass_llllrrrrrrllrlrlrrlrlrrrrrllrrrrl pass_llllrrrrrrllrlrlrrlrlrrrrrllrrrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.r.r pass_llllrrrrrrllrlrlrrlrlrrrrrllrrrl pass_llllrrrrrrllrlrlrrlrlrrrrrllrrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.r pass_llllrrrrrrllrlrlrrlrlrrrrrllrrl pass_llllrrrrrrllrlrlrrlrlrrrrrllrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.r pass_llllrrrrrrllrlrlrrlrlrrrrrllrl pass_llllrrrrrrllrlrlrrlrlrrrrrllrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.l pass_llllrrrrrrllrlrlrrlrlrrrrrlll pass_llllrrrrrrllrlrlrrlrlrrrrrllr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x6aea5672cd35ad169b2c38d93572b45c85d49ea54a2
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1e54
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlrlrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.l.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlrlrrlllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.l.r.r.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1d4ab65a6a6b3398d68751b5a689b4b0baa4
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlrlrrlllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.l.r.r.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1e364d9723a75cd075b0d9e1c0f4a8e55b370e393ad1613956cf0e3b344f34585d48ddc781f1e0e66cd366c06f30e9ae6c7380736370e36a4d5b345c8f1e1ad36686b4d9b0e1b3639b0dac356b441e38dad0d5b44d9b1cd871b5235b34e6c1cd8e6c361cd8dc35a6cd0d69b361c0d5cb350733669e39839b1cd875a0e6c787646ad9a23ce3c1e3366c6cd06b65a39a69b03956cd36638e4d60d5b351727529b3639a3635a4d599a87503d52a3a956ad36a59cb0e3936ad1684
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlrlrrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.l.r.r.l.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.l.r.r.l.l.l.r.l pass_llllrrrrrrllrlrlrrlrlrrrrrlrlrrlllrll pass_llllrrrrrrllrlrlrrlrlrrrrrlrlrrlllrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlrlrrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.l.r.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1ea54ac
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlrlrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.l.r.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.l.r.r.l.l.l.r pass_llllrrrrrrllrlrlrrlrlrrrrrlrlrrlllrl pass_llllrrrrrrllrlrlrrlrlrrrrrlrlrrlllrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlrlrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.l.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.l.r.r.l.l.l pass_llllrrrrrrllrlrlrrlrlrrrrrlrlrrllll pass_llllrrrrrrllrlrlrrlrlrrrrrlrlrrlllr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlrlrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.l.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1daad99d274a2e93a5169a8
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlrlrrllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.l.r.r.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x79b1b8371e1ace66d03c66ad986cd8f1b0ea0f26b71cc73701e69e0dc66cb640ed3459a738d8f1b0ec8d59ad344da5a0e66d1bb0e6c1d51cab59d26b09aada62ea478dc370d669ac73635a0ec6cc6cd1d370e6c1aad69a0da69b361b46cb59307a950
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlrlrrllrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.l.r.r.l.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1af1b1cdf00e6f06f41acf86c9b2e9039f06e1acf86a6ae9078d4dc8dd6c1d70e71c0f4a83cf437078f0f31ad736075cd839c6e1d41bce3703b8e1e3366c6cd801e33a75b81d636706f30e9d80df1874db2e6078df181b8f0ea356cd135725c8d6cd39b078d8e70d5b21cb336a600ed351669d70e71c39c679a23ce1ad9a73606b9a7360e6c6e1d9a03ad9a2e4d43cd1669cd8e6c3ac356b44d5ccd85d213a566cce356c935a179520
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlrlrrllrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.l.r.r.l.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1bcc3a79b1cde00e6ee380f1c6ad9a1b34f8730e86cd39b0e8ed3511ade1e31cdd700e6eb81cde41aba4e94eb706cf0ea1ccea35cd1039b8786e4d4ec6b1b341d8e66359c8e75873583b2d3500
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlrlrrllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.l.r.r.l.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.l.r.r.l.l.r.r.l.r pass_llllrrrrrrllrlrlrrlrlrrrrrlrlrrllrrlrl pass_llllrrrrrrllrlrlrrlrlrrrrrlrlrrllrrlrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlrlrrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.l.r.r.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.l.r.r.l.l.r.r.l pass_llllrrrrrrllrlrlrrlrlrrrrrlrlrrllrrll pass_llllrrrrrrllrlrlrrlrlrrrrrlrlrrllrrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlrlrrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.l.r.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x74f0f1e2379e079c399e680dad8b93943c59a733b3435736136736175218f1669af34367361366e175219ea548
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlrlrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.l.r.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.l.r.r.l.l.r.r pass_llllrrrrrrllrlrlrrlrlrrrrrlrlrrllrrl pass_llllrrrrrrllrlrlrrlrlrrrrrlrlrrllrrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlrlrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.l.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.l.r.r.l.l.r pass_llllrrrrrrllrlrlrrlrlrrrrrlrlrrllrl pass_llllrrrrrrllrlrlrrlrlrrrrrlrlrrllrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.l.r.r.l.l pass_llllrrrrrrllrlrlrrlrlrrrrrlrlrrlll pass_llllrrrrrrllrlrlrrlrlrrrrrlrlrrllr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlrlrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.l.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1dcad169a8
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlrlrrlrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.l.r.r.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x733673478e9c0f1b1cde06b3672839bc1cde606acf46e26e2e41e364dc5a3b86b1ada3690ea0f3760e6f301cf4370e726cb1d8d4d71b206e3c3ce1cce1adb435b4474eb683cd3706e3c3603a768766c39e1c1bce0f8e1ccd6d01b2cd4d9b1726d4b00f2b459a6acd963c6c9ce2e4368dac4d5a6d2ce585c83669b365871b26ae568b91e3539c8dc763710d5ad0d69cb34637166cb1cce364d9b45c86d1b588750
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlrlrrlrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.l.r.r.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1bb8f03e3c1ccd9b1b3603798798d73639b8039b1b86d46d689b34d9b0e36478f0d69b360d9a6cd870d9cd1f0e986ad686b4d9a303c71ab5a1ad39a386cd8e6c36a36b446b66c7360e6c7361b5839b1bd06b4d9cb06cd4d9b0e06b4da59ca0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlrlrrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.l.r.r.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.l.r.r.l.r.l.r.l pass_llllrrrrrrllrlrlrrlrlrrrrrlrlrrlrlrll pass_llllrrrrrrllrlrlrrlrlrrrrrlrlrrlrlrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlrlrrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.l.r.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x770e670d71e688e9da736079a6e0dc7875a036ae68b93943b459a73370e369359b345c863b1669e3c3b34356cda135736175219ea548
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlrlrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.l.r.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.l.r.r.l.r.l.r pass_llllrrrrrrllrlrlrrlrlrrrrrlrlrrlrlrl pass_llllrrrrrrllrlrlrrlrlrrrrrlrlrrlrlrr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlrlrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.l.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.l.r.r.l.r.l pass_llllrrrrrrllrlrlrrlrlrrrrrlrlrrlrll pass_llllrrrrrrllrlrlrrlrlrrrrrlrlrrlrlr

theorem pass_llllrrrrrrllrlrlrrlrlrrrrrlrlrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.r.l.r.r.r.r.r.l.r.l.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x6abc76278b0ba93a94ecf078e3b341ccecd0d5cd84798d6cd8e6c0d78d8e6f01cde0de8356e4d9601cab669b36871d62759a8b06ae6c2e4ea539b1cd86ad686b4d9a31b3658f19b90e8dac43a86b9b0ba93a94e7c1b86af1b26ae9078d4da3761dc39c60f2a1ccda3770770e660f4a8d5738cec4e9443a8daad96728b93a510
  decide +kernel
