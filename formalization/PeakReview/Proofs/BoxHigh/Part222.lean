module

public import PeakReview.Proofs.BoxHigh.Part221

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7991 leaves, numbered 1718976 through 1726966 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrlrllrrrr : high.l.l.r.l.r.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1fe0fb01f0f83d8733647b0d9b1b3803fb07d039c7b0d7386cd83d1b6366c00
  decide +kernel

theorem pass_llrlrllrrr : high.l.l.r.l.r.l.l.r.r.r.ok :=
  Task.join high.l.l.r.l.r.l.l.r.r.r pass_llrlrllrrrl pass_llrlrllrrrr

theorem pass_llrlrllrr : high.l.l.r.l.r.l.l.r.r.ok :=
  Task.join high.l.l.r.l.r.l.l.r.r pass_llrlrllrrl pass_llrlrllrrr

theorem pass_llrlrllr : high.l.l.r.l.r.l.l.r.ok :=
  Task.join high.l.l.r.l.r.l.l.r pass_llrlrllrl pass_llrlrllrr

theorem pass_llrlrll : high.l.l.r.l.r.l.l.ok :=
  Task.join high.l.l.r.l.r.l.l pass_llrlrlll pass_llrlrllr

theorem pass_llrlrlrl : high.l.l.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1ffec1f01f463d1cd61c6b4d9a34e41ec3a6a03ea03ad3519d366c2c798fa19ec3342eb44d9d3529d8d9ca2d250
  decide +kernel

theorem pass_llrlrlrrlll : high.l.l.r.l.r.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x75a3b38d983c73176366ba423c73179e837c686f1a6a0d68732b9a5e3674275a47953842ecd8d987669b21dc39e873662ec6cc4353cc7a33b1b316847cd9879b303d8d9d07b1cce572079e730371d0e668f9ac3c1e4f30e5b27633506b3355980da5a3e6b0e1ec6cd83d0ec78cec586ad474d9a21aa8ec6ce9739885d8d9cd98b909ccd2d699c91caec73137328e62ec6cd86a735a26cce62d691b2b594daa1355ad2176366c2e6b1366694e59b1b2cd16b49ad2884
  decide +kernel

theorem pass_llrlrlrrllr : high.l.l.r.l.r.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x7e1f603f07d81f0e6723df01b3635a754035ce627544fd83ec07f47a03ec0fec1f601b35a3d85ec26ce62d9b3107f430d9ac78b39a501d8d98ba6a4d548
  decide +kernel

theorem pass_llrlrlrrll : high.l.l.r.l.r.l.r.r.l.l.ok :=
  Task.join high.l.l.r.l.r.l.r.r.l.l pass_llrlrlrrlll pass_llrlrlrrllr

theorem pass_llrlrlrrlr : high.l.l.r.l.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x766c6cd73620ecd8d9cd8b40fc3f01cfc0e79c7206ba4cea91fb07d03ec1f41d9b1b30eb4d40ec599aaa0
  decide +kernel

theorem pass_llrlrlrrl : high.l.l.r.l.r.l.r.r.l.ok :=
  Task.join high.l.l.r.l.r.l.r.r.l pass_llrlrlrrll pass_llrlrlrrlr

theorem pass_llrlrlrrrlllllll : high.l.l.r.l.r.l.r.r.r.l.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1ff87b803fb360f6003f31b8ce6a5a0f636681fc3f00fa39b0c78e9b0f1d0d9b1b1acd1d35883f861d8d9cb03ec1f07cc366c6b3583d86cd6078d9b1a3e1ad398366c69b389b358e6356c06d3668d8e935a58d9a669b26ab06cf198f46d19acd62d0d9a6b00
  decide +kernel

theorem pass_llrlrlrrrllllllrl : high.l.l.r.l.r.l.r.r.r.l.l.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x7f479b03e1e3987cf80ec6cd76206cd8e6353e1f07a3d06d93c6b6398395d8d8d41ad01f9b30f3607f0c3b1b3960f61d35a0d9e31ec39ac370e9b31b1b486ccd1ad8d9b0d6803d877278ee1cc0dc6d07ce0fb0f31b360f61d8d9b01b937630e5a9b8ce64073e0dcc9e366c6c0dc6c3656cdc398e9c46e9c5a8730fb07dc07c39c6d36c86ce0f707c339ac788db46d01b4db88d69b2d907336c9b8366c395c9aac6ce0d9b1ccda1ad35835a9b2d1ab54731ad1cb363668d8356cb51b500
  decide +kernel

theorem pass_llrlrlrrrllllllrr : high.l.l.r.l.r.l.r.r.r.l.l.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x7f60fce00
  decide +kernel

theorem pass_llrlrlrrrllllllr : high.l.l.r.l.r.l.r.r.r.l.l.l.l.l.l.r.ok :=
  Task.join high.l.l.r.l.r.l.r.r.r.l.l.l.l.l.l.r pass_llrlrlrrrllllllrl pass_llrlrlrrrllllllrr

theorem pass_llrlrlrrrllllll : high.l.l.r.l.r.l.r.r.r.l.l.l.l.l.l.ok :=
  Task.join high.l.l.r.l.r.l.r.r.r.l.l.l.l.l.l pass_llrlrlrrrlllllll pass_llrlrlrrrllllllr

theorem pass_llrlrlrrrlllllr : high.l.l.r.l.r.l.r.r.r.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llrlrlrrrlllll : high.l.l.r.l.r.l.r.r.r.l.l.l.l.l.ok :=
  Task.join high.l.l.r.l.r.l.r.r.r.l.l.l.l.l pass_llrlrlrrrllllll pass_llrlrlrrrlllllr

theorem pass_llrlrlrrrllllr : high.l.l.r.l.r.l.r.r.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llrlrlrrrllll : high.l.l.r.l.r.l.r.r.r.l.l.l.l.ok :=
  Task.join high.l.l.r.l.r.l.r.r.r.l.l.l.l pass_llrlrlrrrlllll pass_llrlrlrrrllllr

theorem pass_llrlrlrrrlllr : high.l.l.r.l.r.l.r.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llrlrlrrrlll : high.l.l.r.l.r.l.r.r.r.l.l.l.ok :=
  Task.join high.l.l.r.l.r.l.r.r.r.l.l.l pass_llrlrlrrrllll pass_llrlrlrrrlllr

theorem pass_llrlrlrrrllr : high.l.l.r.l.r.l.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1fe1e3987cfc03f1a3d8db91d9406cf878d0d738d39400
  decide +kernel

theorem pass_llrlrlrrrll : high.l.l.r.l.r.l.r.r.r.l.l.ok :=
  Task.join high.l.l.r.l.r.l.r.r.r.l.l pass_llrlrlrrrlll pass_llrlrlrrrllr

theorem pass_llrlrlrrrlr : high.l.l.r.l.r.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llrlrlrrrl : high.l.l.r.l.r.l.r.r.r.l.ok :=
  Task.join high.l.l.r.l.r.l.r.r.r.l pass_llrlrlrrrll pass_llrlrlrrrlr

theorem pass_llrlrlrrrr : high.l.l.r.l.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llrlrlrrr : high.l.l.r.l.r.l.r.r.r.ok :=
  Task.join high.l.l.r.l.r.l.r.r.r pass_llrlrlrrrl pass_llrlrlrrrr

theorem pass_llrlrlrr : high.l.l.r.l.r.l.r.r.ok :=
  Task.join high.l.l.r.l.r.l.r.r pass_llrlrlrrl pass_llrlrlrrr

theorem pass_llrlrlr : high.l.l.r.l.r.l.r.ok :=
  Task.join high.l.l.r.l.r.l.r pass_llrlrlrl pass_llrlrlrr

theorem pass_llrlrl : high.l.l.r.l.r.l.ok :=
  Task.join high.l.l.r.l.r.l pass_llrlrll pass_llrlrlr

theorem pass_llrlrrll : high.l.l.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1ff60e0fa327d0ce9ad450d0e674d4a74d68ad550
  decide +kernel

theorem pass_llrlrrlrl : high.l.l.r.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1d9b1b35a0ecd8d9a83ec6b0f36079c3ce0ec6cd61a9d8d9b0d41cae4cd1f3618f38676366c353a6b44355a0f3e073e0f19ec36681ad3347e18f871ec3668f460d59a1ec34f61a8d66a6a96ccd23669a5b38d989b542f61ad1e89b3364b551b3635a62d69a935510
  decide +kernel

theorem pass_llrlrrlrr : high.l.l.r.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x7fdc0ff0f800fc3cf381b8db03e7e01e70e71cccf1cc601f60fb73403b1b3686ccd1dc78ec73039f06d2f1b1ca0d9f0d686b951b669203ff0fc01fce87007fb07c07ce1e703e1f076366c353a6d86a07cc3cc7339d1a9a03ee70f807e607d8798d9b607a3b1b603ec1f41d8db0d9c723b1b61b3636700f61b3478e686cce4b666cc46d8d98ba6c4d56a83e39c38733a6d1b361cd81b6336694d969aa800
  decide +kernel

theorem pass_llrlrrlr : high.l.l.r.l.r.r.l.r.ok :=
  Task.join high.l.l.r.l.r.r.l.r pass_llrlrrlrl pass_llrlrrlrr

theorem pass_llrlrrl : high.l.l.r.l.r.r.l.ok :=
  Task.join high.l.l.r.l.r.r.l pass_llrlrrll pass_llrlrrlr

theorem pass_llrlrrr : high.l.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x7f60fb01f60fb03b36366d0766c6cd600f98fa19d8c0
  decide +kernel

theorem pass_llrlrr : high.l.l.r.l.r.r.ok :=
  Task.join high.l.l.r.l.r.r pass_llrlrrl pass_llrlrrr

theorem pass_llrlr : high.l.l.r.l.r.ok :=
  Task.join high.l.l.r.l.r pass_llrlrl pass_llrlrr

theorem pass_llrl : high.l.l.r.l.ok :=
  Task.join high.l.l.r.l pass_llrll pass_llrlr

theorem pass_llrrll : high.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llrrlrll : high.l.l.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x76366c2e993674ca6aa5a8d554b53555554ad4ca
  decide +kernel

theorem pass_llrrlrlrl : high.l.l.r.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llrrlrlrrl : high.l.l.r.r.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llrrlrlrrrl : high.l.l.r.r.l.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x6cb66936364b5a99a5aa9a64
  decide +kernel

theorem pass_llrrlrlrrrrll : high.l.l.r.r.l.r.l.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llrrlrlrrrrlrl : high.l.l.r.r.l.r.l.r.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1b34b5a9b1a4d56a8d92d9569554d54
  decide +kernel

theorem pass_llrrlrlrrrrlrr : high.l.l.r.r.l.r.l.r.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x6d8d9b0b6c6cd863666c5b35cd235cc9ad908d99b16cd7235c9ad909b362d6c9d46b5310b73b073b0dc1b1bcc743b19d30d1ba3c7385d8d9b0c3c785d8ec31ccd8b66b91ae4d6a10cec679c399b0d3b1b344763b0ba64d9cb46a96aa11b8f85ec23e17a27334b66942d9cb46a9399b16cd8d49b2b551aaa5aaaa84d65ad93a3a7426cba6691ab994d85ccd8b66b91ae4d6c84d696b64e8e988d9a5ad938d26ad50b67c2f11e2e4e66516cd4c9ccd8b5535532d46aaaa93572a69a5aaa8d5548
  decide +kernel

theorem pass_llrrlrlrrrrlr : high.l.l.r.r.l.r.l.r.r.r.r.l.r.ok :=
  Task.join high.l.l.r.r.l.r.l.r.r.r.r.l.r pass_llrrlrlrrrrlrl pass_llrrlrlrrrrlrr

theorem pass_llrrlrlrrrrl : high.l.l.r.r.l.r.l.r.r.r.r.l.ok :=
  Task.join high.l.l.r.r.l.r.l.r.r.r.r.l pass_llrrlrlrrrrll pass_llrrlrlrrrrlr

theorem pass_llrrlrlrrrrr : high.l.l.r.r.l.r.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1b6366c2db1b361366696ccd236665b3349ad0b6c6cd85b6366c26ccd2d99a46ccd2d99a4d684d6a6696ad4e8e9c235a6725ad935a8d926ab542
  decide +kernel

theorem pass_llrrlrlrrrr : high.l.l.r.r.l.r.l.r.r.r.r.ok :=
  Task.join high.l.l.r.r.l.r.l.r.r.r.r pass_llrrlrlrrrrl pass_llrrlrlrrrrr

theorem pass_llrrlrlrrr : high.l.l.r.r.l.r.l.r.r.r.ok :=
  Task.join high.l.l.r.r.l.r.l.r.r.r pass_llrrlrlrrrl pass_llrrlrlrrrr

theorem pass_llrrlrlrr : high.l.l.r.r.l.r.l.r.r.ok :=
  Task.join high.l.l.r.r.l.r.l.r.r pass_llrrlrlrrl pass_llrrlrlrrr

theorem pass_llrrlrlr : high.l.l.r.r.l.r.l.r.ok :=
  Task.join high.l.l.r.r.l.r.l.r pass_llrrlrlrl pass_llrrlrlrr

theorem pass_llrrlrl : high.l.l.r.r.l.r.l.ok :=
  Task.join high.l.l.r.r.l.r.l pass_llrrlrll pass_llrrlrlr

theorem pass_llrrlrrll : high.l.l.r.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llrrlrrlrl : high.l.l.r.r.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1b3a562b5355552b52
  decide +kernel

theorem pass_llrrlrrlrrl : high.l.l.r.r.l.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1ec358f61a366c6cd871b36366c2366c6cd866cd8d9a26cd8d62d6690bd166b6358b474cad51366c6cd1a6cd349accb51aad4ec6a5a85acad323669a5ab26ab46a5a9aaaa2d5664
  decide +kernel

theorem pass_llrrlrrlrrr : high.l.l.r.r.l.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1f8d9b079b1b360766c6cd83b3636681d533a60f5a6a38ea98d9b03d9b1b30ecd343ab1d0e99b07a66c6cd80ecd8d9b07669a8766b46b3543ab034ecd8d687475a631d33613b3b1ad174d88e6c5a6b32d41d9cb1ab41d99a5ac9ab1ab0eab30755a99a3a3d869e885d336366c2366c6cd85b3635a26cd9b1b3616b4d48ec6cd169acd2d42d6a642d9b1ad16cd8e626b4cb591ab54c4
  decide +kernel

theorem pass_llrrlrrlrr : high.l.l.r.r.l.r.r.l.r.r.ok :=
  Task.join high.l.l.r.r.l.r.r.l.r.r pass_llrrlrrlrrl pass_llrrlrrlrrr

theorem pass_llrrlrrlr : high.l.l.r.r.l.r.r.l.r.ok :=
  Task.join high.l.l.r.r.l.r.r.l.r pass_llrrlrrlrl pass_llrrlrrlrr

theorem pass_llrrlrrl : high.l.l.r.r.l.r.r.l.ok :=
  Task.join high.l.l.r.r.l.r.r.l pass_llrrlrrll pass_llrrlrrlr

theorem pass_llrrlrrrl : high.l.l.r.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llrrlrrrrl : high.l.l.r.r.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1b3b15d8a2b6762bb1453956ca956cab654a8ad9d8aec515b3b15d8a29b2ad952ad956aa5452
  decide +kernel

theorem pass_llrrlrrrrrlll : high.l.l.r.r.l.r.r.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llrrlrrrrrllrl : high.l.l.r.r.l.r.r.r.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1b36366354d9b1b31a8d995b328d56a9d8d8bb1b3610b66c6cc69b3636626cab546ab4ec6cd16a13b1b3176366c273362d9ae46b935a846cad9ad14d95b3285d8d9b0bb1a93678b472d3545aa8d9a9548
  decide +kernel

theorem pass_llrrlrrrrrllrrl : high.l.l.r.r.l.r.r.r.r.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1d9b1b30ecd343a9d43a9d1b0d9b1b30eccd1d661d3a1ccd86cd8d60d9b1b31b29b36366350d9b1a69b3634d1d8d9b0bb1b3610d3ac746c6cd86ccd1b36366c3586cd8d9363669a9b306ccd3636669a3ba1b8d869e98d9b0868
  decide +kernel

theorem pass_llrrlrrrrrllrrrl : high.l.l.r.r.l.r.r.r.r.r.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x7f0e0d9a696b326ab51ab30f986ad3343ec1f0766c6b0eb341d668eb0e9c1ace8738eb1d0e9c6c360e71d8e1ce361ae1b398d9b0e1ccd8d9b0d6366c6cd1b034
  decide +kernel

theorem pass_llrrlrrrrrllrrrrl : high.l.l.r.r.l.r.r.r.r.r.l.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x6ab2
  decide +kernel

theorem pass_llrrlrrrrrllrrrrrl : high.l.l.r.r.l.r.r.r.r.r.l.l.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x7d83e83b363661d9b1b303ad8d1d9a1d4ea0d5a69b60f871d6c68ecd07668ec3a61ace83b327586c6cd86cd8d1d4e8d8d9b0d99a0
  decide +kernel

theorem pass_llrrlrrrrrllrrrrrr : high.l.l.r.r.l.r.r.r.r.r.l.l.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x7f60fb00f61a9ec346cd8d9b0b66c6cd846cd8d98b66c6cc4d99a5ac869ec33c4d9b1b316cd8d2369a5b326ab509b34d2d99a4d56a35698b5996a9ab1ac46b2d4d8d62d599a4d65a83fb07d01e2d36696c8d969b0b59ab46b313569a696b3235996a9ab03ec1f6079c6c6cd83b36366c0766c6cd83b3636683b334766681b332d64d58d9b07d83ec0ecd8d9b0766c6cc0ecd8d98766c6b07598eb0355a9a6d80
  decide +kernel

theorem pass_llrrlrrrrrllrrrrr : high.l.l.r.r.l.r.r.r.r.r.l.l.r.r.r.r.r.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.l.l.r.r.r.r.r pass_llrrlrrrrrllrrrrrl pass_llrrlrrrrrllrrrrrr

theorem pass_llrrlrrrrrllrrrr : high.l.l.r.r.l.r.r.r.r.r.l.l.r.r.r.r.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.l.l.r.r.r.r pass_llrrlrrrrrllrrrrl pass_llrrlrrrrrllrrrrr

theorem pass_llrrlrrrrrllrrr : high.l.l.r.r.l.r.r.r.r.r.l.l.r.r.r.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.l.l.r.r.r pass_llrrlrrrrrllrrrl pass_llrrlrrrrrllrrrr

theorem pass_llrrlrrrrrllrr : high.l.l.r.r.l.r.r.r.r.r.l.l.r.r.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.l.l.r.r pass_llrrlrrrrrllrrl pass_llrrlrrrrrllrrr

theorem pass_llrrlrrrrrllr : high.l.l.r.r.l.r.r.r.r.r.l.l.r.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.l.l.r pass_llrrlrrrrrllrl pass_llrrlrrrrrllrr

theorem pass_llrrlrrrrrll : high.l.l.r.r.l.r.r.r.r.r.l.l.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.l.l pass_llrrlrrrrrlll pass_llrrlrrrrrllr

theorem pass_llrrlrrrrrlrl : high.l.l.r.r.l.r.r.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel
