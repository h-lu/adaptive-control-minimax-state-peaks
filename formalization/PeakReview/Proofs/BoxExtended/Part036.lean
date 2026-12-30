module

public import PeakReview.Proofs.BoxExtended.Part035

/-! Appendix B, extended tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7492 leaves, numbered 278507 through 285998 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.ExtendedProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrllrllrlrllllrrrlrrl : extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x73969ce390eb560dc70db94761b3836738e70e71ce075661b5cb0ec1b3972738e43b0db1c0dd2c66ccd358d99a72d0d671c9b38d9c06b59ad1b960733569acd46b9c720d6d381cb93c78335c9ad1d35a1d8d9b0ec7603699acd4d69a8e5c9b38e6035b19ad358d69ad0d9c731cd8e701b35ab1ad600d69a9cb4d686d56c336636c67236c71b631b633640
  decide +kernel

theorem pass_llrllrllrlrllllrrrlrrr : extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1acd8d9cf0e70f1ce06d69ad1d35a03c678f09ba7446d8e71c9ce39c0dab5356a03b3e13686b4e678e70f81b603678cccecc6b3661d8ec1d8ec3d806b3d858d9cc66b3936668ec6b439c7387639b0075a3ace9d17c20399c9cce47935c86cd74e8c70d9c6b66383ac76980
  decide +kernel

theorem pass_llrllrllrlrllllrrrlrr : extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.r.r.l.r.r.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.r.r.l.r.r pass_llrllrllrlrllllrrrlrrl pass_llrllrllrlrllllrrrlrrr

theorem pass_llrllrllrlrllllrrrlr : extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.r.r.l.r.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.r.r.l.r pass_llrllrllrlrllllrrrlrl pass_llrllrllrlrllllrrrlrr

theorem pass_llrllrllrlrllllrrrl : extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.r.r.l.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.r.r.l pass_llrllrllrlrllllrrrll pass_llrllrllrlrllllrrrlr

theorem pass_llrllrllrlrllllrrrr : extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1b969cb46b4d720e36ad4d69a870dcb4e5a397272e41c6d5a9ab50e0dd35c8e9e6071b5a6b472d3968387397273391b398e67303b0dad35a3969cb41c0
  decide +kernel

theorem pass_llrllrllrlrllllrrr : extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.r.r.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.r.r pass_llrllrllrlrllllrrrl pass_llrllrllrlrllllrrrr

theorem pass_llrllrllrlrllllrr : extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.r.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.r pass_llrllrllrlrllllrrl pass_llrllrllrlrllllrrr

theorem pass_llrllrllrlrllllr : extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.l.r pass_llrllrllrlrllllrl pass_llrllrllrlrllllrr

theorem pass_llrllrllrlrllll : extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.l.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.l pass_llrllrllrlrlllll pass_llrllrllrlrllllr

theorem pass_llrllrllrlrlllrl : extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x6dab0cf13c67236b353969a871da31b5a33c43a5c9c726b36364dc787386ce360eb938e90d6a9b569a835b33471b8356ce391d1ce874b40e6ad4e5a6a0d69a9cb939686e5a69ac86e0
  decide +kernel

theorem pass_llrllrllrlrlllrrl : extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x72d3968ec672763390d6969cb371c6cc3a8d9d50e96c372c66c6b036ab56a0
  decide +kernel

theorem pass_llrllrllrlrlllrrrl : extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1b36b546726cb46d59ab50cd936c6720
  decide +kernel

theorem pass_llrllrllrlrlllrrrrlll : extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.r.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x6cf2c36d5835c371e1b0d6b1cb939c721b56a6b4d41b68ec1b35ca36d0d9c0f256cb659acd6359a1c35d588e5b56a386b903969a9cb4d6872cd8d9366c71b31b8cd03666c9b38d8dc707a5c86d36ad40
  decide +kernel

theorem pass_llrllrllrlrlllrrrrllr : extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.r.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1b8e59ce39c0db34d935c9ad0379721b6ad40da6e71c86d56b4d681b8dd0399f0e783c781ba6b474e81b3c71c9e38f1c0dcb4d4d69ad01acda39e1ce1e39c0dad35a3a6b40d9cb39721b566ac035bc73827a47cb1386aec761636c5ace364d66cc6b3583e303666cd8d9b0eb1d60e1cb5acd351d00e99c9cb47339399c86e98cd8e670e99c6b0d69b1b36b4d4386cd8d8dd51c036786c6e361b68eb439c371e1ce06b5b56a38791ae9381ab5356a365a9b8cd366680
  decide +kernel

theorem pass_llrllrllrlrlllrrrrll : extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.r.r.r.r.l.l.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.r.r.r.r.l.l pass_llrllrllrlrlllrrrrlll pass_llrllrllrlrlllrrrrllr

theorem pass_llrllrllrlrlllrrrrlr : extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x72ce5ba1ae1cb63838d9a6a733939686b5a71c83cb45b563836b4e3916d69a8e1cb90
  decide +kernel

theorem pass_llrllrllrlrlllrrrrl : extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.r.r.r.r.l.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.r.r.r.r.l pass_llrllrllrlrlllrrrrll pass_llrllrllrlrlllrrrrlr

theorem pass_llrllrllrlrlllrrrrr : extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1b59a9ad35838ed8636ad4d66b071da30dcb4e5a3969cb41c766ad431b969cb472d396838ecd5860
  decide +kernel

theorem pass_llrllrllrlrlllrrrr : extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.r.r.r.r.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.r.r.r.r pass_llrllrllrlrlllrrrrl pass_llrllrllrlrlllrrrrr

theorem pass_llrllrllrlrlllrrr : extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.r.r.r.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.r.r.r pass_llrllrllrlrlllrrrl pass_llrllrllrlrlllrrrr

theorem pass_llrllrllrlrlllrr : extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.r.r.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.r.r pass_llrllrllrlrlllrrl pass_llrllrllrlrlllrrr

theorem pass_llrllrllrlrlllr : extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.r.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.r pass_llrllrllrlrlllrl pass_llrllrllrlrlllrr

theorem pass_llrllrllrlrlll : extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.r.l.r.l.l.l pass_llrllrllrlrllll pass_llrllrllrlrlllr

theorem pass_llrllrllrlrllr : extended.l.l.r.l.l.r.l.l.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1d8cf13b17236cd5a866da31b5ab50cdb10
  decide +kernel

theorem pass_llrllrllrlrll : extended.l.l.r.l.l.r.l.l.r.l.r.l.l.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.r.l.r.l.l pass_llrllrllrlrlll pass_llrllrllrlrllr

theorem pass_llrllrllrlrlrlll : extended.l.l.r.l.l.r.l.l.r.l.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1b3c70d6366d8f1c7278e3c701ce6e581b366b960db81ce3669b34d986d8f0db1e0d9b86dc1b36c36c0366d68e71c9b63c3c700d9acd99a3b1c726d8ec3b1c06cda6b9601ae5c9d8e3a706d0d6d30d6b94c760e66d8ec3b1d836c6d986d8ec0e9674e8f406b99c9d8e8ec706e506bb1c72763b0e9c1a35b94c03672c6d1b63c3b1c367372c1b706dc36c0ec74749adcb18ec3b1d00
  decide +kernel

theorem pass_llrllrllrlrlrllrl : extended.l.l.r.l.l.r.l.l.r.l.r.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x737236c36d8761b70dc1b36b1cb93c71e380e736c0d9b4d6738e60736d01b6b18ec3731d0d738e4ec71d8e0dd2c1adcb4706b967638e47435d300
  decide +kernel

theorem pass_llrllrllrlrlrllrrll : extended.l.l.r.l.l.r.l.l.r.l.r.l.r.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x6cec761d8ec1ec3a76078cf80d738e4ec71d8e0dac0d9d8e8ec70ec761d8ec0e59e3906b9674ce470367a3b60f683e11ccdb1d8798ec1b66374d836e386e701d38e93a7474e807339b61b63b076b0da6b6607a39d0f47a036763a3b1c36d8e1e61b9c3b039674e8e900
  decide +kernel

theorem pass_llrllrllrlrlrllrrlr : extended.l.l.r.l.l.r.l.l.r.l.r.l.r.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1b366b478f0f1c39e1e3c039b3972738e700d9ad68f1c78e1b63c3c780739b39720399b358d69ad0ee1b36c1dc3b601b8d66b35878e3c70db1b86dc3c01cd8d66b1b34d9a1b636c36c6d8369b361b639b600dc6cd9b0f1c78e1b70f0db87800
  decide +kernel

theorem pass_llrllrllrlrlrllrrl : extended.l.l.r.l.l.r.l.l.r.l.r.l.r.l.l.r.r.l.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.r.l.r.l.r.l.l.r.r.l pass_llrllrllrlrlrllrrll pass_llrllrllrlrlrllrrlr

theorem pass_llrllrllrlrlrllrrr : extended.l.l.r.l.l.r.l.l.r.l.r.l.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x6cd8
  decide +kernel

theorem pass_llrllrllrlrlrllrr : extended.l.l.r.l.l.r.l.l.r.l.r.l.r.l.l.r.r.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.r.l.r.l.r.l.l.r.r pass_llrllrllrlrlrllrrl pass_llrllrllrlrlrllrrr

theorem pass_llrllrllrlrlrllr : extended.l.l.r.l.l.r.l.l.r.l.r.l.r.l.l.r.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.r.l.r.l.r.l.l.r pass_llrllrllrlrlrllrl pass_llrllrllrlrlrllrr

theorem pass_llrllrllrlrlrll : extended.l.l.r.l.l.r.l.l.r.l.r.l.r.l.l.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.r.l.r.l.r.l.l pass_llrllrllrlrlrlll pass_llrllrllrlrlrllr

theorem pass_llrllrllrlrlrlr : extended.l.l.r.l.l.r.l.l.r.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1b8d8db6c1d86db0f073672e4f1c78e036d839b396733906db01bcb13a3c98d78e398ec78763836c1b5cb1c1ae59d8e391c3b300d9b1cce4ec71e383674e8e9c036c6c6dc3c36c70e735cb06d86dc36c0e969adcb18ec3cc7406e398e59e38e61ba580
  decide +kernel

theorem pass_llrllrllrlrlrl : extended.l.l.r.l.l.r.l.l.r.l.r.l.r.l.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.r.l.r.l.r.l pass_llrllrllrlrlrll pass_llrllrllrlrlrlr

theorem pass_llrllrllrlrlrr : extended.l.l.r.l.l.r.l.l.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x738e6738e6371c6e380d9b3672e40e6c6b68e5c9b8e3c701b6366d80d9cf06e39c6e1ce37078f0f1c371e1ce01b36c366cce70e71b1ce37006cd8d9e30da9b51b8dc371e0e71e1b386cf0d9c0371b61b399c9b8dc371c00
  decide +kernel

theorem pass_llrllrllrlrlr : extended.l.l.r.l.l.r.l.l.r.l.r.l.r.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.r.l.r.l.r pass_llrllrllrlrlrl pass_llrllrllrlrlrr

theorem pass_llrllrllrlrl : extended.l.l.r.l.l.r.l.l.r.l.r.l.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.r.l.r.l pass_llrllrllrlrll pass_llrllrllrlrlr

theorem pass_llrllrllrlrrllllll : extended.l.l.r.l.l.r.l.l.r.l.r.r.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x6b4d68d726b4369c6d8e1b33661d98ecc0
  decide +kernel

theorem pass_llrllrllrlrrlllllrll : extended.l.l.r.l.l.r.l.l.r.l.r.r.l.l.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x7ad1d7c26d059d3c8b0f5a6c3b382ce9d160
  decide +kernel

theorem pass_llrllrllrlrrlllllrlrl : extended.l.l.r.l.l.r.l.l.r.l.r.r.l.l.l.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x6ce678e70f81b60d5a6ace54da0bacf45a1d72b04d9cc6b45d98ec88d6c72ce71c86d61b8e1b8e3670733c5368da6b946d0d671b381b335a6a6b4d86bc435ad4e835acc7435d2a6b566686b4d6c072d3535a6a3699b272d1acd98d680
  decide +kernel

theorem pass_llrllrllrlrrlllllrlrr : extended.l.l.r.l.l.r.l.l.r.l.r.r.l.l.l.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1eb42f613d85ec235f09b46b398e71c9e39c0db307333c7387c0dcc369cae586d81d7c26d0d66c6cce71c9e3c0db01ad3666b4d68e9d0f19f00d99d35a3d0f1f01b3359a6b4d61ae71c80eb3d161b36674d68f43c738601cce4e5a3c9cb90d66d8e1b638db18766366d300
  decide +kernel

theorem pass_llrllrllrlrrlllllrlr : extended.l.l.r.l.l.r.l.l.r.l.r.r.l.l.l.l.l.r.l.r.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.r.l.r.r.l.l.l.l.l.r.l.r pass_llrllrllrlrrlllllrlrl pass_llrllrllrlrrlllllrlrr

theorem pass_llrllrllrlrrlllllrl : extended.l.l.r.l.l.r.l.l.r.l.r.r.l.l.l.l.l.r.l.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.r.l.r.r.l.l.l.l.l.r.l pass_llrllrllrlrrlllllrll pass_llrllrllrlrrlllllrlr

theorem pass_llrllrllrlrrlllllrr : extended.l.l.r.l.l.r.l.l.r.l.r.r.l.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1af984e8d9cce6399c8d9cc733981d8366ce6366730f31e41b46ce5c9cb473393968383671b3cc6ce61d8f303b06b38d9cce4d723cc741c0
  decide +kernel

theorem pass_llrllrllrlrrlllllr : extended.l.l.r.l.l.r.l.l.r.l.r.r.l.l.l.l.l.r.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.r.l.r.r.l.l.l.l.l.r pass_llrllrllrlrrlllllrl pass_llrllrllrlrrlllllrr

theorem pass_llrllrllrlrrlllll : extended.l.l.r.l.l.r.l.l.r.l.r.r.l.l.l.l.l.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.r.l.r.r.l.l.l.l.l pass_llrllrllrlrrllllll pass_llrllrllrlrrlllllr

theorem pass_llrllrllrlrrllllr : extended.l.l.r.l.l.r.l.l.r.l.r.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x7ab42bd14
  decide +kernel

theorem pass_llrllrllrlrrllll : extended.l.l.r.l.l.r.l.l.r.l.r.r.l.l.l.l.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.r.l.r.r.l.l.l.l pass_llrllrllrlrrlllll pass_llrllrllrlrrllllr

theorem pass_llrllrllrlrrlllr : extended.l.l.r.l.l.r.l.l.r.l.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x6b4ee9e44e1acde636730e9e60741d9c3bd84e075a3f166c36738cf1e1f037a303d683b1d67a2d04f31ae61e8763b4e083d9b01d35a3a743ac769c1ece00
  decide +kernel

theorem pass_llrllrllrlrrlll : extended.l.l.r.l.l.r.l.l.r.l.r.r.l.l.l.ok :=
  Task.join extended.l.l.r.l.l.r.l.l.r.l.r.r.l.l.l pass_llrllrllrlrrllll pass_llrllrllrlrrlllr

theorem pass_llrllrllrlrrllrlll : extended.l.l.r.l.l.r.l.l.r.l.r.r.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x6ad4e5a6a366ab5a6a1c6e31b8cd1b3a6a7a0e36d518daad519b20
  decide +kernel

theorem pass_llrllrllrlrrllrllrlll : extended.l.l.r.l.l.r.l.l.r.l.r.r.l.l.r.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1ad39a378e7035ce9ad0367946ea8369e586dab06cf03c67c26f446ada39c7278e436ace9a81ace639c72788dad353a4366e51b680d7274749ab58d96ba6b43835ae926baa40e67272d1cce4e5a1ccd8d6359359c6ce386ccd603671b1b361cda36c3670d9c6c1b5d52747486ab5635b334d40
  decide +kernel
