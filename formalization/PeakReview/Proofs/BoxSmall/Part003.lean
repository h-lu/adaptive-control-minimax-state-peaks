module

public import PeakReview.Proofs.BoxSmall.Part002

/-! Appendix B, small tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7739 leaves, numbered 23054 through 30792 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.SmallProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_lllllrrrrlll : small.l.l.l.l.l.r.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1cb93c5e23a5c9d2e90d9bc86cb64e59a72d341d86d8c9af27c435a69ce35872e4d4e6731cb03cd5a835ab51b11bc8d8db19a69b4cd346acb6590f530da994f27b11b1b336635366738d86ccc366669b335341d5a986ad4cd20
  decide +kernel

theorem pass_lllllrrrrllr : small.l.l.l.l.l.r.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x73730db60e6b6706db0371ba1cdb0dad80d9b38e47661ace6e1b1b383b306d98ece30d9b38d1da60366e31b61b36371bc1b37039c73a39c06cd98d8d5c9acb668735a06d8e6c397370de06cdc399ce035b1b1cccd99d30da6b4073a3639c6c359ac371e1b3b06e36d81ce8ec74371ce81b64dc8e9d0d6b31b1d380e9c69d38d1ad1b334d668d5b235a740d9a6cc6cdb839b60dc6e1cdc0e71ce1d38e701b34d8db1a6d8e1b2e472e635a00
  decide +kernel

theorem pass_lllllrrrrll : small.l.l.l.l.l.r.r.r.r.l.l.ok :=
  Task.join small.l.l.l.l.l.r.r.r.r.l.l pass_lllllrrrrlll pass_lllllrrrrllr

theorem pass_lllllrrrrlrl : small.l.l.l.l.l.r.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1b363ccd9b81d9ba06d8d9b86e35e0dc6b700ecdcb4076d8de03cba7903b1bc3e0de1adc1bc366d8079699e2e4ec5e201db86de06ce70dc7380f93e2360d9b1cec39c6d839d86ce36d80dc761adb0e86e3b0d9b1d01e5a762d1b03b7839bb0371cec1b8e7601f89f11e93d206cd8e7706ccd9b6073cd83666cdb01b63cc359d98367661acd6cc03d8b93b3617623a574b400
  decide +kernel

theorem pass_lllllrrrrlrr : small.l.l.l.l.l.r.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1bc783ce0e786d8ecc1cf0db1d6039db074d8dce1b39c078dd839b61e6366e37007363b1ce371b80e71b8d86ce61b63c37386d839d1ce86d35b30e9b4039b1b39c6e3701ad36639c6e361ce39c3a7473800
  decide +kernel

theorem pass_lllllrrrrlr : small.l.l.l.l.l.r.r.r.r.l.r.ok :=
  Task.join small.l.l.l.l.l.r.r.r.r.l.r pass_lllllrrrrlrl pass_lllllrrrrlrr

theorem pass_lllllrrrrl : small.l.l.l.l.l.r.r.r.r.l.ok :=
  Task.join small.l.l.l.l.l.r.r.r.r.l pass_lllllrrrrll pass_lllllrrrrlr

theorem pass_lllllrrrrrll : small.l.l.l.l.l.r.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1b9723636c6d355aa19ca6d8d69acb96438d946ccd56cb2750cd53666cb2dc664d5aa8746ca0
  decide +kernel

theorem pass_lllllrrrrrlrlll : small.l.l.l.l.l.r.r.r.r.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x6d8e5b3836c6d8366d86b366b41b70d6e0371b1d3a39c0dc786cdce0ec1b8f0e6d1d81d8bb313b1d1d621adb18e5a35b631ad0db19b36346a9b2d9b1a396035b4e1ac6e4e86ccd668d35ac6872d39686cccb6664d5a8ea60
  decide +kernel

theorem pass_lllllrrrrrlrllr : small.l.l.l.l.l.r.r.r.r.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x6e399ce0db1cce70366d86d8db0d99ce3a7406cdb0da6d1b339c7380371ba1d35b88e9ada40dc786db0e1b8f0d9b70760762ecc4ec5d9886b939635d89cb0db16cc9aa6d8cd993540d9e38746cd8d86cb1ad8cd9b1ad836586d3636366b435a34e66c6d1ccd1a1b2e9355a86b2d64d5a8d0
  decide +kernel

theorem pass_lllllrrrrrlrll : small.l.l.l.l.l.r.r.r.r.r.l.r.l.l.ok :=
  Task.join small.l.l.l.l.l.r.r.r.r.r.l.r.l.l pass_lllllrrrrrlrlll pass_lllllrrrrrlrllr

theorem pass_lllllrrrrrlrlr : small.l.l.l.l.l.r.r.r.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x6cdc6e0db0e71ce70d9b8e06cdc7380da731ae639639731ac1b35a1ab5355ac8e0d9ba3741b61ce366e3c1b8dc780d9ce39d01ccd8dc9c74e0db0d5a9acb6646e80
  decide +kernel

theorem pass_lllllrrrrrlrl : small.l.l.l.l.l.r.r.r.r.r.l.r.l.ok :=
  Task.join small.l.l.l.l.l.r.r.r.r.r.l.r.l pass_lllllrrrrrlrll pass_lllllrrrrrlrlr

theorem pass_lllllrrrrrlrr : small.l.l.l.l.l.r.r.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1cdce0ed836c74e8e71da2738f1c076c0e6e706db06d8e71b8e70e6e036d80d99b9c373835d26ba41d986ccdb61c6d9b0e1b638db47074ba4e97483b306ccdce1b61b9360ecc366738dc70e71ce0e5d26b41d980
  decide +kernel

theorem pass_lllllrrrrrlr : small.l.l.l.l.l.r.r.r.r.r.l.r.ok :=
  Task.join small.l.l.l.l.l.r.r.r.r.r.l.r pass_lllllrrrrrlrl pass_lllllrrrrrlrr

theorem pass_lllllrrrrrl : small.l.l.l.l.l.r.r.r.r.r.l.ok :=
  Task.join small.l.l.l.l.l.r.r.r.r.r.l pass_lllllrrrrrll pass_lllllrrrrrlr

theorem pass_lllllrrrrrr : small.l.l.l.l.l.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x6cf1e0e6e3c0e761ad9b0ecc1cec35ad8766039e1b638dce1b701cec36c71b9c3738073636e1ce366e039e1b636c1b39c1b636c3726e439d1ce8735cc369cb670039b1b9c39c6e39c078f0db86dc0d9ce0db86d86e4dce073c8e790da72d9c1b4d6ce000d9b1db83c3b1b8da6d81e0f39b07706d8e6c6dc366e03b603b636c3673907646ccdc6cc6e367072d3c5d883c876c6cdc1b39c367380ecc36673c39c70d9e1ce3b0371d1ad89b63a35b86076600
  decide +kernel

theorem pass_lllllrrrrr : small.l.l.l.l.l.r.r.r.r.r.ok :=
  Task.join small.l.l.l.l.l.r.r.r.r.r pass_lllllrrrrrl pass_lllllrrrrrr

theorem pass_lllllrrrr : small.l.l.l.l.l.r.r.r.r.ok :=
  Task.join small.l.l.l.l.l.r.r.r.r pass_lllllrrrrl pass_lllllrrrrr

theorem pass_lllllrrr : small.l.l.l.l.l.r.r.r.ok :=
  Task.join small.l.l.l.l.l.r.r.r pass_lllllrrrl pass_lllllrrrr

theorem pass_lllllrr : small.l.l.l.l.l.r.r.ok :=
  Task.join small.l.l.l.l.l.r.r pass_lllllrrl pass_lllllrrr

theorem pass_lllllr : small.l.l.l.l.l.r.ok :=
  Task.join small.l.l.l.l.l.r pass_lllllrl pass_lllllrr

theorem pass_lllll : small.l.l.l.l.l.ok :=
  Task.join small.l.l.l.l.l pass_llllll pass_lllllr

theorem pass_llllrl : small.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1e70b9c6d738db61bcc0f380de5c981e70356b4a751adb361e703b560f2d4c4d9cce4dc5d88dc69d8e341d875588dea61a796c98ec340d72b1d560
  decide +kernel

theorem pass_llllrrl : small.l.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x6cf15ec28f8abb150
  decide +kernel

theorem pass_llllrrrl : small.l.l.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1cbb1366c53969b3628d9b3619acf89a9aee1396826ce66d342f5446d9b5c83c35ae939788d69cb41369ae4d68e5e272e419f15762a20
  decide +kernel

theorem pass_llllrrrr : small.l.l.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1ecdcba46d7207d4ea03d75a383d03ce1ccdc6b61b8d9b8078f271cb6c4f1e1b6e0ec01e743ce0e71b70e1ce36d1d035b1b2d9c476399b21ccd9c36c71b2399b63706cd8d8d9b460366c6d62d365a8db169b366b433501bb9b83ce0379c6e8f41e700f38f1e0f381b668f239c74db06d3636b1ce06e3760e6e1d35ae00795e4367635cb60f0e53761c6e200
  decide +kernel

theorem pass_llllrrr : small.l.l.l.l.r.r.r.ok :=
  Task.join small.l.l.l.l.r.r.r pass_llllrrrl pass_llllrrrr

theorem pass_llllrr : small.l.l.l.l.r.r.ok :=
  Task.join small.l.l.l.l.r.r pass_llllrrl pass_llllrrr

theorem pass_llllr : small.l.l.l.l.r.ok :=
  Task.join small.l.l.l.l.r pass_llllrl pass_llllrr

theorem pass_llll : small.l.l.l.l.ok :=
  Task.join small.l.l.l.l pass_lllll pass_llllr

theorem pass_lllr : small.l.l.l.r.ok := by
  apply Task.checked _ 0x7f44f380f839c3d9b0bb3613c5b5b0ec0e9749e90798797385a3ac0
  decide +kernel

theorem pass_lll : small.l.l.l.ok :=
  Task.join small.l.l.l pass_llll pass_lllr

theorem pass_llrlllllll : small.l.l.r.l.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llrllllllrl : small.l.l.r.l.l.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x7a6b61da19d8ec27a2ae953a5699ad53433d13b1d10
  decide +kernel

theorem pass_llrllllllrrlll : small.l.l.r.l.l.l.l.l.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x75e8a8eb42
  decide +kernel

theorem pass_llrllllllrrllrll : small.l.l.r.l.l.l.l.l.l.r.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1d69aad95ce261d3a15ace66359ac3ad130
  decide +kernel

theorem pass_llrllllllrrllrlr : small.l.l.r.l.l.l.l.l.l.r.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1d69cceb875875a3ac18f4b19ae3635c70e66c73361b3636703a71c9e8f4035d8f0eb1e0c7339c726b38d91bc40d69d3a3333569ad3361ad366c1ad356c3a6b607a286b4d74e3939d1303d1e84dd266c6b56a35a6b474e8387338e9ae91c1ad35a6b46b6635a1d3a26c35a6b4d4d69d0d36079c568eb421ad35e2b1ad69874e874ea31a6cce66359b30d69b3361acd683ad1e107f45455ec74568ead0a3f15066b4d59ad35a1d3a26c35a6d698d360f4e8ad1e956830
  decide +kernel

theorem pass_llrllllllrrllrl : small.l.l.r.l.l.l.l.l.l.r.r.l.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.l.r.r.l.l.r.l pass_llrllllllrrllrll pass_llrllllllrrllrlr

theorem pass_llrllllllrrllrrl : small.l.l.r.l.l.l.l.l.l.r.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x1d72a3ad0aeb1d14d9ab598c6b986b98e86f44ce9d1d263d2c66acd58d5a0d6b1b6074e8bd11b2d353666c9b2e4359a9ad1d98e80
  decide +kernel

theorem pass_llrllllllrrllrrrll : small.l.l.r.l.l.l.l.l.l.r.r.l.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x735d238dc63667236671cd56b4c386ccd983a7459b1aad69a8f48e1b33661e9d1d3a19b0f3380
  decide +kernel

theorem pass_llrllllllrrllrrrlr : small.l.l.r.l.l.l.l.l.l.r.r.l.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x74e8e93b1d874e833666c9b3391b33663666cc1ae35c359c3ad87580dd2c66b35365c9cb4399a6b8e366035d3a319cb4d6366726b439c69d8e07335ab46e580eb78987b075a3ad067663b30eb1d60c7ca63a3b1d0d738e4d9ac73831ad738e4741ad738f063d3035d3a236d19b26cce46cdd238db5618d99b8c1b363670d66b0d69b93361acd9b007a3d0f47a0cecc791d63ac18e96798ec3a7419cb4d68d99b26cce4359c731acd6366b0035e8e2c795d38e461d3b075e8f43d1e830f78980
  decide +kernel

theorem pass_llrllllllrrllrrrl : small.l.l.r.l.l.l.l.l.l.r.r.l.l.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.l.r.r.l.l.r.r.r.l pass_llrllllllrrllrrrll pass_llrllllllrrllrrrlr

theorem pass_llrllllllrrllrrrr : small.l.l.r.l.l.l.l.l.l.r.r.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1f1e85763b30a3e8aba7450aeb1d614
  decide +kernel

theorem pass_llrllllllrrllrrr : small.l.l.r.l.l.l.l.l.l.r.r.l.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.l.r.r.l.l.r.r.r pass_llrllllllrrllrrrl pass_llrllllllrrllrrrr

theorem pass_llrllllllrrllrr : small.l.l.r.l.l.l.l.l.l.r.r.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.l.r.r.l.l.r.r pass_llrllllllrrllrrl pass_llrllllllrrllrrr

theorem pass_llrllllllrrllr : small.l.l.r.l.l.l.l.l.l.r.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.l.r.r.l.l.r pass_llrllllllrrllrl pass_llrllllllrrllrr

theorem pass_llrllllllrrll : small.l.l.r.l.l.l.l.l.l.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.l.r.r.l.l pass_llrllllllrrlll pass_llrllllllrrllr

theorem pass_llrllllllrrlr : small.l.l.r.l.l.l.l.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x7d1535d334e9d1d3a0c3a6b5d33183e9ad7a261d35a1475e8a83b1d84
  decide +kernel

theorem pass_llrllllllrrl : small.l.l.r.l.l.l.l.l.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.l.r.r.l pass_llrllllllrrll pass_llrllllllrrlr

theorem pass_llrllllllrrr : small.l.l.r.l.l.l.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llrllllllrr : small.l.l.r.l.l.l.l.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.l.r.r pass_llrllllllrrl pass_llrllllllrrr

theorem pass_llrllllllr : small.l.l.r.l.l.l.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.l.r pass_llrllllllrl pass_llrllllllrr

theorem pass_llrllllll : small.l.l.r.l.l.l.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.l pass_llrlllllll pass_llrllllllr

theorem pass_llrlllllrll : small.l.l.r.l.l.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1daf1474d9b34cc1ad4e5a6cd07c3b6075a29aec535d8ec2366e8b31b95728356a6c8ecd87990eb95450
  decide +kernel
