module

public import PeakReview.Proofs.BoxExtended.Part000

/-! Appendix B, extended tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7827 leaves, numbered 7829 through 15655 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.ExtendedProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllllrllrl : extended.l.l.l.l.l.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x6cda6366c6cc6d30d9b1b3360db19d333631ce371b0d8d99b1b41ccd635cc66cc0db334e46d5721cce6356a357506ccd686cdaa6d5c8366cd80e56b629d1d53aa1b326a6b98aea5354d956ad29aca8d99351b3535366d5386b40d6a69ad98d86b2d9a1ad35a1ab5326a9b3668d6b0da6cd86d366836c69b6383696b531ae435a56b98e8d698cd1ab551d530d5aa746475334cb57319ad31a9aa1b3aa0
  decide +kernel

theorem pass_llllllrllrrll : extended.l.l.l.l.l.l.r.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x6ccd669a8d9b30da70d69ad44d69d168d99a6a6b335351ab4cd586b4d86b54d69689ad35a2d0d731d519d529d2a6cd8e98ead46731ccc7669c8ecd390f51ea0e71ce0359aaf91c7a89cc8356a6b4d46ad99684d69ab71a6a1ea86a0
  decide +kernel

theorem pass_llllllrllrrlrll : extended.l.l.l.l.l.l.r.l.l.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x6cdc366ce0ec760db61d986b63a1b8ec371d80db1b61b63b0759a6ccd0ead9a0e66c66b0e71ad0ecd391d9a721d5a8f50738e700d6ccd8746b598e86b68ed8c35b1e981d2d3a5d21b58e35a668d998d99ccd3a361b335a0d699a6ad33635356035b386b51d8ec1ad334d99b06d38e9c36669b33606b4cd35a668da8d5b29d40
  decide +kernel

theorem pass_llllllrllrrlrlr : extended.l.l.l.l.l.l.r.l.l.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x6d3ce30d738d8e5c9ad0369e7186b999ab5039c6cdce36073366d680d78e8f18f1c78c361d986b65b263a1adc6c7386c3b30d6cb98c740e66d99cc38733661ae98d7307334d635a6b0ec8e9356a53a953a719b2d59a1ba86ad93346acd3503ab68c5ea62766c63a3ad3186c6b4cd334d6ad1c6a6ac3ab340d671ad1ab1ccd68d986cd35a6686b34d69a3a86ad933a90
  decide +kernel

theorem pass_llllllrllrrlrl : extended.l.l.l.l.l.l.r.l.l.r.r.l.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.l.r.r.l.r.l pass_llllllrllrrlrll pass_llllllrllrrlrlr

theorem pass_llllllrllrrlrrll : extended.l.l.l.l.l.l.r.l.l.r.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1b4d9b0d9b360da6b3661b4d673036cc6d986d636b035a6b1ad47334da668d5cc86d38db1b40e71ce86e39c1b63872d3a746b4c372d0d99ad4d1ad41cce9c35c8e6356a66874da370e71ce0e71ce1ad83b1d61b3631ce3661cb4e747306ce99a35635b361ac3669b58d80db1c73a1cce61cce70d86acb5a3a8d5ad1d4073633635a35a636666c6ccd6986b33635a06cd369936536731c69b4cda68d6c26d32d43599a6cce993540
  decide +kernel

theorem pass_llllllrllrrlrrlrll : extended.l.l.l.l.l.l.r.l.l.r.r.l.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x74ce6367386cd874c399b1b39c36c398371b1b61b34d86d36c369b43a71b360d9b1b3607339c368d98da6d1b636c1ce3a706b4d80d9a6b6366c361b33666c1b36399cc6cd1cc3669b36358d80
  decide +kernel

theorem pass_llllllrllrrlrrlrlr : extended.l.l.l.l.l.l.r.l.l.r.r.l.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1b3639b0d9b1b4366c6b61b636b0db1ad98366c6d8db00e71ce1b3706b6361cb93974e836d0db31b646b668d6cc1b4e36b1b500e5b26e38d9c1b2da70d7361ad9b07636c1ad68d6cd0db1b980738ce71c39c6e1b360e5d8ec1b9c1cb937381ad71b0d9b8cd835b1ae6c0d6cc6b661b6636cc00d9b46b66c6e361b3606ccd8d73398d5a81b3358db19b8dc371d0e71ce03999b1b6336c71d3a1cce600
  decide +kernel

theorem pass_llllllrllrrlrrlrl : extended.l.l.l.l.l.l.r.l.l.r.r.l.r.r.l.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.l.r.r.l.r.r.l.r.l pass_llllllrllrrlrrlrll pass_llllllrllrrlrrlrlr

theorem pass_llllllrllrrlrrlrr : extended.l.l.l.l.l.l.r.l.l.r.r.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1cd9b0d9b360dcd87366b035b346b661b636b40d731b361ad8d9b06b3598e666b30e66b1ad8cd6073636c369ad1b3580
  decide +kernel

theorem pass_llllllrllrrlrrlr : extended.l.l.l.l.l.l.r.l.l.r.r.l.r.r.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.l.r.r.l.r.r.l.r pass_llllllrllrrlrrlrl pass_llllllrllrrlrrlrr

theorem pass_llllllrllrrlrrl : extended.l.l.l.l.l.l.r.l.l.r.r.l.r.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.l.r.r.l.r.r.l pass_llllllrllrrlrrll pass_llllllrllrrlrrlr

theorem pass_llllllrllrrlrrrl : extended.l.l.l.l.l.l.r.l.l.r.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x6b6635b30d9b346b660d9ad8e1ad661ad98d6cc0e71b4d874e39c0dc7386cd86d1ccd1ad334c738e70d9b0e63572d19ad30e5cc746c6a1ccd334dc66c66ac1aad5a9a8d5aa0
  decide +kernel

theorem pass_llllllrllrrlrrrr : extended.l.l.l.l.l.l.r.l.l.r.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1b366c366d360d9b361b366c0e66cd87335a6c1ad9c35b30369b46cd635b06d368da6d0371b1cd86ccdc7386d366c06cd8d9b0d9b0d99b3398d5b3406cd8d8d9b0d9b1c736369b4366c6cd80d9ce1b361b346d35a38e9c6d4e86cce601b371b1cd360eb68c3667334d721ea60d9b366c1ada6cd1b06ccd6cc35ab5301b2e6c6356cc3669b636361b3366c683666b4cc6cb1b33669ad1b0d99a80
  decide +kernel

theorem pass_llllllrllrrlrrr : extended.l.l.l.l.l.l.r.l.l.r.r.l.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.l.r.r.l.r.r.r pass_llllllrllrrlrrrl pass_llllllrllrrlrrrr

theorem pass_llllllrllrrlrr : extended.l.l.l.l.l.l.r.l.l.r.r.l.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.l.r.r.l.r.r pass_llllllrllrrlrrl pass_llllllrllrrlrrr

theorem pass_llllllrllrrlr : extended.l.l.l.l.l.l.r.l.l.r.r.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.l.r.r.l.r pass_llllllrllrrlrl pass_llllllrllrrlrr

theorem pass_llllllrllrrl : extended.l.l.l.l.l.l.r.l.l.r.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.l.r.r.l pass_llllllrllrrll pass_llllllrllrrlr

theorem pass_llllllrllrrrll : extended.l.l.l.l.l.l.r.l.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1e9d1d235a6a798ec0ebb1e0b55d263b2e45d5235a6d07a43b1aaf467a31ccd07948e9ae9d07a5273aa30f47a15d9b1b38763b066b4ce9d0c3ce33c783360a74e8e935aa6d1a39c7666c76383e90738ea9c1d8ec0e71c9b35c367079d11d58eb4c1e53361e58cd8c6ce99b0d9ad83d13d14d69ad1d3a1d3a23715d29d2a6b56a356a439956ac781b3635a3b47601e8abad1e14d673398d98ec7606b2b94d57480
  decide +kernel

theorem pass_llllllrllrrrlrlll : extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1b3362cd5ac58da59a3956cca6ccad6c50
  decide +kernel

theorem pass_llllllrllrrrlrllrl : extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1cd6b438dc637466c8d69a9ae4d686cd8eb1d06c6d69a8d9accd4386ab5a636536399c0d99ce1ce26c6d6359a8e1ccd8d98738ad399a789a6c35a6b40
  decide +kernel

theorem pass_llllllrllrrrlrllrr : extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x735d30dd8366b46b5a0d66ce39835b2791ad63ac1ad8ec366683b1c726b698cd1e961ab536669a8d65a6b33903c66b31e51d33a6399ac1b33660d99cc6ccd86b4d6c3a741acd70e709b34cda635a6b986b4d6c0d69ad1d886b562ce58e568d9c6c6cc9b4e3a46b8d36581acb34d3699c9ad3a31b28d6cc0d6b39c31ae56b1c1ad98e8795355b2ca30
  decide +kernel

theorem pass_llllllrllrrrlrllr : extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.l.r pass_llllllrllrrrlrllrl pass_llllllrllrrrlrllrr

theorem pass_llllllrllrrrlrll : extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.l pass_llllllrllrrrlrlll pass_llllllrllrrrlrllr

theorem pass_llllllrllrrrlrlrll : extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x6e8ce4d968dab51ad3535c9ad071b6a8c74d56ad438d60d572d351cb4d63666c9b3341c74d6a8c754d5cac389b339365c8d6ea8c6b660d9cd6a8e1b3661b355a6ca9b0d9ad80e6ab5a6b40d56ca6cadc51b83959ad1b2e4e711ba1c0
  decide +kernel

theorem pass_llllllrllrrrlrlrlrl : extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x733b1c749cce9d835b0d6c706bb1d1d20d6b94e0d6aec58e868e99d274b19e33c633a674e87323699b4d6835a66b6351d8399ad69ad06ce0d9f298731d3aa306ace569ac1ab3b16729ca88
  decide +kernel

theorem pass_llllllrllrrrlrlrlrrll : extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x6b662cea58d5a39996c9acd8b91b362d35a583568
  decide +kernel

theorem pass_llllllrllrrrlrlrlrrlrl : extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.r.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1d2cd635a36659acb1b2ce50
  decide +kernel

theorem pass_llllllrllrrrlrlrlrrlrrl : extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.r.l.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x6d58d5a9cb4d6838e6d18e9ad5871b30d69ad1ad351b334d968ec61b86b4d68e1ab3563566c3636703969ca6ccd98d99a1b38d8d64d9ae1b306dab06b4d68dc1aad96395cb0dc35b0798e2b54d69ac735a0d95a9d80
  decide +kernel

theorem pass_llllllrllrrrlrlrlrrlrrr : extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.r.l.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1ae98ce935ad346748d74b0e6c66cc6ccc6b4d68d8d9c366c7073370d8d6c4d69b1d368761ad8835a66b58d6835a71b2cd658e59cb06b60ea59a6b1ad35a36d0d6c366c70d5a71d2356ad4747626c1ab569a86ae59a6b0e0e67638e935b4c6748f2c1b661ad69c26ad963a3a90
  decide +kernel

theorem pass_llllllrllrrrlrlrlrrlrr : extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.r.l.r.r.l.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.r.l.r.r.l.r.r pass_llllllrllrrrlrlrlrrlrrl pass_llllllrllrrrlrlrlrrlrrr

theorem pass_llllllrllrrrlrlrlrrlr : extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.r.l.r.r.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.r.l.r.r.l.r pass_llllllrllrrrlrlrlrrlrl pass_llllllrllrrrlrlrlrrlrr

theorem pass_llllllrllrrrlrlrlrrl : extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.r.l.r.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.r.l.r.r.l pass_llllllrllrrrlrlrlrrll pass_llllllrllrrrlrlrlrrlr
