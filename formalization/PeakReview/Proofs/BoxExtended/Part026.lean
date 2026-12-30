module

public import PeakReview.Proofs.BoxExtended.Part025

/-! Appendix B, extended tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7460 leaves, numbered 201660 through 209119 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.ExtendedProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrlllllrrrllllllrrllr : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.l.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x6e33663719b30e6ad4d69ad071cd9ad35a0e1e356b46b4d6838e6cd69ad0703566b4d68763a3b31d981b86d69ad0d66b1b33663667303706cd69ad0e9d1d98ecc0dc36b4d686b358d99cc6cce606e06b98d730ad3969cb473398d99cc1b4cdac70d99b6383ac7581cd5a9d3a035cc6b98569cb4e5a3666cc6ccd983666d8e1b336c70758eb039b3a7400dab51cb4e5a36731b3980
  decide +kernel

theorem pass_llrlllllrrrllllllrrll : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.l.l.r.r.l.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.l.l.r.r.l.l pass_llrlllllrrrllllllrrlll pass_llrlllllrrrllllllrrllr

theorem pass_llrlllllrrrllllllrrlrl : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.l.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1cb9399c8e6731b6c3371836c7671b381c73386d8eccd9838e6706b4d68e5a72e436d866e31b6c337186e9d1d3a0e36cd69ad070dad35a3a741c6d9ad35a0e036d5a8356a6b4d686cce36670db61c6e31b6ad438de181b7035a6b472e4e6721b6c38dc636d871b8c39ad35a3a741c7366b4d6838735a6b474e838e6cd69ad0701b6ad681ab535a6b436671b3386dab50e37618db56a1c6ec3036d8039ab53969cb40
  decide +kernel

theorem pass_llrlllllrrrllllllrrlrr : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.l.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1b8ce63719cc3cc71d8c6da9ad35a0e36d5ad07036a6b4d68763b0ecc76606e1b5a6b4359ac6ccd98d99b303706ad4d69ad0ec761d98ecc0dc36b4d686b358d99b31b336606e06b4d68ad35a72d1b39399cc1b4cdb31c3699b66383ac7581b674e80d731ae615a72d3968e6731cce60da66d98e1b4cdb31c1d63ac0dab53a7400dc72d3968d726ce40
  decide +kernel

theorem pass_llrlllllrrrllllllrrlr : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.l.l.r.r.l.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.l.l.r.r.l.r pass_llrlllllrrrllllllrrlrl pass_llrlllllrrrllllllrrlrr

theorem pass_llrlllllrrrllllllrrl : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.l.l.r.r.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.l.l.r.r.l pass_llrlllllrrrllllllrrll pass_llrlllllrrrllllllrrlr

theorem pass_llrlllllrrrllllllrrr : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x6ad4e5a72d0db619b1b8cd8735a6b46b4d6838d9c39ab35a6b41c6ce036d5a835ad35a1b3935c8d9b31b36606e0d59cb4e5a1b8ce3998e6b5a6b41c6ce1b6b4e838d981b6ac1b5a6b435c9ad1b366367303c0
  decide +kernel

theorem pass_llrlllllrrrllllllrr : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.l.l.r.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.l.l.r.r pass_llrlllllrrrllllllrrl pass_llrlllllrrrllllllrrr

theorem pass_llrlllllrrrllllllr : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.l.l.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.l.l.r pass_llrlllllrrrllllllrl pass_llrlllllrrrllllllrr

theorem pass_llrlllllrrrllllll : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.l.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.l.l pass_llrlllllrrrlllllll pass_llrlllllrrrllllllr

theorem pass_llrlllllrrrlllllr : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x1d3a3a7433635a6b47339399c86b36c70d66ce0ece1d9c06dd3a03a74763b066c6b4d68e67273390d66cc6b3661d9c3b380dba7403ac75856a6ccdc63666e30ed31da703ba743361dd3a19b04de874e88758eb0ad4d99b8c6ccdc7077a270ece9d1381dd3a19b0ee9d0cd826ce9d0e9d103d68eb42bb1d851eb475a15d3a284e67273391b366359b30758eb08
  decide +kernel

theorem pass_llrlllllrrrlllll : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.l pass_llrlllllrrrllllll pass_llrlllllrrrlllllr

theorem pass_llrlllllrrrllllrll : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1ad35a397272e4366b4d68e9d071b5ad350c6ce974e838db56a186cf43a744d8db51ad35a3a741c356a74e874e89b1b56a35a6b474e8380
  decide +kernel

theorem pass_llrlllllrrrllllrlrlllll : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x6dab50e3718db56a1c6e30dad35a271b56a6b4d68386d69ad138dab535a6b41c0d69ad1d3a19b1ad3969cb43cb90d86b4d68e9d0cd8d69ad35a1e5c86c1d726b91d3a1d63ac26c3ae4d723a743ac7584d80
  decide +kernel

theorem pass_llrlllllrrrllllrlrllllrl : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x6b3666c359ccd83d2e93361d66c0cd69ad1da3b418e9ad1c6ce1cd38d986acd58d8d8d9c6c3699b1ad81ad8d9b0d69d835a6b61d3a06cda69b4d0d69ad1b398d720359b361acd61d6c3ad0674e8ed1da0c6ce38e4d9b1c7623a71c9a35b4d3691ad3535a603aad8d9a6d0d5a760f47a0d35ac73986b58e73075a3ad0763b087a667a3d066b63730d6c7983ad1d68340
  decide +kernel

theorem pass_llrlllllrrrllllrlrllllrrll : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x766c336cc366ead40ecd866d986cdd5a80e9d15a6ccd98f31e60f1e1374e8874e8ad3666cc798f3078f09ba7440d69b3e3c186b4d7c78304e67273391b398d9cc1acd9c359b38236c6c6d8e1ad399a73343b38d9c0dab535a6b40eb466d9ab5035a7334e66c1d9c6ce06d5a9ad35a075a336cd5ad006cd8e36c70d9ce39c3b1d831b3ace359c1f1e01b39c738763b0636759c6b383e3c006b4d68e5c9cce43766c1c6ce1bb360e36706ba744e39acd63a741c35d3a271cd66b1d3a0e00
  decide +kernel

theorem pass_llrlllllrrrllllrlrllllrrlr : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x766c336cc366ed40ecd866d986cdd5a80e9d15a6b358f43c784de8874e8ad359ac74f3078f09ba7440d69ba744f8f061ad369f1e0c1397272e46b98d7306b3670d66ce08db1b1b6361ad36b43b38d9c0db3a6b40f466db035a6b4e5a1d9c6ce06d5a9ad35a075a336d5a806d598d8da70da6c6ce0d9ce39c3b1d831b3b38d9c1f1e01b39c738763b06367671ace0f8f001ad35a397272e43766c1c6ce1bb360e36706e9d138e6b358e9d070dd3a271cd66b1d3a0e00
  decide +kernel

theorem pass_llrlllllrrrllllrlrllllrrl : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.l.l.r.r.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.l.l.r.r.l pass_llrlllllrrrllllrlrllllrrll pass_llrlllllrrrllllrlrllllrrlr

theorem pass_llrlllllrrrllllrlrllllrrr : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1b36c6c6d8d8399cc733986cd8db61c366c6db0e0356a6b4d686ce3670d9c6ce1b38d9c036ad47339399c8dc678c6e33981d66b0ee38dc700d9b63636c6c1cce6399cc366c6d8e1b3636701ab535a6b43671b386ce3670d9c6ce01b56a3969a9b3363990ead4771c6ce00
  decide +kernel

theorem pass_llrlllllrrrllllrlrllllrr : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.l.l.r.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.l.l.r.r pass_llrlllllrrrllllrlrllllrrl pass_llrlllllrrrllllrlrllllrrr

theorem pass_llrlllllrrrllllrlrllllr : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.l.l.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.l.l.r pass_llrlllllrrrllllrlrllllrl pass_llrlllllrrrllllrlrllllrr

theorem pass_llrlllllrrrllllrlrllll : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.l.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.l.l pass_llrlllllrrrllllrlrlllll pass_llrlllllrrrllllrlrllllr

theorem pass_llrlllllrrrllllrlrlllr : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1ad366c6cd86b4d6c35a6b60763b0eb475a06b4d68d69ae43b1d8758eb00d69b36366c35a6b61ad35b03b1d875a3ad035a6b46b935c8763b0eb1d600f9c568f38ad0ae9d147ce2b479c568574ec283ad1d684d66dd3a0e1acdba470758eb075a3ad08
  decide +kernel

theorem pass_llrlllllrrrllllrlrlll : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.l pass_llrlllllrrrllllrlrllll pass_llrlllllrrrllllrlrlllr

theorem pass_llrlllllrrrllllrlrllrll : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1b6ad438f18db56a1c6e30dd35a271b6a6b4d68386d69ad138dab535a6b41c0d69ad1d3a19b1ad3969cb43cb90dc1ad35a3a7433635a72d396879721b075c9cb91d3a1d63ac26c3cce4e6723a743ac7584d80
  decide +kernel

theorem pass_llrlllllrrrllllrlrllrlrll : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1d731b39874e8758eb09b1cb4e5c8e6726cd0d99b31b33661d8f036c1b398d9cc3a743ac761363969cb46b36366c1acd8d66c3c46d81ec78568ead07ad1e8574e8a3e2ae9d1426b58e730d6b1ce60eb475a0eb1d610ece6366c33c53635a6a6cb1b2e49b60d9b1b36166c6cd364da0f47a0f51e84d6b1ce61ad639cc1d68eb41d63ac20
  decide +kernel

theorem pass_llrlllllrrrllllrlrllrlrlrl : extended.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x6b4dd3a1a6c35a6e934d83d3a3a743361e9d1d3a19b0335a6b4768ed0636c6ad4d69ad06c735ab0e1b63566b4c38e6d1c1ad35a35a6b435a6b4758eb036366b4d46ad4d96c86c35a6a6b4d686b4cec46c6b635b0d81ce3a4cd8d66ac71b0d66c6d3360d5a6cb9396336c686b4d666cc06ad4da69b4d0d69ad1acd98d9b300
  decide +kernel
