module

public import PeakReview.Proofs.BoxSmall.Part003

/-! Appendix B, small tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7842 leaves, numbered 30793 through 38634 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.SmallProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrlllllrlr : small.l.l.r.l.l.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1fe11f9c21be3c2379c6e361c07c1db379c710ea6e5a0a3abb546509cbb1d84dd3a235b8dc3a71b839c7381b5a6b46b4d680d9763b09cba7446ce9d1ce1d3a39c1e3c0d9cb4e5c8d9b1b3600f368766d03e3c2ba745397266d3b26d69ad10da6ad6a0f11ab538d9cc6cd98763b00f1d8574e8a72dc70ce9ab587a1356b46e86b366359ac3c40ed1e83ea2aeb1d6147e2a1359b31acdb18758eb07568f4ab421ec55d3a29b8b334d69a9d89ce287535a856b369c359b383ad13ad1410
  decide +kernel

theorem pass_llrlllllrl : small.l.l.r.l.l.l.l.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.l pass_llrlllllrll pass_llrlllllrlr

theorem pass_llrlllllrrlll : small.l.l.r.l.l.l.l.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1d35a6a733939720e36b5a618e6b5471b2366c736b4da0e39b5a6a1c39b6471ba30d74e89b1b99c9b27623706ad8da6c0736b4d681b3d19cc6a75a3c3630f541acd9c56a39b5436690dae91c6dab0c6cce61ccd8e9ab366c470d9c6ce06b4da99b0d66b0eb361e06b5a6a355d3a078cb39b1c58d9c5733628e7541cae53398d1d2eb133635a6a6ccd98d91d8bc47374835b1b3360f62ad44eb45399c9cb91d63c1d628da6d1ba166ab668a6b62a6ab665366560d56a9a0
  decide +kernel

theorem pass_llrlllllrrllr : small.l.l.r.l.l.l.l.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1b3635b1db0d6e0e783b361adae41d3b00e6c6b71e06cdc71a78ed0e63640d99b4d86b636c366b40d99a6cd8ed3721b39ce33c786074f36075a3b9c660f01b38e9f074ec1f0f03671da3ad43c70d99a3a758731a81b33669cb0d69b46c6cce61ad35a035d9c3d3a0f60ecc75cc9ad07a0e9d17a21af18cdb166cd9a2c6ba506d98e66cc1ea7c5e8987a1e89a3d1c669ccda63533a96350ea6b34d40
  decide +kernel

theorem pass_llrlllllrrll : small.l.l.r.l.l.l.l.l.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.l.l pass_llrlllllrrlll pass_llrlllllrrllr

theorem pass_llrlllllrrlr : small.l.l.r.l.l.l.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x758dce2e71e0f617b083d0ea7c787867cc287a83f45614d66c6d69ad0d726b47663b30361b3636a6cbc470763b0ad399cc73398763b0799c3cce09ce9d10f1569cd8b93e14d9a07ac75859ac3e2b3608
  decide +kernel

theorem pass_llrlllllrrl : small.l.l.r.l.l.l.l.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.l pass_llrlllllrrll pass_llrlllllrrlr

theorem pass_llrlllllrrrlllllll : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1cb4e5a366726cce43666c9b33646b39a70d66cc0
  decide +kernel

theorem pass_llrlllllrrrllllllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1d63a3ac783363566b2c72b4738359b1b3360f156a6b4ce4e9c634d59ad351b06b4d99b4c0eb61e87a235a6b46b366359b307663a3ac760399b1c726ccda6c38e91d8b3a586ad4e5a6a395a9b3363640d69c7274e899ad3535698d1b336703aba5455d63ac29d668b2b666c6c9ce2738a1d4ea0
  decide +kernel

theorem pass_llrlllllrrrllllllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x6d9ad35a0e3b618db3471b630e9c764e1ad8e9c0d9cc6cd8762763c26e9d11cad4d96359c72639ad353a41ad32b6359a9b50756a236b4d687339399c8ec7603c66c6c9ce36391b3536b0e3c4d6c58763969a9ccd3640da9c6cc6b26b4e31ad38c9b5a6a35c9a986b4d3a6b40
  decide +kernel

theorem pass_llrlllllrrrllllllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1cb4d68dc6731e3390e6b4d68d726b41c6d9ab0e1b566ac38db1c1ab535a6b436731b361acd9c366b037436b4d4732d93671c721b8366b4d46cd8b9b11b86d368dc036ace5a6b40d5a9cb93946e336364e6d1c6b1ae21b6ac0d69a9cce4e646d38d8d93699b1ae1ad886dad3506b4da3740
  decide +kernel

theorem pass_llrlllllrrrllllllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.l.l.r.r pass_llrlllllrrrllllllrrl pass_llrlllllrrrllllllrrr

theorem pass_llrlllllrrrllllllr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.l.l.r pass_llrlllllrrrllllllrl pass_llrlllllrrrllllllrr

theorem pass_llrlllllrrrllllll : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.l.l pass_llrlllllrrrlllllll pass_llrlllllrrrllllllr

theorem pass_llrlllllrrrlllllr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x1d3a3ac7583398e67273391b33718d99b8c1ace74e89c359b4e0f4e8e9d0cd8774e866c0735a6b474e80e9d1d63ac19b1cb935a3666e31b33718359b386b358766c3ad039d2e9d00f69c3b4e0af451ed38758574a83ad1d684e6731cce4758eb0758eb08
  decide +kernel

theorem pass_llrlllllrrrlllll : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.l pass_llrlllllrrrllllll pass_llrlllllrrrlllllr

theorem pass_llrlllllrrrllllrll : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x72d3968e67273390e6e91c6ec31b8cdc61ab366b4d68e9d070d59b35d2380
  decide +kernel

theorem pass_llrlllllrrrllllrlrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1eb1d856a6ce3670d66c3c4f45356a74e874e8878ab53671c95b33415ad98d6cc28f4d56ac3d0ad6cc6b5142bac758539672c72c9b6356686ada1ab668e8753b0e91d53b0e9272e4e5a359b31acd83666cc6b361e21cb34d4d59ab1b2ce581d8b34d4e56a6cb1b2c8ecd07c54d5cb3343d07c54dcb28e26d33718d99b30d6734e1acd9c0d59acd361acd5c1e20
  decide +kernel

theorem pass_llrlllllrrrllllrlrllrll : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x6d8cdc636c66e30d67366386b39a9c0e9d15a6ad4d69ad0d69ad1d3a0d874ab4d59ad3a1ad35a26c1e9568eb40
  decide +kernel

theorem pass_llrlllllrrrllllrlrllrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1e9d51e856b4d5999b0d69acd828ead66b473a142bad35a2b47a74568536669b34d8d70d9b1c35a71c8d69d87491e59a6b079669a8ea1ea27a8a6ad4d69ad0d69ad1d236369ab3470d9ab1ab26c6b4e0d5a6acd86b4d6c0ec55a6cb3353686b4d5b07883f15157a55a3ac29d52cad669b1b386ce38738c73a320fc544
  decide +kernel

theorem pass_llrlllllrrrllllrlrllrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1e747856b4e8a3aba542bac7585396669ab3636591d686b59a3a1e89ea29b33663666cc359b31b360d66b386b3587883d15758eb0a74b2b666c6c9ce31ce320
  decide +kernel

theorem pass_llrlllllrrrllllrlrllrlrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x6b358e6c3b0d6c70d5ad1c748d6b35874749d4b0d69ad1cb4e5a1b8cd98d99a3671b1b320
  decide +kernel

theorem pass_llrlllllrrrllllrlrllrlrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x6d9ab50e36c636b471b30da6ac9c6d386cd38d9c0d5a9b2d46cb931b1b36361ad3536366c1ab4d5b0e9d80d9ab51ad35a35a6b40d99b1b26cb91ad8e393961b356a6ad40d9c6c6ce386ce38e46cd8e3b1c39986d5a8d69ad1ad306cd358e6b40d69ad8738669ad35a33a51cb34d4d59ab1ab30738cad6996356b350356a6ad9874ec19a6b36635c8ec4eb1e11d8b34d4e5a6a6cb646b38d9341d2cad69ad19a356b4d41ea2366726cb91b33663666cc1b336c63666cc3ac7580
  decide +kernel

theorem pass_llrlllllrrrllllrlrllrlrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r.l.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r.l.r.r.r.l pass_llrlllllrrrllllrlrllrlrrrll pass_llrlllllrrrllllrlrllrlrrrlr

theorem pass_llrlllllrrrllllrlrllrlrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x6cce636668d99b1b30d69c6b1b38e1b3638e439b356a0d59b1acd1b68365c9cb1cb3961cd9ab06cd3683671c7272e4762e4e586b56a35a6a6ad41acd366b06cd35369b343b0356d1c762762e475a2e9361ad35a3969a8d99b1b3361b38d8e641acd3669b341cb34d4d59ab1b2ce583ad06b334d99b1b26cb1b38e48eb3583b34d4740e5a72d1cb939721b8cd98dc66cc39b31c6d8c73538d980
  decide +kernel

theorem pass_llrlllllrrrllllrlrllrlrrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r.l.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x6cce4d99c8d99b31b33660da66d631b336c61d63ac0
  decide +kernel

theorem pass_llrlllllrrrllllrlrllrlrrrrrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r.l.r.r.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x7a751e856b366366b0a3ab66c7850
  decide +kernel

theorem pass_llrlllllrrrllllrlrllrlrrrrrrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r.l.r.r.r.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x758eb0ad4d9c71b274e391ce326cd69a8d69983c7856a72cd34d6c6a0f51e83d47a1359b31acd98758eb0758eb08d69ac6d35a1d86b6386ad63a3a46b598e8ea4c72e4e5a3666cc6ccd0d99b31b3361b358f00
  decide +kernel
