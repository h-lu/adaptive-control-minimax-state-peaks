module

public import PeakReview.Proofs.FastLow

/-! Appendix B, small tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7839 leaves, numbered 1 through 7839 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.SmallProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_lllllll : small.l.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1d9b0af453b315d9b0a3e2d3156a9ea750b4eb56a168e969d5a98b42af545a6756a6ad42d3d51685455ae9562a6ad4e2af53169d5a9d42d1aba5a15355732a2af545a6756750b4f451574a9d2bcc5a38abd1574b495150
  decide +kernel

theorem pass_llllllrllll : small.l.l.l.l.l.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1d5a3a8eb4743b1d134e99cc733195b34a6b32a4
  decide +kernel

theorem pass_llllllrlllrl : small.l.l.l.l.l.l.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1cf0e39c63a7474c6cc36c74e5ce306d8db2d981ce39c1b3659ce3636683669ab35b1c0db61b36d01acb669ad1365a8d99b49ab435ad326b46b59303b1b61b8738e1ad347358ce69397236699ac9b3350d9839d8e8f3831f1e1366c6a66b93a366c6c81cb3a673898d6a6aaea80d9738e709b2d9b86cd846cec367436b61b5b03a5a73a39835b26a764c6cb4e66b1b206cb6535b28e56cd1d46c1ec761e278f09d2e93a50f2b340d99696b69cc6b4334ea9d5135476731ad133aad51353a90
  decide +kernel

theorem pass_llllllrlllrr : small.l.l.l.l.l.l.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1d6a8ead0ed1d683b1d84d5d955b0f429aaf154751d68ea1d8e88
  decide +kernel

theorem pass_llllllrlllr : small.l.l.l.l.l.l.r.l.l.l.r.ok :=
  Task.join small.l.l.l.l.l.l.r.l.l.l.r pass_llllllrlllrl pass_llllllrlllrr

theorem pass_llllllrlll : small.l.l.l.l.l.l.r.l.l.l.ok :=
  Task.join small.l.l.l.l.l.l.r.l.l.l pass_llllllrllll pass_llllllrlllr

theorem pass_llllllrllrl : small.l.l.l.l.l.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1b36366730d66c8d9a9b3633586ad990e71ccd86c9b366c366a0d569b34b5c90d699a56cd36b1a35cc34a6ad6944
  decide +kernel

theorem pass_llllllrllrrll : small.l.l.l.l.l.l.r.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x6cda2ad9a54d69d4656b365a738d3643d50e4e50
  decide +kernel

theorem pass_llllllrllrrlrl : small.l.l.l.l.l.l.r.l.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x6ce8e8d998d9ad873350e99a74cd0d669b6361ab5668356b467530d5b267531a8d6e1ad61d8ec1d33639d1cc1b4e8e70d99a738d8d981d334d6c746b4c36a355733351d41acd3c70ea36731d43a99a0
  decide +kernel

theorem pass_llllllrllrrlrrl : small.l.l.l.l.l.l.r.l.l.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x7366c39b3436c6da0dac6d61d8ec0d5a9ad46b53a1b4e3a740dc7387361b6386b4d7238d99b58d86b6681ce39c366e0e98dad19d4c1cb64d99a37266d361b98d8e6c36a6c74e039c5b31b331ad3356b435a6b46b601b3635d30e66c6366c6b5cc741acd8d681b335a744d94d665ccd8d689acb643666a6a6ada64d50366cd1ad986d68dad06d8d8ec741d33a6399b06b98ce63354e666b1ae319d3362356b4cd0d56a9c0
  decide +kernel

theorem pass_llllllrllrrlrrr : small.l.l.l.l.l.l.r.l.l.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x6d98db30db31b660d6cc6b661b6636cc0e66cd8738e703666c6ba61ad8e36351b3638d8e66b98e8366c6c6c6b41ad8cd535b1d1ad306ad356c9a8d56ad036c9b1b58da1acd36c6c1ad8d686aad699a3a8d0
  decide +kernel

theorem pass_llllllrllrrlrr : small.l.l.l.l.l.l.r.l.l.r.r.l.r.r.ok :=
  Task.join small.l.l.l.l.l.l.r.l.l.r.r.l.r.r pass_llllllrllrrlrrl pass_llllllrllrrlrrr

theorem pass_llllllrllrrlr : small.l.l.l.l.l.l.r.l.l.r.r.l.r.ok :=
  Task.join small.l.l.l.l.l.l.r.l.l.r.r.l.r pass_llllllrllrrlrl pass_llllllrllrrlrr

theorem pass_llllllrllrrl : small.l.l.l.l.l.l.r.l.l.r.r.l.ok :=
  Task.join small.l.l.l.l.l.l.r.l.l.r.r.l pass_llllllrllrrll pass_llllllrllrrlr

theorem pass_llllllrllrrrll : small.l.l.l.l.l.l.r.l.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1d35a6b4798ec0eb4e968d69b07a43a6ab99a6cc1d237a47949ba8c35756c3c29ab67386cd8763b03c55b3635a3a41b3b32e91c0
  decide +kernel

theorem pass_llllllrllrrrlrll : small.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1d2b4d4d995ad29aca8d4
  decide +kernel

theorem pass_llllllrllrrrlrlrl : small.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1b34d635ca72bc50
  decide +kernel

theorem pass_llllllrllrrrlrlrrl : small.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1d58d5a9cb4d6838dd518e6d5866c8d69ad1d3a1d63a26c6b563959b28e1ab5334d8d9c0d726b4758e87629b1aae563659ca361ab3636707955b0f40
  decide +kernel

theorem pass_llllllrllrrrlrlrrr : small.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1ae59ae2e46ba5c83cc3b4e13666b638e4d6c71c8ec59d2c1d9875a688e9c749d2c39ad69a871b8c6e8cd86ad4e5a6a3969a9acd8d90d8d9b470d69ad1b1b381ad359a6a38d8e71b0d99b1b0e6c5e266c6d3539a1ad8ec035a69aad96395ca0d69ac6ccb36717235c59d2c1d0f4b2975256b34d93c4f14d8d66a6c3555b1d83d1e0f51e11ab96729ca86ad69725235ad35b0e9d0f44c6b95d2986b5498
  decide +kernel

theorem pass_llllllrllrrrlrlrr : small.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.r.r.ok :=
  Task.join small.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.r.r pass_llllllrllrrrlrlrrl pass_llllllrllrrrlrlrrr

theorem pass_llllllrllrrrlrlr : small.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.r.ok :=
  Task.join small.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.r pass_llllllrllrrrlrlrl pass_llllllrllrrrlrlrr

theorem pass_llllllrllrrrlrl : small.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l.ok :=
  Task.join small.l.l.l.l.l.l.r.l.l.r.r.r.l.r.l pass_llllllrllrrrlrll pass_llllllrllrrrlrlr

theorem pass_llllllrllrrrlrr : small.l.l.l.l.l.l.r.l.l.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1ad6ac750d6c35cc70e59e63a3a47472d358d99c9cb4366727338d6359b01d335a6d0794cd56ac6b658383a6749ae5763a3a618f4c3e53183969a9b8ce4e5a1ba334d5355ad351acd35a6c1c73a8c74d63340d66b1b474d683a56d8a7946d5355b3286c8
  decide +kernel

theorem pass_llllllrllrrrlr : small.l.l.l.l.l.l.r.l.l.r.r.r.l.r.ok :=
  Task.join small.l.l.l.l.l.l.r.l.l.r.r.r.l.r pass_llllllrllrrrlrl pass_llllllrllrrrlrr

theorem pass_llllllrllrrrl : small.l.l.l.l.l.l.r.l.l.r.r.r.l.ok :=
  Task.join small.l.l.l.l.l.l.r.l.l.r.r.r.l pass_llllllrllrrrll pass_llllllrllrrrlr

theorem pass_llllllrllrrrr : small.l.l.l.l.l.l.r.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x6cd74e3918d9b1b31b398d83674c6d8d8db18359ada6368e93a963646e38d35a71b1b341b336698e66c69b34d40dce39d60d9d3a0ee1e701b99d8e1b39c1e70f380763a39c36765b21ad6986ce351cecb90d70e71ac0d99d68e3663663a9d4738738d01b66c6c763836cd8d8ec703a71b1b2d6686ad5b206cdb370d9b0ec7606b67386cd8763b00d9b669c8db334f1c00
  decide +kernel

theorem pass_llllllrllrrr : small.l.l.l.l.l.l.r.l.l.r.r.r.ok :=
  Task.join small.l.l.l.l.l.l.r.l.l.r.r.r pass_llllllrllrrrl pass_llllllrllrrrr

theorem pass_llllllrllrr : small.l.l.l.l.l.l.r.l.l.r.r.ok :=
  Task.join small.l.l.l.l.l.l.r.l.l.r.r pass_llllllrllrrl pass_llllllrllrrr

theorem pass_llllllrllr : small.l.l.l.l.l.l.r.l.l.r.ok :=
  Task.join small.l.l.l.l.l.l.r.l.l.r pass_llllllrllrl pass_llllllrllrr

theorem pass_llllllrll : small.l.l.l.l.l.l.r.l.l.ok :=
  Task.join small.l.l.l.l.l.l.r.l.l pass_llllllrlll pass_llllllrllr

theorem pass_llllllrlrll : small.l.l.l.l.l.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1f84d9ad3360f9c26b5a672c0d96cd1acd686b9c698e60f91e86d68dc0d99a6b31ce370f1e0e6635d31a1ab34e5a6b11b4e6b30d69b36039ad19c96b5e238ec4e651aab5754c90f9275585729b8e364e539b469ce3436a98ae9ad144
  decide +kernel

theorem pass_llllllrlrlrl : small.l.l.l.l.l.l.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1e8e376a61b0f23e3c26e370e673839c738356cd1ad91b3635b01e71e384dc6c733472e46b4d36c935a5b2366c6c81ce39e0b9b1cdb078f0399c9ae46cd8d6875335a740e5c96da33c4e51aacd55aa07ce39c23e5436b9c6a61b03b15e29ab51ab35a6a35a2e64d539c6c99ad353c71b21cea875526aaea8a0
  decide +kernel

theorem pass_llllllrlrlrrll : small.l.l.l.l.l.l.r.l.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1b3a766c1b86db0e1b38e4367339399a399cc6cd80f2cd1b566cb03674b346ce65c9b2e41b360daec78474f2cc1ab5360f2ca751d495acd8d9c356c6b0eb4783d1e11aae59ca72a1aad6972531e88f19c9bb0ce61bd138db3470da71b381ab53a743a744d8dab1ab3470d5a99a6c6ce0eab61e80e71a6a6e3635a1b361cab994d95d8a0d5b3459d4b1a9b8cad5a5356951ad323c55dc3b0a738d9b0f3835e3b039c699b39c36686ea41ad3a6738d91e9d0754c0
  decide +kernel

theorem pass_llllllrlrlrrlr : small.l.l.l.l.l.l.r.l.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1b66c37360f387835b361d686d9b0c3c9d9661e4f21ad9f035b3a740ed4c780
  decide +kernel

theorem pass_llllllrlrlrrl : small.l.l.l.l.l.l.r.l.r.l.r.r.l.ok :=
  Task.join small.l.l.l.l.l.l.r.l.r.l.r.r.l pass_llllllrlrlrrll pass_llllllrlrlrrlr

theorem pass_llllllrlrlrrr : small.l.l.l.l.l.l.r.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1f23e4376cd8706ed9b0f803ce0e6f2cc37436b46d0e71ce0ea9d191e4dc6e1b361ce39c1d33606cb4da699b1a8f1ce16e31ad3a3b1d0d9a073d4369be16f800
  decide +kernel

theorem pass_llllllrlrlrr : small.l.l.l.l.l.l.r.l.r.l.r.r.ok :=
  Task.join small.l.l.l.l.l.l.r.l.r.l.r.r pass_llllllrlrlrrl pass_llllllrlrlrrr

theorem pass_llllllrlrlr : small.l.l.l.l.l.l.r.l.r.l.r.ok :=
  Task.join small.l.l.l.l.l.l.r.l.r.l.r pass_llllllrlrlrl pass_llllllrlrlrr

theorem pass_llllllrlrl : small.l.l.l.l.l.l.r.l.r.l.ok :=
  Task.join small.l.l.l.l.l.l.r.l.r.l pass_llllllrlrll pass_llllllrlrlr

theorem pass_llllllrlrrll : small.l.l.l.l.l.l.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x6b4d356a35a69cce635438ad7370de0e6c4f1c6e21d56a8535b269b366351b2d6a686c56ce9c366d1ce0d9a4e6b1d35a1b348d69ccd1aa6d359a350d98a2
  decide +kernel

theorem pass_llllllrlrrlr : small.l.l.l.l.l.l.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x6cd8d9ce39839b3560d9b5a1cce6c6d81cd6835b1b661ce1ad698d6c88dd1c7c3e0ec6d83c787381ae399c9a9b34c1b66c38de1bc1b639b078f0f1b80d71ad335a606b4d7236b43671b38366b435a729cb51acd9354d9a6a1b036738e1c6b4da1cce71b0d730d69b41b4cd8d69d11d3a36371c399b0d9a6b0e9b98736874db0db06e3636706b4d60e669ac6b1b4cd9396883b156d68b49b2ad9950
  decide +kernel

theorem pass_llllllrlrrl : small.l.l.l.l.l.l.r.l.r.r.l.ok :=
  Task.join small.l.l.l.l.l.l.r.l.r.r.l pass_llllllrlrrll pass_llllllrlrrlr

theorem pass_llllllrlrrrll : small.l.l.l.l.l.l.r.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1aaec56a369b156b4d68b48
  decide +kernel
