module

public import PeakReview.Proofs.BoxHigh.Part125

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7767 leaves, numbered 976391 through 984157 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrllrlrrrrrlllrlrlrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.l.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x78f0ec6e731e3981bc731cd83e1b61b4d8d9a079e0dcd8d9a0e6cd8d91cd8e68d580de781f1e0de36366c06f8f03e3c1b3669a81e3c35a6cd0d9a6cd86399b1b361b51acd48e6c7361b34d46cd364d86cb534d980df1e07c78366cd3641be383cc733606d8e6c3669b2366c6cd1ab0d9a6a69acc39a69b1ab31acd81cd9b1b3439b1cd86cd350e6c7346ac6cb34371ab1ccd346b335836599a9ad1acd3580
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlllrlrlrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.l.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.l.r.r.l.r.r pass_llllrrrrrrllrrllrlrrrrrlllrlrlrrlrrl pass_llllrrrrrrllrrllrlrrrrrlllrlrlrrlrrr

theorem pass_llllrrrrrrllrrllrlrrrrrlllrlrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.l.r.r.l.r pass_llllrrrrrrllrrllrlrrrrrlllrlrlrrlrl pass_llllrrrrrrllrrllrlrrrrrlllrlrlrrlrr

theorem pass_llllrrrrrrllrrllrlrrrrrlllrlrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.l.r.r.l pass_llllrrrrrrllrrllrlrrrrrlllrlrlrrll pass_llllrrrrrrllrrllrlrrrrrlllrlrlrrlr

theorem pass_llllrrrrrrllrrllrlrrrrrlllrlrlrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1ab95a2ce535ad16729b34d4cd9356866d49ad359a2d0
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlllrlrlrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.l.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1e3c3b86da7341b9b1cd836c7361b507c7839b363660e6cd351cd34d80df1e07c7839b34d9a06f8f03e386e36581e36c38da935a6cd17239b1cd1ab1acd49ab335037c781f1c366ccd41cf30ec6cd073639b0d5a8d9a6a70d59a6a39669ac6b341b366c6c8e6c7346ac39a69b1ab30d9b1acc6b360d966a6b4d80
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlllrlrlrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.l.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x73c399e3711d8ed0db4e6873c303e1d8f06ec3b86d6d01cad37166cb03761dc36d39b01bcf03e3c1ce6c6cd8073c2e4d5ad163c6e1b51ab6689b363668e36a41b6d0e713c6d871b523734d9b06d8e6c3873639b0d5a8d69b310dab40
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlllrlrlrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.l.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.l.r.r.r.l.r pass_llllrrrrrrllrrllrlrrrrrlllrlrlrrrlrl pass_llllrrrrrrllrrllrlrrrrrlllrlrlrrrlrr

theorem pass_llllrrrrrrllrrllrlrrrrrlllrlrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.l.r.r.r.l pass_llllrrrrrrllrrllrlrrrrrlllrlrlrrrll pass_llllrrrrrrllrrllrlrrrrrlllrlrlrrrlr

theorem pass_llllrrrrrrllrrllrlrrrrrlllrlrlrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.l.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x7b0ec6e6c7360379e07c783734d903c786d46b36689b36366c38da91e370d69a8d9b1b3470d9a6a69b20f34e6c1e3c3878dc356b43669b3446e6c734371cd86b4d439b1cd1ab1b2cd06ad3659a8373639b078e6c3669a86d8e68d58d9a6a687365a39a69a359a6b06b352e4d58d669ac1b36364d8d5936668d666c6b436a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlllrlrlrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.l.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1e39da0f1e3b4e6c03659ca73c2e4d5ad160e6c9b8b476d0e713c7871b5886c3b4e6878f0e1e3c36b435a6cd11e6c73983c7c1ab5a0f8786cd36687336366c381ab6966a1b52ce535a6cd85c9ad4b08
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlllrlrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.l.r.r.r.r.l pass_llllrrrrrrllrrllrlrrrrrlllrlrlrrrrll pass_llllrrrrrrllrrllrlrrrrrlllrlrlrrrrlr

theorem pass_llllrrrrrrllrrllrlrrrrrlllrlrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x73f0dec03bd839bb8078f0f1d6d079a7360f1e1b50770dcd8e6c0dcd8e6c1b8e6c35a6cd0039e6f3c0737c70079be3c0737603c7c1f1e0dcd8d9a0e6cd351cd8e63560f8c6cd586cd8d6600
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlllrlrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.l.r.r.r.r pass_llllrrrrrrllrrllrlrrrrrlllrlrlrrrrl pass_llllrrrrrrllrrllrlrrrrrlllrlrlrrrrr

theorem pass_llllrrrrrrllrrllrlrrrrrlllrlrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.l.r.r.r pass_llllrrrrrrllrrllrlrrrrrlllrlrlrrrl pass_llllrrrrrrllrrllrlrrrrrlllrlrlrrrr

theorem pass_llllrrrrrrllrrllrlrrrrrlllrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.l.r.r pass_llllrrrrrrllrrllrlrrrrrlllrlrlrrl pass_llllrrrrrrllrrllrlrrrrrlllrlrlrrr

theorem pass_llllrrrrrrllrrllrlrrrrrlllrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.l.r pass_llllrrrrrrllrrllrlrrrrrlllrlrlrl pass_llllrrrrrrllrrllrlrrrrrlllrlrlrr

theorem pass_llllrrrrrrllrrllrlrrrrrlllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.l pass_llllrrrrrrllrrllrlrrrrrlllrlrll pass_llllrrrrrrllrrllrlrrrrrlllrlrlr

theorem pass_llllrrrrrrllrrllrlrrrrrlllrlrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1b3358d9a3669b0d669b2359b1b346ac3669a9a6b30d9a6a69ab31acd0d99a6b46b4d83659a6b1b346b34d61ab50
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlllrlrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x6e69a3c726ac369a69b30da6b31acd0d99a6b46b4d835669ac6cd1b34d61ab50d669ac6b361b34d46b34d4d8359b1ac6b361b34d46b34d9361b2cd35836a59a9ab4d60
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlllrlrrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x78f0ec79b1c86e69a39a6c1e636b0da6cc0ddc1e70dcb06ec3b1cd078e3563666a68d599ac3599ac6cd037987639a1ba39ac1acd358d668d669ac1b63598d66c3666c6b43669b1acd03c7c1d398d668e69ac1ba39b0e71b43669ac6b341b8e68e66c359b1b235a6c6cd1ab03669a9a6acc6b346b363586ad36686acd4d66c31acd8d93635646b4d8d9a3563659a35666c0
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlllrlrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.r.l.l.r pass_llllrrrrrrllrrllrlrrrrrlllrlrrllrl pass_llllrrrrrrllrrllrlrrrrrlllrlrrllrr

theorem pass_llllrrrrrrllrrllrlrrrrrlllrlrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.r.l.l pass_llllrrrrrrllrrllrlrrrrrlllrlrrlll pass_llllrrrrrrllrrllrlrrrrrlllrlrrllr

theorem pass_llllrrrrrrllrrllrlrrrrrlllrlrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x72b4d966a2e4dad163669ac6b361c6b526acb438
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlllrlrrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x72b4d5a966cb0
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlllrlrrlrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.r.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1b9b1cd0f1b1b2c371c9ab1ab3436b1cb346b3360d599ac6cd1b34d60d9a6a69acc6b346b363586b34d9a0d99b1ad1ad361acd351acd8d93560
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlllrlrrlrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.r.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x76f073703c786d358e69b340f1e1d34d9a39a6b06e39b0dc6d0d5a6b340f363c6c1e3c39a6b1b36078f0d9b1b30e66c6cd1ab035a6b4d61726ad68b1ad363668d8d5a4d599a8367346e39a1b5a1ab4d66a26b4d6359b0e36a46e36366c3669a8d66c6c9c3669a9a6c86d68371cd1ccd86b363646b4d8d9a3561b34d4d8d5986cd364d8d598d66c1cad35a6c1ab2d356359a6b0e0
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlllrlrrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.r.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.r.l.r.l.r.r pass_llllrrrrrrllrrllrlrrrrrlllrlrrlrlrrl pass_llllrrrrrrllrrllrlrrrrrlllrlrrlrlrrr

theorem pass_llllrrrrrrllrrllrlrrrrrlllrlrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.r.l.r.l.r pass_llllrrrrrrllrrllrlrrrrrlllrlrrlrlrl pass_llllrrrrrrllrrllrlrrrrrlllrlrrlrlrr

theorem pass_llllrrrrrrllrrllrlrrrrrlllrlrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.r.l.r.l pass_llllrrrrrrllrrllrlrrrrrlllrlrrlrll pass_llllrrrrrrllrrllrlrrrrrlllrlrrlrlr

theorem pass_llllrrrrrrllrrllrlrrrrrlllrlrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x76364dc5c8f361cf0e1e3c36b0da6cd10da8d66d4b3944d6d166d4b1b36366d0e36a4d5a6b345c871b523cd8e6c1e3c35ad078f0d9a9b4d8366c6cd87079b1cd83c786cd36683c786cd351b34d936072b4d69a969ab06b4d9b0b936b458e66c6cd1b1ab526accd4386cd8d9b0d5a8d9a6a4d9669a8d969a6b1acd0d5ab4395a6b3610da8
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlllrlrrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x72b4d6d166ca2e4dad1639b1b36871b526ad359a2e46cda366c356a3569b313669a99b21c6ae5689b52cd4d5a6b0b90
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlllrlrrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.r.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1b8e76c736079b87360f1e1b358e69ac078f3639b03cd8e6c1e3c3669b203c78f3639b01ec3b1e6c734078f0d5b350d9a6cd84d9b46cd86d46ad5a23c786d3636686cd8d9b0da86cd8d9a356365980f61d8f3639b01ee0f386e69a078f0e69ac6cd8371b46cd86b4d4366c6cd1b2c6cd35343c786cb46cd35346acd3581e6c7360f8786d3636683c786cd351b363668d583736391e368d586cd3635660d669b271b26cb46accd4d680
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlllrlrrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.r.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1cdd879c36706f3c0f8db073c356b4039bb81e39dc73601cb4da58dc71b689b4e6c2e40f1cf8e6c078e79b873601b8dad0da7344e6c73c6871b5a23c786cd4da6b07368d9cd0e1b8e68dc6d0d5acd0d66a6b36107c6e0de1b50e786b4d9a8734d9b4383cd8e6e078f0d69b3581e3e0e69ad1cd360d9cd1b361ad680e569ab568b3940
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlllrlrrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.r.l.r.r.r.r pass_llllrrrrrrllrrllrlrrrrrlllrlrrlrrrrl pass_llllrrrrrrllrrllrlrrrrrlllrlrrlrrrrr

theorem pass_llllrrrrrrllrrllrlrrrrrlllrlrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.r.l.r.r.r pass_llllrrrrrrllrrllrlrrrrrlllrlrrlrrrl pass_llllrrrrrrllrrllrlrrrrrlllrlrrlrrrr

theorem pass_llllrrrrrrllrrllrlrrrrrlllrlrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.r.l.r.r pass_llllrrrrrrllrrllrlrrrrrlllrlrrlrrl pass_llllrrrrrrllrrllrlrrrrrlllrlrrlrrr

theorem pass_llllrrrrrrllrrllrlrrrrrlllrlrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.r.l.r pass_llllrrrrrrllrrllrlrrrrrlllrlrrlrl pass_llllrrrrrrllrrllrlrrrrrlllrlrrlrr

theorem pass_llllrrrrrrllrrllrlrrrrrlllrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.r.l pass_llllrrrrrrllrrllrlrrrrrlllrlrrll pass_llllrrrrrrllrrllrlrrrrrlllrlrrlr

theorem pass_llllrrrrrrllrrllrlrrrrrlllrlrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x7379e039be3c03cdc3c7381f0f83a6cc6b34734d607c3c39b1ac6cd839c73473361acd8d906f1b1cd8371cd86cd8d90db1cd86cd351b34d4d80ee1bc73878e606f1cc7360e6e1cd8734d6359a07c7839b363668366cd8d91cd8e68d581ce8e6c39c6d0d9a6b1acd0d669ac6b361b34d435a6c6cd1ab1b2cd0d9b1b346ac6cb4d1ab33580
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlllrlrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1bc78f3760e6e01ec3b1bc731e3600dec1cde78079bcc1cdd80f1e1f1c373350dab1cb343b1b346ccd603c7c1d8e68d9a6b0e9ac6cd06ec3a6cc39c7360d99b1ad1b34d80f39c3c7307c3e0e6b1b34734d81f0dc39a6b1b3439c6c6cd86cd3500
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrlllrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.r.r.l pass_llllrrrrrrllrrllrlrrrrrlllrlrrrll pass_llllrrrrrrllrrllrlrrrrrlllrlrrrlr

theorem pass_llllrrrrrrllrrllrlrrrrrlllrlrrrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.l.r.l.r.r.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1be383e31cd583761d8d98371cd1ab1b2cd1ab33586b3358d9a0db34d4734e4d872d34d61b34d98d6686b34d635a6c0d9b1acc6b361acd8d61b34d8d9a1acd358d66c3666a0
  decide +kernel
