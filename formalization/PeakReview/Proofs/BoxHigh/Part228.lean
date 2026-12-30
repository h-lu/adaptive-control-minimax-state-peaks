module

public import PeakReview.Proofs.BoxHigh.Part227

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
6883 leaves, numbered 1765414 through 1772296 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_lrrllrrlrrllrrl : high.l.r.r.l.l.r.r.l.r.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x6cd8d9c366c7239d1b1b361b363660d99a6a6ccd350d59cac76398bb1b310d4f3276661b1b361b363661d99a3b38d0e74366c366c6cc1b38d35366c69b286cccd36669a3b1b317636621a8
  decide +kernel

theorem pass_lrrllrrlrrllrrrl : high.l.r.r.l.l.r.r.l.r.r.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1fd83ec0371b3e18762f1b31355ca83fb07d807c8f70763660f1b3686a736c35d89ad50d4366d1ad316cf8635cd2355aa626ccada6503f607cc3cd8d9c079b1a3b363643a9d41d2e71a4d6a366c1f60fb80f38d8d9b079e46c6cd80ecd8d98766c6cc1d4eca0d9b1a5ae9368d926ab546cd80e7c1d93b30738d86d33b07c3e0eccd1d9b1a0e9d91b0d5aa66d81b3636636668e751b1b361b38d0366c696cda349ab544
  decide +kernel

theorem pass_lrrllrrlrrllrrrr : high.l.r.r.l.l.r.r.l.r.r.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1f360fc1d8da6b40f361b3636c1fc0e7a1ce8369b1cd80e6e1b361cce1ce39d4371b0d99e06cd8d98d998d9b1b31b3340d9996ce349ad44
  decide +kernel

theorem pass_lrrllrrlrrllrrr : high.l.r.r.l.l.r.r.l.r.r.l.l.r.r.r.ok :=
  Task.join high.l.r.r.l.l.r.r.l.r.r.l.l.r.r.r pass_lrrllrrlrrllrrrl pass_lrrllrrlrrllrrrr

theorem pass_lrrllrrlrrllrr : high.l.r.r.l.l.r.r.l.r.r.l.l.r.r.ok :=
  Task.join high.l.r.r.l.l.r.r.l.r.r.l.l.r.r pass_lrrllrrlrrllrrl pass_lrrllrrlrrllrrr

theorem pass_lrrllrrlrrllr : high.l.r.r.l.l.r.r.l.r.r.l.l.r.ok :=
  Task.join high.l.r.r.l.l.r.r.l.r.r.l.l.r pass_lrrllrrlrrllrl pass_lrrllrrlrrllrr

theorem pass_lrrllrrlrrll : high.l.r.r.l.l.r.r.l.r.r.l.l.ok :=
  Task.join high.l.r.r.l.l.r.r.l.r.r.l.l pass_lrrllrrlrrlll pass_lrrllrrlrrllr

theorem pass_lrrllrrlrrlr : high.l.r.r.l.l.r.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1fc0e78736a0da6c4fc1f60f8736c07c3c3c6cd86b839a6a6cd8d39906b94da239e61b61b357286a78d99a3c6cc6cd8d0d69b32d4356a9cd2f1a4350d6a6c6ce16acd999a36366c26cd8d2d5ca6c6cc42
  decide +kernel

theorem pass_lrrllrrlrrl : high.l.r.r.l.l.r.r.l.r.r.l.ok :=
  Task.join high.l.r.r.l.l.r.r.l.r.r.l pass_lrrllrrlrrll pass_lrrllrrlrrlr

theorem pass_lrrllrrlrrrll : high.l.r.r.l.l.r.r.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_lrrllrrlrrrlrl : high.l.r.r.l.l.r.r.l.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1ecda0f70f17b09ae6c503b368da7077c272f1a46ab54d80d9b0bce3e19ee0c3d85ec26cd8ad9b141e7b11f383653e706a87b0bd84d9b15b36281ecd85dc366c26cd8e4b66c6cc46ccad994da0f3c39d0d9b0be361ec6c1d93cc873a361366c6cc5b3636708d9c56cd8a6ad501b3613b3275aa711b36366c3366c6cd86a1d8d8bb1b31355cca1755cca6c4eccad9993688d9b1b361a9b39c366c350ec6cc5d8d9b09b334b666908
  decide +kernel

theorem pass_lrrllrrlrrrlrrll : high.l.r.r.l.l.r.r.l.r.r.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x7ff003fc1cf87207cfb01f30f70763660ecda1cc9dc367b0c74bb1c90d99803f839ec39a0f361a76366c351cd8d2d9b1a41f9b07be03b1b360771b0e6c68ef81e3cc39d06cd8d06e39c366c353d1e68753a86cd86a366c6cc5b368d9881f383cc5e366c31cccb66691aad5383e706e368d69b0d39c762ec6cc46b94d6a1a8d69b1a5cab66536348d56cca6c03b36176369ad09b36366c2da6b46cd846cab6548
  decide +kernel

theorem pass_lrrllrrlrrrlrrlr : high.l.r.r.l.l.r.r.l.r.r.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1fd80f66c1f86d8d7481ec39b1b30f61b4d68da980dec27662ec6cd846cab6548
  decide +kernel

theorem pass_lrrllrrlrrrlrrl : high.l.r.r.l.l.r.r.l.r.r.r.l.r.r.l.ok :=
  Task.join high.l.r.r.l.l.r.r.l.r.r.r.l.r.r.l pass_lrrllrrlrrrlrrll pass_lrrllrrlrrrlrrlr

theorem pass_lrrllrrlrrrlrrr : high.l.r.r.l.l.r.r.l.r.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x7fb803b1ad35d8a0ffe0f9b003e7e07a3d878d01fec07b360f9f3601d8da6b40ef0e706cd8d1df80f47b1b0753a8369b1b3001cdec235e29b368ad9ad140
  decide +kernel

theorem pass_lrrllrrlrrrlrr : high.l.r.r.l.l.r.r.l.r.r.r.l.r.r.ok :=
  Task.join high.l.r.r.l.l.r.r.l.r.r.r.l.r.r pass_lrrllrrlrrrlrrl pass_lrrllrrlrrrlrrr

theorem pass_lrrllrrlrrrlr : high.l.r.r.l.l.r.r.l.r.r.r.l.r.ok :=
  Task.join high.l.r.r.l.l.r.r.l.r.r.r.l.r pass_lrrllrrlrrrlrl pass_lrrllrrlrrrlrr

theorem pass_lrrllrrlrrrl : high.l.r.r.l.l.r.r.l.r.r.r.l.ok :=
  Task.join high.l.r.r.l.l.r.r.l.r.r.r.l pass_lrrllrrlrrrll pass_lrrllrrlrrrlr

theorem pass_lrrllrrlrrrr : high.l.r.r.l.l.r.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1f60f66b40f8763647f81e3e3980d9bc46b483e1b3617e6c0f987c6cc0d9b09ce3730d9b0ba766478e63366c6cc61caf1a4d6a842
  decide +kernel

theorem pass_lrrllrrlrrr : high.l.r.r.l.l.r.r.l.r.r.r.ok :=
  Task.join high.l.r.r.l.l.r.r.l.r.r.r pass_lrrllrrlrrrl pass_lrrllrrlrrrr

theorem pass_lrrllrrlrr : high.l.r.r.l.l.r.r.l.r.r.ok :=
  Task.join high.l.r.r.l.l.r.r.l.r.r pass_lrrllrrlrrl pass_lrrllrrlrrr

theorem pass_lrrllrrlr : high.l.r.r.l.l.r.r.l.r.ok :=
  Task.join high.l.r.r.l.l.r.r.l.r pass_lrrllrrlrl pass_lrrllrrlrr

theorem pass_lrrllrrl : high.l.r.r.l.l.r.r.l.ok :=
  Task.join high.l.r.r.l.l.r.r.l pass_lrrllrrll pass_lrrllrrlr

theorem pass_lrrllrrr : high.l.r.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1f0d9b42fe073e3906bcd84e5cd8e7084e71b986d3685b93cd86cc8f1ce19cd8d9b0d0e656cd8d89aae6508d9b15b54d6a292
  decide +kernel

theorem pass_lrrllrr : high.l.r.r.l.l.r.r.ok :=
  Task.join high.l.r.r.l.l.r.r pass_lrrllrrl pass_lrrllrrr

theorem pass_lrrllr : high.l.r.r.l.l.r.ok :=
  Task.join high.l.r.r.l.l.r pass_lrrllrl pass_lrrllrr

theorem pass_lrrll : high.l.r.r.l.l.ok :=
  Task.join high.l.r.r.l.l pass_lrrlll pass_lrrllr

theorem pass_lrrlrl : high.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x7b0de51b13d8766c4ecd88f1729dc39c369b10d9c0db1d26ce26ce736c0d789cae50e55b8d8b946e54720
  decide +kernel

theorem pass_lrrlrr : high.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x7cfc07d83ec0f38e4771b86cd803fcf807fb07e7000fb81f9c079c74ed06cda0fd83ec0f363661dc6c6cd80ece2766c46be1ca003c7c8ee36371c0db43a6d9c721b681ee0f3ee03ca771c720f1e7186e81fce07e78079e61ce86e383e63cd0e9b50e9d1b40771b86ce0f38e70dc6c0f2c6d9c7201e371723c794db4e390dc39d1b01b9d1b46ce0f8758eccd0d9cd0d5ca9b035c9ca6e366c36500
  decide +kernel

theorem pass_lrrlr : high.l.r.r.l.r.ok :=
  Task.join high.l.r.r.l.r pass_lrrlrl pass_lrrlrr

theorem pass_lrrl : high.l.r.r.l.ok :=
  Task.join high.l.r.r.l pass_lrrll pass_lrrlr

theorem pass_lrrr : high.l.r.r.r.ok := by
  apply Task.checked _ 0x1f83e71ce03e479b1b380db6711b50d9b46d496bcd84f1a5cd8d9b08f15b62926cab956ca9b144
  decide +kernel

theorem pass_lrr : high.l.r.r.ok :=
  Task.join high.l.r.r pass_lrrl pass_lrrr

theorem pass_lr : high.l.r.ok :=
  Task.join high.l.r pass_lrl pass_lrr

theorem pass_l : high.l.ok :=
  Task.join high.l pass_ll pass_lr

theorem pass_rlll : high.r.l.l.l.ok := by
  apply Task.checked _ 0x1ff60fb01ec4f623b362766c40fe863d89c7669300d9d8ec2ec7611ad516cec745d8a29b36366c2d9b1b344d9d8d9b0bb1b3611d8ad366c56b4a16cec6b45c8d6a88cb66c65b34a6cd2b5144
  decide +kernel

theorem pass_rllrll : high.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_rllrlrll : high.r.l.l.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1ce70d9b0b66c6cd84e9d1ff07d80fa4e07cc7603ec1f60766c6cd83b3636680d3ec760e1cceb4c611d8d9b0bb1b3613a674c6cd85b36366885b3b1b36176366c23b1ad1763a26cd32d9c6c4236762b456b4a6cd8ad694d9b15aa8ad42
  decide +kernel

theorem pass_rllrlrlrl : high.r.l.l.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_rllrlrlrrl : high.r.l.l.r.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x6cec57628ad9d8aec514d9b15b3629b362b66c515b362b66c5366c56cd8a28
  decide +kernel

theorem pass_rllrlrlrrrl : high.r.l.l.r.l.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x7e0fa0ff9f6001e366b41fe701f3e0f6687b180ff80f1e4766c4eb4803b1ab503f83ec0738ecd89d9b105fb07d80e6766c4f209ecd83dc366c0f38e74366c1e71d31b3603b362766c46c2ecd8d9b0766c6cd81d9b1b360ecd8d9b01d9a4e8d842f1e47f307d81f1f360f8d9b01d33a60f8e3cd8c766c4366c0366b463fec1ecd803fb1ad0f6201f60fb03ccea98d9b0766c6cd806cd487ec1f40d9cc2f386cd84ecd8d9b0766c6b41d9b1b360ecd8d681b361766c63ad88ecd89d690d9b084
  decide +kernel

theorem pass_rllrlrlrrrr : high.r.l.l.r.l.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x799cc2f386cd84
  decide +kernel

theorem pass_rllrlrlrrr : high.r.l.l.r.l.r.l.r.r.r.ok :=
  Task.join high.r.l.l.r.l.r.l.r.r.r pass_rllrlrlrrrl pass_rllrlrlrrrr

theorem pass_rllrlrlrr : high.r.l.l.r.l.r.l.r.r.ok :=
  Task.join high.r.l.l.r.l.r.l.r.r pass_rllrlrlrrl pass_rllrlrlrrr

theorem pass_rllrlrlr : high.r.l.l.r.l.r.l.r.ok :=
  Task.join high.r.l.l.r.l.r.l.r pass_rllrlrlrl pass_rllrlrlrr

theorem pass_rllrlrl : high.r.l.l.r.l.r.l.ok :=
  Task.join high.r.l.l.r.l.r.l pass_rllrlrll pass_rllrlrlr

theorem pass_rllrlrr : high.r.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x6cf617b08d9d8aec50b67b0bc7611b3b15d284
  decide +kernel

theorem pass_rllrlr : high.r.l.l.r.l.r.ok :=
  Task.join high.r.l.l.r.l.r pass_rllrlrl pass_rllrlrr

theorem pass_rllrl : high.r.l.l.r.l.ok :=
  Task.join high.r.l.l.r.l pass_rllrll pass_rllrlr

theorem pass_rllrr : high.r.l.l.r.r.ok := by
  apply Task.checked _ 0x7fd83ec06e360fec1f603d89ec4766c4ece200
  decide +kernel

theorem pass_rllr : high.r.l.l.r.ok :=
  Task.join high.r.l.l.r pass_rllrl pass_rllrr

theorem pass_rll : high.r.l.l.ok :=
  Task.join high.r.l.l pass_rlll pass_rllr

theorem pass_rlr : high.r.l.r.ok := by
  apply Task.checked _ 0x766c4ecd88
  decide +kernel

theorem pass_rl : high.r.l.ok :=
  Task.join high.r.l pass_rll pass_rlr

theorem pass_rr : high.r.r.ok := by
  apply Task.checked _ 0x766c4ecd88f9ec41e6c2ecd84e6c6d35a1738d8d69ad94227ee1c8f9f80d9b00ee1b35d8a17398d9d8aec509ce3d85d9b08e6c56cda29b362b69b65142f9c19dc738279f831ec2f38d842fd83d9b407c73833ce3d89d9b106a3f83e6c07c4ecd88d85f83e6c0f66c1f386cd80ecd89d9b11b0846cd7628ad9d8aec514e6c56cd8a6cd8ad9b1456cd8ad9b14d9b15b3628a110
  decide +kernel

theorem pass_r : high.r.ok :=
  Task.join high.r pass_rl pass_rr

theorem pass_root : high.ok :=
  Task.join high pass_l pass_r
