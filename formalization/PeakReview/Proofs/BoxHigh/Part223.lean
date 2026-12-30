module

public import PeakReview.Proofs.BoxHigh.Part222

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7529 leaves, numbered 1726967 through 1734495 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrrlrrrrrlrrl : high.l.l.r.r.l.r.r.r.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1b36366394d9b1b31b323956cca355aa7634bb1a42d9b1b31b326cd8d98d991b32b6651aad53b1a5d8d884ec6cc5d8d989aad646ab54d685d8d98bb1b313596b2355aa6b508
  decide +kernel

theorem pass_llrrlrrrrrlrrrl : high.l.l.r.r.l.r.r.r.r.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1d9b1a3b36390ea750d9b0d9b1b30ecd8d91d9b1b30753a86e361b363660d9b1b26cc9b36366366436669a9b334d4763662ec6cd84353b363661d9b1b30753a873a361b363661d9b1b30ecd8d983ca7543a9d46c366c6cc1b363663664d9b1b31b286ce34d4d9b1a6a3b1b36176366c21a8
  decide +kernel

theorem pass_llrrlrrrrrlrrrrll : high.l.l.r.r.l.r.r.r.r.r.l.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x6b32d53562
  decide +kernel

theorem pass_llrrlrrrrrlrrrrlrl : high.l.l.r.r.l.r.r.r.r.r.l.r.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x7d83ec0ecd8d98766c6cc0ecd8d1d9b1a1d4ea0d656a9b1b60fb07d81d9b1b30ecd8d981d9b1a3b36390ea7506ab54d8db03b29d991b1b361b36347664ecc8d8d9b0d9b1a0
  decide +kernel

theorem pass_llrrlrrrrrlrrrrlrrl : high.l.l.r.r.l.r.r.r.r.r.l.r.r.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1f9c0fce03e68f343a9d0e9c6c1f31e61d3a1ccd80f38d8d9b0766c6cd81d9c68ecd8d035996b26ad1b316b2d53636626cad51aad4d83f381f607cc71d31b360f38d8d9b01d9b1b360ecd8d9b03b3634766c681ab53634b56669355a8d5a6c0
  decide +kernel

theorem pass_llrrlrrrrrlrrrrlrrrl : high.l.l.r.r.l.r.r.r.r.r.l.r.r.r.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1fd83ec03d86ab536347b0d599a1ce3a74366c3539c731b361a1b36366c34d9b1b3618d9b1b316cd8d9886a7b0d998f61ac366c6cd869b36366c30d9b1b3616cd8d9b09b3634b66690d1b36366c2d9b1b344d99a5b3348d665ac9ab0b66c6cc5b3636626b32d646ab53611b34d2d99a4d56a35698b66696cc9ab46cc4d99a5b320
  decide +kernel

theorem pass_llrrlrrrrrlrrrrlrrrrll : high.l.l.r.r.l.r.r.r.r.r.l.r.r.r.r.l.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1b363662d9b1b3136665b32355aa6c2d9b1b316cd8d89acb546ad4d84d5a69a5b3348
  decide +kernel

theorem pass_llrrlrrrrrlrrrrlrrrrlr : high.l.l.r.r.l.r.r.r.r.r.l.r.r.r.r.l.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1f9c3ce035e272d51ab5360fe1c1cd2d9a4d56a356983d8db07b1b607669a3b3341d663ac3a706ccd1ec6d0f360eccd1d9983ac751b0d99a0e71d3a1ce361ac738e9c366c351b36366c3366c6cd8436663e706ccd2d664d5a8d987ce0d65aa6c6cc1e6c3ce0ecc7583a9d1b0d663cc71d4ea1d3a361ac1b39c366c35366c6cd868d9b1b3616cd8d9886cc3a9d1b1b361a74e8d8d9b0d1b363662d9b1b311b3634b6669355aa1a74cd8d9b0d366c6cd84d9b1ac5b36348d99a5b3326ad430
  decide +kernel

theorem pass_llrrlrrrrrlrrrrlrrrrl : high.l.l.r.r.l.r.r.r.r.r.l.r.r.r.r.l.r.r.r.r.l.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.l.r.r.r.r.l.r.r.r.r.l pass_llrrlrrrrrlrrrrlrrrrll pass_llrrlrrrrrlrrrrlrrrrlr

theorem pass_llrrlrrrrrlrrrrlrrrrr : high.l.l.r.r.l.r.r.r.r.r.l.r.r.r.r.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x7f60fb00
  decide +kernel

theorem pass_llrrlrrrrrlrrrrlrrrr : high.l.l.r.r.l.r.r.r.r.r.l.r.r.r.r.l.r.r.r.r.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.l.r.r.r.r.l.r.r.r.r pass_llrrlrrrrrlrrrrlrrrrl pass_llrrlrrrrrlrrrrlrrrrr

theorem pass_llrrlrrrrrlrrrrlrrr : high.l.l.r.r.l.r.r.r.r.r.l.r.r.r.r.l.r.r.r.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.l.r.r.r.r.l.r.r.r pass_llrrlrrrrrlrrrrlrrrl pass_llrrlrrrrrlrrrrlrrrr

theorem pass_llrrlrrrrrlrrrrlrr : high.l.l.r.r.l.r.r.r.r.r.l.r.r.r.r.l.r.r.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.l.r.r.r.r.l.r.r pass_llrrlrrrrrlrrrrlrrl pass_llrrlrrrrrlrrrrlrrr

theorem pass_llrrlrrrrrlrrrrlr : high.l.l.r.r.l.r.r.r.r.r.l.r.r.r.r.l.r.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.l.r.r.r.r.l.r pass_llrrlrrrrrlrrrrlrl pass_llrrlrrrrrlrrrrlrr

theorem pass_llrrlrrrrrlrrrrl : high.l.l.r.r.l.r.r.r.r.r.l.r.r.r.r.l.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.l.r.r.r.r.l pass_llrrlrrrrrlrrrrll pass_llrrlrrrrrlrrrrlr

theorem pass_llrrlrrrrrlrrrrrl : high.l.l.r.r.l.r.r.r.r.r.l.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x6cd8d2d99a4d56a2
  decide +kernel

theorem pass_llrrlrrrrrlrrrrrrl : high.l.l.r.r.l.r.r.r.r.r.l.r.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1f60fb03b3634766c6cc0ec9d986c355aa71b60fb07d81d9b1b30ecd8d981d9a3b38d0e741cab654d8db03a9d46c6cd86cd8d1d4f28d8d9b0d9b1a0
  decide +kernel

theorem pass_llrrlrrrrrlrrrrrrrl : high.l.l.r.r.l.r.r.r.r.r.l.r.r.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x7e703f380f93cc370d9b07e347b1a1d3a86cd80ecd8d98766c6cd81d993b3303b1a5b36349aad51b316d34d2d6669355aa36626ab546d360fce07e701f6347b1b0753a86cd83ec68f343a9d439d1b01dc6c6cd83ce36366c0eccd1d99a06ccd2d99a4d5a8d698b66696ccc9ab51b313655b328d5aa6c0
  decide +kernel

theorem pass_llrrlrrrrrlrrrrrrrrlll : high.l.l.r.r.l.r.r.r.r.r.l.r.r.r.r.r.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1b36366c2d9b1b361366696ccd23596b26c34d9b1b345b3636626ccd2d99a46b2d53618d5a9b1a5ab536348
  decide +kernel

theorem pass_llrrlrrrrrlrrrrrrrrllr : high.l.l.r.r.l.r.r.r.r.r.l.r.r.r.r.r.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1f83d9b03dc1d8d9878e7873a8366c6b03b8738d86ccd1be0f1e60e9d1b0d99a1ce36366c34e9d1b1b361a0d6a6c68f9f4076369b07e70f380d9ae46b536073e1f303cd1e668753a0da6c68fb07b3607b1ac3b36341d99a3b330e9d06b534d0738ecc7583a71b0d998e71d63a8738d86b30e9c6c6cd869b36366c341accd0e6e1b361ac73c39d0d9b0d61b36366c3366c6cd846cd8d98b66c6cc4d996b21a9e63ac3a70d9b0d4eb1d46c6cd86a366c6cd16cd8d988d9b1ac5b363626b2d50d0
  decide +kernel

theorem pass_llrrlrrrrrlrrrrrrrrll : high.l.l.r.r.l.r.r.r.r.r.l.r.r.r.r.r.r.r.r.l.l.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.l.r.r.r.r.r.r.r.r.l.l pass_llrrlrrrrrlrrrrrrrrlll pass_llrrlrrrrrlrrrrrrrrllr

theorem pass_llrrlrrrrrlrrrrrrrrlr : high.l.l.r.r.l.r.r.r.r.r.l.r.r.r.r.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x7f60fb00
  decide +kernel

theorem pass_llrrlrrrrrlrrrrrrrrl : high.l.l.r.r.l.r.r.r.r.r.l.r.r.r.r.r.r.r.r.l.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.l.r.r.r.r.r.r.r.r.l pass_llrrlrrrrrlrrrrrrrrll pass_llrrlrrrrrlrrrrrrrrlr

theorem pass_llrrlrrrrrlrrrrrrrrr : high.l.l.r.r.l.r.r.r.r.r.l.r.r.r.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x7f60fb00f1cf0f8679b0d06cd8d987e1f303d873476730e66876366c35366c6cd86a0da6c6c1cdc3e19e366c343c6cc5b3636626cab6650d4f361cc78d9b0d98736366c34d9b1b361a1b363662d9b1b3135996cc86a1e366c34e6c6cd868d99a5b3348d56a9b0cd9b1b361a6cd8d9b0c6ccd2d99a46cad94d868d5aa6696ab54cd20
  decide +kernel

theorem pass_llrrlrrrrrlrrrrrrrr : high.l.l.r.r.l.r.r.r.r.r.l.r.r.r.r.r.r.r.r.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.l.r.r.r.r.r.r.r.r pass_llrrlrrrrrlrrrrrrrrl pass_llrrlrrrrrlrrrrrrrrr

theorem pass_llrrlrrrrrlrrrrrrr : high.l.l.r.r.l.r.r.r.r.r.l.r.r.r.r.r.r.r.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.l.r.r.r.r.r.r.r pass_llrrlrrrrrlrrrrrrrl pass_llrrlrrrrrlrrrrrrrr

theorem pass_llrrlrrrrrlrrrrrr : high.l.l.r.r.l.r.r.r.r.r.l.r.r.r.r.r.r.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.l.r.r.r.r.r.r pass_llrrlrrrrrlrrrrrrl pass_llrrlrrrrrlrrrrrrr

theorem pass_llrrlrrrrrlrrrrr : high.l.l.r.r.l.r.r.r.r.r.l.r.r.r.r.r.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.l.r.r.r.r.r pass_llrrlrrrrrlrrrrrl pass_llrrlrrrrrlrrrrrr

theorem pass_llrrlrrrrrlrrrr : high.l.l.r.r.l.r.r.r.r.r.l.r.r.r.r.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.l.r.r.r.r pass_llrrlrrrrrlrrrrl pass_llrrlrrrrrlrrrrr

theorem pass_llrrlrrrrrlrrr : high.l.l.r.r.l.r.r.r.r.r.l.r.r.r.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.l.r.r.r pass_llrrlrrrrrlrrrl pass_llrrlrrrrrlrrrr

theorem pass_llrrlrrrrrlrr : high.l.l.r.r.l.r.r.r.r.r.l.r.r.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.l.r.r pass_llrrlrrrrrlrrl pass_llrrlrrrrrlrrr

theorem pass_llrrlrrrrrlr : high.l.l.r.r.l.r.r.r.r.r.l.r.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.l.r pass_llrrlrrrrrlrl pass_llrrlrrrrrlrr

theorem pass_llrrlrrrrrl : high.l.l.r.r.l.r.r.r.r.r.l.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.l pass_llrrlrrrrrll pass_llrrlrrrrrlr

theorem pass_llrrlrrrrrrll : high.l.l.r.r.l.r.r.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llrrlrrrrrrlrl : high.l.l.r.r.l.r.r.r.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1d9ec2f611b3560ecf45a30ecd8d9b0b66c6cd84d9b1b316cd8d88d568766c6b16cd8c9b332d6518366c2ecd6275475a56a6ab513a1b3613accb593562755a9a4738f2790e71b0d4d9ce1ccd86a1d8d9b0bb1b361366c696cd8d217593a36731b361a6cd8d9b0c3b1b36176366c26cd8d2d9a6908
  decide +kernel

theorem pass_llrrlrrrrrrlrrll : high.l.l.r.r.l.r.r.r.r.r.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1ecd34b599355a8d661d56a69a1f3870e71d4e83598f31b361a1d8d9b0d4ec6cd86399b1b3616cd8d9b083d58e8ec6cd8676366c23b1b3617635b09b363662d9a6903d663a8e98d9b0ce99b1b361366c6cd85b363662366c6cc5b34d26b32d50766c6cd85b3636626cd34b591accb54d503b36366c2d9b1b313669a5acc8d665aa6ac1d9a696b326ab51ab307b0d56a69a3d86b3034
  decide +kernel

theorem pass_llrrlrrrrrrlrrlrl : high.l.l.r.r.l.r.r.r.r.r.r.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x1ab32b53656a2
  decide +kernel

theorem pass_llrrlrrrrrrlrrlrrl : high.l.l.r.r.l.r.r.r.r.r.r.l.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x7b363668766c6cc1d99a3b30753a361ac769a3b343a9d0e99b0d1d3a36366c2d9b1b3611b36366c2d9b1b344d9b1a5b33483d8e398d9b0ce66c6cd84d9b1b3616cd8d988d9b1b316cd349accb540fe1f01b35a3662d9b1ac4d99a5ac8d56a6c1f383669a5acc9aad46acc0
  decide +kernel

theorem pass_llrrlrrrrrrlrrlrrrll : high.l.l.r.r.l.r.r.r.r.r.r.l.r.r.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x7b36366c1d9b1b360766c6cc3b34d076668eb30e9d06b31d9b1b30ecd343acc750ea746c351d98ea3a6366b0d3a66c6cd847336366c2d9b1b361366b46cc5b34d20
  decide +kernel

theorem pass_llrrlrrrrrrlrrlrrrlr : high.l.l.r.r.l.r.r.r.r.r.r.l.r.r.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x7f60f66c0f363661d9b1a0ecd347598753a07d8d9a1d9b1ac1d99a3ac1d63a3607acc751d31b360f4e36366c0799b1b360ecd8d9b03b363661d9b1a06cccb593563587ad347661d4e874cd83d38d8d9b03b36366c1d9b1b340ecd8d9a1d9b1ac1d99a3ac0d5a69a1d9ccb991ad3583b35a3660ead4d3476660eb31d47b0d3c43598ecd8d61d99a1d63a1d38f1686a1d9a68eb30ea74399b0d3ac746c6cd868d9b6362d9a4732d35685b39968d69a20
  decide +kernel

theorem pass_llrrlrrrrrrlrrlrrrl : high.l.l.r.r.l.r.r.r.r.r.r.l.r.r.l.r.r.r.l.ok :=
  Task.join high.l.l.r.r.l.r.r.r.r.r.r.l.r.r.l.r.r.r.l pass_llrrlrrrrrrlrrlrrrll pass_llrrlrrrrrrlrrlrrrlr
