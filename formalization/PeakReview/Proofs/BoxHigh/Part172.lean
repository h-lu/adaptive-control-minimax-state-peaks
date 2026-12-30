module

public import PeakReview.Proofs.BoxHigh.Part171

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7780 leaves, numbered 1332362 through 1340141 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrllrrrrrllllrrlrlrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.l.r.r.l.r.l.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x78f0ee39b06e366c6c873c356a39a6a61e69a3c66c3669ac0df1e07c70d9b2c1bb43ac6cd073639a356365a9a35666c35666b1b340dda1cd986e8e6b06b334d6359a6b06cd58d6636668d99b1ad0d65b20
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrllllrrlrlrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.l.r.r.l.r.l.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x6e3e3c1b66c73360756a39a73461f1e0e7336399ac0e6ad4734e68c0fc7c07c783b34e6681fc3c0f8f06e669b3601cd8f1cc3596b239a6b1cd3586c365b2668f1cc78d86b2d91cd358d9b0d5a1b2d933603d87387b0e6c1b4cd358d699a6b0756a399cd18d99a39ab51cd39a31b3343596b20
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrllllrrlrlrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.l.r.r.l.r.l.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.l.r.r.l.r.l.r.l.r.l.r pass_llllrrrrrrllrrllrrrrrllllrrlrlrlrlrl pass_llllrrrrrrllrrllrrrrrllllrrlrlrlrlrr

theorem pass_llllrrrrrrllrrllrrrrrllllrrlrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.l.r.r.l.r.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.l.r.r.l.r.l.r.l.r.l pass_llllrrrrrrllrrllrrrrrllllrrlrlrlrll pass_llllrrrrrrllrrllrrrrrllllrrlrlrlrlr

theorem pass_llllrrrrrrllrrllrrrrrllllrrlrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.l.r.r.l.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1bf9c0e7ce00fc3781b8ec71b476398d9a0379bcce681ce758079b878e703c7c1d8d98d68e9b31ad00f9c1d8e1bcd83b1cc1ad334d6397266c6b06d96c8e69cd8635a668e6cb6473639b0c6b4cd0d56b48734d8e669b0cd65ac91bcd39a0eb4738c39e69a1d63998365b266c6b1b2ccd8d60f1e1b2d91b363668d86ad4cd1e3358d598d99a1ad2d690d99a6c6b34d866b2d64c0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrllllrrlrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.l.r.r.l.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.l.r.r.l.r.l.r.l.r pass_llllrrrrrrllrrllrrrrrllllrrlrlrlrl pass_llllrrrrrrllrrllrrrrrllllrrlrlrlrr

theorem pass_llllrrrrrrllrrllrrrrrllllrrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.l.r.r.l.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.l.r.r.l.r.l.r.l pass_llllrrrrrrllrrllrrrrrllllrrlrlrll pass_llllrrrrrrllrrllrrrrrllllrrlrlrlr

theorem pass_llllrrrrrrllrrllrrrrrllllrrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.l.r.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x7cf03cf07b340fe1f807c7c0db368f1c6d00d73455f0f18f7076383d2a3726a7b239cc4da5a135734d175483d9a1cd39b09cd39b0bb93511b99b711dc3cd39b03ad1ce303c73ae681f0f1e69cd01b8abc6e1d51b34e69ac26ad4b40e6e1f0e706cab6669ac1e364d68eb46cc6cd0ea81f64a950f64734e709cb4b91b669b3439b1e361ab50e5c99b30754769a2ada69b4d19ab649ad08
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrllllrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.l.r.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.l.r.r.l.r.l.r pass_llllrrrrrrllrrllrrrrrllllrrlrlrl pass_llllrrrrrrllrrllrrrrrllllrrlrlrr

theorem pass_llllrrrrrrllrrllrrrrrllllrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.l.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.l.r.r.l.r.l pass_llllrrrrrrllrrllrrrrrllllrrlrll pass_llllrrrrrrllrrllrrrrrllllrrlrlr

theorem pass_llllrrrrrrllrrllrrrrrllllrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.l.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x6e2cb99d4734e6c2734e68ba90bd4a93aa539e1cd3639a6c1e39a371cd0d56b21cd3668cd5b247c3e0e69ac734d839c7347638e686b2d643669b3466cb53072ad969a1ccd358d99a6b0b55ac93536669ac6d334d61b1acb5931b3426b4d35a68ba90
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrllllrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.l.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x7ee07f1e00e75c336b9a23e3e06d9a78cda06d9a6cd0f1b1e361d4039d8cda3b1b56a1b3607cf03b1e0fc781d8db035c9572e4cd5a935a03cdf1ce039bcd8f1b0078f0fc39b81b8ec6c6cd1da3718d99a06e369a6d343c6c78da1acb59079b87c3c703c7c1d68e718d99a3ad1ce31b3340f1f06d34da686e368e71b43596b201cf0ed1cd5a873361e5c8f1e1ab50d99b037c781d8e6c1bcd8f1b03cb91e3c36072e4cd5a98d68d96c99ab531ad00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrllllrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.l.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.l.r.r.l.r.r pass_llllrrrrrrllrrllrrrrrllllrrlrrl pass_llllrrrrrrllrrllrrrrrllllrrlrrr

theorem pass_llllrrrrrrllrrllrrrrrllllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.l.r.r.l.r pass_llllrrrrrrllrrllrrrrrllllrrlrl pass_llllrrrrrrllrrllrrrrrllllrrlrr

theorem pass_llllrrrrrrllrrllrrrrrllllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.l.r.r.l pass_llllrrrrrrllrrllrrrrrllllrrll pass_llllrrrrrrllrrllrrrrrllllrrlr

theorem pass_llllrrrrrrllrrllrrrrrllllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1e8dc4dc5d23ccdc1ccee4e506ced350e69f0f1842ea55cd3e1e30bba4e944ee93a5144e95734f1cc2ed3513b2514
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrllllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.l.r.r pass_llllrrrrrrllrrllrrrrrllllrrl pass_llllrrrrrrllrrllrrrrrllllrrr

theorem pass_llllrrrrrrllrrllrrrrrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.l.r pass_llllrrrrrrllrrllrrrrrllllrl pass_llllrrrrrrllrrllrrrrrllllrr

theorem pass_llllrrrrrrllrrllrrrrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.l pass_llllrrrrrrllrrllrrrrrlllll pass_llllrrrrrrllrrllrrrrrllllr

theorem pass_llllrrrrrrllrrllrrrrrlllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrlrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x72ad5ad459b528b93a94dc9b8b1e37139e16d4871b5272b4d69b35166d4b0b91da6cd0f1b870f1cdc1b5a1ad3672c23b37236735073639b83572b41cdd0e6e0d966a6b4d60e6c9ab4734d61c0d5cad0da96729b394da6ac2e4d5ab4584da6b1d8e4d99a1c6d5a26ab535a6c2e473635a369b0d5a8d669b24d9a6a69b21c6ae568871ab95a26e568b394d5a966a6b34d61749acd92c2e42
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrlrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x772b454
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrlrllrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.l.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1e568
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrlrllrrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.l.r.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1dd1cd61ce39a0e6e1ce61acd8d635a6c0e6e1e361ad36359a1cd358d9b0d99a837336366878d8e6c3669a873639a3563669a9a0d9a6b1acd1c6ad49ab2d1ab33536683a6b1b34734d61acd3646b4d8d9a386b34d4d35646cd8d9363566359b06ad5a0da6c6cd1ab1b2cd1ab33586accd635a1acd359a1acd358d66c36a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrlrllrrlllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.l.r.r.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x7c7836d436b4d473639383cc6d58734d660e569ab350da7345c9b2c72ccd4d68639a69a6c9acd1acd3586d61ab4d6688e9b31acd1cd8d686b4d8d9a1acd358d66c3586b363668d58d59835cad0da96729ad352e4d584
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrlrllrrlllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.l.r.r.l.l.l.r.r.r.ok := by
  apply Task.checked _ 0x1e6d1e3b1a0f1f606ad5ca0fce06fc701acda539c6da26d392e41d8ce6d23cf06e1b6369a436a0eee0f386ce0dda1d636681be60e6ec0e5c9ad2c6cd35935681cdd839b8366c6b26ccd1b33635a0f31b61cd35874d98d6686ad359b00e95a72b4d5966a2e4dad160d9a7337217526b36d16728b1dc34dc6b48ec7347335836b0e569b2cd44d65a6b1b34d61c6d68870
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrlrllrrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.l.r.r.l.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.l.r.r.l.l.l.r.r pass_llllrrrrrrllrrllrrrrrlllrlrllrrlllrrl pass_llllrrrrrrllrrllrrrrrlllrlrllrrlllrrr

theorem pass_llllrrrrrrllrrllrrrrrlllrlrllrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.l.r.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.l.r.r.l.l.l.r pass_llllrrrrrrllrrllrrrrrlllrlrllrrlllrl pass_llllrrrrrrllrrllrrrrrlllrlrllrrlllrr

theorem pass_llllrrrrrrllrrllrrrrrlllrlrllrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.l.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.l.r.r.l.l.l pass_llllrrrrrrllrrllrrrrrlllrlrllrrllll pass_llllrrrrrrllrrllrrrrrlllrlrllrrlllr

theorem pass_llllrrrrrrllrrllrrrrrlllrlrllrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.l.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x6ce536c9ce2d0b9356d4b39458eda1cf09e3c38da91e69a3c71c399a6c86d472b4d5966a26cd352e4d58d669ac38dab442dcad13a956ad364b93514e9b31acd1cd8d61acd36686b34d6359b0e1acd8d98d58d591ad363668d58d9668d599b06ad5a1ab52cd4d5a6b09b334d68d69b0ea356c90
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrlrllrrllrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.l.r.r.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x7f0f03e3c1b66c6cd037c70798d9ab03c731cd86b36364734d8d9a3561b34d93635661cd8e4d8d598d99b037336366c1e398e6c359a6c873639b0d968d9a6a6873669a8e69c9b0e59a6b06cd3534d98d668d669ac0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrlrllrrllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.l.r.r.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1b8fd83e06ec74735874e39a06e9c73473360f1ce1e3986cd358d6681f1e0e7336366c0d9b36366873639a35603f87c07e1f03738e68e66c07e3c0f8f06d9b1b2078e70f1ce0d99b1ad1ad360e9b31acd1cd3586b34d90e6c6b46d361b34d46b36364d83c6c7361b34d46cd8d98d586cd3534d980
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrlrllrrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.l.r.r.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.l.r.r.l.l.r.r.l pass_llllrrrrrrllrrllrrrrrlllrlrllrrllrrll pass_llllrrrrrrllrrllrrrrrlllrlrllrrllrrlr

theorem pass_llllrrrrrrllrrllrrrrrlllrlrllrrllrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.l.r.r.l.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x77c781f1e0e6b4d41bcd0ecd1b340df8f01cdd81cda8da7344e6c73471b2366ac72d31accd40e6f3073741b3658e69a68d666b0d9a6b1acd07c70dab0e6c6b30ec6cc6ccd835969ac6b4d80eec3a6cc39c7341cdd0e6e0d99ac6cd1b34d607370f1cc359a6b1acd839ac6b4734d86b34d40da7345c9b4b1b34d4cd9356866d49aad668a6b34d6359b0da8d5a6a4d9666a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrlrllrrllrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.l.r.r.l.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1f8f03e3c1df1b41d68dc6c1bac3a6cc03f1f01f87c0dce39b0e71b4039bcd8e6c0739e69a078f0ea35a6cd13669b345d48f1e1ab1b34d4c6accd41dc7360dc6d439e1ad3647363668e0f36391e38d5878cd8d598355b2cd41e5c8e786ad43666cc3ac73346ccd60d56b4d0e5a99ab26b46ccd8d6861e39d0f1d383669ac6b346b34d60eb1b31b3361cd635a1ad36366839ac6cd1cd3586b34d91ad363668d580
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrrrlllrlrllrrllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.l.r.r.l.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.r.r.l.l.l.r.l.r.l.l.r.r.l.l.r.r.r.l pass_llllrrrrrrllrrllrrrrrlllrlrllrrllrrrll pass_llllrrrrrrllrrllrrrrrlllrlrllrrllrrrlr
