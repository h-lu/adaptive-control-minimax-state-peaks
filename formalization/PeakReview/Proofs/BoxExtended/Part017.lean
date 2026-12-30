module

public import PeakReview.Proofs.BoxExtended.Part016

/-! Appendix B, extended tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7434 leaves, numbered 131889 through 139322 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.ExtendedProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllllrrrrlr : extended.l.l.l.l.l.l.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x79c2dac6e5cc1cd99b0e78e4f38366c0738f1f203a6b6707e13e16d8db0f1b601ae70d9b86b983973635b0f1ce06d8da3c6f0369c6d8db007c8fe10df0b71b06f25cd8d9e0f1c806ce363671b0e6e1b36c1e39b81ba36d83746da06d368db1b60db1b474e80d9b1b1ad8d86b9b0d6cc366e1ae6c0d6d1b51b5a36b0369c6d36874e3a700e9ccd87c6d84ec6d878f074e8e74072d366c6c39c6cdc16da36d0f1e06da36c36c6d83a71d3800
  decide +kernel

theorem pass_llllllrrrrl : extended.l.l.l.l.l.l.r.r.r.r.l.ok :=
  Task.join extended.l.l.l.l.l.l.r.r.r.r.l pass_llllllrrrrll pass_llllllrrrrlr

theorem pass_llllllrrrrrl : extended.l.l.l.l.l.l.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x7c5e24e71be366e0f80de5f227901e706b9c373c1b9c1b3c760d9cec03bc4dc8d76c26bb10378f079c1ce3a743c74e81e3ae70366c6d3671b36039e8738e6d980db1b671ce06cd8d99ce36366c0763738e70366c6cd9b1b36006cd8f339c1766d1b4db809f30bcb6e1b7011d9c6b60bad35b836c13ce366c175b86dc1b4d682037c73b07c07cbb13c81f384e71cf05b8dae439b1b3666ce039c6cdd00e9cbe44bcb9c176e1b9c1adc36ec0272f64400
  decide +kernel

theorem pass_llllllrrrrrr : extended.l.l.l.l.l.l.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1e786e3704e71ba37c6079c1b363731e3371b80d6c6cd86dc3e0e6e1b7039d1ce873a39c0371bc87358fc26f0b9d1c00
  decide +kernel

theorem pass_llllllrrrrr : extended.l.l.l.l.l.l.r.r.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.r.r.r.r pass_llllllrrrrrl pass_llllllrrrrrr

theorem pass_llllllrrrr : extended.l.l.l.l.l.l.r.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.r.r.r pass_llllllrrrrl pass_llllllrrrrr

theorem pass_llllllrrr : extended.l.l.l.l.l.l.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.r.r pass_llllllrrrl pass_llllllrrrr

theorem pass_llllllrr : extended.l.l.l.l.l.l.r.r.ok :=
  Task.join extended.l.l.l.l.l.l.r.r pass_llllllrrl pass_llllllrrr

theorem pass_llllllr : extended.l.l.l.l.l.l.r.ok :=
  Task.join extended.l.l.l.l.l.l.r pass_llllllrl pass_llllllrr

theorem pass_llllll : extended.l.l.l.l.l.l.ok :=
  Task.join extended.l.l.l.l.l.l pass_lllllll pass_llllllr

theorem pass_lllllrl : extended.l.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1d9b0bb3613b3616ce57629caec508dd98bb310e55b8cb946ad9c725ca855b68dcb43d0b9d45372678b93e177421d6a85ab356a8a3969e2e474af31721ab54eaa16ad4da8a770bb13b8e6c1c7a6b50c3b4c5d89d9b46da0bab5310e55b2b51b2ad9d150b56a9ab5142a72ab956a9ba5a38d5aa98ba99475150
  decide +kernel

theorem pass_lllllrrllll : extended.l.l.l.l.l.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x6cd3a66c335b49a6d386ab5a9a1a35c5a8d69b1ccd8dc99ce0e61b34d6668355ad25574e34d55b3234d65ac94d50dcad24d55ab25572cb5a9a356a3a4d49d544
  decide +kernel

theorem pass_lllllrrlllrll : extended.l.l.l.l.l.r.r.l.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1aae99729aa2
  decide +kernel

theorem pass_lllllrrlllrlrl : extended.l.l.l.l.l.r.r.l.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1e4b4db45b37438791b9722d5ad35130baa4cdb968ac953671b1ce8dc365b27338e71c06b71c9b8d987a5072e4da3635c9ad1d3a1aab999a0d6ad9a21cb6396cdd0d9e0db1b6035b8dc366c3a5a78b903666c6ae666a6b3606b59a6cc6ad40792d35db12f493cb1d1d58c38791ad5b24e81ba2e5353d33619b3355acd0c78cd43d6a4aa1e4b4ecc5d238ead4aa472d35a3356935354d9b19ac6b46ac36c8ea9356a50
  decide +kernel

theorem pass_lllllrrlllrlrrll : extended.l.l.l.l.l.r.r.l.l.l.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1b4cdc6c6ce3706c365cb35a30d6cd98e1ad6b183666cd8dc1d1ad363635986ad5a3351b4cd9b1b1b83699a8399cc72da60da6d1b1ad319aa6d36368d9c353a6586acb5a6686ad530
  decide +kernel

theorem pass_lllllrrlllrlrrlr : extended.l.l.l.l.l.r.r.l.l.l.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x6b66399b39c360d6ce1ccd9cc6c0da71b636e3701ccdc6c368d9b1b1ccd9a9ce01b38da6e60da67336373300e71cd86b935c8dc9b40d9b986b66c6d81ce36366cd835ad307336c35b370d9b40d9b1b61b366c1ad7346ad406b71b1ad35a0e8d6ad9356a18d6e370da6d07661ae6731ab50e81adb139635b6272d43745a9aa6d8ce9936580
  decide +kernel

theorem pass_lllllrrlllrlrrl : extended.l.l.l.l.l.r.r.l.l.l.r.l.r.r.l.ok :=
  Task.join extended.l.l.l.l.l.r.r.l.l.l.r.l.r.r.l pass_lllllrrlllrlrrll pass_lllllrrlllrlrrlr

theorem pass_lllllrrlllrlrrr : extended.l.l.l.l.l.r.r.l.l.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1cb6636c6738e70d8396ce1b4ce71ce1b0371c72e707370db43b836d16e21b98e366c6cd9b80d9c739c36e06e706d3636371b86ad668039b1d2e9ad03673c1d91b339c6d0e86cdb383ce360dc71cce673076981e4ad6cda385ad5a921ad6a6a3aa8366e37071b636c35a6b43706cd8d65d30cd5a991adc70e371b86cd366c1b60d73319aad3a886cd6371ac372d0e4f294ea95366c738738d8dc6c1ae872d3968e3a46cb9356a2d41ae989b32cd3699a668da88
  decide +kernel

theorem pass_lllllrrlllrlrr : extended.l.l.l.l.l.r.r.l.l.l.r.l.r.r.ok :=
  Task.join extended.l.l.l.l.l.r.r.l.l.l.r.l.r.r pass_lllllrrlllrlrrl pass_lllllrrlllrlrrr

theorem pass_lllllrrlllrlr : extended.l.l.l.l.l.r.r.l.l.l.r.l.r.ok :=
  Task.join extended.l.l.l.l.l.r.r.l.l.l.r.l.r pass_lllllrrlllrlrl pass_lllllrrlllrlrr

theorem pass_lllllrrlllrl : extended.l.l.l.l.l.r.r.l.l.l.r.l.ok :=
  Task.join extended.l.l.l.l.l.r.r.l.l.l.r.l pass_lllllrrlllrll pass_lllllrrlllrlr

theorem pass_lllllrrlllrrl : extended.l.l.l.l.l.r.r.l.l.l.r.r.l.ok := by
  apply Task.checked _ 0x6b4ce573356b351e5835c8d74c741d1aae5a6a3b287a58ce47a58ba4e9435e335350
  decide +kernel

theorem pass_lllllrrlllrrrlll : extended.l.l.l.l.l.r.r.l.l.l.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1e63c8e6365c69acd6a3671ad838e91aad6cd14758f0e716b8d86e83b19ccb5a340dd69836d8d6c39c1d1ce3639d1a738d0dd0765c8ce5a6687336e34d8750e66cc1b4e74730baa4e53a953c71b1b8d86c6b2e626ccea46ad4cb06ba708
  decide +kernel

theorem pass_lllllrrlllrrrllrl : extended.l.l.l.l.l.r.r.l.l.l.r.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1b6e1c3a399b8e70e6e06e9ad874dc80db636c39c1d1ce363c71e3a1ce39c0d6b4d68f27900e66dc63ce21ccdcf0d879c40db916e35b1ad8272d9acf88e5a611b39d1ce82e66b4d6870e5bb15921b9363399ce1ccf1c1d8f306cdd1ab036673b7035cbb03676c1ad439e711bce398dc6c073ce23756a037b13c8f4980e71ce1b8dc1b1cbb86397a30f31d0d6d4d81b33666a6b1ce36358764035c9ae474e872ba52e99719ad3535f30c6b43a26aaea940
  decide +kernel

theorem pass_lllllrrlllrrrllrr : extended.l.l.l.l.l.r.r.l.l.l.r.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x6e63730e70d9969ce71ce0b74e8473338d369ce39c16d8879c3c39e169adce03b361e1e38b9c35b600d9b35a6b40
  decide +kernel

theorem pass_lllllrrlllrrrllr : extended.l.l.l.l.l.r.r.l.l.l.r.r.r.l.l.r.ok :=
  Task.join extended.l.l.l.l.l.r.r.l.l.l.r.r.r.l.l.r pass_lllllrrlllrrrllrl pass_lllllrrlllrrrllrr

theorem pass_lllllrrlllrrrll : extended.l.l.l.l.l.r.r.l.l.l.r.r.r.l.l.ok :=
  Task.join extended.l.l.l.l.l.r.r.l.l.l.r.r.r.l.l pass_lllllrrlllrrrlll pass_lllllrrlllrrrllr

theorem pass_lllllrrlllrrrlr : extended.l.l.l.l.l.r.r.l.l.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x6b63c66e30d78c6bbc39d07039b395ca0e670d7c1cb4738bd0ed16c86db703cc39c761b66cd603d1c6cd9c6cd81e674e81cd9c371b83cb90f471ab5901bc97921ad2d726b423c672ec31e2d51af3a3a7418d7a5d30c1ae578a61b26b536c6b438d3ca53aa54e9d1b1cb5366c6cd07a1b38d635c6b0e391d334ea8bac943a88
  decide +kernel

theorem pass_lllllrrlllrrrl : extended.l.l.l.l.l.r.r.l.l.l.r.r.r.l.ok :=
  Task.join extended.l.l.l.l.l.r.r.l.l.l.r.r.r.l pass_lllllrrlllrrrll pass_lllllrrlllrrrlr

theorem pass_lllllrrlllrrrr : extended.l.l.l.l.l.r.r.l.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1b3d1e0e639d1ce86b9396e70c35cc7336e38701cd8371b1d3a39c1cc6b6635b630d726e437319e8f0e6b1ad35a0e1b58ba6731d6911cb5d3a3986396ba66c30366c0d9cc6cd6386e8e70dcc6ba61d3a0d9b1b3606cd4da63a747386e63723a741ad3680
  decide +kernel

theorem pass_lllllrrlllrrr : extended.l.l.l.l.l.r.r.l.l.l.r.r.r.ok :=
  Task.join extended.l.l.l.l.l.r.r.l.l.l.r.r.r pass_lllllrrlllrrrl pass_lllllrrlllrrrr

theorem pass_lllllrrlllrr : extended.l.l.l.l.l.r.r.l.l.l.r.r.ok :=
  Task.join extended.l.l.l.l.l.r.r.l.l.l.r.r pass_lllllrrlllrrl pass_lllllrrlllrrr

theorem pass_lllllrrlllr : extended.l.l.l.l.l.r.r.l.l.l.r.ok :=
  Task.join extended.l.l.l.l.l.r.r.l.l.l.r pass_lllllrrlllrl pass_lllllrrlllrr

theorem pass_lllllrrlll : extended.l.l.l.l.l.r.r.l.l.l.ok :=
  Task.join extended.l.l.l.l.l.r.r.l.l.l pass_lllllrrllll pass_lllllrrlllr

theorem pass_lllllrrllr : extended.l.l.l.l.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1e2dc736c18d9b3a6b419b3a6b4356b2239b867a37439ad874d6cc0e1cdd0e9af11d3c833a6b711ae4e5ce70c1cb539537386738e8c6ba2e941a0e5674a9b35b1ad0b935ce35985d2396adc53574a1c5b954a0da4d9b47199ab54a9b4d6c35ac6e2f1e1c0d69b38e59839d0dad2e5c914e71729ca9b39b83366d87135b1d5175286adb45517954a1b5135d25574cd8d5748cd56b6525254
  decide +kernel

theorem pass_lllllrrll : extended.l.l.l.l.l.r.r.l.l.ok :=
  Task.join extended.l.l.l.l.l.r.r.l.l pass_lllllrrlll pass_lllllrrllr
