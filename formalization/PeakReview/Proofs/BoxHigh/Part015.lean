module

public import PeakReview.Proofs.BoxHigh.Part014

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7927 leaves, numbered 115959 through 123885 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrlrlrrllrrlrrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1f1e0e786ee0ee1ce6c736037c781f1c366cd3500e786f383cf06ce69a839e61d8d9a078e7c6c0de1e36b03673639a1cd8e68d9a6a1cd8e4d58d59a1b35639668d99b00dbc39b81e3c39e61d8d9a1cda366b01e3c39d1d35873636683761d361b8e686ccd8d68d69b00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrrlrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.r.r.r.l.r pass_llllrrrrrrllrlrlrrllrrlrrrrrlrl pass_llllrrrrrrllrlrlrrllrrlrrrrrlrr

theorem pass_llllrrrrrrllrlrlrrllrrlrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.r.r.r.l pass_llllrrrrrrllrlrlrrllrrlrrrrrll pass_llllrrrrrrllrlrlrrllrrlrrrrrlr

theorem pass_llllrrrrrrllrlrlrrllrrlrrrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.r.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1dc39cdc3c73039cd8e6c1b8e6c39a6c6cd03e3c1b366c6cd06cd9a6a39b1c9ab0371cd86e361acd359a1ad358d66c361acd8d935635646cd8d9a3563659a3599b03787361cd358da6c1ce39a39a6c359b21ccd8d9a365a8d9a6a6873639b0d9a6a3669a9ac35669ac1b52cd4d669ac0e6c7361b34d46cd364d586cb34d61cb4d358d6686ccd35a35a6c1ab34d63668d9a6c356a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrrlrrrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.r.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1cf8dc0f8de078f0d69b3603b1b9b1cdc06e6e1cdc0f1f078d35a39a6b4039a7361c6d26ad68b47398dc734356ad0d69acd44d9ab1b34d61c6d483c786b5a1ad36689b36366d0e36a478f8366a6d358366c7339a1b0d9cd1ce39a1ab56872b4d66886ae5683c787336399cd06ce68dc74d0d6b41bc39b0dc7343569acd8359ac6cd361c1e370e6c6cd1cd360dc73473361acd3668366c6cd86cd351acd353606d2cd4d69b25a6ac1ad359a8b4da9635a6c6cd1c6d49ab2d0e0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrrlrrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.r.r.r.r.l.l pass_llllrrrrrrllrlrlrrllrrlrrrrrrlll pass_llllrrrrrrllrlrlrrllrrlrrrrrrllr

theorem pass_llllrrrrrrllrlrlrrllrrlrrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1f1e0e786ec3b1b9b1cd80de781e783678e6371cd0039e1bb0ee1ce6e1e39c0379e07c783678d8d9b0078e7c780dc7378db00e73639ce06f0e6e0d9a6d3581bc39b839a6b1cd358399cd1cd8d61ab5681b3c731b8d839b87361cd358d66839b1cd86cd8d91b363668d58036f0e6e078f0e7c781f1e0dc6e36366c0736e39b036e39a1e38d968078f0e7c781f1c39c6cd350736cd0dac6cd03761d8dcd3906ec3b1cd073c366c6cc39b1cd1b2c39a6a6c6acc399ab1ab346b3600
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrrlrrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.r.r.r.r.l pass_llllrrrrrrllrlrlrrllrrlrrrrrrll pass_llllrrrrrrllrlrlrrllrrlrrrrrrlr

theorem pass_llllrrrrrrllrlrlrrllrrlrrrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.r.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1b3c736f0e6c06ec3b1b9b1cd00e6ee0737c7806de1cdc0f1e1ce39a39a6b03c787336366c1b8da366c359a6a0dcd8e6c1e370d9b1b21e363658d9a6a680e6ee0737606dc7360f1e1b363660f1e1b34d46cd35360dcd34734d586cd3581dc39cd8e6839cd8e4736398d583e31b36586cd3598366c6cd1b2c6ccd4d1ab33586accd636680
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrrlrrrrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.r.r.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x6dc39bb03e3c1b3678d1bc3a681b3761d361b8e6c0e6e878e706b4d63669ac07c7c0e786e39a39c6c0e786e36366c1e398d9b0d66c6c80e6f86dc06de1cdc0f1e1ce39a39b1b3407637370e6c0dcd8e6c1e370e69b1b34073639ba0d5a6b350d9ca7393561c3c726b47363586d46ad5a23c7386e3686cd358d668734d6359b0d6a1b4d8d9a356365980
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrrlrrrrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.r.r.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1ce6f8f01e39f1f00378737607c78366b4d9a0d9b36366d073639b0da83e3e073c366c7339a81cf0dc74d4738e683c7386e39b072b4d69ac00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrrlrrrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.r.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.r.r.r.r.r.l.r pass_llllrrrrrrllrlrlrrllrrlrrrrrrrlrl pass_llllrrrrrrllrlrlrrllrrlrrrrrrrlrr

theorem pass_llllrrrrrrllrlrlrrllrrlrrrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.r.r.r.r.r.l pass_llllrrrrrrllrlrlrrllrrlrrrrrrrll pass_llllrrrrrrllrlrlrrllrrlrrrrrrrlr

theorem pass_llllrrrrrrllrlrlrrllrrlrrrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1e39f1e03c736f0e6e00
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrrlrrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.r.r.r.r.r pass_llllrrrrrrllrlrlrrllrrlrrrrrrrl pass_llllrrrrrrllrlrlrrllrrlrrrrrrrr

theorem pass_llllrrrrrrllrlrlrrllrrlrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.r.r.r.r pass_llllrrrrrrllrlrlrrllrrlrrrrrrl pass_llllrrrrrrllrlrlrrllrrlrrrrrrr

theorem pass_llllrrrrrrllrlrlrrllrrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.r.r.r pass_llllrrrrrrllrlrlrrllrrlrrrrrl pass_llllrrrrrrllrlrlrrllrrlrrrrrr

theorem pass_llllrrrrrrllrlrlrrllrrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.r.r pass_llllrrrrrrllrlrlrrllrrlrrrrl pass_llllrrrrrrllrlrlrrllrrlrrrrr

theorem pass_llllrrrrrrllrlrlrrllrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.r pass_llllrrrrrrllrlrlrrllrrlrrrl pass_llllrrrrrrllrlrlrrllrrlrrrr

theorem pass_llllrrrrrrllrlrlrrllrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.r pass_llllrrrrrrllrlrlrrllrrlrrl pass_llllrrrrrrllrlrlrrllrrlrrr

theorem pass_llllrrrrrrllrlrlrrllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.r pass_llllrrrrrrllrlrlrrllrrlrl pass_llllrrrrrrllrlrlrrllrrlrr

theorem pass_llllrrrrrrllrlrlrrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.l pass_llllrrrrrrllrlrlrrllrrll pass_llllrrrrrrllrlrlrrllrrlr

theorem pass_llllrrrrrrllrlrlrrllrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1e7e1e36a1e8e681f1cd1b0f19b34d35074eb0e9ac0fe1c1e63673636341e8e6d07d0dc37331ccd51acd1b34d0f31b36586cd358734d86ab3536350e6a6b1a6cb1acb34366a6ac6b03d874da1b1acd539668d668d661ad63668d668e69a359a69a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrrrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1b3353558d6359359635a699a8d5668
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrrrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1e3c3761d8e686e8e6c0f1ce86e39b06d63668d66c359b1ac0dc7361b8e686cd8d6359b06cd63668d9a6c359b1b20f1e1ce368da686e39a3668d669a86cd35354d9668399a6cc6b346b363586cd3636686cd358d668d9a6a1acd8d9356356686b34d4d5355a35683b1b346b361b3635a1acd8d6359b06b36358d66c359a6a1acd8d93658d96686b4d8d4d963659a359a1b34d4d8d598d668d669a0d9a6c6c9b2c6cb346b346b34d1acd34d46acd36353560
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.l.l pass_llllrrrrrrllrlrlrrllrrrrllll pass_llllrrrrrrllrlrlrrllrrrrlllr

theorem pass_llllrrrrrrllrlrlrrllrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x6cf70770d9cdc3c7301f8f03e386e366c6a03e1e378dc07b0ec6e6c7206ce6ec1cdc0e6e1cdc1d8da366b0e9ac6cd039b87361d363668e69b07363668e69b0d9a6c6c8371e398d9a1cd8e6c39a6c6c873634d963659a03e1d8db63907b0ec6cd06ce6c7360e6c7361cd3636439b1c9b2c6cb350e66ac72cd1acd06de1cd83c786cd8d90f1a6ccc6cccd50e72c6b346b3439a6b1b26cd31b34cd51ab346b34d03673cc3a6b0e6c6c1ec3a6b43c70e66a9aad1ab46b3078d8d359a63669a69aa0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.l pass_llllrrrrrrllrlrlrrllrrrrlll pass_llllrrrrrrllrlrlrrllrrrrllr

theorem pass_llllrrrrrrllrlrlrrllrrrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x7d83e0f8c7336586cd358735360ec73961cd3561d358d61cb34d6358d643a6b1ac6c9acb1acccd0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrrrrlrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x7378dc0db8e6878e399b1a83b1b9a686d4d6839b87361cd8d6366873635a369a359a6a1cd34d4d53659a1cd3353558d60f1e1b8e68e6686e39a366c3669b1b21b36353658d9668734d5355a35686b36353563659a359a359a0
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrrrrlrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x7c3f03b1ce6ec1ce7406ce6e878e7039b8737076366359b0e6c6b01e783678e70dc6c0d9e3636473639359a6039bc781bc6f03c786e8e6c39c734078dbc39b036d8e6878e399a6a06dc39b83b1cd61cd3661d366359a0e761d8d9a1cda366c1acd358d9a3669ac0e6d1b361cd8d61acd358d6686b36358d668d669a839b87361cd358d64736358d9a359a686cd34d535580
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrrrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.l.r pass_llllrrrrrrllrlrlrrllrrrrlrlrl pass_llllrrrrrrllrlrlrrllrrrrlrlrr

theorem pass_llllrrrrrrllrlrlrrllrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.l pass_llllrrrrrrllrlrlrrllrrrrlrll pass_llllrrrrrrllrlrlrrllrrrrlrlr

theorem pass_llllrrrrrrllrlrlrrllrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x7cf80fc3e06cf9c1e70d9cd8d9073cc3a6cd00fe1f01f8636738d6340
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.r pass_llllrrrrrrllrlrlrrllrrrrlrl pass_llllrrrrrrllrlrlrrllrrrrlrr

theorem pass_llllrrrrrrllrlrlrrllrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.r.r.l pass_llllrrrrrrllrlrlrrllrrrrll pass_llllrrrrrrllrlrlrrllrrrrlr

theorem pass_llllrrrrrrllrlrlrrllrrrrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.r.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1d8e7370e6c0e736391b8e4d9a60ec6ce586cd35839b878d86cd358d64736358d936586cb34d586cb34d63583787361cd8d63661ce368da68d669a87334d354d56872cd358d61acd3353558d63590
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrrrrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.r.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x7d83ee03e3c1b8de1e36b06ec3a6c06e3787361b8e6839b878e706d358d9a3669b01f1b83c786e39a399a0f1c6cd351b363536580ec739bc1cdd01ce6e1cdc0dc737078da366c39b1ac0770d9cdc3c6c0d9cd8e47363936581cdd83c73836b473346cd3586d358d9a0f31b3586cd35874d636686accd635a3669b03a6cc6b34734d61b34d8d91b34d63598d998371cd1b361b34d8d46cd358d936586b2cd3580
  decide +kernel

theorem pass_llllrrrrrrllrlrlrrllrrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.l.r.l.r.r.l.l.r.r.r.r.r.l.l.l pass_llllrrrrrrllrlrlrrllrrrrrllll pass_llllrrrrrrllrlrlrrllrrrrrlllr
