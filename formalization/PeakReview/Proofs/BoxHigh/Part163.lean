module

public import PeakReview.Proofs.BoxHigh.Part162

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7458 leaves, numbered 1262871 through 1270328 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrlrrrllllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.r.r.l.l.l.l.r.ok := by
  apply Task.checked _ 0x7f83ed39a00fe69cd80fcd8e6c01eb6869ba8da734479b1cd839b50d9ad351cd8e68e00ff3639a073758077cd341cdd0379b1c8dc6ac399a6b30ec6cc6ccd80399e3711e3c3ada1cf08751cad371675289cf0b9356b458f1e1d46b4d9a26cd8d9a2d90b6a4770ed39a0f3639a1e3c36a0f8f07669a8756399a0ea569ab2d3583c785b5a26b4d92e478e363564d99a1c3c71ab1b34d4c6accd46ccd636686d5a1ab3535a6c20
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrlrrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.r.r.l.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.r.r.l.l.l.l pass_llllrrrrrrllrrllrrrlrrlrrllrrlrrrlllll pass_llllrrrrrrllrrllrrrlrrlrrllrrlrrrllllr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrlrrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x6f34e6c1e3c3878f8356b943669ccdc8479e31f0ee183f07dc06b4d9b4a0fb07e7806e4d6d163b51b4e689cd8e6c2da907633b47388f3c1dad0769b343c787036a03f1e07c783ad366a07e37c03f6d037cd39a01bc726cb91d6d0dc4e7871b4d4806ad9a2cda94d9b1d8cf1b885b95a26cad4e785c9ab52c2e40
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrlrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.r.r.l.l.l pass_llllrrrrrrllrrllrrrlrrlrrllrrlrrrllll pass_llllrrrrrrllrrllrrrlrrlrrllrrlrrrlllr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrlrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x1b72738b1da39e13c7871b5a20e7631ee0f3c1e06e5683e781f1e0ed681f8f03e3eda01d9a78cd7201b52b94d9a6cd85c9ab65728b078db44e69cd85c8ead68734e6c273c63e1dc30ea35a6cda510e0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrlrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.r.r.l.l pass_llllrrrrrrllrrllrrrlrrlrrllrrlrrrlll pass_llllrrrrrrllrrllrrrlrrlrrllrrlrrrllr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrlrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1ff8f01fc7c003ff87d803fe60fa000
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.r.r.l pass_llllrrrrrrllrrllrrrlrrlrrllrrlrrrll pass_llllrrrrrrllrrllrrrlrrlrrllrrlrrrlr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrlrrrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.r.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x73f0ee18f9c1f1e0ed6807c3f0366d29e36d1369cd85c81f83ee03b51b4e689cd8e730b6b4475a6cd839b1cd870f1cc7361ab51b34d9a20e76d0769cd83c7870763cd39b03cd8e6c1e3c356a06ad356b459ca07f1e07c783b34d9a07e383e31d580fbc07f181d5ad0e69cd84e6c7361d46b4d923b34d4736398d8734d34d980fe381f60766c6c8e6c7346ac39a7269ab30ec6b31b336079e0f363643cd351e3343cc761d3660d9a6a5a9ab46b34d600
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrlrrrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.r.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x79bf3c0f8f075a6cd03f1e07e1e0f336366c00739fc781f1c3b2d41f30ec7400
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrlrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.r.r.r.l.l.l pass_llllrrrrrrllrrllrrrlrrlrrllrrlrrrrllll pass_llllrrrrrrllrrllrrrlrrlrrllrrlrrrrlllr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrlrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x7cde6c73b180e6fb83cf0783e781f1e0eb4d9a000
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrlrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.r.r.r.l.l pass_llllrrrrrrllrrllrrrlrrlrrllrrlrrrrlll pass_llllrrrrrrllrrllrrrlrrlrrllrrlrrrrllr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrlrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x7f839bb4e6c00ef9b1cd80e6f3b18f7079e0f001bae6873c278f0da8da6cd11e6c73c60f1e1b5a0f1f06b94dc9ae68b06cdc8e6768e710e00
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.r.r.r.l pass_llllrrrrrrllrrllrrrlrrlrrllrrlrrrrll pass_llllrrrrrrllrrllrrrlrrlrrllrrlrrrrlr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.r.r.r pass_llllrrrrrrllrrllrrrlrrlrrllrrlrrrrl pass_llllrrrrrrllrrllrrrlrrlrrllrrlrrrrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.r.r pass_llllrrrrrrllrrllrrrlrrlrrllrrlrrrl pass_llllrrrrrrllrrllrrrlrrlrrllrrlrrrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.r pass_llllrrrrrrllrrllrrrlrrlrrllrrlrrl pass_llllrrrrrrllrrllrrrlrrlrrllrrlrrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.r pass_llllrrrrrrllrrllrrrlrrlrrllrrlrl pass_llllrrrrrrllrrllrrrlrrlrrllrrlrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.l pass_llllrrrrrrllrrllrrrlrrlrrllrrll pass_llllrrrrrrllrrllrrrlrrlrrllrrlr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1f87c0f4e39a399b03ccd8d9b078e639b0d669b20f8f0766c6c87669a8e6c72683669ac6b4d86cb51acd364d1b2d4d3586cd3534d6359a0f1ce1e3986b4d8d66873635a369b0d9a6a1b4d8d9a356365a9a1cd8e68d58d9a6a68d599ac1ab33535a35a6c0e6c7361b2c6cd35346cb34d61cb4d358d6686b34d63591ab3358d68d69b0d9a60f31d1d35874e3686b34d63646b3358d68d69b0d946ad34d4cd950d59a9acd17526aa9ab48
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1d8e8e6b0e71b435a6c6cd0d669ac6b361b2c35a6c6cd1ab1b2cc366c6cd1ab1b34d4d1ab3350d599a6b46b2359a6a69ab31acd1acd3586ad4356669ac6b269acb23559a9b1a99acac6b0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1fd874e1e3981f473878d8371cd358d9b01f8d8e6c0f3639a1e3c365a80ff0f01fc701b3a6b1acd1cd3583d1cd61e3686b4d8d9a0f1cd1cd86b34d46b4d8d9a3560e786cd8d91cd8e68d58736364d356603f8f01f6073c369b1b3439b1cd86cb0e6c6cd1ab1b2cc3c71aa6cb346aad07c783b3636683b34d473639a3560f31d5874d660d669a9a6acc6b346b34d80fcd343a9ccc3c6d07d83e0f19a6acc6b346ad341f0f0d5a69a8e9c6d1b26ca0
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.l.r pass_llllrrrrrrllrrllrrrlrrlrrllrrrlllrl pass_llllrrrrrrllrrllrrrlrrlrrllrrrlllrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.l pass_llllrrrrrrllrrllrrrlrrlrrllrrrllll pass_llllrrrrrrllrrllrrrlrrlrrllrrrlllr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrllrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x738da366c3669a8d66c6cc6c3669a9a6cc3669a9a6acc6b343566a6b3435666a6cd1b34d61d4359a6b1ac9aa6b34d48
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.r.l.l.r.ok := by
  apply Task.checked _ 0x7c783ab6683b36399b07398f1cc36a0f8f0766c6cd81d9b1b3439b1cd86ac0e569ab4d9a2d3650e6c73616d49ad369b0b91e3639b0da8d9a6cd13669a99ab21c3c731cd86ad3646d358d9a31b36364d356473639a3635663666c1b5686d4b353569ac23e38765875639661d8e8e6b06accd35a35a6c1cd34d3566359a359a6b0d5a86b33635a35a6c3669a8d66c6c98372b4372b459ca6b4d4d668b6a4d5961359a6b1ad361c6ad49b2d4b46cd3534d4d66871ab5688
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.r.l.l pass_llllrrrrrrllrrllrrrlrrlrrllrrrllrlll pass_llllrrrrrrllrrllrrrlrrlrrllrrrllrllr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x7f1cc78d81f1b1cd839e1b363641f3639a0f34d1e38d580fe3c07e606e39a6b1b360f1b47361acd350e6c6cd86ac6cd35343c786cb1b34d4d1b2ccd603f8c1f6073c3669a8e6c6c9b0d9a6a69b30e669b31acd07c70ecd350eac734d343b1d1cd60d599ac6b46cd3580
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrllrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1fec1f00fe3c0379b1c8f1c6ac3c669ab30ec6cc6ccd81f36390f34d1b60f5874e60d9a6a69b31acd1acd3581eb0e9b0f1cd8359a6b1ad360da6cc6b346b34d61acd3641b39b1ad1b4d83c7347361acd8d90f1b47361b34d46b36364d03f983e81f8e1d587635987638e6c07b1d1cd61ce39a0e6e1e39c1b33635a35a6c07e1e0f38da366c0f336366878d8e6c3669a81b5639a69a3599ac366b1b34359a6b3436669ad1ad361b50d69b1acd1ab1b34d48d9a6b1acd1ab1b34d4d1ab33580
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrllrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1ff8f01f600ff43e00dda7360f1e1c3c786ad5a1b34d9b08f3639b078f0d5a878f0d963669a9a07cd39b03cd8e6c1d69b340f9b1cd81e6c73436cb0356b459ca6cd8d9a2d93565a07cd8e6c0f3639a1b669a83e69a1e58da0e66c6cd1c6ad49ab2d46cb3358d9a0ecd8d9a1cd8e6c361cd8e68d8d5986d58e598d666c1ab59a073b2c73346ccd61d358d6683e5a1d639a1e8e6b06accd4d68d69b03d1cd61e39a1b34d6359a1ccd635a35a6c3669a80
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrllrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x7f8763cda39b01ee0f3c1e6c6cd007d8770f3639a07cf03e38756037c6d1cd83c786b34d90f1e1b34d46cd8d9360f34d478e3561ccd356601fe383cc7560f61d380fb0ec70f47381b3a6cc6b34734d600
  decide +kernel

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrllrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.r.l.r.r.r pass_llllrrrrrrllrrllrrrlrrlrrllrrrllrlrrrl pass_llllrrrrrrllrrllrrrlrrlrrllrrrllrlrrrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.r.l.r.r pass_llllrrrrrrllrrllrrrlrrlrrllrrrllrlrrl pass_llllrrrrrrllrrllrrrlrrlrrllrrrllrlrrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.r.l.r pass_llllrrrrrrllrrllrrrlrrlrrllrrrllrlrl pass_llllrrrrrrllrrllrrrlrrlrrllrrrllrlrr

theorem pass_llllrrrrrrllrrllrrrlrrlrrllrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.r.r.l.r.r.l.r.r.l.l.r.r.r.l.l.r.l pass_llllrrrrrrllrrllrrrlrrlrrllrrrllrll pass_llllrrrrrrllrrllrrrlrrlrrllrrrllrlr
