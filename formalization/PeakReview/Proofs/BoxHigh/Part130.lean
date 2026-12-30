module

public import PeakReview.Proofs.BoxHigh.Part129

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7916 leaves, numbered 1007508 through 1015423 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llllrrrrrrllrrllrlrrrrrllrllrrrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x6ce79b878d81f1cc7360f1e1b3636681d8f3639a0f34d1e38d580f8763e3639b01ec3b879a681e3c39a6b1b360dc6d1ccd86b34d4399b1b346cb1b34d4d0f1e1b2d46cd35346cb34d603d8770f34e41f30f31b6078f0d9a6a366c6c9ab0d96a66cc3669a6b31acd079b1cd0f1e1b3350f1b46ac6cb3436b1ad346b335835669ac6b46cd3580
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrllrrrrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r.r.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1e37c73603e1e3cd8e6c0371b34d9a1e363c6d0d5a872e4cda9878f8369a6d34371b473361b2d90d96c99ab5303f0e6e073c39b1b473635a073c365b48e6c6e361ab5079b878d83c78734d6366c0f1e1b4b66873363668d581b4d35a68cd5b24d68d69a6cd19b2d4c6b40
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrllrrrrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r.r.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x737f06f9807e1bc0de1ccda3b1b1b34073cdd839b80f370e6e078f0e9cc6cd1cd358039cef60e6ec01e39e6e1cd806e3c71b711e70eb436b1b34c0f61d8f681ee0f31b581b8ab9a5c9b2c0f87386ec39b06cab6669ac1e36935a369b31b343aa0f1e1d8da369ac3a6c6b341bb0ec6c371cd836669ad1b34d81ba39ac371cd0d9a6b1acd0d9b1ac6b4d86cb500
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrllrrrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r.r.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r.r.r.l.r.r.r pass_llllrrrrrrllrrllrlrrrrrllrllrrrrlrrrl pass_llllrrrrrrllrrllrlrrrrrllrllrrrrlrrrr

theorem pass_llllrrrrrrllrrllrlrrrrrllrllrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r.r.r.l.r.r pass_llllrrrrrrllrrllrlrrrrrllrllrrrrlrrl pass_llllrrrrrrllrrllrlrrrrrllrllrrrrlrrr

theorem pass_llllrrrrrrllrrllrlrrrrrllrllrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r.r.r.l.r pass_llllrrrrrrllrrllrlrrrrrllrllrrrrlrl pass_llllrrrrrrllrrllrlrrrrrllrllrrrrlrr

theorem pass_llllrrrrrrllrrllrlrrrrrllrllrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r.r.r.l pass_llllrrrrrrllrrllrlrrrrrllrllrrrrll pass_llllrrrrrrllrrllrlrrrrrllrllrrrrlr

theorem pass_llllrrrrrrllrrllrlrrrrrllrllrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x6d8b394e69cd85c9ab5a2c2e4d5b52b51639e31f0ec686d46b4d67289ae4d96366a6b438da91ba3a6c371cd0d56a6b360d69ac6cd361c3669ac6b361ab1b34d486d46ad36b459ca26ad359a2e4d9635666a6b438da90
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrllrrrrrlrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x78e79b873603e1d8f3639b00f1e1d8d8d9b0e6c6b41bb0e9b0dc7343569ac6b3606e39a371b0d69b1b343669ac6b361ab078f0e69b1b34366c6cd86cd350d9b1b346ac6cb340f370e6e078f0e9b1b34734d6078f0e6c6b46d360dc7346cd86b363641e6c7360f1e1b3636683c786cd351b36364d581b353668d9a6b0da8d5a6cd13669a99b2359a6a6c6acc6b340
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrllrrrrrlrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x737c6f601dec1cdd039e1d8cd9b23a6c6cd01cf370e6e03cdc39b078f0e6c6b1b4d8039cef60e6e01e39e6e1cd806e3669e34d6839b1e3b1a1b50f61d8d86e8e6c1ab4d59a86cd53669ad0c3c7874d3668e69ac1ba39b0dc7343569acd06e39a366c359b1b235a6c6cd1b00
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrllrrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.l pass_llllrrrrrrllrrllrlrrrrrllrllrrrrrlrll pass_llllrrrrrrllrrllrlrrrrrllrllrrrrrlrlr

theorem pass_llllrrrrrrllrrllrlrrrrrllrllrrrrrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1cdf87d8039cef60e6e80366b4d9b073639e30e1cf18f61d8f03572b435a6e4dc5846e3c66e4798e36c6b20f87631ec3b1b41ab695a83d8798db06ec3a6c1b4b356359a6b078da4d65a366b1b3436a03e3c1b35a6cd06cd9b1d8cf1b20e731f0ec61b5a07ec1bd80dc78cdc8ec66cd40e78763c369b23b1b1b3607b0ec6d0dd1cd83659a9ab4d601b5a2ce536729b936585c9ab59a2c0
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrllrrrrrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1b79c1f1e0e6d681be3c0f8fb01b3669b3600e6f8f01cdf1f801b8da4da7345c8d9ab5a1b4e6c273639e30e356b440
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrllrrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.r pass_llllrrrrrrllrrllrlrrrrrllrllrrrrrlrrl pass_llllrrrrrrllrrllrlrrrrrllrllrrrrrlrrr

theorem pass_llllrrrrrrllrrllrlrrrrrllrllrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.r pass_llllrrrrrrllrrllrlrrrrrllrllrrrrrlrl pass_llllrrrrrrllrrllrlrrrrrllrllrrrrrlrr

theorem pass_llllrrrrrrllrrllrlrrrrrllrllrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r.r.r.r.l pass_llllrrrrrrllrrllrlrrrrrllrllrrrrrll pass_llllrrrrrrllrrllrlrrrrrllrllrrrrrlr

theorem pass_llllrrrrrrllrrllrlrrrrrllrllrrrrrrlll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r.r.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1e6ec1cdc0f1e1d8da399ac3a6b1b340f1e1d366359a39a6b06e8e6c371cd0d9a6b1acd03ce70f1b078f0e69ac6cd81e3c366c6cd0e66c6cd1b2c0db1ac9acd1b33635a1ab5a1aad4d66c26b363668e35646b4d8d9a356365a68d599ac0dd876361b8e6c1b2d358d69b06d35359a3669ac36b06cd358d69b0d9a6a359b1b2706e368d9b0d9a6a359b1b31ab0d9a6a69b3072b4d59ac0
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrllrrrrrrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r.r.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x739dbcc1cdd00f1cf370e7300e786cd63b1a6cd9073c63e1d8d0dad07b83cc6e0dd876398395a6b2d35835c9acb1b4d9359a1c1e3c3b1cc6ccd47358d9a0dd874e61b8e6c1b2cd4d69b03747361b8da1b34d8d6686b34d6359b0d5a80fe0dbb01b8d9b1e34d72073c3b869b8d6476368e66b03d8798dc1bb0e9b072b4d59a81e6e873703c787636399a39b1ad03c787358d9a39a6b06e39a371b0d69b1b3406b4d66ca2e4dad16399a9ad1acd35871ab5a26b34d92e40
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrllrrrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r.r.r.r.r.l.l pass_llllrrrrrrllrrllrlrrrrrllrllrrrrrrlll pass_llllrrrrrrllrrllrlrrrrrllrllrrrrrrllr

theorem pass_llllrrrrrrllrrllrlrrrrrllrllrrrrrrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r.r.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x7c7e0366cd366c0d9b34ee19cdb1078e63d8770f40f2b03f9c0df8c06e3b19e3691e70dc36b1ad2073c3e3c1b6a1b5639a698798db0e69ac0f9c1f18dab06ec3b1b06d39a2e4d963599a9ad00eb455b4da58dc6da2734d2e438da93956acd45c839b1cf1871ad689b394dc9b8b0b91f0ee18f9c1e636c0d69b4b350d9b29e3693596863b51cd26b4cd91b4d98d6686d46ad359a88750
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrllrrrrrrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r.r.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x737c780e6f8fb00371b689b4e6c2e46cd5b3439a736139b1f0ee186d46b3672883cf06e1cdad0da73611f1e0d9ab5a0d9b34e66e41cd8e7630da81ab695a0
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrllrrrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r.r.r.r.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r.r.r.r.r.l.r pass_llllrrrrrrllrrllrlrrrrrllrllrrrrrrlrl pass_llllrrrrrrllrrllrlrrrrrllrllrrrrrrlrr

theorem pass_llllrrrrrrllrrllrlrrrrrllrllrrrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r.r.r.r.r.l pass_llllrrrrrrllrrllrlrrrrrllrllrrrrrrll pass_llllrrrrrrllrrllrlrrrrrllrllrrrrrrlr

theorem pass_llllrrrrrrllrrllrlrrrrrllrllrrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x7e3c0f8f81b7c7e01fc1f700d9ccdc8ec678dc406fdc0df300ef9839bb01cf0f38761b58d661d8da366b000df87c07e1f80d9cf37439b80f370e6c1e3c39b1b34734d6039e6c736079b1cd83c786cd36400
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrllrrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r.r.r.r.r pass_llllrrrrrrllrrllrlrrrrrllrllrrrrrrl pass_llllrrrrrrllrrllrlrrrrrllrllrrrrrrr

theorem pass_llllrrrrrrllrrllrlrrrrrllrllrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r.r.r.r pass_llllrrrrrrllrrllrlrrrrrllrllrrrrrl pass_llllrrrrrrllrrllrlrrrrrllrllrrrrrr

theorem pass_llllrrrrrrllrrllrlrrrrrllrllrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r.r.r pass_llllrrrrrrllrrllrlrrrrrllrllrrrrl pass_llllrrrrrrllrrllrlrrrrrllrllrrrrr

theorem pass_llllrrrrrrllrrllrlrrrrrllrllrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r.r pass_llllrrrrrrllrrllrlrrrrrllrllrrrl pass_llllrrrrrrllrrllrlrrrrrllrllrrrr

theorem pass_llllrrrrrrllrrllrlrrrrrllrllrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.r pass_llllrrrrrrllrrllrlrrrrrllrllrrl pass_llllrrrrrrllrrllrlrrrrrllrllrrr

theorem pass_llllrrrrrrllrrllrlrrrrrllrllr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.r pass_llllrrrrrrllrrllrlrrrrrllrllrl pass_llllrrrrrrllrrllrlrrrrrllrllrr

theorem pass_llllrrrrrrllrrllrlrrrrrllrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.l pass_llllrrrrrrllrrllrlrrrrrllrlll pass_llllrrrrrrllrrllrlrrrrrllrllr

theorem pass_llllrrrrrrllrrllrlrrrrrllrlrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x7b3455d8cda3b1b1b343aa3956b9334d61356b25a17aa549d528a
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrlrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x76b455b4d963c6a6ae438da9395a6b68b36a517217527aa54a2
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrlrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrlrrrrll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.r.r.r.r.l.l.ok := by
  apply Task.checked _ 0x1d5b3439a736139a6e1769a88df0f18de781e783766806f7039be3e00d5d274a6ecd0e69e3984e69e361769a881bdc0e6f8f00dd2729bb34399cd84d725c83b866dcc47c7c0e6cd399b40e6cb6473639b0e81ed34540f5cd152a3b939455dc36366e688f8f81b3669ccdc81cd9a733720f1b1f0f1e81f1503d9ca2a373455ce63c730ea35a6ce513669e37139c5c85d484dcd157363e1ce0ea8d99cd935a1356c975217aa5484
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrlrrrrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x1f8f03e3c1d5b340fc7079e0dbc3c6a379e079e0db66800d7345c9ca73637b80ecb4e94372729d8d9359b484dc9ca770dc371ae6885d73459a20ead9a1cd39b0c734e6c2db939447678d91f0ee1a839bc1b7701cad35672839ee0737c7806cb93a536d46ce689cd39b0ba90770e64d66da23cf06da1cd66cd0e69cd860ea07ad150
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrlrrrrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.r.r.r.r.l pass_llllrrrrrrllrrllrlrrrrrllrlrrrrll pass_llllrrrrrrllrrllrlrrrrrllrlrrrrlr

theorem pass_llllrrrrrrllrrllrlrrrrrllrlrrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x6cd3e1e350bb2e93a513ae93a514
  decide +kernel

theorem pass_llllrrrrrrllrrllrlrrrrrllrlrrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.r.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.r.r.r.r pass_llllrrrrrrllrrllrlrrrrrllrlrrrrl pass_llllrrrrrrllrrllrlrrrrrllrlrrrrr

theorem pass_llllrrrrrrllrrllrlrrrrrllrlrrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.r.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.r.r.r pass_llllrrrrrrllrrllrlrrrrrllrlrrrl pass_llllrrrrrrllrrllrlrrrrrllrlrrrr

theorem pass_llllrrrrrrllrrllrlrrrrrllrlrr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.r.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.r.r pass_llllrrrrrrllrrllrlrrrrrllrlrrl pass_llllrrrrrrllrrllrlrrrrrllrlrrr

theorem pass_llllrrrrrrllrrllrlrrrrrllrlr : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.r.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.r pass_llllrrrrrrllrrllrlrrrrrllrlrl pass_llllrrrrrrllrrllrlrrrrrllrlrr

theorem pass_llllrrrrrrllrrllrlrrrrrllrl : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l.ok :=
  Task.join high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.l pass_llllrrrrrrllrrllrlrrrrrllrll pass_llllrrrrrrllrrllrlrrrrrllrlr

theorem pass_llllrrrrrrllrrllrlrrrrrllrrlllll : high.l.l.l.l.r.r.r.r.r.r.l.l.r.r.l.l.r.l.r.r.r.r.r.l.l.r.r.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1f0f0e69ac6cd839c6d1b361b34d4399b1b346ac6cd3534371cd1b2c6cd35346accd60d969a6b1acd1acd358359b1b26ac6acd1b3361b33635a1b34d8d9a0d599ac6cd1b34d86b2d46b4d8d9a3560
  decide +kernel
