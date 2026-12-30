module

public import PeakReview.Proofs.BoxExtended.Part032

/-! Appendix B, extended tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7276 leaves, numbered 255690 through 262965 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.ExtendedProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrlllllrrrlrlrlrlrr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x6cd8e6731ccd86cce63667306cd8d9b7380d9b1b36d035a6cdce21ad366d00dcb1b61acd6399c9ccd0e6da1b61b63b06cdb34d69ac0d9b6b0366d6b06dc00d99ccd36636731cd835b1b61d8ec1d366c3a7601ce3669ad3587638e636e1b61b63c00
  decide +kernel

theorem pass_llrlllllrrrlrlrlrlr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.l.r.l.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.l.r.l.r pass_llrlllllrrrlrlrlrlrl pass_llrlllllrrrlrlrlrlrr

theorem pass_llrlllllrrrlrlrlrl : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.l.r.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.l.r.l pass_llrlllllrrrlrlrlrll pass_llrlllllrrrlrlrlrlr

theorem pass_llrlllllrrrlrlrlrr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1b34
  decide +kernel

theorem pass_llrlllllrrrlrlrlr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.l.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.l.r pass_llrlllllrrrlrlrlrl pass_llrlllllrrrlrlrlrr

theorem pass_llrlllllrrrlrlrl : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.l pass_llrlllllrrrlrlrll pass_llrlllllrrrlrlrlr

theorem pass_llrlllllrrrlrlrrllllll : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.l.l.l.l.l.l.ok := by
  apply Task.checked _ 0x1adc68cd9b1b9c1b58db06d8d9b3e0e43b1b35e31a81ce8e63a746e80
  decide +kernel

theorem pass_llrlllllrrrlrlrrlllllr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.l.l.l.l.l.r.ok := by
  apply Task.checked _ 0x72d3a674c38e9c6e3c371e0d9b61cf06cdc37036c761d8ec1ad98db4e0d6cc6e700761b3c71ce1adc370dc781d8e3a70dcc761d8ec038738e4ec761d8e836738f0366d86e36d81ccdb0d9b681b9c34da36b472c9b6a4373869b46d8d790dab3a806cf858d9cb92c3678be0c6ce59cb91c8366b46b4d680d74ec0e59d38e706c6cdb0d9b60d9b61af03666d1ce8dad581b36366da035bc4c6b72c686d8dcc1ad35a35a6b406dc06ba5d274e8e9d0633ae9d18c635a6d1ad3680
  decide +kernel

theorem pass_llrlllllrrrlrlrrlllll : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.l.l.l.l.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.l.l.l.l.l pass_llrlllllrrrlrlrrllllll pass_llrlllllrrrlrlrrlllllr

theorem pass_llrlllllrrrlrlrrllllrl : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.l.l.l.l.r.l.ok := by
  apply Task.checked _ 0x6cdc6e0e3b1b371a1b8d6d8f01b9d8366c37386cf8581ec3d0e9b474d680
  decide +kernel

theorem pass_llrlllllrrrlrlrrllllrr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.l.l.l.l.r.r.ok := by
  apply Task.checked _ 0x72e4e99d30db0dcb91c6ce370e71b83671b386ce36780da6d86d8dcc1b35a35a6b406d86e58e39c6e1b8dc1b38d9e0d9d86cf01b63730db1d835ac6cd961ad98d6e5c8c03b074e8e9c3a6d1d3a0cd9c6ce1b36399b06b4d68d69ad078f0f1e0366d636738e700e9c74e1d8ec3b1d81e326cd8e69b4366d86e36e0359b1b2cd86f0cd8d6b466c0d9ad1ad35a1e3c06cec6e5c806be163a35d3a3a743e0c70da7986b4f300
  decide +kernel

theorem pass_llrlllllrrrlrlrrllllr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.l.l.l.l.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.l.l.l.l.r pass_llrlllllrrrlrlrrllllrl pass_llrlllllrrrlrlrrllllrr

theorem pass_llrlllllrrrlrlrrllll : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.l.l.l.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.l.l.l.l pass_llrlllllrrrlrlrrlllll pass_llrlllllrrrlrlrrllllr

theorem pass_llrlllllrrrlrlrrlllr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x6d8cdb6372e416db1d0e1b39c7386e3c371c1d8e3b1c36c761d8ec038d9cb93c71e383a71c9d8ec3b1d01c1e62e93bd18c5db188399d8e3b1c369d86d8ec0d9ce8e90399b9c3a3b1d0d9cb3c71ce0e59d8e39071ad72e46e58360e972798ba41b399c9d8ec3b1c1ba580
  decide +kernel

theorem pass_llrlllllrrrlrlrrlll : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.l.l.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.l.l.l pass_llrlllllrrrlrlrrllll pass_llrlllllrrrlrlrrlllr

theorem pass_llrlllllrrrlrlrrllrll : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1d38e70ee85e70d839731d8bb10f19b1ccd86db50e2db56871b073a36b3635a6b40e39c6d69ad3581b0e71c9b363670738e70db1d8763b01b397272e473398e67301ce1cb3671ce0e5a7638ec7039cb93968e6731cce40dc0359e38f1c1b3a71ce072d35a399cc73398366c6e1b363706b639c6d9b035b1b36d800
  decide +kernel

theorem pass_llrlllllrrrlrlrrllrlr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1e2f1c3c5f08e97279c2f310e65e3361d32ee1c46d63738e436b4d68d69ad0363b1b961b59ac6b4e5a06c3666ce1ccd8e66c1d8f0ec7835b1b706b636e01ce5c9cb91cce6399cc0738738e70e66c6cd83b1c78e1b636c36c7603672e4e5c8e6731cce6039c03726e472ce747381ab5365ccd835a6cf06cd8d9e0738e66e4371ce36cf000
  decide +kernel

theorem pass_llrlllllrrrlrlrrllrl : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.l.l.r.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.l.l.r.l pass_llrlllllrrrlrlrrllrll pass_llrlllllrrrlrlrrllrlr

theorem pass_llrlllllrrrlrlrrllrr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x6e58db0d66b1cb4e5a1bc2dc70d9b5ad071b36d6820e71b36a39c7386e3c371e00e9b61b34d69ad0dc786e3c1b36d836366da1b806e35b361cb9371c78e00
  decide +kernel

theorem pass_llrlllllrrrlrlrrllr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.l.l.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.l.l.r pass_llrlllllrrrlrlrrllrl pass_llrlllllrrrlrlrrllrr

theorem pass_llrlllllrrrlrlrrll : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.l.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.l.l pass_llrlllllrrrlrlrrlll pass_llrlllllrrrlrlrrllr

theorem pass_llrlllllrrrlrlrrlr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1bc70d74e83731b0
  decide +kernel

theorem pass_llrlllllrrrlrlrrl : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.l pass_llrlllllrrrlrlrrll pass_llrlllllrrrlrlrrlr

theorem pass_llrlllllrrrlrlrrrlll : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1b366766763b83d60c366cceb86cd70758ece07b420eb47e167ad0b03d68435a6ccd69bc63366ce1ae370766c359b36076c3b60ec76806bd853666b6370db1b835a6cd86b4d9b03a761d3b0768f401f1e1f419d68ecd83d6830f8bd1e0cecd8766c1d68eb4181d6a3d420
  decide +kernel

theorem pass_llrlllllrrrlrlrrrllr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x6cd8e7866b58d9cb939c7383c678f00d9e3c3e0d1b3972738e706ce71ce00d69b39c73c1dc3b81e8f43e806b4d9cf0f1e0d9b86cdc0f474e87a3d800f61d3b07a3b6600d99d68eb583d683e11b6336738e70f1ce0de3c06b5ce391b97206ce5c9ce39c1bc60db63a06cf1e1ec18d9e38f1c371b86e3c0e9d1d3873b0e9d803678e70ec7703c787c06ce71c9b8f0f1c1cb93a7474e0074ec3b1d0e9b661d3ac00
  decide +kernel

theorem pass_llrlllllrrrlrlrrrll : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.r.l.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.r.l.l pass_llrlllllrrrlrlrrrlll pass_llrlllllrrrlrlrrrllr

theorem pass_llrlllllrrrlrlrrrlrll : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x1b34ecc6b371c1d9c3b381d68eb423a761d3b073b60de607b0f0f47a06d8cdc636d871b8c3738e7071b66d36838739c73838db369b41c0de3c1a6e9d11b97235ce39c0e6b4d68e5c9cce406f1e0de3c0d9d3b0e9d80db1b9721cd69ad1cce4e668078f0b363671b386ce70e6e073b0e783b61cdb01b636731b398798d9cc03c7878f066cc738e70f1b878d839c73874ec3a76036c73398e6730d9cc6ce6000
  decide +kernel

theorem pass_llrlllllrrrlrlrrrlrlr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x6ccf31d98763ac18e9e1d3b073d0e7b01e8f60f47a06ccf18db19b630e9c798e1b7838db35a1c0d66c6cd9cc3c678e7036b4d68e9ad01b9c33635cce61b39c7381cd69ad1ae4d7201ad366c6cd86ce6367307a3d83b47681b3a791d8ec035a6cd8d9b0d9cc6ce60f61cec1da3b60371e635cc3b1e6000
  decide +kernel

theorem pass_llrlllllrrrlrlrrrlrl : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.r.l.r.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.r.l.r.l pass_llrlllllrrrlrlrrrlrll pass_llrlllllrrrlrlrrrlrlr

theorem pass_llrlllllrrrlrlrrrlrr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x1b363cc6b98798f3075a3b360f5a036738e706cf1e072d3968e6731cce60d9b61b36d81b36c366da06cda39c6d9a6b4d680d9b9c7a06e36b4d66b000d9b1cce6399cc36731cce60ecda1ad366d81d9b0ecd806e71c8d78c35a6b473398e67306cdb60db8366dad06dc0e66e6c74e81b36b359ac0738db3635a6b40d9b66cd000
  decide +kernel

theorem pass_llrlllllrrrlrlrrrlr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.r.l.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.r.l.r pass_llrlllllrrrlrlrrrlrl pass_llrlllllrrrlrlrrrlrr

theorem pass_llrlllllrrrlrlrrrl : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.r.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.r.l pass_llrlllllrrrlrlrrrll pass_llrlllllrrrlrlrrrlr

theorem pass_llrlllllrrrlrlrrrr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1b34
  decide +kernel

theorem pass_llrlllllrrrlrlrrr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.r pass_llrlllllrrrlrlrrrl pass_llrlllllrrrlrlrrrr

theorem pass_llrlllllrrrlrlrr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.r pass_llrlllllrrrlrlrrl pass_llrlllllrrrlrlrrr

theorem pass_llrlllllrrrlrlr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.r pass_llrlllllrrrlrlrl pass_llrlllllrrrlrlrr

theorem pass_llrlllllrrrlrl : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.l pass_llrlllllrrrlrll pass_llrlllllrrrlrlr

theorem pass_llrlllllrrrlrrll : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x7c784e71b8dc1e7076366ce636730d9b1b39c03ce39e0f381ae6731cce61b3639c7380359ab5366c6cd8366cc7361b3670e6b806be1c7c3c0db1cce6399cc36c71d8e1b8e3b1c00de71b37046f38dc6e087397385b39c3a6b703c7a03f09b92e9d1ce1b636db40db386f01e3c36f11bcc000f38f47a09b3c8ee4f21b56a6ce399b01dc373606f178e1e38f1b03672d3968e66c78ce6036cd86d9b01bce366c2377243e709ae71ce1d8f0e7078e3761b807c936cb64d800
  decide +kernel

theorem pass_llrlllllrrrlrrlr : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.r.l.r.ok := by
  apply Task.checked _ 0x1be3c379c6cd879c06f2d9a3ce00f380df1e1bb53c837701e700
  decide +kernel

theorem pass_llrlllllrrrlrrl : extended.l.l.r.l.l.l.l.l.r.r.r.l.r.r.l.ok :=
  Task.join extended.l.l.r.l.l.l.l.l.r.r.r.l.r.r.l pass_llrlllllrrrlrrll pass_llrlllllrrrlrrlr
