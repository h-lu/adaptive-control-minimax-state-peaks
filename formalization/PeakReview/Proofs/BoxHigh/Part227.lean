module

public import PeakReview.Proofs.BoxHigh.Part226

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7807 leaves, numbered 1757607 through 1765413 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrrrrlllrlrlrlrrl : high.l.l.r.r.r.r.l.l.l.r.l.r.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1db0ee39c0e6c6d8d9cc0e6cd8738e71b306d3669ac0d9b16ce36626ab546ab54c3736366c1b66e1ce39a06e39c366c6cd836c6cd86d8da369b01cf0d9b1b383c6d8734d6c8d69a0d9c6cc6ccd1b36366c35981b363662d699355355436c6cd61b51b526a738e636668d9b1b361b334355b3348d56ccd270d0
  decide +kernel

theorem pass_llrrrrlllrlrlrlrrr : high.l.l.r.r.r.r.l.l.l.r.l.r.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1e7839f07636cd80e6c78d9b06cd8d9b1b341b63668d9ce1ccd0da69b39883ec3e39b01f83ec0f1ce366c1ec366c6cd80736c366c6cd83b1b361b34d439c6ce1ccd1b36366c354366c6cd86ccd1b36366c26cd8d98b669a903c6d86e366c1b6366cd836c6cd606cd35b1a356a356a9878d9ce0e6d86cd8d9b0366c6ce70738d9c366c6cd80d9b1ce366c1b36366c366c6cd81b36399a366c6cd86ccd039c7316cd8d989aad51aad4c0
  decide +kernel

theorem pass_llrrrrlllrlrlrlrr : high.l.l.r.r.r.r.l.l.l.r.l.r.l.r.l.r.r.ok :=
  Task.join high.l.l.r.r.r.r.l.l.l.r.l.r.l.r.l.r.r pass_llrrrrlllrlrlrlrrl pass_llrrrrlllrlrlrlrrr

theorem pass_llrrrrlllrlrlrlr : high.l.l.r.r.r.r.l.l.l.r.l.r.l.r.l.r.ok :=
  Task.join high.l.l.r.r.r.r.l.l.l.r.l.r.l.r.l.r pass_llrrrrlllrlrlrlrl pass_llrrrrlllrlrlrlrr

theorem pass_llrrrrlllrlrlrl : high.l.l.r.r.r.r.l.l.l.r.l.r.l.r.l.ok :=
  Task.join high.l.l.r.r.r.r.l.l.l.r.l.r.l.r.l pass_llrrrrlllrlrlrll pass_llrrrrlllrlrlrlr

theorem pass_llrrrrlllrlrlrrl : high.l.l.r.r.r.r.l.l.l.r.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1fd3518e6763b0b41e9a83d8d6c1c7ec1c3ec6b438359aaa6a8ec7610d9a6a5a6a98
  decide +kernel

theorem pass_llrrrrlllrlrlrrrl : high.l.l.r.r.r.r.l.l.l.r.l.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x73e0ec6d9b03c79a1cd8e6e1a0e5a9aa63ce19f0d53474cdb1ad1684e6c7370d46e34d9ce11b8b9c731355aa1736366c2d69a93669a94d5548e69cdc26e2e6691b8b54d545d2ad5326ab53328
  decide +kernel

theorem pass_llrrrrlllrlrlrrrr : high.l.l.r.r.r.r.l.l.l.r.l.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1fc79b03e1e6e078d9b0f8738d9c01fb1b360f6366c07b1b360f635a0e761b363668763b0d9a600fe1e780e7e06e6e0f8736366c01fb1d8387d0cf61b34d47a2079f03e6c3d8e6c03c6cd87c366c6cd81b363668e6c6cd86ccd078e70e668e6c6cd86ccd0e71cc5b3636620fe0fb01f6366e07ce1cce601ec366c6b43d86a8d9b1b361aa6cd8d9a88d9b1b36869ad8d49b363662d5500
  decide +kernel

theorem pass_llrrrrlllrlrlrrr : high.l.l.r.r.r.r.l.l.l.r.l.r.l.r.r.r.ok :=
  Task.join high.l.l.r.r.r.r.l.l.l.r.l.r.l.r.r.r pass_llrrrrlllrlrlrrrl pass_llrrrrlllrlrlrrrr

theorem pass_llrrrrlllrlrlrr : high.l.l.r.r.r.r.l.l.l.r.l.r.l.r.r.ok :=
  Task.join high.l.l.r.r.r.r.l.l.l.r.l.r.l.r.r pass_llrrrrlllrlrlrrl pass_llrrrrlllrlrlrrr

theorem pass_llrrrrlllrlrlr : high.l.l.r.r.r.r.l.l.l.r.l.r.l.r.ok :=
  Task.join high.l.l.r.r.r.r.l.l.l.r.l.r.l.r pass_llrrrrlllrlrlrl pass_llrrrrlllrlrlrr

theorem pass_llrrrrlllrlrl : high.l.l.r.r.r.r.l.l.l.r.l.r.l.ok :=
  Task.join high.l.l.r.r.r.r.l.l.l.r.l.r.l pass_llrrrrlllrlrll pass_llrrrrlllrlrlr

theorem pass_llrrrrlllrlrr : high.l.l.r.r.r.r.l.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1fe39e07cf06cec79c00fc1f1dc0771c723e3b0e9e60e761ba007fc3e06e3cd8771b803f87c0e71db1b60ecd007b1f1e03d8f8e03763b83b361b71b03b1e6c1d4dac07c3ce1e61b69a34798cd6c800f70f8f8f007f60fb01ee70d9b079b1b3401be31e6e1b36074ee286f28e0f876763b073c39d036ce98e66c0dd3a363478cd69a60db29cd51b500
  decide +kernel

theorem pass_llrrrrlllrlr : high.l.l.r.r.r.r.l.l.l.r.l.r.ok :=
  Task.join high.l.l.r.r.r.r.l.l.l.r.l.r pass_llrrrrlllrlrl pass_llrrrrlllrlrr

theorem pass_llrrrrlllrl : high.l.l.r.r.r.r.l.l.l.r.l.ok :=
  Task.join high.l.l.r.r.r.r.l.l.l.r.l pass_llrrrrlllrll pass_llrrrrlllrlr

theorem pass_llrrrrlllrr : high.l.l.r.r.r.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x1fec6cd83d207d81f70d9cc1ec6b41ee0e66b646b4d43e61b35307b0d9a6a3d1a371e3a1ccda7886aa6cd8d9a20f33d16359aa07d319d531b3b1ad1683b34d43f3e07cd87a6a03e63b01fcc60fa0f61e6c38e786a78ec23c69e26ccb6641f30d9a9a81e6366b0ba6a4d69b2d46aa5a8d6a551f4e86399e8cc3540fd0ceb49d0e674d68b40
  decide +kernel

theorem pass_llrrrrlllr : high.l.l.r.r.r.r.l.l.l.r.ok :=
  Task.join high.l.l.r.r.r.r.l.l.l.r pass_llrrrrlllrl pass_llrrrrlllrr

theorem pass_llrrrrlll : high.l.l.r.r.r.r.l.l.l.ok :=
  Task.join high.l.l.r.r.r.r.l.l.l pass_llrrrrllll pass_llrrrrlllr

theorem pass_llrrrrllr : high.l.l.r.r.r.r.l.l.r.ok := by
  apply Task.checked _ 0x7f0ec6cd7303f87c079bc780e7e073639b1cb400
  decide +kernel

theorem pass_llrrrrll : high.l.l.r.r.r.r.l.l.ok :=
  Task.join high.l.l.r.r.r.r.l.l pass_llrrrrlll pass_llrrrrllr

theorem pass_llrrrrlrll : high.l.l.r.r.r.r.l.r.l.l.ok := by
  apply Task.checked _ 0x78ec36cd8e47639b0d6d1ad46d306d34d99c9ca1b334d3671a6a35a0ef81b8e9f1c81dc371b839a9e351b2d9b11cab6664d83f83ec073ec0f38d1d9b1b20736c353b1b361366c6cc5b36352366696aa6a839e61b1b26d5331d9b1b23b8d8d9b40e5ca763935a710d72e51b0d56a99a0d9b1b2729cf38c368d98d51ab9503669ccd86d4ce474f38e436371b0d5b54ac6c6a0
  decide +kernel

theorem pass_llrrrrlrlrllll : high.l.l.r.r.r.r.l.r.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x794ece39c0db9436d46365ccd26c6c8db36371b07b839e1b8f1b41b3c68d96cd20738e4d9c7237873b073b0d86cb669356a36a6078e4da64dc73a1b8e1b2d9936364372a1b334b5a99a4d8d983959b656a2b50
  decide +kernel

theorem pass_llrrrrlrlrlllrl : high.l.l.r.r.r.r.l.r.l.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x6d4db360dd836e51c365b3626ad51ab523b1ce1b36366c1d8d9b836e1cd86cd9b0d9cd01cb366c6c8dc6c6e386d8da35a6072e4d9b1b239e1b61cec3706cd935a8d5a9835b8ad41b363662dc9b1b24d56a35660
  decide +kernel

theorem pass_llrrrrlrlrlllrr : high.l.l.r.r.r.r.l.r.l.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x7d8d9c1ec6cd80f3707b1b60794db339c036699b36366c1b38d9b1b341b34d9b1a8d96e3483ec6cd83dc371cdb007b1cd83d8d9cf00e786cd8d9b0763cf039d86cd9b06cf1b0e5cd8806e39b0e6c6cd8366e1b8db06cda3698366c6cd86ccc6d8db0db1ad90d94366c6cd86a6d8da369ad4351b3634b5a99a40
  decide +kernel

theorem pass_llrrrrlrlrlllr : high.l.l.r.r.r.r.l.r.l.r.l.l.l.r.ok :=
  Task.join high.l.l.r.r.r.r.l.r.l.r.l.l.l.r pass_llrrrrlrlrlllrl pass_llrrrrlrlrlllrr

theorem pass_llrrrrlrlrlll : high.l.l.r.r.r.r.l.r.l.r.l.l.l.ok :=
  Task.join high.l.l.r.r.r.r.l.r.l.r.l.l.l pass_llrrrrlrlrllll pass_llrrrrlrlrlllr

theorem pass_llrrrrlrlrllr : high.l.l.r.r.r.r.l.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x7c7b86e37403e1f1dc0753bc38e40
  decide +kernel

theorem pass_llrrrrlrlrll : high.l.l.r.r.r.r.l.r.l.r.l.l.ok :=
  Task.join high.l.l.r.r.r.r.l.r.l.r.l.l pass_llrrrrlrlrlll pass_llrrrrlrlrllr

theorem pass_llrrrrlrlrlr : high.l.l.r.r.r.r.l.r.l.r.l.r.ok := by
  apply Task.checked _ 0x1dc39c3b1c9b32d9a4da8da9b079f1a0e71b836696cd26ad46ad63681b4dc59b38e41ae5366726d330da0
  decide +kernel

theorem pass_llrrrrlrlrl : high.l.l.r.r.r.r.l.r.l.r.l.ok :=
  Task.join high.l.l.r.r.r.r.l.r.l.r.l pass_llrrrrlrlrll pass_llrrrrlrlrlr

theorem pass_llrrrrlrlrrl : high.l.l.r.r.r.r.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1fe63cc07f3707b1cd801f361e6c1e358f1ae078d4f1ac3669c6cd8e6c03e6e0f6366c0f1ce39c1ec366c6cd80f1ce39c1ec366c6cd81b8e6c39b1cc366e1b3706cd8d401e71d3b073b0e671ce3603f0f8db03b8dc1d9b1b340ecd879a61e39b0d98ec6cd840f3cec073e0e79c720734e39b1cc3669b370d4365b3626ae6507e3b07b1e7803ec1f9e01b66e1b360f61cf0e9e343a6d1ad403c7361ce3476366c3546cd8d9b0d4dc6d1b4d846cd8d98b66d1b4c4d9996cca00
  decide +kernel

theorem pass_llrrrrlrlrrr : high.l.l.r.r.r.r.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1fe63cc07f31e601f361e6c1b53c6a1b4da356cd20f9b0f360f1a9e3583c6a78d46cd2d9a4079c74e8738e6c0f38e9d0e71cce6603c6c6b94d8d91dc366c39a5cd26b3586b53600
  decide +kernel

theorem pass_llrrrrlrlrr : high.l.l.r.r.r.r.l.r.l.r.r.ok :=
  Task.join high.l.l.r.r.r.r.l.r.l.r.r pass_llrrrrlrlrrl pass_llrrrrlrlrrr

theorem pass_llrrrrlrlr : high.l.l.r.r.r.r.l.r.l.r.ok :=
  Task.join high.l.l.r.r.r.r.l.r.l.r pass_llrrrrlrlrl pass_llrrrrlrlrr

theorem pass_llrrrrlrl : high.l.l.r.r.r.r.l.r.l.ok :=
  Task.join high.l.l.r.r.r.r.l.r.l pass_llrrrrlrll pass_llrrrrlrlr

theorem pass_llrrrrlrr : high.l.l.r.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x7e70f1d39b00
  decide +kernel

theorem pass_llrrrrlr : high.l.l.r.r.r.r.l.r.ok :=
  Task.join high.l.l.r.r.r.r.l.r pass_llrrrrlrl pass_llrrrrlrr

theorem pass_llrrrrl : high.l.l.r.r.r.r.l.ok :=
  Task.join high.l.l.r.r.r.r.l pass_llrrrrll pass_llrrrrlr

theorem pass_llrrrrr : high.l.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x7ff381f9c00ff9c0ff0f38001fec1f600ff60fb003f703f3c80f38e70d9b079c78f41d3a8d680ecd8e4766c6cd81e6c36713c6cd86d363901fe4f881fd26079c7a3b41d4ecc8e9767083ce3cd1d0ea99cd9b0ba6b440766c6cda0ecd8d9ac0ec6cd86b94daa36479c366e0ec6c5a6cad46a003ff983e807e603fd0c1f607ec1c766c6cd43aa1d698cf31b361a74d6883b36366c00
  decide +kernel

theorem pass_llrrrr : high.l.l.r.r.r.r.ok :=
  Task.join high.l.l.r.r.r.r pass_llrrrrl pass_llrrrrr

theorem pass_llrrr : high.l.l.r.r.r.ok :=
  Task.join high.l.l.r.r.r pass_llrrrl pass_llrrrr

theorem pass_llrr : high.l.l.r.r.ok :=
  Task.join high.l.l.r.r pass_llrrl pass_llrrr

theorem pass_llr : high.l.l.r.ok :=
  Task.join high.l.l.r pass_llrl pass_llrr

theorem pass_ll : high.l.l.ok :=
  Task.join high.l.l pass_lll pass_llr

theorem pass_lrl : high.l.r.l.ok := by
  apply Task.checked _ 0x1bca36369c35a5369b38d91b8e36c7c0d9b4e51b1ad99a4d81bce1b2e41cab78d46d91aad53a86ce236d4e39886ad9528
  decide +kernel

theorem pass_lrrlll : high.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_lrrllrl : high.l.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1ad4d8e4b671a5b4d8d926d51b4c4da8ae6978d26b51b3176398bb1b31355aa356a989aae591aad64da1763662ec6ce13965b332355aa70bb1b3616d8d9b09b334b66691acb6664da1366696b4cd2366973349ad09b4b2d69c6c914
  decide +kernel

theorem pass_lrrllrrll : high.l.r.r.l.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_lrrllrrlrl : high.l.r.r.l.l.r.r.l.r.l.ok := by
  apply Task.checked _ 0x6ce2b66d14e55b2a2b672b9456cec57628a6b54ab55aa5452
  decide +kernel

theorem pass_lrrllrrlrrlll : high.l.r.r.l.l.r.r.l.r.r.l.l.l.ok := by
  apply Task.checked _ 0x1
  decide +kernel

theorem pass_lrrllrrlrrllrl : high.l.r.r.l.l.r.r.l.r.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1b334d4d9b1a6a356a8d9ab942d9b1c9a9b36366351aad51ad4e65cd2139a5e349ab546cc5d8e62ec6cc4d56a8d5aa708
  decide +kernel
