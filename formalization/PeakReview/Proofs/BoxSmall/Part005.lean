module

public import PeakReview.Proofs.BoxSmall.Part004

/-! Appendix B, small tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7870 leaves, numbered 38635 through 46504 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.SmallProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrlllllrrrllllrlrllrlrrrrrrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r.l.r.r.r.r.r.r.l.r.r.l.ok := by
  apply Task.checked _ 0x6ce3663666c35a71b1ae38366e1d86b6386ada3c3b10dab1ad35a3969cb40e59cb1cb3473566ac0d97272e472ce586d8d5a9ab506cd39b035b1c7269a9ad353a635a7446b34d69b341cb2b5666a3ad03b1d1d269a6cce4d668d9ac6cd8366b1d861accd59b2c72ce581aad96a6c78a3b360753b28f503667272e46ccd98d99b306d8cdb618d99b630d66b31acd980
  decide +kernel

theorem pass_llrlllllrrrllllrlrllrlrrrrrrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r.l.r.r.r.r.r.r.l.r.r.r.ok := by
  apply Task.checked _ 0x799b0f3360ae9d14db1d33a741b1cd6c386d8d8e39b1c1ad35a33a5363566c6acc6c35659b1b34d81ad36699b0d69b3360ead87a06ad4d69ad0d69ad1d3a03b387670574a9b4ce3670d9c6ce0d56c6cd86b4f035a6b61d3a1e2366b4d686b4d68e9d00f5a3d0ae9d147c55d2a0fa3d0aec7451d5d2a1359b31acd98758eb0758eb08
  decide +kernel

theorem pass_llrlllllrrrllllrlrllrlrrrrrrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r.l.r.r.r.r.r.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r.l.r.r.r.r.r.r.l.r.r pass_llrlllllrrrllllrlrllrlrrrrrrlrrl pass_llrlllllrrrllllrlrllrlrrrrrrlrrr

theorem pass_llrlllllrrrllllrlrllrlrrrrrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r.l.r.r.r.r.r.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r.l.r.r.r.r.r.r.l.r pass_llrlllllrrrllllrlrllrlrrrrrrlrl pass_llrlllllrrrllllrlrllrlrrrrrrlrr

theorem pass_llrlllllrrrllllrlrllrlrrrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r.l.r.r.r.r.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r.l.r.r.r.r.r.r.l pass_llrlllllrrrllllrlrllrlrrrrrrll pass_llrlllllrrrllllrlrllrlrrrrrrlr

theorem pass_llrlllllrrrllllrlrllrlrrrrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r.l.r.r.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1d3a2b4d9ab51ae4d68e91b0e9d15a6cd58d69a98d83ab475a0f63c2b475684d69ad1d3a1d3a236c6acd5871b6386cd638d9c1ad36366c35b1e06cb33539a8d9a6d8355b4760e747a06ad4d69ad0e5a72d1ad35a036569b3364d86ad35a6c1e3c1e8f09ad35a3a743a7446ce3635c70d69c7235b1c7498d5a9ad351cb4d68e980
  decide +kernel

theorem pass_llrlllllrrrllllrlrllrlrrrrrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r.l.r.r.r.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x7356a4e36a70e6ac9c6d3836c75a6b41c73ab0e1b63d238e74703969cb45b33663666cc36731b3606d86b4d4b6669b2733636437072d3968b59b31acd87363c0db0d596cb3961b81ad3cb1cb926d0d69cd4da0366ad46b4d68d726b40da66cc6cce61b8e3663671b06ad68d8d9b0d69b1ac39b1b61d86b6381b635a6a6b4d680
  decide +kernel

theorem pass_llrlllllrrrllllrlrllrlrrrrrrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r.l.r.r.r.r.r.r.r.r.r.l.ok := by
  apply Task.checked _ 0x6d33663699b30dd69a871ba31bb0e3660d69ad172e4e5a399b1ccd81b1b2d59ab0d86ad4b56a6cb90d8d6c6c1d9a6c8e66c6c9b38e436d83a6b46e0ec72cd86da1b4d80db1ad35a35a6b40
  decide +kernel

theorem pass_llrlllllrrrllllrlrllrlrrrrrrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r.l.r.r.r.r.r.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1cd69a938db270e6ad49c6d93836c75a6b41c6ceb4d68386d8eb4d6838d9d69ad070397272e45b33718d99b30d9d31b3a606d86b4d68b666cc6ccd9876c33b18ed19e3037072e4e5a2d99b31b33661b3a63674c0db0d69ad16ccd98d99c8ec6731d33606e06b4eccd98d66cc1d33a9c399ce0eb1e073660d69d66c6ce0d9cc6ce1e236cc0366b4d472d35a35c9ae40
  decide +kernel

theorem pass_llrlllllrrrllllrlrllrlrrrrrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r.l.r.r.r.r.r.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r.l.r.r.r.r.r.r.r.r.r pass_llrlllllrrrllllrlrllrlrrrrrrrrrl pass_llrlllllrrrllllrlrllrlrrrrrrrrrr

theorem pass_llrlllllrrrllllrlrllrlrrrrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r.l.r.r.r.r.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r.l.r.r.r.r.r.r.r.r pass_llrlllllrrrllllrlrllrlrrrrrrrrl pass_llrlllllrrrllllrlrllrlrrrrrrrrr

theorem pass_llrlllllrrrllllrlrllrlrrrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r.l.r.r.r.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r.l.r.r.r.r.r.r.r pass_llrlllllrrrllllrlrllrlrrrrrrrl pass_llrlllllrrrllllrlrllrlrrrrrrrr

theorem pass_llrlllllrrrllllrlrllrlrrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r.l.r.r.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r.l.r.r.r.r.r.r pass_llrlllllrrrllllrlrllrlrrrrrrl pass_llrlllllrrrllllrlrllrlrrrrrrr

theorem pass_llrlllllrrrllllrlrllrlrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r.l.r.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r.l.r.r.r.r.r pass_llrlllllrrrllllrlrllrlrrrrrl pass_llrlllllrrrllllrlrllrlrrrrrr

theorem pass_llrlllllrrrllllrlrllrlrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r.l.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r.l.r.r.r.r pass_llrlllllrrrllllrlrllrlrrrrl pass_llrlllllrrrllllrlrllrlrrrrr

theorem pass_llrlllllrrrllllrlrllrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r.l.r.r.r pass_llrlllllrrrllllrlrllrlrrrl pass_llrlllllrrrllllrlrllrlrrrr

theorem pass_llrlllllrrrllllrlrllrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r.l.r.r pass_llrlllllrrrllllrlrllrlrrl pass_llrlllllrrrllllrlrllrlrrr

theorem pass_llrlllllrrrllllrlrllrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r.l.r pass_llrlllllrrrllllrlrllrlrl pass_llrlllllrrrllllrlrllrlrr

theorem pass_llrlllllrrrllllrlrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r.l pass_llrlllllrrrllllrlrllrll pass_llrlllllrrrllllrlrllrlr

theorem pass_llrlllllrrrllllrlrllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x758eb0a
  decide +kernel

theorem pass_llrlllllrrrllllrlrllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x7ac758574e8a6ce9d13636c6b4d689c3674e89b1b635a6b44e0ecccd876666c0eb6635b30b361d6cc6b9859b04d69ad1d3a1d3a21d63ac2ba54d9d3a26c6d35a6b44e1b3a744d8d9ad35a27076666c3b3336075c9ae459b0eb935a2cd826b4d68e9d0e9d1056b366359b30a3d63ac2b53674e89b1cd69ad1ad35a0e1b3a744e39ad3535a61c1d9a6c3acd81d69ad1d266c3d32cd826b4d4e9d0e9d10eb1d615a9b34e39ab3470d9c734e0eac7583ab61d684d5a9d3a1d3a20ad66cc6cd9850a
  decide +kernel

theorem pass_llrlllllrrrllllrlrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r.r pass_llrlllllrrrllllrlrllrrl pass_llrlllllrrrllllrlrllrrr

theorem pass_llrlllllrrrllllrlrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.r pass_llrlllllrrrllllrlrllrl pass_llrlllllrrrllllrlrllrr

theorem pass_llrlllllrrrllllrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.l pass_llrlllllrrrllllrlrlll pass_llrlllllrrrllllrlrllr

theorem pass_llrlllllrrrllllrlrlrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x6b4d68d99c9b2e4366726cb91ce38dd863666cc0
  decide +kernel

theorem pass_llrlllllrrrllllrlrlrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1b2d394dc66cc6ccd83999b1b326cd8d8d70d9c7039b560d69ad1b83566cb1cae586e86cd8369ad1c6ce1b38e1b3658d72c374399b0d9c6e1d06b4d4e6c35b0d6c70d699ad58d1d86b98e06cd69ad0d69ad1b339366681cb396395a36ac6ab5606cb36c5c8e59d2c36ad46acd95a83667380d6c71d89ad8ec3a46b46ad4d69ad0d69a9ad63a06b4e369ad072b4cd6ac6b0ec1ad3b0e93a74633666cc6b346b366366c1d8bc43599aad96395cb0355ab34c7980
  decide +kernel

theorem pass_llrlllllrrrllllrlrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.l.l pass_llrlllllrrrllllrlrlrlll pass_llrlllllrrrllllrlrlrllr

theorem pass_llrlllllrrrllllrlrlrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1b339365c8d66cc6b3660ecc7661d63ac0
  decide +kernel

theorem pass_llrlllllrrrllllrlrlrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x7ad875a1d68f419d3a3a7430f8b33a5d260eb475a0
  decide +kernel

theorem pass_llrlllllrrrllllrlrlrlrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x1d68eb42ba74535a6b46b4d6874e89b1b35a6a35a6a6b34d90d874cd69d0d3635ab1ad86c1e63b0eb1d60cd8e669cb46ccd98d99b06b363670d66b47381cdd303b1d1d8f066c6acd97235a39d01ad3b17899b0d69ad83ab661d6c06b4d68e5c9ae435a6b47663b300eb475a15d2a6b33639c6c366c6b83666c6d3361ad8d6c0e9ad1e87a2356a6b4d686b4d68eb1d00
  decide +kernel

theorem pass_llrlllllrrrllllrlrlrlrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.l.r.r.r.r.ok := by
  apply Task.checked _ 0x1d98ecc3ac75833663719b31b33661b6374e838e6d5a870e6c71b68c1b336369c70d99cce0d5a6acd58d361ad3599b01b63566b4d680ecc7661d63ac19cc6cce4d99a399c6cc6ccd83666cc6b386b4d6c39c0e6d6980
  decide +kernel

theorem pass_llrlllllrrrllllrlrlrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.l.r.r.r pass_llrlllllrrrllllrlrlrlrrrl pass_llrlllllrrrllllrlrlrlrrrr

theorem pass_llrlllllrrrllllrlrlrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.l.r.r pass_llrlllllrrrllllrlrlrlrrl pass_llrlllllrrrllllrlrlrlrrr

theorem pass_llrlllllrrrllllrlrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.l.r pass_llrlllllrrrllllrlrlrlrl pass_llrlllllrrrllllrlrlrlrr

theorem pass_llrlllllrrrllllrlrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.l pass_llrlllllrrrllllrlrlrll pass_llrlllllrrrllllrlrlrlr

theorem pass_llrlllllrrrllllrlrlrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.l.ok := by
  apply Task.checked _ 0x1cb4e5a3719b26cce436c66e31b33661b5a63a5d3a0d8e6acd69ad070da6e9d071cdab50c0
  decide +kernel

theorem pass_llrlllllrrrllllrlrlrrlrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1e8f0cce9d1d2639669a6acd58d6835ac6b660d74a9accd972738c6874eb303d163666cc6ccd986b399c359cce07663ac3ad1d680ee19d2766c2e91d2ce961b334e536c66cc6cce0e671b1b326cd8d6c35a700
  decide +kernel

theorem pass_llrlllllrrrllllrlrlrrlrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x763393b1723a59cb0d5a9cb4d472d353666c6c83666d36835a69ad35b0760ec59d2c6b46ccd364d9c6c6cce0d9c71b89b363c35b1c06b5b1ad06ccd59b2c72ce583cc0e99b38e364d69c7239c661d69b075cb1a3a1ae9c727a263acc3aa43719b26cce47366b4d6838db618e6d5871b8c1b56a35a6748d8e6b470db1a71b30d69ad1ad35a1d2c6c6b5635cb0d86b4cd8e71b00
  decide +kernel

theorem pass_llrlllllrrrllllrlrlrrlrllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x6ccdc63666cc359b63a5d3a0e1acda6e91c0eccd8799c1d68eb40
  decide +kernel

theorem pass_llrlllllrrrllllrlrlrrlrllrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r.l.l.r.r.r.l.ok := by
  apply Task.checked _ 0x75d63b0f1e0c3af1660eb47a0
  decide +kernel

theorem pass_llrlllllrrrllllrlrlrrlrllrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r.l.l.r.r.r.r.ok := by
  apply Task.checked _ 0x7c5e266c3ccd83ab475a0ce9d1d63b06372c673687337074cda35b072e4e58cd9ab1a3666cd83599b31d81d8f30e9d83a75874e81cb4d68d99c9b3390d99b31b33661acd98d66cc03ad875a1d68f419d3a3a7431ad8e3c4d6c71d23a59a35a6a72d39686b34d68d9ac73600eb47a15d63ac29aae99d2635ad35835ac760d6cc6b672c61d3b303d163666cc6ccd986ce3a69c36673381d9b0eb0eb475a01e8abac7614e9d1d274b19b3366359b0d66ce1acd83ac787880
  decide +kernel

theorem pass_llrlllllrrrllllrlrlrrlrllrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r.l.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r.l.l.r.r.r pass_llrlllllrrrllllrlrlrrlrllrrrl pass_llrlllllrrrllllrlrlrrlrllrrrr

theorem pass_llrlllllrrrllllrlrlrrlrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r.l.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r.l.l.r.r pass_llrlllllrrrllllrlrlrrlrllrrl pass_llrlllllrrrllllrlrlrrlrllrrr

theorem pass_llrlllllrrrllllrlrlrrlrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r.l.l.r pass_llrlllllrrrllllrlrlrrlrllrl pass_llrlllllrrrllllrlrlrrlrllrr

theorem pass_llrlllllrrrllllrlrlrrlrll : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r.l.l pass_llrlllllrrrllllrlrlrrlrlll pass_llrlllllrrrllllrlrlrrlrllr

theorem pass_llrlllllrrrllllrlrlrrlrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x73370d6c35b1ad8396738e7066d8e586d8ce9ad581b4cd98d9ce03a7474e1d3cc3a740d69ad1b33939721b33663972359b31acd980ec71c9ad8e391aec586acd69a8e5a6a6ccd3640
  decide +kernel
