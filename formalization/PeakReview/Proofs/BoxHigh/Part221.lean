module

public import PeakReview.Proofs.BoxHigh.Part220

/-! Appendix B, high tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7882 leaves, numbered 1711094 through 1718975 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.HighProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_lllrrrrllrrl : high.l.l.l.r.r.r.r.l.l.r.r.l.ok := by
  apply Task.checked _ 0x7b1db1b380e79e074dcb03b1b39c1b4d365a8d951d8d9b0d1ce3a6399b0d553669a91b398d9b0d3669a936550edb1b360f1b4d41f1b43cd0e6ccd1d8e70d074d2d354d543a6e516c9b2ad4a6cd968e6c6ce1a8da8d72a4d0e751b1b26aa9b5639e1a3572a35aa498d4
  decide +kernel

theorem pass_lllrrrrllrrr : high.l.l.l.r.r.r.r.l.l.r.r.r.ok := by
  apply Task.checked _ 0x73cb91bb1d9b073ad074ecd0d81b7286dba288ee1ce1cf3639b06d9b1b3606b9c6ce0d9b36366c06e6c738366cd8d9b03ca6b66680ec73706d9b1b360db36350e66cd8d98738d50d9b34d46cd1b353990366d4d9b33438e46e370d93666a9b349ab51ab520d9d4dccd0e391b38e4d9a6c9aa6a86d40dcaea50d6a72d35a944e6cd86d1b49a9b4d9a39c7386cb0d5ccd2355ccd270d46e546e5496cd8d9b0d4d9a6b51ad344d99a5aa8d99a5aa9a2d5555355355525a8
  decide +kernel

theorem pass_lllrrrrllrr : high.l.l.l.r.r.r.r.l.l.r.r.ok :=
  Task.join high.l.l.l.r.r.r.r.l.l.r.r pass_lllrrrrllrrl pass_lllrrrrllrrr

theorem pass_lllrrrrllr : high.l.l.l.r.r.r.r.l.l.r.ok :=
  Task.join high.l.l.l.r.r.r.r.l.l.r pass_lllrrrrllrl pass_lllrrrrllrr

theorem pass_lllrrrrll : high.l.l.l.r.r.r.r.l.l.ok :=
  Task.join high.l.l.l.r.r.r.r.l.l pass_lllrrrrlll pass_lllrrrrllr

theorem pass_lllrrrrlr : high.l.l.l.r.r.r.r.l.r.ok := by
  apply Task.checked _ 0x73bc0ee1b8d83c7781bf03b1b71ba1ba380f1b6e1e381b367280e786c6d9a386cd61bc356369c6d89b6436a58371ae6c1ce6c36b06b37235b26c1af1f039b1b47366c360e6c6ce61d8d9b9a0d9b341b34d636a71b31ad039b1ce4d961b46cb64d06d336636668d9a6cd26c6ad64c6c0
  decide +kernel

theorem pass_lllrrrrl : high.l.l.l.r.r.r.r.l.ok :=
  Task.join high.l.l.l.r.r.r.r.l pass_lllrrrrll pass_lllrrrrlr

theorem pass_lllrrrrr : high.l.l.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x79b0f8735b03c6b98e6730369b346e39c366c6cc1b4d8e66c6b40db1b2c73e2e42e4e566e56a8ad45c86b4b646ce398b59b31356a0
  decide +kernel

theorem pass_lllrrrr : high.l.l.l.r.r.r.r.ok :=
  Task.join high.l.l.l.r.r.r.r pass_lllrrrrl pass_lllrrrrr

theorem pass_lllrrr : high.l.l.l.r.r.r.ok :=
  Task.join high.l.l.l.r.r.r pass_lllrrrl pass_lllrrrr

theorem pass_lllrr : high.l.l.l.r.r.ok :=
  Task.join high.l.l.l.r.r pass_lllrrl pass_lllrrr

theorem pass_lllr : high.l.l.l.r.ok :=
  Task.join high.l.l.l.r pass_lllrl pass_lllrr

theorem pass_lll : high.l.l.l.ok :=
  Task.join high.l.l.l pass_llll pass_lllr

theorem pass_llrll : high.l.l.r.l.l.ok := by
  apply Task.checked _ 0x1b363670b66c6cd1366696b323656a62d99a5a9aa64d5a99a5aa32d554d5552
  decide +kernel

theorem pass_llrlrlll : high.l.l.r.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1f31b3c74da1838f98d9cd8e60d6cc6cd583a6d874d07b0ec6d83d1ce0e66ccd46b4d86cd8d61ad358d41cec35a8cd9a6a535a6b45a474d48f8f43707d0e3b1b36586b4d7a8c1d368dd01e733438e6c6a9b239ec6cd0ed0ecd86ad1d21d4b4b5a5476689cce539a9668a1d8d9ccc356a86b58d9ac35a6b0da6b1ac3669ac6b1ac8d966c6cb3c61ad396686b68d1acd9a28d554d956aa4356a954
  decide +kernel

theorem pass_llrlrllrl : high.l.l.r.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x78cf61b3436696cda366239a5d8d9c27542f61b3391e346cd8d9ad0b5a6cd44770dc6c353b1ccd84d699a5aa84ea956b4aa8dd33499d53172e4cdaa4b9696aa9335a5498
  decide +kernel

theorem pass_llrlrllrrllll : high.l.l.r.l.r.l.l.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x6b358e67872c35366c78cd135a536976709b5a476531758b4d535996689aa8
  decide +kernel

theorem pass_llrlrllrrlllr : high.l.l.r.l.r.l.l.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x6ce9b87361ce360e71cc7370dc1b3636635a731b603719b363646cd8d98d99b1b20d9cd8e61e38d8d9b1b1b21b36359b0366c7386cd86cd68d86ce36366c35b1b06ccd98d66c6d8359a6cd3606cd8d4d963666c726ac1b36364d9635a69b26cb0d9a6b40d69b33661ad366686d39e06b4d9a366b6cc0e6a739986ad681b36370d98d9b1b1b235a6ccd86b8d6780e59eb0e1e366c68f86b360e66c9b481ad68da8dd1b0d6cd1d4730d99b1c9ab1d35b0da1e2cd356680
  decide +kernel

theorem pass_llrlrllrrlll : high.l.l.r.l.r.l.l.r.r.l.l.l.ok :=
  Task.join high.l.l.r.l.r.l.l.r.r.l.l.l pass_llrlrllrrllll pass_llrlrllrrlllr

theorem pass_llrlrllrrllr : high.l.l.r.l.r.l.l.r.r.l.l.r.ok := by
  apply Task.checked _ 0x6ce6d0d9b0e6d1b51cc371cce63c6c6e360736c359b3607398f1c3666cc6cd8db0369b361ad680d6b4751cc7331b336639c6c73360d669b34d98356cd1b50d56cd8da1d51d4c0e71a6a6d3639c3671cc1aae669a836a6696e2d98ec8db27509ab5a46e6530
  decide +kernel

theorem pass_llrlrllrrll : high.l.l.r.l.r.l.l.r.r.l.l.ok :=
  Task.join high.l.l.r.l.r.l.l.r.r.l.l pass_llrlrllrrlll pass_llrlrllrrllr

theorem pass_llrlrllrrlrllll : high.l.l.r.l.r.l.l.r.r.l.r.l.l.l.l.ok := by
  apply Task.checked _ 0x6ee383f987ac1d4ec03786ccd1f383671ae9303c6c732770d98d5cb51b51b072ad9b1a7320e96972e4cd696a6266e6530fc66c1eb07b0d99ac3c6879e0db46c399a6c9ab1b383b1b4e4d586ad43a66c731acd86b35886b352ad6950
  decide +kernel

theorem pass_llrlrllrrlrlllrl : high.l.l.r.l.r.l.l.r.r.l.r.l.l.l.r.l.ok := by
  apply Task.checked _ 0x1d3fb07d03b38c766c6c1b64e9b3301f8c7669b30ec3cc6b47481e787383d8d9c1da1e359a3c46ad3996a36a83f0f0f1c1b358d5a59b00fb343c3b1872cd8d9668766c356873363a966c35359a91e99ac359ac3b346c3669b346c6b48e65b26b4d361ab4d43666cc39669b2cd1a35a59b1b345ad20
  decide +kernel

theorem pass_llrlrllrrlrlllrr : high.l.l.r.l.r.l.l.r.r.l.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x6d8f9e0d9b07f0fc074ec8db407670dd1b4730ee361e63d8d836a73998366c03f30f9e1bc80f27b1d38078bd84db48e995e2f138dcca6261fe61eb07a63b01f8cd81ec6d4e4d583d36680f617a26d2da478b4e58d69670b59ac4d56c81e3c3635e635a1b94353e1e1b1e71b0d99b30ecd86b43b1b385cd486b41ae9ce23732d4398ea993cc6da8da361d9b0d9c9ab1b381b3634d9c6399b1cc6cd3606d5a361b334b56c4ce60e65732d4d9a69ac356a8e620
  decide +kernel

theorem pass_llrlrllrrlrlllr : high.l.l.r.l.r.l.l.r.r.l.r.l.l.l.r.ok :=
  Task.join high.l.l.r.l.r.l.l.r.r.l.r.l.l.l.r pass_llrlrllrrlrlllrl pass_llrlrllrrlrlllrr

theorem pass_llrlrllrrlrlll : high.l.l.r.l.r.l.l.r.r.l.r.l.l.l.ok :=
  Task.join high.l.l.r.l.r.l.l.r.r.l.r.l.l.l pass_llrlrllrrlrllll pass_llrlrllrrlrlllr

theorem pass_llrlrllrrlrllr : high.l.l.r.l.r.l.l.r.r.l.r.l.l.r.ok := by
  apply Task.checked _ 0x1e3b1ecd83e786c0ed1e680dd3e66c1ecd079a3035b1b3586e363c5e261b635b0e669e2e4c0
  decide +kernel

theorem pass_llrlrllrrlrll : high.l.l.r.l.r.l.l.r.r.l.r.l.l.ok :=
  Task.join high.l.l.r.l.r.l.l.r.r.l.r.l.l pass_llrlrllrrlrlll pass_llrlrllrrlrllr

theorem pass_llrlrllrrlrlr : high.l.l.r.l.r.l.l.r.r.l.r.l.r.ok := by
  apply Task.checked _ 0x7d87636e307b0e6d80f3b079d81e6d8366d0e66d36706cf47b00f8e361cd8d69ccd81b3963666bb383d9b000
  decide +kernel

theorem pass_llrlrllrrlrl : high.l.l.r.l.r.l.l.r.r.l.r.l.ok :=
  Task.join high.l.l.r.l.r.l.l.r.r.l.r.l pass_llrlrllrrlrll pass_llrlrllrrlrlr

theorem pass_llrlrllrrlrr : high.l.l.r.l.r.l.l.r.r.l.r.r.ok := by
  apply Task.checked _ 0x7c7636c1ec3b1b39b4039e70738dc63b1b86cd8db803e1e36741e8ec7a3d9837406cd68d9c35a36738e1ccd69b381b33c981cd394db1cf8d0dd35074d4ee386bc4ce60db8e348ea98355bd0f350ea63aa640
  decide +kernel

theorem pass_llrlrllrrlr : high.l.l.r.l.r.l.l.r.r.l.r.ok :=
  Task.join high.l.l.r.l.r.l.l.r.r.l.r pass_llrlrllrrlrl pass_llrlrllrrlrr

theorem pass_llrlrllrrl : high.l.l.r.l.r.l.l.r.r.l.ok :=
  Task.join high.l.l.r.l.r.l.l.r.r.l pass_llrlrllrrll pass_llrlrllrrlr

theorem pass_llrlrllrrrll : high.l.l.r.l.r.l.l.r.r.r.l.l.ok := by
  apply Task.checked _ 0x7ce1b39d87361ce8e606ce71cc738e60dc6e1b36366c079c36738e63c6c0d9cce6399b06ce3669b3403de1c1e6367363981ec3b1b3581e3c3c70d9b1b346cd1b36360ec6cd86cd8736361b34d68d6366c6c0d9b1b346cd3661b36364d968371b1b33636686cd8d98d99a86cd358d66c03b1b3c7078ce66a7360e9d86ad907635cc366d31ccd581ce639cc3665acd43669b346ad4355b325a39b1c6b363646b4d63586caa1b366c366b0d699c8d9b1b361b3350d5a6725b33520
  decide +kernel

theorem pass_llrlrllrrrlrl : high.l.l.r.l.r.l.l.r.r.r.l.r.l.ok := by
  apply Task.checked _ 0x76366c36668ec6ce781b8dcc8da60da66c972e6c36a8d5b26350d9cb51ccb9345ccd9734396c6d90e9686b4b9690
  decide +kernel

theorem pass_llrlrllrrrlrr : high.l.l.r.l.r.l.l.r.r.r.l.r.r.ok := by
  apply Task.checked _ 0x7f0e1cce71b8e61e36c3a6cd806ce678d83c71b706cd8b66c41f870d9cdac3b1ad839d873603678e63c7306e370d9b1a6ccd803dc1de1e0e71cd399b3407b9c3c780f386ce6c6e1cd806e63c78d83666cd1ce36366c6c0d9b1ccd986cb666a0d9b1b3474dc3686ab66691ab666a383e1cda1e39c1b368d9b0d6c6cd8366c6cd61b3606e3639c6c36c6cd86d35b039c6c738d86cda3670d69b380738d8d9b0d696c8d69b1b1b6361acb6900
  decide +kernel

theorem pass_llrlrllrrrlr : high.l.l.r.l.r.l.l.r.r.r.l.r.ok :=
  Task.join high.l.l.r.l.r.l.l.r.r.r.l.r pass_llrlrllrrrlrl pass_llrlrllrrrlrr

theorem pass_llrlrllrrrl : high.l.l.r.l.r.l.l.r.r.r.l.ok :=
  Task.join high.l.l.r.l.r.l.l.r.r.r.l pass_llrlrllrrrll pass_llrlrllrrrlr
