module

public import PeakReview.Proofs.BoxSmall.Part044

/-! Appendix B, small tree. Each hexadecimal instruction word describes one subtree
in preorder, low bit first. Its leaves are checked by reduction. This file covers
7557 leaves, numbered 348814 through 356370 from left to right. -/

@[expose] public section

namespace StatePeaks.Proof.FastBox.Direct.SmallProof

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrlrlrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.l.r.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1d69b0e8e93ad31748e966c36c6cb39721b86d8f06cd6c370d9c1ab3658e71c9e38e436ad4d69a8366b1b5b0369b346d9ab06cdb01e2ce96358e5a6a7336399b06b363670d9c7380d99ad8d9cb03599ab365c8e59cb0766c0e9674b19b3398e670d9c6e1ae3839d1ce1ce8f01ae59cb1cb3606ccd9c726ce391ac3ad3600
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrlrlrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.l.r.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x74e8d69ad0ec76136366b4d686cce6359b0d9c7386b3606db03a746b4d68762c6e1b3563671b26ce390db603c9d1e63b066c72d3968e6731ccd8359b386b3706b4d6c39d80e6b4d68d69ad01d3a3b1d8336356a6cd8d91ce39c39c61cd69ad1ad35a00d69cd68e743d1e0cd69ad1d8ec186b4f1666b4e8ec760c1f4599d63b0eb1d830ebb1e1e3c180
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrlrlrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.l.r.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1accd9ce1b3706cdc39b078a3666e38e4f1c723a59d2c0d738e70e71e0c79672c6b035dc3c3c7831af1c789e38e46b06bc598ecd303a747a1e88
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrlrlrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.l.r.l.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.l.r.l.r.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrlrlrlrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrlrlrlrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrlrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.l.r.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.l.r.l.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrlrlrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrlrlrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrlrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.l.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.l.r.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrlrlrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrlrlrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrlrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x1b335b1ac3b60ecc7435cb3631d987598e83a74668db1c6d8e1b4e367073638e6b61c399c6d8e06b4d9b19cc35b1b339835a6b3366986b4d6cc03a59b1ac6ccd8e670d9c6e1ce38399ce1d876386b66d0ec3b1d00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrlrlrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.l.r.l.r.r.r.l.ok := by
  apply Task.checked _ 0x6b9b43a3b13b4d61d1d88eb1674b0db466cc6e33986d9b0e371c36c71b381b39639672c39b3560d9a6d8369ac735a1ad8397272e472cd86cd69a8d5a9acd8d906ccda6b41ad36366c6ce5835ce00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrlrlrrrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.l.r.l.r.r.r.r.l.ok := by
  apply Task.checked _ 0x1b74e838dad5a870dba741c6dab0e0d9d3a3a741c735a6b47334d9a0e1b3a7474e838e6acd96a1c0ec74569b36366c359cc6cd83c78788d9ba7406ad365c9b38e469cd81ad366e1b38735b0e7069d3a35a6b43a7474835a738e4e718cd9ad3a1b00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrlrlrrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.l.r.l.r.r.r.r.r.ok := by
  apply Task.checked _ 0x1b8e3939c72358d69ad1ad35a1b358e6c3ac76035a69b356365c9e38e40e59b19ab356a39c7878f01ada6cd80e71c9cb19b398d9b0d9cc6ce60eb4787a3c06b33659b2e478e393b17206b3366c6c9b38e7078b0d6b635a035a9ae966c61d3acc1d3acc3a740
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrlrlrrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.l.r.l.r.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.l.r.l.r.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrlrlrrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrlrlrrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrlrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.l.r.l.r.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.l.r.l.r.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrlrlrrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrlrlrrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrlrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.l.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.l.r.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrlrlrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrlrlrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrlrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.l.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrlrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrlrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrlrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrlrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.l.r.r.ok := by
  apply Task.checked _ 0x1aecc59d2c68eb0eb313d2cd8c7476623668
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x6cd363a59d2c6b4738e3670d9c6c366c6e1b361b363b0399b61d86b6386ccda6c3b0ec7406b9672e472ce581b335c71c9ad8e391d8b93b160eb4d81b34d8d6c6b4735b06b61b339b0ec1b34d8d9ab1ab365835b360d5b4da1d81ad6c6c3b0ecc7435cb39631d987598835d8b93b163668357638ec4f38747623a59d2c1d69a06ba74749d3a3a463ad30ecd31d0d74b34c7661d4835da62e93b31636683579672c6b43a8ecc4f2cd8d61d1d988ea59d2c1d69a0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrlllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.l.l.l.r.ok := by
  apply Task.checked _ 0x1d2ce9635a39c72762e472cd86ad4d69a8d69a9b3363641accd69ad81b34d8d9ab1b365835b360762e4ec58d9a399a73346ccd8d99b06ce363671c366c6b61ad8e03666cd963672c0d699ab53671c8e5c9ce390769b406b3399c726b8e39c1ce393960eb635835cb39636687660d99ad8e3b1c35b1d8748d61d69b079672c68e80d763a3b13cd874748e9674b03666b69b43b0f387435ad8d9a1d876688ed345d27662c1d9a6c0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrllll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrlllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrllrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.l.l.r.l.l.ok := by
  apply Task.checked _ 0x72ce58d68ed1c7386e38dc1d9b0db60e7836c6d86e06b4d366ac72ce583b360d6d35a1d83599b2e4d9c72397278b90769b06b5b1ad0ec035738e4f1c723a59d2c0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrllrlrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.l.l.r.l.r.l.ok := by
  apply Task.checked _ 0x1b36396e3878bc706b66d0ec3b1d0d6b4d68761d9a20
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrllrlrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.l.l.r.l.r.r.l.ok := by
  apply Task.checked _ 0x7638e70ee1c7383b1d86e1d9c3b60e9d80e71e1b8e1cec3c3c7079c3a3b13b361d1d21ad35a3969cb4366731b3361b633663666cc072ce58d68d59ab51ab365c81cb93c58d9a35a6a72d351b334d93666c6ce03666b4d6c06ec3c3c70dd6878768e0eb4c5d27662e4399cc7339876c38e636c71cc1b4d68d8d9c39b1b1b38366ac6ce586e87363706d368dc35b00d9a6c6b4d4e66c6c8d71c726b638e40e9674b1ad1ccd8e66c366731ccd8366c71ad8e1b370ec35b1c06ad9cb1cb39600
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrllrlrrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.l.l.r.l.r.r.r.ok := by
  apply Task.checked _ 0x1cbc4dc8eb4c5d27662e90
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrllrlrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.l.l.r.l.r.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.l.l.r.l.r.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrllrlrrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrllrlrrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrllrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.l.l.r.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.l.l.r.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrllrlrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrllrlrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.l.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.l.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrllrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrllrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.l.l.r.r.ok := by
  apply Task.checked _ 0x72f870e5e23cb363587476627669b0e8e90e66c78ce61e38e70ec71ce06ad4d69a8d9726b8e390db60da6b46e0d9b1b3961b6c1ce370399b1b2738d8dc706b638e70d6c71d886d8d69ad1cb4e5a06cd8d68e6cd581cb397239672c36c6acd5a836673680399ad1cb64e5b2366c71ad8e1ccdc3b0ec700f17278b1b3473398e66c3b1c731ce360d9b46e86b61b363b06b4d8db1ad835b0d5cd87601b33659b2e472e4ec580
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrllrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrlll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.l.r.ok := by
  apply Task.checked _ 0x7668ba4eb1748d9b0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrllll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.l.l.l.ok := by
  apply Task.checked _ 0x1ad3a59a66aeb475a1d68f418d699b3638d6c70d6c761ad8e0e7467a20d78f0f131ae5c9d2e46835e8f429accd6c761d3a1d3b0e9d0686b535d2ce96303d1e860
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlllrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.l.l.r.l.l.l.ok := by
  apply Task.checked _ 0x1d7a2a3d0f47a0
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlllrllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.l.l.r.l.l.r.l.ok := by
  apply Task.checked _ 0x1ad35e8b31d69874e874ecc3a61a758eb0eb1d60ce63671b26ce38e4738e4e7186d8d59ad3a03b1e1e3c19cc6ce58d636c6cd03ad1e1e8f0674e8e9d0c6b638e9c35b1d874e0d635a6b46b4d686b4e8eb1d8078b33a747498e59cb19ab535a6a35e203ad9875b075a8f403575a3ad0a74b363366731b4cda6c1ad8d7306b663599b36360d6c6b6607a3d0f440
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlllrllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.l.l.r.l.l.r.r.ok := by
  apply Task.checked _ 0x75a3ad43ad1e833ad1d6875a3ad063599ace39c3a71ce0d1d9cb1ac1ae59cb18ecc1ae747387a318ecd360eb31d41e8cf446cd69ad0e9748d8dab1b3561b0d9ab1b1b1b368d835a6b46b58d6c1b1b1ab356a3659b2e43706b4cec633635b1ad86e035a6b3361ad359b06b4d66cc35a6b600f47a1e899d68eb43ad1d6831d662e93a5c8d35a66c6cd86ccd8d9c1accd8d9b1b8359b1ad81ad35b0e9d83a6b61d3a00
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlllrllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.l.l.r.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.l.l.r.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlllrllrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlllrllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlllrll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.l.l.r.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.l.l.r.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlllrlll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlllrllr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlllrlr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.l.l.r.l.r.ok := by
  apply Task.checked _ 0x1d4eb4c3a743a751d30c
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlllrl : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.l.l.r.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.l.l.r.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlllrll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlllrlr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlllrr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.l.l.r.r.ok := by
  apply Task.checked _ 0x6b4
  decide +kernel

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlllr : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.l.l.r.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.l.l.r pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlllrl pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlllrr

theorem pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlll : small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.l.l.ok :=
  Task.join small.l.l.r.l.l.l.l.l.r.r.r.l.r.l.l.r.l.l.l.r.r.r.l.r.l.r.l.l.r.l.r.l.r.r.l.r.l.l.l.r.r.r.l.l.l pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrllll pass_llrlllllrrrlrllrlllrrrlrlrllrlrlrrlrlllrrrlllr
