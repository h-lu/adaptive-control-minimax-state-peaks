module

public import PeakReview.Proofs.MixM4.Part0095

/-! Mixed root 4, leaves 1885526 through 1904914 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrlllrlrlrlllrrlr : start.l.r.r.r.l.l.l.r.l.r.l.r.l.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360b66c6cd86cd8d9b04d99ac6cd8d9a16b358d9a6cd08d9b1b361b36366c19b36366c366c6cd826ccd98d9b1b342d66b1b34d9a10d9b1b361b36366c1b36366c36cd81acd98d9a6cd8359b31b34d9b01b1b36366c366c6b360cd9b1b361b36366c1366c6cd86cd8d9b066cd8d9b0d9b1b36083669b361b36366c16ccd9a366c6cd826b4d99b30b59acd9846cd8d9b0d9b1b360b66c6cd86cd8d9b04d69b336616b4d99b3086cd8d9b0db360d9b1b361b0d9b1acd986d8d66cc0e366c6cd86cd8d9b06cd8d9b0d6cd81b3366366c6cd83666b1b3636681b40
  decide +kernel

theorem part_lrrrlllrlrlrlllrrl : start.l.r.r.r.l.l.l.r.l.r.l.r.l.l.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.l.r.l.l.l.r.r.l (by decide +kernel) part_lrrrlllrlrlrlllrrll part_lrrrlllrlrlrlllrrlr

theorem part_lrrrlllrlrlrlllrrr : start.l.r.r.r.l.l.l.r.l.r.l.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1b6359b30b6c6b366136c5b623666cd1b36366c16b3663669b3609b6359b30b6c6cd610d9ac6c6cd6361b63705b34d9b0db360d99b346c366cd61b366b030d9b361b361cc5b358d99b30d9ac6ccd98371b831b636366c39c2d66cc6c6b366361cd8db060e5a6c6d8bb1361b8b935a39cd85cdb09cb906b4d8e5c9b0d69b1b8b713580
  decide +kernel

theorem part_lrrrlllrlrlrlllrr : start.l.r.r.r.l.l.l.r.l.r.l.r.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.l.r.l.l.l.r.r (by decide +kernel) part_lrrrlllrlrlrlllrrl part_lrrrlllrlrlrlllrrr

theorem part_lrrrlllrlrlrlllr : start.l.r.r.r.l.l.l.r.l.r.l.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.l.r.l.l.l.r (by decide +kernel) part_lrrrlllrlrlrlllrl part_lrrrlllrlrlrlllrr

theorem part_lrrrlllrlrlrlll : start.l.r.r.r.l.l.l.r.l.r.l.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.l.r.l.l.l (by decide +kernel) part_lrrrlllrlrlrllll part_lrrrlllrlrlrlllr

theorem part_lrrrlllrlrlrllrl : start.l.r.r.r.l.l.l.r.l.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlllrlrlrllrrlll : start.l.r.r.r.l.l.l.r.l.r.l.r.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1b36366c366c6cd82d9b1b361b36366c13666cc6cd8d9b05b3366366c6cd08d9b1b361ab358726cd8d9b0d9b1ad360c6ccd98d9b1b0b666cc6cd8d9a10d9b1b1ad86cd8d9b0da1b363668d9b0d9a6cd1b36366c06d46b36364d9ab1b2d60d9b1b26cd8d9b03568366c6cd86cd8d9b05b34d9b0d9b1b3609ab53666cc2d69b336611b36366c366c6cd83366c6cd86cd8d9b04d5a9b336616b4d99b3086cd8d9b0d8d9b1b361b0d66cc6cd366c1b3663666cd80e366c6cd86b66c1b36366c35b21b3366366c6cd83666cc6cd8d9b01ac0
  decide +kernel

theorem part_lrrrlllrlrlrllrrllrl : start.l.r.r.r.l.l.l.r.l.r.l.r.l.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1b36366c366c6cd8366c6cd86cd8d9b0359b31b34d9b06cd98d9a6cd80d9b1b369b1b3606cd8d9b06cd8d9b0d9b1b3607334dc6e1b0d9b1b36c6e03669b38d86cd8d9b00db61e386db0e46cd8d9b0da366c6cd86c1b3635a6c3665b34c365ad361acb6660d9b1b361b36366c1b36366c35b3600d66b46b4d5a1b4d9ac0
  decide +kernel

theorem part_lrrrlllrlrlrllrrllrr : start.l.r.r.r.l.l.l.r.l.r.l.r.l.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6cd8d9b636c0d9b1b360d9b1b361b36366c0d99ccd1b36367381acd9a366c6cd80d9b4d8d9b06d8d366c36669cd8d81b36361b39b1cd8366b63636c6c0d9b1b3606cd8d8d9b61b835a6cd86cd86e34d839c6c6dc36c3986cdc70d9b1b361cd8e6c00d9b1ac6cb91ad9b0d96b21b36366c366c366c6cd86cd8d9b01ab358d94d66cb1b32d98366c6c9b36366b00d69ad1cacd536d19672a1b36365b340
  decide +kernel

theorem part_lrrrlllrlrlrllrrllr : start.l.r.r.r.l.l.l.r.l.r.l.r.l.l.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.l.r.l.l.r.r.l.l.r (by decide +kernel) part_lrrrlllrlrlrllrrllrl part_lrrrlllrlrlrllrrllrr

theorem part_lrrrlllrlrlrllrrll : start.l.r.r.r.l.l.l.r.l.r.l.r.l.l.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.l.r.l.l.r.r.l.l (by decide +kernel) part_lrrrlllrlrlrllrrlll part_lrrrlllrlrlrllrrllr

theorem part_lrrrlllrlrlrllrrlr : start.l.r.r.r.l.l.l.r.l.r.l.r.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x6cd63666cd0d9ac6ccd9a0db1b60d99b346cd8d9b06ccd98d9b1b3606cd9ac39b36035a6cd636cd8366b1b06cd8d9b0da36cd86d0d99b361b36366c1b33668d9b1b3600d9b1ad3561cd6c0d9ac6ccd9a1b36361b63706b366366c6cd8359b31b36366c0e7361cdb01ad366b1b1b6360e6726ccd98db360d66cc6c06d366b0ec0d9ac6ccd9a1736359b3426cd9ac2e6d846cd366c366c6cd82d99b361b36366c1359b31b34d9b05b358d99b3421acd98d8d66cc6c39cd61cdb02d9b1b361b1b36366c361b3663669b360d9ac6ccd9a061b366b0e6d8398b59b31b34d9b05b358d99b3426d366cc2d9b358436c6c6d8d86e385b33668d8d66cc6c366cd61cdb020
  decide +kernel

theorem part_lrrrlllrlrlrllrrl : start.l.r.r.r.l.l.l.r.l.r.l.r.l.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.l.r.l.l.r.r.l (by decide +kernel) part_lrrrlllrlrlrllrrll part_lrrrlllrlrlrllrrlr

theorem part_lrrrlllrlrlrllrrrll : start.l.r.r.r.l.l.l.r.l.r.l.r.l.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6ad3669b30b5a6ccd984ec5c8d5a6cd3b1c616b4d99b309d8b90d9b1b346cd8d9b066cd366366c6cd826cd99b30b66cb6446cd8db1d868d9b1b360cd9a6cc6cd8d9b04d66ccd985b365b220d9b33585b359a89ad1b3666cc2d9acd44d686ccd98d9b1b360b666cc6cd8d9a136b45d623666cc6cd8d9b05b3366366c6cd826d68bac40
  decide +kernel

theorem part_lrrrlllrlrlrllrrrlrl : start.l.r.r.r.l.l.l.r.l.r.l.r.l.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360cd9b1b361b36366c1366738c6cd8d9b066ccd98d9b1b3608d9b1b366c6b606b4d8d69b066cd8d9b0d9b1ad360c6cd39c6366c6cd833666cc6cd8d9b04366c6cd86cd8d9b066cd8d9b0d9b1b3609b36366c366c6cd82d9b1b361b36366c11b36369b0d69b1cb935a0cd9b1b4d86b3635a6d06366c6cd86cd8d69b066cd8d9b0d9b1b360c0
  decide +kernel

theorem part_lrrrlllrlrlrllrrrlrr : start.l.r.r.r.l.l.l.r.l.r.l.r.l.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6cd8d9b58d8d9b0366c6d360cd9b1b361b36366c18d9b1b361b1b3636c361b36366c19b36366c366c6cd830d9b36366c1b36366c35a6b46c6d636072e4d8e67626c19b36366cd8d9b039726c72e4d831b36366c36366c6b61b0d9b1b366c6b603366c6d8db0d86cd8d9b060d9b1b361b3635a6c19b36366c366c6b360c6cd8d9b0d9b1b360cd9b1b361b36366c11ad36399c9b0e5c9ad1d8cdb44e5c834d69b1ae4d872e4d68ec5e272e418d9b1b366c6cd81ad3639726c1a6cd8d9b0d69b1cb9360c0
  decide +kernel

theorem part_lrrrlllrlrlrllrrrlr : start.l.r.r.r.l.l.l.r.l.r.l.r.l.l.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.l.r.l.l.r.r.r.l.r (by decide +kernel) part_lrrrlllrlrlrllrrrlrl part_lrrrlllrlrlrllrrrlrr

theorem part_lrrrlllrlrlrllrrrl : start.l.r.r.r.l.l.l.r.l.r.l.r.l.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.l.r.l.l.r.r.r.l (by decide +kernel) part_lrrrlllrlrlrllrrrll part_lrrrlllrlrlrllrrrlr

theorem part_lrrrlllrlrlrllrrrrl : start.l.r.r.r.l.l.l.r.l.r.l.r.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b39ac2e6d84f1723569b34d985ad3666cc2762e436c6b36616e366b09cdb0b711b33668d9b1b360b59b31b34d9b04d9b336616cd5b220dc5b89ad1b366b0b66cd44d68736c2db13972366b1acd9a16d8d66cc26da2ec40
  decide +kernel

theorem part_lrrrlllrlrlrllrrrrr : start.l.r.r.r.l.l.l.r.l.r.l.r.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1b33668d9b1b360b666cd1b36366c1366b1b336685cd8d66cc2366c6cdc6e06cd8d9b05b36366c366c6cd826cd371b1b0d9b1b360b666cd86cd8d9b04366c6cd86cd8d9b06cd366c36cd81cd8d66cc36c6b366066cd8d9b0d9b1b360b66c6cd86cd8d9b04d9b1b361b36366c16cd366c366c6cd820d9ac6ccd9b05b358d99b3426cd9ac2d9cd846cd366c366c6cd82d9a6cd86cd8d9b04d66cc6cd366c16cd63666cd086ccd9a36cd83666cc6c366cd8736c0cd9b1b361b36366c1b36366c36cd81b358d99b34366b1b336681c0
  decide +kernel

theorem part_lrrrlllrlrlrllrrrr : start.l.r.r.r.l.l.l.r.l.r.l.r.l.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.l.r.l.l.r.r.r.r (by decide +kernel) part_lrrrlllrlrlrllrrrrl part_lrrrlllrlrlrllrrrrr

theorem part_lrrrlllrlrlrllrrr : start.l.r.r.r.l.l.l.r.l.r.l.r.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.l.r.l.l.r.r.r (by decide +kernel) part_lrrrlllrlrlrllrrrl part_lrrrlllrlrlrllrrrr

theorem part_lrrrlllrlrlrllrr : start.l.r.r.r.l.l.l.r.l.r.l.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.l.r.l.l.r.r (by decide +kernel) part_lrrrlllrlrlrllrrl part_lrrrlllrlrlrllrrr

theorem part_lrrrlllrlrlrllr : start.l.r.r.r.l.l.l.r.l.r.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.l.r.l.l.r (by decide +kernel) part_lrrrlllrlrlrllrl part_lrrrlllrlrlrllrr

theorem part_lrrrlllrlrlrll : start.l.r.r.r.l.l.l.r.l.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.l.r.l.l (by decide +kernel) part_lrrrlllrlrlrlll part_lrrrlllrlrlrllr

theorem part_lrrrlllrlrlrlrll : start.l.r.r.r.l.l.l.r.l.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6
  decide +kernel

theorem part_lrrrlllrlrlrlrlrlll : start.l.r.r.r.l.l.l.r.l.r.l.r.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360d9b1b361b36366c0da6ccd986b63666cc0d9b1b636c39c1b36366c1b3636738366c6cd81ad366738d0d9ac6cd36680ec6d8d86d9b0db1c1b36366c36cd8366c6cd86c1b36366c3599b3360d5b361accd99b0366c6cd86cd8d9b06cd8d9b0d9b1b3600e55a72ad51b366c3b0adb1c535a6cd86d856d6c38a1ad35a3569cab40d9b1b361b66c1b36366c3686cd8d99b30d9b1b336606cd8d9b0d9b1b360d9b1b361b36366c0d9ac6cd366c1acd63669b3601b636c70dad86ce0e72730db346cd9b0db06b59ac35ad1b606cd8d9b0d68d9b1b361ad01ad35a3956a9d8cae54366b1acd680
  decide +kernel

theorem part_lrrrlllrlrlrlrlrllrl : start.l.r.r.r.l.l.l.r.l.r.l.r.l.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1ad99b30d9b1b361b66c0d9a6cd36686cd8d9b0d83a6cd9b0db075a36c6d03738ce7186cd8d9b0d9b1b3606cb4d9b1ce8d835b1b361b635b01b36366c3599b4d8366c6cd86b33666c0366c6cd86cd8d9b06cd86cd8d9b0d9b1b360d46b666b0d9a6cd86c35a6ccd986cd81b3639c6366c6cd835a6d0d9b1b361b36366c1b4d835b33661b36366c36cd81ad3666cc366c6cd86c03696d5a26b90
  decide +kernel

theorem part_lrrrlllrlrlrlrlrllrr : start.l.r.r.r.l.l.l.r.l.r.l.r.l.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6d99b30d9b1b361ad366c0d66ccd986cd366c366cd80d9b1b361ab66c1b36366c356b035a6c6d361ce38d6c39c66b606b4d8d69b0e6c6c6b61cec3636c06cd8d9b636c0d9b1b360d9b1b361b36369b00d99b31b36366c1ad9b0d86ccd98d9b1b360da6c1b66c366c6cd86cd9b0366ccd986cd9b0dad01b334d9b1b360d9b1b3586b90dc66e31b36367381ad9b0da0db33661b36366c366c6cd81ad99b30d9b1b361ad366c00d672b5172b4e71b16cc89b4b6b10
  decide +kernel

theorem part_lrrrlllrlrlrlrlrllr : start.l.r.r.r.l.l.l.r.l.r.l.r.l.r.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.l.r.l.r.l.r.l.l.r (by decide +kernel) part_lrrrlllrlrlrlrlrllrl part_lrrrlllrlrlrlrlrllrr

theorem part_lrrrlllrlrlrlrlrll : start.l.r.r.r.l.l.l.r.l.r.l.r.l.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.l.r.l.r.l.r.l.l (by decide +kernel) part_lrrrlllrlrlrlrlrlll part_lrrrlllrlrlrlrlrllr

theorem part_lrrrlllrlrlrlrlrlr : start.l.r.r.r.l.l.l.r.l.r.l.r.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1b66c366cd86d8366b3586d8d839cc7390db361ad366c366b41b3666cc366cd86d81cdb1c3b1b380d99b31b36686cc6cd98d9b0c6d6c3670d9b61cc1b3366366c6cd8366c3669b31b36366c1b360db361b366c36c1b366c36c6c03696d89ae4359acd986ce1b36366b0d9c1ce636c721b3666cc3669b361b0d9a6ccd986cd83c6d8e1b636701b358db0cdb1b18d9b469b4d8c366c6cd86b4d9b066b4d9b0d9ad831b366cc36c70d9a6cd61b3806b9368366c6d9a1acd6361b636c1acd6366c6cd83666cc6cd8d9b036c6d81cd398d8e731e346b36636cd8359b31b01ad35a35a6ad0d6c6b4d681b4db1b683666cc6c6ccd98d8736c39b360399cc6c7398db1a39a0d9ac6b4d68735b00
  decide +kernel

theorem part_lrrrlllrlrlrlrlrl : start.l.r.r.r.l.l.l.r.l.r.l.r.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.l.r.l.r.l.r.l (by decide +kernel) part_lrrrlllrlrlrlrlrll part_lrrrlllrlrlrlrlrlr

theorem part_lrrrlllrlrlrlrlrrlll : start.l.r.r.r.l.l.l.r.l.r.l.r.l.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1b36366c366c6cd8366c6cd86b66c0d66cc6cd366c1acd98d9a6cd80d6c366c6cd86cd8da6c19b36366c366c6b4d831b36366e3c0d9b1b360cd9b1b361b36366c18366c6cd86b51ad9b0d6c86ccd9a366c6cd83666cd1b36366c06cd86cd8d9b0d65ad360d9b1b361acb6660d9b1b39c1b36366c1b36366c366c6cd80d9ac0
  decide +kernel

theorem part_lrrrlllrlrlrlrlrrllr : start.l.r.r.r.l.l.l.r.l.r.l.r.l.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360cd9b1b361b36366c18d9b1b3986cd8d9b066cd8d9b0d9b1b360c366c6cd86b4d8d726c19b36366c35a6c6b4d831b39b1b60d9b1b361b36366c0d9b1b360cd9b1b366c6b606cd8d9b060d9b1b361b2d9b06cd8d9b0d96c86cd8d9b0d9b1b360d9b1b361b36366c06cd61b36369b0d69b1cb9368366c6d361b3335c9b40d9b8d86cdb1b606cd8d9b06cd8d9b0d9b1b3603672b40
  decide +kernel

theorem part_lrrrlllrlrlrlrlrrll : start.l.r.r.r.l.l.l.r.l.r.l.r.l.r.l.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.l.r.l.r.l.r.r.l.l (by decide +kernel) part_lrrrlllrlrlrlrlrrlll part_lrrrlllrlrlrlrlrrllr

theorem part_lrrrlllrlrlrlrlrrlrl : start.l.r.r.r.l.l.l.r.l.r.l.r.l.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360d9b1b361b3366c0d9a6cd86cd8d9b06cd8d9b0d9b1b360366c6cd86cd8d9b06cd8d9b0d9b1b3606b4d8d9ce1ce360d9a6b1b36366c035b33661b635b0da6d81acd366c6cd0d9b46c1b36366c365ac366c6cd86cb6606b666cc369b61b368359b36366c1cd8e70366c6cd86d36369b06cd8d9b0d999ad3600d9ab1b3956a1cb90
  decide +kernel

theorem part_lrrrlllrlrlrlrlrrlrr : start.l.r.r.r.l.l.l.r.l.r.l.r.l.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1b36366c366c6cd8366c6cd86cd8d9b03666b1b363a746c1b34d98d9b1b39c0366c6b1b36367381b3635a366c6cd81b339c731b360d66c738e70d9b00d69b1b4d86cce3719c1b33369b0dc69c738d8e06cd8d9b0d9b1b360d9b1b361b36366c06cd8d9b0d69ad1ad35a0d9b1b361b3638d9c703673639b06b6366c36d1b606cd8d9b06cd8d9ad8d6c0da6c6d3600d59b8e2b951cab539b61b856e38a1b356359b2ad40
  decide +kernel

theorem part_lrrrlllrlrlrlrlrrlr : start.l.r.r.r.l.l.l.r.l.r.l.r.l.r.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.l.r.l.r.l.r.r.l.r (by decide +kernel) part_lrrrlllrlrlrlrlrrlrl part_lrrrlllrlrlrlrlrrlrr

theorem part_lrrrlllrlrlrlrlrrl : start.l.r.r.r.l.l.l.r.l.r.l.r.l.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.l.r.l.r.l.r.r.l (by decide +kernel) part_lrrrlllrlrlrlrlrrll part_lrrrlllrlrlrlrlrrlr

theorem part_lrrrlllrlrlrlrlrrrl : start.l.r.r.r.l.l.l.r.l.r.l.r.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1cd6c366cd836366cd86cd9ac1ce0d99b31b66c1b3366361b6c39b606ccd9a366c6cd83666cd1b36366c0d9b361b366c035a6b472ad3956a1b36359ad0366cd86cd66b07386d359ac35b1b33660e6c1ad39ad86cdb03669b361b66c1b36366c361b366b0d9b35806cd6359ad0d9b3580
  decide +kernel

theorem part_lrrrlllrlrlrlrlrrrr : start.l.r.r.r.l.l.l.r.l.r.l.r.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6cd3668d9b1b360d9b1b361b36366c0d9b361b359b30366c6cd86cd8d9b06cd8d9b0d9b1b3606cd66b0d69b336603b1b6386d9b0d9c1b33668db360d9b1b361b06cd8d9b0d99b30d5b361b335983669b361b36366c1b36366c366c6cd8035672ad1cab539b4715b8e286cd6359aad0366c6cd86b46d9b0d686cd8d99b30d9b1b336606cd8d9b0d9b1b360d9b1b361ab66c0d9b1b33661b358d9a6cd01b58db1b4366cd86d8e0e7273436cd1b35b0db06b666b0d6c6d81b36366c368d9b1b361ad01b358d9cab50d720
  decide +kernel

theorem part_lrrrlllrlrlrlrlrrr : start.l.r.r.r.l.l.l.r.l.r.l.r.l.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.l.r.l.r.l.r.r.r (by decide +kernel) part_lrrrlllrlrlrlrlrrrl part_lrrrlllrlrlrlrlrrrr

theorem part_lrrrlllrlrlrlrlrr : start.l.r.r.r.l.l.l.r.l.r.l.r.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.l.r.l.r.l.r.r (by decide +kernel) part_lrrrlllrlrlrlrlrrl part_lrrrlllrlrlrlrlrrr

theorem part_lrrrlllrlrlrlrlr : start.l.r.r.r.l.l.l.r.l.r.l.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.l.r.l.r.l.r (by decide +kernel) part_lrrrlllrlrlrlrlrl part_lrrrlllrlrlrlrlrr

theorem part_lrrrlllrlrlrlrl : start.l.r.r.r.l.l.l.r.l.r.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.l.r.l.r.l (by decide +kernel) part_lrrrlllrlrlrlrll part_lrrrlllrlrlrlrlr

theorem part_lrrrlllrlrlrlrrl : start.l.r.r.r.l.l.l.r.l.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x72
  decide +kernel

theorem part_lrrrlllrlrlrlrrrllll : start.l.r.r.r.l.l.l.r.l.r.l.r.l.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1b36366c366c6cd8366c6cd86cd8d9b03666cc6cd8d9b06ccd98d9b1b360366d8db06d98d8d9b0e6d873606cd8d9b06cd8d9b36366c0d9b1b3607334e718d9ce1b36366c371b80e669ce361b36366cd8036cd61b366c36c1b359ac36b46d81b36366c35a8d9b1b361ad06b4d8d69b0d9a6c738d8d6c0d999ad361b33639c6c6b40d9b1b361b36369b06cd8d9b0d5b3600d569cab51b366c3c2b6c6535a6cd86d856d6c38a1ad35a35a6ab40
  decide +kernel

theorem part_lrrrlllrlrlrlrrrlllr : start.l.r.r.r.l.l.l.r.l.r.l.r.l.r.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x6ce70d9b1b361b370366c6cd8366c6cdc6e06cd8d9b03666cc6cd8da6d86c1b3366366c6cd80e6c6c6cd8d86d8db06ccd9366b1b60e6d81b36361b636366c36c6d8366b1b1acd98d86d6c39b360366c6cd81b3366366d86e1b4e0e66738c73639b0e70d9b1b361cdc00d9b1ab1accd91b2d9b0d999b3381b36366c366c366c6cd86cd8d9b01b2cd63653659b3386cccd9b0366c6c9b36359ac036d1c572a6cd9b0e2b6c651b36366c39b0ad6c6cd86da14d9b1ad35a1ad3615b36366b0d9b360a1ad35a3595ae4a0
  decide +kernel

theorem part_lrrrlllrlrlrlrrrlll : start.l.r.r.r.l.l.l.r.l.r.l.r.l.r.r.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.l.r.l.r.r.r.l.l.l (by decide +kernel) part_lrrrlllrlrlrlrrrllll part_lrrrlllrlrlrlrrrlllr

theorem part_lrrrlllrlrlrlrrrllrl : start.l.r.r.r.l.l.l.r.l.r.l.r.l.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6b4d8d69b0d99b1b8cd683666c6b4d86ccd8e71c6b40d9b1b361b36366c1b36366c366c6cd80d69b1b4d873398d68e67626cd81ae4d8d69b0e6c6c6b61e3b0d8d6c06cdb1b60d9b1b1b6361b68e6cd80d9b1b360d9b1b366c6cd81b36366c0359a6cd8d9b06cd8d9ac3686ccd98d9b1b360d9b1b361b06d66b0d9b1b361ad366c0d6ccd986b4d9b0d9b3601b334d9b86d8db0dc0d9ac6cd686cd8d9ac0e719b8c6cd8d9ce06cd8d9b0d6cd80db33661b3635a6c366c6cd81adc69ce30d9b1b361b36366c00e55a9b68e2b71946e38ae54d6c6cd8736c15b4db0dc286cd68d59b8cae540
  decide +kernel

theorem part_lrrrlllrlrlrlrrrllrr : start.l.r.r.r.l.l.l.r.l.r.l.r.l.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x6cd8d9b0d69b1b39360da6c6d361b33636726d036738736366c39c1b36366c1b39c366cdc0d9b1b360366cd8e70d8d9b06cd99a6ce3606e363b0d9d06d3636730e6731cd1ccec63a6c06cd9b0d9b660e78369b366c1b8366cd36c6c1b0db1b1b6361b636c1b34d99b34366c6d9b03b1b606cd8d9b39b0d8db31b00359b36361b36366b0d9b06ccd98d9b1b360d9b1b361b36366c0766366c6cd86d360db33661b36366c366cd806ad99369b46c8d99c9b39c35a706cda8d9b036671ac6cc9b2e366743719b1ccd8039d1b15b329b36366c39ad82b66cd86d851b636362b9b46c5366c7361b63615b36366c35b1b360a1ab4e55aa3656cb718a0
  decide +kernel

theorem part_lrrrlllrlrlrlrrrllr : start.l.r.r.r.l.l.l.r.l.r.l.r.l.r.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.l.r.l.r.r.r.l.l.r (by decide +kernel) part_lrrrlllrlrlrlrrrllrl part_lrrrlllrlrlrlrrrllrr

theorem part_lrrrlllrlrlrlrrrll : start.l.r.r.r.l.l.l.r.l.r.l.r.l.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.l.r.l.r.r.r.l.l (by decide +kernel) part_lrrrlllrlrlrlrrrlll part_lrrrlllrlrlrlrrrllr

theorem part_lrrrlllrlrlrlrrrlrl : start.l.r.r.r.l.l.l.r.l.r.l.r.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1b3366366c6cd83666cc6cd8d9b039cd87366c0d99b346cd8d9b06ccd9a366c6cd81b366b0d9b3580e7278d1b336636cd83666cc6c1b36366c35a8db361ad43669b361b36366c1b34d9b0d9b1b3600d69ad1cab54db195ca86cd635a6b40d99b31b66c1b33668d87366c366cd81b34d9a366c6cd83669b361b36366c0d9b3586cd66b01ce4f18e68ec6d8e1b63986cd366c36cd83669b361b01ad35a35a6ab4369acd680
  decide +kernel

theorem part_lrrrlllrlrlrlrrrlrr : start.l.r.r.r.l.l.l.r.l.r.l.r.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x7636c6d836cd86d8e0d9b1b361b36366c1b36366c36cd80d9b1b361b3366c1b36366c3666b306cd8d9b0d9b1b360d9b1b361b36366c0366ccd986cd8d9b0d9b3606cd99b30d9b361b07636c6c36c6d8e06b666cc366c6cd86cd8d9b03669b34d9a1b36366c366cd80ec6cd9b0db41b66c366b46d8035a6ab46e32b9536b4715b63286b35a35a6b40db1b35a36c1ad9b0db1c1b36366c3636cd86c1d9a366cd86cd6835b33586cd9b0db0366c6cd86cd8d9b06cd8d9b0d681b363669b34366b46c3666cc6b366c1b3836c6d8e1b58d9c0d9a6cd3661b36366c361acd8d9b1b360db361b076366cd86d836cd86cd68db006b35a355a72ad436c6cd680
  decide +kernel

theorem part_lrrrlllrlrlrlrrrlr : start.l.r.r.r.l.l.l.r.l.r.l.r.l.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.l.r.l.r.r.r.l.r (by decide +kernel) part_lrrrlllrlrlrlrrrlrl part_lrrrlllrlrlrlrrrlrr

theorem part_lrrrlllrlrlrlrrrl : start.l.r.r.r.l.l.l.r.l.r.l.r.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.r.l.r.l.r.l.r.r.r.l (by decide +kernel) part_lrrrlllrlrlrlrrrll part_lrrrlllrlrlrlrrrlr
