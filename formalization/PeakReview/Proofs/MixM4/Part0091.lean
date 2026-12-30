module

public import PeakReview.Proofs.MixM4.Part0090

/-! Mixed root 4, leaves 1787618 through 1807354 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrllllrllrrllrl : start.l.r.r.r.l.l.l.l.r.l.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1b358d66cb50dac6cd60b4db1ad8736858dc6c5a9b4da39b434e71b11b368d8cd994d69b1b635b06ce1b3639b43072cd9b172365a6d36c363366c419b1b366c5a3569cd8d8b66c4366b46ce5a0b0d56a6d8d8ce546ccb395366c6da19b8e2c1b3963566cb581a6c6cd58d5a72b35435b1b3582c6cd8da6d8339b1b16366c6cd8d686cd86cd8db1b3438366c6b635a1b1b36366d0b1ab5a6c366c3666b4d686c0d9b19cac6b6366c35b360e4da6b61b186d8d6c368cdc716366c6cd86cd8d9b06cd86cd8d9b0d6cd83036639b0d9c59ca9b36366d0ce6c6c61cd8dc2cdc714d9c6b4d61c6cd8d9b0c1ab366c5c8e566a6d35b0d8cd9b10726c0
  decide +kernel

theorem part_lrrrllllrllrrllrrl : start.l.r.r.r.l.l.l.l.r.l.l.r.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1ae62cd9b853a6cd86b62c36c59ad8b1cdc6c36c58371b15b329ccd9b0ce71ce187336c2ce71b14d7386c6cd9b0c0db1b0e366c56ce29ad8cd9b146b98ad9b8536c59ad8a1aad4dc6c5ca8d9c572a7339b0cdc6c506cc6366c6cd872b51acd68c6b36366c6cd835a6b1ad9b01acd8d9b1b360d9b1ad1ab43666cd361b36366c6cd01ad9c36366cd863cc6cda361ad9c366c0dcc6cd86b670b1b36366c3656c8d96cd86cad9406d635a6ad0d9b0c76366c36c539b8d87628d9ad19b62c6b3635b360d69b1ab40e673619b8d8a6e70d9b0d9ce186b9c34d9ce163cc6cd86b9c2c0db1b0e0
  decide +kernel

theorem part_lrrrllllrllrrllrrr : start.l.r.r.r.l.l.l.l.r.l.l.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6ce2b95366e19b3630d9b15b38a6d8cd9b183566cd8b6711cab539b1b866e3620e4cd59b38b51cab5366c673286b58d66ce2d06636c6cd86b98c74dc6c3b1b381d8dc6c36c6ce0d9b1b346b66c1ad9b0d6a06ce370adc6c5366cd867339b0c399b3619ce36c2c6d9c366c366cd8607363626cd8cd9c53b1b386d8c36c66cd8a74d9b0ec730366c5a9b8dc3366c46e36339536738726cdc303930
  decide +kernel

theorem part_lrrrllllrllrrllrr : start.l.r.r.r.l.l.l.l.r.l.l.r.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.r.r.l.l.r.r (by decide +kernel) part_lrrrllllrllrrllrrl part_lrrrllllrllrrllrrr

theorem part_lrrrllllrllrrllr : start.l.r.r.r.l.l.l.l.r.l.l.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.r.r.l.l.r (by decide +kernel) part_lrrrllllrllrrllrl part_lrrrllllrllrrllrr

theorem part_lrrrllllrllrrll : start.l.r.r.r.l.l.l.l.r.l.l.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.r.r.l.l (by decide +kernel) part_lrrrllllrllrrlll part_lrrrllllrllrrllr

theorem part_lrrrllllrllrrlrl : start.l.r.r.r.l.l.l.l.r.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6
  decide +kernel

theorem part_lrrrllllrllrrlrrlll : start.l.r.r.r.l.l.l.l.r.l.l.r.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6b66c6c366c3669b36366c1b0eccd1ad8d9b0dad81ab66c6b0db1b61b036cd86cdb0d86b66c6c36c6c1b36366c359c6cda0d9b1b361b34e35940d9b1b361b36366c1b1b36366c35b1b360b61b36366366c6ce70365d8366c6cd86cd8d9b072e06cd8d8d9b1b360d70d9b1b361b36366c16d83666cdc366c1ad8e706ce36366c6cdc0d9740366d61b870d9b1b36366c1b1b3636c6cd82e1ad9b1ac366c3669b36366c1ac1ad6c6c3963669b3635a1b0ecd1ad8d9b0d86ad9b1ac366c06cd8d9b0d9b60b369ad86e16366c6cd86cd8d9b06e1b36366c35b1b360b70366c6cd86b6366c16c6cd8d9b0da6b60b1b36358d9b1b360e5c366c6cd86cd8d9b06b807363630
  decide +kernel

theorem part_lrrrllllrllrrlrrllr : start.l.r.r.r.l.l.l.l.r.l.l.r.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6cd8d9b4339b1b163671b36366c1b361b3635b1b360e0e66d361c6ce39b0b1ad9b0d9b0d99b36361c0d9b172b46b6366c368e4dad86c61b4db0d8cd9c58d9b1b361b36366c1b386cd8d9b0d6b60e0364d9b0dc7166ca9b4d8da6d83366c6d861b36370b36c6c58d9c6b635a1c6cd8da6d0e06b34d9b16c8e569ab1b635b0d8cd9b181c9b60
  decide +kernel

theorem part_lrrrllllrllrrlrrll : start.l.r.r.r.l.l.l.l.r.l.l.r.r.l.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.r.r.l.r.r.l.l (by decide +kernel) part_lrrrllllrllrrlrrlll part_lrrrllllrllrrlrrllr

theorem part_lrrrllllrllrrlrrlrl : start.l.r.r.r.l.l.l.l.r.l.l.r.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1b36366c366c6cd838d9b1b361ad8d9b070d9a6cd8d9b06cd86cd8d8d9b1b360d60d9a6cd8d9b06b1ad36366c6cd8361ad9b1b30d9b1b361b0d9a6cd8d9b06cd80d6c6cd8736859b36c370b1b36366c366c6cda0d8d9b1b361ad8d9b05b81b36366c36c6cd82d8d6c6cd8736c16366c6cd86cd8d9b06b86cd8d9b0d9b1b360dc0371b18db1ad8736167368d8a6cd8d68d9b1b360d8d6c6b46d8d6c1c1b3635a35b1b360e369ad1cda163669b36366c1cb1b36366c6cd83606e362cd9535b1b361cda167368dc2c366d86e166e3629b36366c35b1b360b70d6c6cd8736c1606cc8
  decide +kernel

theorem part_lrrrllllrllrrlrrlrr : start.l.r.r.r.l.l.l.l.r.l.l.r.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6e362e54db1ad86d36c1c9b368d8c366d1b19b38b1b36368d6c6cd83670db1ad1b4db060e59b362d91b2d636d86c66cd88336c3566e362e472ad4d9b46c66e36306ce5a366cb90670
  decide +kernel

theorem part_lrrrllllrllrrlrrlr : start.l.r.r.r.l.l.l.l.r.l.l.r.r.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.r.r.l.r.r.l.r (by decide +kernel) part_lrrrllllrllrrlrrlrl part_lrrrllllrllrrlrrlrr

theorem part_lrrrllllrllrrlrrl : start.l.r.r.r.l.l.l.l.r.l.l.r.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.r.r.l.r.r.l (by decide +kernel) part_lrrrllllrllrrlrrll part_lrrrllllrllrrlrrlr

theorem part_lrrrllllrllrrlrrrll : start.l.r.r.r.l.l.l.l.r.l.l.r.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1b36366c6cd0d66c6cd8d9b0399b361b38d9b1ac0d9b361b38d9a6c1b6635b3603b31ce3706b66c371b06cd8d9b0d9b1b360d9b1b361b3366c06cd8d9b0d96cd8366c6cd86cad90d9b1b1b36366c1b36366c366c6cd80359cad45cae536716cc89b4b5ab44366c6cc72d9b06cd8d9b0e56a1b36366c6cd83666c6cd8d9b01b36366c6cd83666c6cd8d9b0399acd86ccd9b1ac06b66c366c399b3618ecc6cd8db06d9b0e6c6c0ecc736361ad9b0b1b36366c365b360d9b1b361b2b6406d63569ab4366c30
  decide +kernel

theorem part_lrrrllllrllrrlrrrlr : start.l.r.r.r.l.l.l.l.r.l.l.r.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1b36363568d66b46366c6cd8d9a1b34d8d6cd80d9c6cd8d86b3635a1b366c3671b3636035ce1c6cd9c31e6366c6c35b386cd81d8dc6c35b3858d9b1b361cae473365c8c0dac6b395a1cd863b1b361ae62c74dc6c359ad186cd68cd66b46366c6cd8d9b06cd8d635681ccd9b0cd9c6e1635b386cd86cd9b0e0dcc6c6cd9c2c798d9b0d6ce160736361b0
  decide +kernel

theorem part_lrrrllllrllrrlrrrl : start.l.r.r.r.l.l.l.l.r.l.l.r.r.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.r.r.l.r.r.r.l (by decide +kernel) part_lrrrllllrllrrlrrrll part_lrrrllllrllrrlrrrlr

theorem part_lrrrllllrllrrlrrrrl : start.l.r.r.r.l.l.l.l.r.l.l.r.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b363668d6cd8366c6cd872d0d9b1b36366c1b336366c6cd80d9b1b36366c1b34d8d9b1b36073359b0d9c6cd8d6035b361b368d87335a6c366c1d98d9b46cd836b361cd8dc076639b1b835b361ce360d9b1b361b36366c1b36366c3666cc035ab46ad3665ca1b36863cc6e361ae70d9c1b363668d9b1b360d9b1b361cb41b363668e5b360d6cd872e50d9b1b36366c1b34d8d9b1b3601ccd9b0d8d9c6cd8636cd86d36c361b366c366c0d6cd86cd873366c361d98d9b46d835b361cd8d806cd6b0db08
  decide +kernel

theorem part_lrrrllllrllrrlrrrrr : start.l.r.r.r.l.l.l.l.r.l.l.r.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6e6366c366ce18e9cd8dc1b98dc6c0ec6cd86b98d9b07366c3cc6cd80d9b1cd859cd8d8a7335a6c38d9c6d361873366c33671cd858d6ce1b361ccd9b0e039b1b13673866cd8a6e6366c35ce186d8cd9ce163a6e361b98d9b01b8d8b95366c7361c9cd8dc30e6c73866ce29ccd9b0d9c3671cd8606ce18
  decide +kernel

theorem part_lrrrllllrllrrlrrrr : start.l.r.r.r.l.l.l.l.r.l.l.r.r.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.r.r.l.r.r.r.r (by decide +kernel) part_lrrrllllrllrrlrrrrl part_lrrrllllrllrrlrrrrr

theorem part_lrrrllllrllrrlrrr : start.l.r.r.r.l.l.l.l.r.l.l.r.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.r.r.l.r.r.r (by decide +kernel) part_lrrrllllrllrrlrrrl part_lrrrllllrllrrlrrrr

theorem part_lrrrllllrllrrlrr : start.l.r.r.r.l.l.l.l.r.l.l.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.r.r.l.r.r (by decide +kernel) part_lrrrllllrllrrlrrl part_lrrrllllrllrrlrrr

theorem part_lrrrllllrllrrlr : start.l.r.r.r.l.l.l.l.r.l.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.r.r.l.r (by decide +kernel) part_lrrrllllrllrrlrl part_lrrrllllrllrrlrr

theorem part_lrrrllllrllrrl : start.l.r.r.r.l.l.l.l.r.l.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.r.r.l (by decide +kernel) part_lrrrllllrllrrll part_lrrrllllrllrrlr

theorem part_lrrrllllrllrrrl : start.l.r.r.r.l.l.l.l.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b3670d6c2ec5359ad1acd9b1686b5a359ad05d4d6b0dd4235ac3671b35a3686ce3670673369c367309b362d4d9b16cd88d9b19b329ad8d366e18359ad1ad371b16a0d359ad472ad4d9b172a1ad6366b4186b69b460e95736b0dc2d9c46b586cd8d68bb14d5ad1acd686d36b4174d6c39c235ad02
  decide +kernel

theorem part_lrrrllllrllrrrrl : start.l.r.r.r.l.l.l.l.r.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrllllrllrrrrrl : start.l.r.r.r.l.l.l.l.r.l.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6cdac370b5b1b44d69cb46b4d9721b58d6b416b5a366b439b508d66cb4366b1b3586cdac1733670d9b09cb4dc6c5b362366c5c9b38dc2e71b10d69cb46b4d9720b672d1ab4d9b16c86b5a3672d046b36c5a0
  decide +kernel

theorem part_lrrrllllrllrrrrrr : start.l.r.r.r.l.l.l.l.r.l.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1b367168d5a6cd8b5435ac6cd60cd9c6d8e1b36704d9b16cd89b39c3399b11b363366c636c726b98e41ad371b16cd88d9b169ce370b71b1066ce2d366c5b362366c5aa6cdc3366c60d66b46b366c5a0c366e36360e55aa6cd8cd9946e2b6653a66d8a1acd9c5a8d5a9b362e541c9ad3568e8e5729b32d991b43671ad63a0e476364d6c723a6cc6d8d90e9b31b62c7663a6cc0d9b16cd89b39c3399ce186cd8d366c636c6c9ae639039366c66ce29b6366366c61b6335b163a6ce1b636701ad4e71b16cd88d9b19ca9b39c34e66e181b21b339c6b46cd80
  decide +kernel

theorem part_lrrrllllrllrrrrr : start.l.r.r.r.l.l.l.l.r.l.l.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.r.r.r.r.r (by decide +kernel) part_lrrrllllrllrrrrrl part_lrrrllllrllrrrrrr

theorem part_lrrrllllrllrrrr : start.l.r.r.r.l.l.l.l.r.l.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.r.r.r.r (by decide +kernel) part_lrrrllllrllrrrrl part_lrrrllllrllrrrrr

theorem part_lrrrllllrllrrr : start.l.r.r.r.l.l.l.l.r.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.r.r.r (by decide +kernel) part_lrrrllllrllrrrl part_lrrrllllrllrrrr

theorem part_lrrrllllrllrr : start.l.r.r.r.l.l.l.l.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.r.r (by decide +kernel) part_lrrrllllrllrrl part_lrrrllllrllrrr

theorem part_lrrrllllrllr : start.l.r.r.r.l.l.l.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l.r (by decide +kernel) part_lrrrllllrllrl part_lrrrllllrllrr

theorem part_lrrrllllrll : start.l.r.r.r.l.l.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.l (by decide +kernel) part_lrrrllllrlll part_lrrrllllrllr

theorem part_lrrrllllrlrlllllllll : start.l.r.r.r.l.l.l.l.r.l.r.l.l.l.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x6aeada6e073667360766636cd8e607998db36360dd03666cda1c9b39c1b3636c335b06d99a366c6cd86e37035b63661b31b39c07663663673835b361c9b39c0e9b36366e0d9b1b360766366c6cd86e3700736362e71b1369b361cd866cdb0dc30e71b1ce1ad8d6c399cc369b46b6036c6b61cd869cce9d06cdb0dc3366e06cd8e6366c6cd8371c3a746b635b0366c6cd86d8d9b06c9ce36c6d800
  decide +kernel

theorem part_lrrrllllrlrllllllllr : start.l.r.r.r.l.l.l.l.r.l.r.l.l.l.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x7b331b66c73073a1e8c3b3346b6366c371b81adb1ac364d9ce074d9b1b39c1b36366c0eccc6cd8d9b0dc6cd8074d9b1b361ad8d9b03b31b635b0e6e0366c727339c367381b39c3670e67386d39c01ad8d9b0e6d0d39c7636c0da6b61b86738dd0367386cc6cd8d9cc1b8d86d8db0d9b1b3606cd8d9b0d6c6cd8366369b46b635b00d9b1b1b6386c9ce36706cd8d9c366d83939c6d8db01ad9b1b0d9b61b36706d6c37036666cd8d9b0736361b636c366c6cd800
  decide +kernel

theorem part_lrrrllllrlrllllllll : start.l.r.r.r.l.l.l.l.r.l.r.l.l.l.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.l.l.l.l.l.l.l.l (by decide +kernel) part_lrrrllllrlrlllllllll part_lrrrllllrlrllllllllr

theorem part_lrrrllllrlrlllllllr : start.l.r.r.r.l.l.l.l.r.l.r.l.l.l.l.l.l.l.r.ok := by
  apply Work.checked _ 0x1cecc3339b39874cdb075b360eb39b01e8eb60e9d9980dc6c5b1b38b61ab9b0cd9cc3669b866b606b6336c366c5b83b31b336c1b66c34d9cc072b94d9c5b3235a6d393983656cc9b8cb71b11b38e9c6b1ce3600ed877074f3073b0c73670d8e734d8771b80ecd8737075cd0ece70072b94d996cc8d9c5b389ad8b69b10d6b46b4e56a06cd39cc73435b1b1ce36d0d9b80d69b638d986cd36c6c6d300
  decide +kernel

theorem part_lrrrllllrlrlllllll : start.l.r.r.r.l.l.l.l.r.l.r.l.l.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.l.l.l.l.l.l.l (by decide +kernel) part_lrrrllllrlrllllllll part_lrrrllllrlrlllllllr

theorem part_lrrrllllrlrllllllrll : start.l.r.r.r.l.l.l.l.r.l.r.l.l.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1dcd0eb60e9d60e9d6618ec73639c1d391cd6c6cc6b6366c0e6d370d9b601d366c6cda0f3639c0eb5b1b306d66d36c00db1b16d86ce2e1b635c39b434d9ce0d9b46e19b606cd8dc3366c39b1b16d83666d8d9b06c9b3a706cd8d9b60e4d9ce01cae536716cc8d69b8e4e60d9c5b327368d8b71b11ccd36c6ce1d3900
  decide +kernel

theorem part_lrrrllllrlrllllllrlr : start.l.r.r.r.l.l.l.l.r.l.r.l.l.l.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x74eccc338e9b6358db1ad81d8da6d8736075b36367039b335b1b3601d6d8d839acd9b40f331b66c7300db1ad873619b39c1b368dc3366e0733366c6cd8371b361b8dd03671b1b6366c1c9b3a7406ccdb1ad8393674e0d9b1cda1a6ce7036ccd1b36366c37473681ad9b1b30d9b1b361b8dc01b8d8b71c4da6b61b867368d88e66c739c39c6e0dc6ce0369b61b86738d68736362d9b06cd8d9b0d6c6cd836636c6d86b6366c0d9b1b361b4db07274e8d6d800
  decide +kernel

theorem part_lrrrllllrlrllllllrl : start.l.r.r.r.l.l.l.l.r.l.r.l.l.l.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.l.l.l.l.l.l.r.l (by decide +kernel) part_lrrrllllrlrllllllrll part_lrrrllllrlrllllllrlr

theorem part_lrrrllllrlrllllllrr : start.l.r.r.r.l.l.l.l.r.l.r.l.l.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1d9b0ece0ee61d7380f61d6c1d3b30365b26b61ae68dc6c3c6e381b6366c3c5b383a6cd37076366c6c03569cae51b2b94dc716ce21b4d66b40d69d393986cce71ac733606b4d6c66cc35a6d8d8db180d97670e1d9c398ee61d9b01d935b17371c3c81ad68d5a72b9439b41ab99a359ccd83a71ab66680
  decide +kernel

theorem part_lrrrllllrlrllllllr : start.l.r.r.r.l.l.l.l.r.l.r.l.l.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.l.l.l.l.l.l.r (by decide +kernel) part_lrrrllllrlrllllllrl part_lrrrllllrlrllllllrr

theorem part_lrrrllllrlrllllll : start.l.r.r.r.l.l.l.l.r.l.r.l.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.l.l.l.l.l.l (by decide +kernel) part_lrrrllllrlrlllllll part_lrrrllllrlrllllllr

theorem part_lrrrllllrlrlllllrl : start.l.r.r.r.l.l.l.l.r.l.r.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6d9c399ad83a7660e746372e1d3970766c6cd839b36360766c399b0d6cd8d86ccd9b3600ecd873386b66c3666b606b670e66b43a6d981d373438d99c72c6cd68d8d674703cb8753368766c6d839b363600f15b3366c6cd8359b1b36366c0eccd1ad9b1b303b31ad9b1b06ea07536cd0f0f13b36366d074e6c6c1b3366c6cd8359b1b36366c06ccd9b1b360d9b1ccd9b03b3346b66c6cc00
  decide +kernel

theorem part_lrrrllllrlrlllllrr : start.l.r.r.r.l.l.l.l.r.l.r.l.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1e76198e9b361d8b879b1ce0e6e360766c3b360d6cd86cce6c06cd8b63671635b619b61ccd8b6c0d6c5b46cd8b61d4d9b1b0f3466d8035b9361ad8b8d9c58e9b8d8762e0e99c762e1e71b839b8d80e569b32d991b366c6c1b38b36658d6e19b61b362e00d6cd361b3366c6b41d4db341d4db343c1d35b1b361cd83b31b6c37036cd8d9b0d6c6cd81d36c6b61b4db00db636369b6074d9b473606ccd9b1b360d9b1b1b36366c01e6c6e0e6e360d6b4d86ccd9b1ad035ad361b339ac1d4db340eb1b59a1c6b4e8e36970e6cd86b3586b35a36074d6b61b60ecc6cce0eb636636c6b6074da6d8736800
  decide +kernel

theorem part_lrrrllllrlrlllllr : start.l.r.r.r.l.l.l.l.r.l.r.l.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.l.l.l.l.l.r (by decide +kernel) part_lrrrllllrlrlllllrl part_lrrrllllrlrlllllrr

theorem part_lrrrllllrlrlllll : start.l.r.r.r.l.l.l.l.r.l.r.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.l.l.l.l.l (by decide +kernel) part_lrrrllllrlrllllll part_lrrrllllrlrlllllr

theorem part_lrrrllllrlrllllr : start.l.r.r.r.l.l.l.l.r.l.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x7b169b0
  decide +kernel

theorem part_lrrrllllrlrllll : start.l.r.r.r.l.l.l.l.r.l.r.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.l.l.l.l (by decide +kernel) part_lrrrllllrlrlllll part_lrrrllllrlrllllr

theorem part_lrrrllllrlrlllrlll : start.l.r.r.r.l.l.l.l.r.l.r.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1cbcb477306c39699ac7939c71cc1b38d8b5b0d6cd8726cd9b01d34d68e738db0e606cad9998d7338d83566ab40e996cd8d8d6c70d9ce1a73a3703b631b36366c3671b3606dc6e1cce706e370dc6e00d9b1ac6e361b4b6731b0366c6cd86ce1a9ce38d9c1ae70cd9ce1b839ac6d8736c1b5b0dc06ad3536e280
  decide +kernel

theorem part_lrrrllllrlrlllrllrll : start.l.r.r.r.l.l.l.l.r.l.r.l.l.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1b2f33366c6cd81d371a6d8d6c06d99b0d6cd8d981d98d6cd8d9839d40d99a6cd8d9b06e366c3c781ad8d98d9b60d366d3a06d9ce1b30d9cc6ce706ce6366ce035b36366c1b36366c36d1b6c01b66c6c366c6cd86e37035b3636706cd9b0f1b80ea6ce70d9d3b0367386ce701d99a366c6ce61b363673006d8d6c39c33a746b6c0e6d1b19ce35a0d9ce1b39c1b358d9ad06ce1ad8d6c366c6cd606cd8d9cc36c6cd60e4db1b61ad8d9b00d9b1b1cc69b4e39c1b6366c39b0ce71adb01b39d83670e6c6c39d18d9cc6d86d8d836731b39c1b35a366c1b8e1b636c366c6cd800
  decide +kernel

theorem part_lrrrllllrlrlllrllrlr : start.l.r.r.r.l.l.l.l.r.l.r.l.l.l.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x75b8d8751b0db31b36363c706ad9b1b360d9b1b361ba36d01d4d9ce1b8738d83ce3c391b39c36738399ce1cce700766366c6c6ce0db8dc3670e71b01b36363634e71c6b839c6e1ce1cd361b331b3636371b03959a9b2b7140
  decide +kernel

theorem part_lrrrllllrlrlllrllrl : start.l.r.r.r.l.l.l.l.r.l.r.l.l.l.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.l.l.l.r.l.l.r.l (by decide +kernel) part_lrrrllllrlrlllrllrll part_lrrrllllrlrlllrllrlr

theorem part_lrrrllllrlrlllrllrr : start.l.r.r.r.l.l.l.l.r.l.r.l.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1cecc333a6cce61d99cc1d3839996b1b8d8b9b06cb98e71cc36c6c736866ce9c06ccccd635cc7338e606ab6664d6cd0d66ab40f61d6c1d3acc1d3b30c6d8cd730d6c66b60e9b4d8da6d81d6366c7380dccd1d367381d730eb366c01b38b636658da6c6e19b39c1cd8d8b66c0e71b16b61b8d8b61b3366d0d36738366c73619b39c0356a6ccb651ad36c69cc1ab94d996ce235a6d34e9a00
  decide +kernel

theorem part_lrrrllllrlrlllrllr : start.l.r.r.r.l.l.l.l.r.l.r.l.l.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.l.l.l.r.l.l.r (by decide +kernel) part_lrrrllllrlrlllrllrl part_lrrrllllrlrlllrllrr

theorem part_lrrrllllrlrlllrll : start.l.r.r.r.l.l.l.l.r.l.r.l.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.l.l.l.r.l.l (by decide +kernel) part_lrrrllllrlrlllrlll part_lrrrllllrlrlllrllr

theorem part_lrrrllllrlrlllrlr : start.l.r.r.r.l.l.l.l.r.l.r.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1ad9b0e66cd8d83a9b660e9e61c39b368d876636c6c1db1b46d8db03a6d36c366d01e668e6e360d96cc6cd8d9b1b3600ecd8766c1ad69b0d99b363581ad9c399acd83a76607536670db3472e0e6cd8d9b0e6c1d4d6b61ce036cd8d874e5c1da6c6d36c0e6cd8e6c00d5b33366c6cd8366c6b1b36366c0f38e346b673a1ce303b31ad9b1b306ea07536cd0e3c4d9b1b361b6366c1b36366c35b1b606cccd9cc6ce70366c6cc6cd8d9b01b3366c6cd8366c6c6cd8d9b03b3346b67386cc00d5b2d98db30d873c8e34ee361cd9b06ad9b1b0d99b36366c06b98e66b60e9b66807a53d998d6cd8d60dd43d180
  decide +kernel

theorem part_lrrrllllrlrlllrl : start.l.r.r.r.l.l.l.l.r.l.r.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.l.l.l.r.l (by decide +kernel) part_lrrrllllrlrlllrll part_lrrrllllrlrlllrlr

theorem part_lrrrllllrlrlllrr : start.l.r.r.r.l.l.l.l.r.l.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1b62
  decide +kernel

theorem part_lrrrllllrlrlllr : start.l.r.r.r.l.l.l.l.r.l.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.l.l.l.r (by decide +kernel) part_lrrrllllrlrlllrl part_lrrrllllrlrlllrr

theorem part_lrrrllllrlrlll : start.l.r.r.r.l.l.l.l.r.l.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.l.l.l (by decide +kernel) part_lrrrllllrlrllll part_lrrrllllrlrlllr

theorem part_lrrrllllrlrllrlll : start.l.r.r.r.l.l.l.l.r.l.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1b38d9c363d2792f1d0736c1cd8d86f238dc703671ace1b1d4d730e6e583a9c6ad56a1ccda9c0dd1c6cea8ec03c9adc1b686e361b370ec371c1b8d8dd18d7386cdc0d69b0df0e1cb47935e4e06cdb0dc074e370e9b61b60d9c6e38367386c6cb9b1b4366b4db01acd59a8d5a9ab3560da746d68da06e6368f26b660dab46b355a873369c00
  decide +kernel

theorem part_lrrrllllrlrllrllr : start.l.r.r.r.l.l.l.l.r.l.r.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x6b70e6e1b83e1b383b1b4d721d8da9b40ec9ab66c1b63b21b3874cd8f31b1d8d839c7386d9b0e9b0356cdc391b4db06d8cd635cc6c6b63603ae26cba71b0739c36b3600ec6ce3670d9b06ad35a8d9b6360d6cd1acd5a81d8e9ada1cd83aa6ad68736a81d93674b1d9b0dc1ccd8dcc6b701acb664e5ae2366b6360e59b8b1b8e9700ec78b4dd2399ad8da0dc74b8766c39c0e55b32d991ae7186ccb99396b88d9ad8d800
  decide +kernel

theorem part_lrrrllllrlrllrll : start.l.r.r.r.l.l.l.l.r.l.r.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.l.l.r.l.l (by decide +kernel) part_lrrrllllrlrllrlll part_lrrrllllrlrllrllr

theorem part_lrrrllllrlrllrlr : start.l.r.r.r.l.l.l.l.r.l.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1b668
  decide +kernel

theorem part_lrrrllllrlrllrl : start.l.r.r.r.l.l.l.l.r.l.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.l.l.r.l (by decide +kernel) part_lrrrllllrlrllrll part_lrrrllllrlrllrlr

theorem part_lrrrllllrlrllrrll : start.l.r.r.r.l.l.l.l.r.l.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1ce3a9e0e750f270d998dac71ac3e272f1b06f28736361ccdc39c6c0ec75b073d0731aad3a6b60d9d06ab93656ce2396ccc8d69c35b1c6d381dc363ad8766c0f61d7078f40e7178d98dc86e8d6c3a6cc76366c0366b46b4d5a86cd8359ccd1ace6686b638d66cd00e71ce1b1d386ccc6d38e8d61cb6336c76668738355b2c9cb66c6c46cb5a61ad4e86d38d8da700
  decide +kernel
