module

public import PeakReview.Proofs.MixM4.Part0091

/-! Mixed root 4, leaves 1807355 through 1826947 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrllllrlrllrrlr : start.l.r.r.r.l.l.l.l.r.l.r.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1af1c6c730d66a9cb3961b358ec781b35a36b0d9ad46d80d9cbc70d686cda369b0d9b06cd9a366b6360d6b46cd680f8c9d9b0e9c3b361d9b03b1d86e635b380d9966cac76370d6c5b06b3658ecc74d806bc786e87a30f166b8b1d9b0e9b0766c3a58ecd8766c06ad4d996ca366cd8d835966cac762e35b17003a6cd8e6c35c36b1b06d9e863669b361b3639b06da36c36c6d80736c37433b1d99a1ae0ec6c6e635b81d36c3741ba3366c6cce39703b1b8758ecd800
  decide +kernel

theorem part_lrrrllllrlrllrrl : start.l.r.r.r.l.l.l.l.r.l.r.l.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.l.l.r.r.l (by decide +kernel) part_lrrrllllrlrllrrll part_lrrrllllrlrllrrlr

theorem part_lrrrllllrlrllrrr : start.l.r.r.r.l.l.l.l.r.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1bd1f21e3c18
  decide +kernel

theorem part_lrrrllllrlrllrr : start.l.r.r.r.l.l.l.l.r.l.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.l.l.r.r (by decide +kernel) part_lrrrllllrlrllrrl part_lrrrllllrlrllrrr

theorem part_lrrrllllrlrllr : start.l.r.r.r.l.l.l.l.r.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.l.l.r (by decide +kernel) part_lrrrllllrlrllrl part_lrrrllllrlrllrr

theorem part_lrrrllllrlrll : start.l.r.r.r.l.l.l.l.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.l.l (by decide +kernel) part_lrrrllllrlrlll part_lrrrllllrlrllr

theorem part_lrrrllllrlrlrlllll : start.l.r.r.r.l.l.l.l.r.l.r.l.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1d8bce3870ee38761d5cd83b380ec9b62f1b8e1c0d5ad1ab4e5728736c0d5ccd1ace99a1d3a35b8c740de471ba8e1b8e3751c0eb66c1d9b81cead07998dce60dc1d8e9ad86d83cb0eb366366cd81cd9ac6d80ec6cd8d9b0d9b3607a6b61cd81e59b36366c0ecce6366cd801cda362d9c371b168d9b1b361b36366c1cb706d366c36c339c0db1ad873619b3706cda370b66c1b36366366c6cd83671b39c0d9b1b361b36366c1cb6c03665ca6e38b6711b36686e362dc71369b61b85cda3623669b8dc639a01e4bb687c0eb7071d63b0399771c3b07968bad36635ad81dd1d00e55cd8d8b71c46cdc2da4db1ad8736866cda37086ae568e55b38b6641adc635b370d835b1ad9a00
  decide +kernel

theorem part_lrrrllllrlrlrllllr : start.l.r.r.r.l.l.l.l.r.l.r.l.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x6f92363751b0dc6c6ea38366c3b8e1c76c3b36079b1ce0ec8f47b01acbb1b361b0dcb1cc736c6d839b3601cad395a8d6c36716ca6d8e2d9c46cd9835b1d1cad395a8d6b01f24e5d9b0e0d9ec43a9ab665a1ba1ce8f00
  decide +kernel

theorem part_lrrrllllrlrlrllll : start.l.r.r.r.l.l.l.l.r.l.r.l.r.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.l.r.l.l.l.l (by decide +kernel) part_lrrrllllrlrlrlllll part_lrrrllllrlrlrllllr

theorem part_lrrrllllrlrlrlllrl : start.l.r.r.r.l.l.l.l.r.l.r.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1b3e17a278b4366c5c6ce2c7668d9b0d7386c1b98d8d6c5c36cd8d875371b01b2b4d9c5b388d66cd0d9c5b389ccd8b71b11b3399b1b3600ec6ad9c5a35b3630d9c59ac6e6363671703a9d46ad9968d6cd00ee8cc7366c7360eb1b8d83b36366d06e6c7380f3639c1d371b06b66c6b0d99b36366c0366c6e19b61cd8d8b6c1ad9b1b30db1ad86d8359b4db06da3606b69b0db47383666d866d83a6cd8d9b0d6c6cd81d668db1ad8736006f45a72c36c6cd86cd8b1b9b1ce0e9b8d81d39c6c3b1b360f3639b0771b01b38b8e563669b866e1b8d8b839b1b16d86e362e1ada6c36d1b0d66d866d800
  decide +kernel

theorem part_lrrrllllrlrlrlllrr : start.l.r.r.r.l.l.l.l.r.l.r.l.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1b3c9cbd84356ce2e51ad9a1b38b358e67386c6e362c1d53a8d5b2b946b6680f1bca8e3747035e8f0e39c61acd9b0d9b0e69ce1c39b4db0db41d68e6c6c0ecc736361ad9b0d9b0769ad1b4db03a73639c036c6c59b38b1b3636c358db1b1a1b4da366d0d8db1b16c359ad3661b5b0d86cd8d9ad0d601b6367165b68d9b0d9b186cdc38e563ac736361b9a366c06ae568d6c39596cd8db0d8dc71600
  decide +kernel

theorem part_lrrrllllrlrlrlllr : start.l.r.r.r.l.l.l.l.r.l.r.l.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.l.r.l.l.l.r (by decide +kernel) part_lrrrllllrlrlrlllrl part_lrrrllllrlrlrlllrr

theorem part_lrrrllllrlrlrlll : start.l.r.r.r.l.l.l.l.r.l.r.l.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.l.r.l.l.l (by decide +kernel) part_lrrrllllrlrlrllll part_lrrrllllrlrlrlllr

theorem part_lrrrllllrlrlrllr : start.l.r.r.r.l.l.l.l.r.l.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x1b58
  decide +kernel

theorem part_lrrrllllrlrlrll : start.l.r.r.r.l.l.l.l.r.l.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.l.r.l.l (by decide +kernel) part_lrrrllllrlrlrlll part_lrrrllllrlrlrllr

theorem part_lrrrllllrlrlrlrlllll : start.l.r.r.r.l.l.l.l.r.l.r.l.r.l.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x79636cce60cf18ea6cd8d9b0d9b1b360758d9b1b361b36075b3660eb4d9b01d999b36366c0e9b36366366c6cd80db3346d9b1b300d9b1b361b366c1cb6706d8d9b0e6c3366c1b38d98d9b1b360dc73686e36d0366c6cd86cd8d9b06ce36c06cd8d98d9b1b360d99b39c0d9b1b361b4d6c1a733740d6cd8d9b06cd6366cd0db61cdb01b33366c6cd8371ce86e8db401cda362dc6c4d9b361b619b35b0dc30d9a73718da0db1b361cda19d3a3686cdb0dc2e61b363673839b1b39a0dc71ce8e6d80d9b1b361ad8d9b0726d36c3600
  decide +kernel

theorem part_lrrrllllrlrlrlrllllr : start.l.r.r.r.l.l.l.l.r.l.r.l.r.l.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x6e4bb334d9b1b36073671b31b36366c079636ccd981b668d5d8d9b03750366c6cc6cd8d9b06e36399b63681b36366c366c6cd83666ce701ad9b1b38366cd1acce66c1cda369b36036669b36366c1b358d9b3436c735b006b366c6cd839b46cd61b6c36d80d99a6cd8d9b06e363674e80f3a3391b3366e0d9b1d8e0e71ab3586ce3566ac06b6738738e0d9b351b39b0735b0e66b3801b36366c36c6b60d369b61b0db1b361cda19cc366c6cd86cd8d66c1cda3639c736c06cd8d9b0d9b360dc71b3c0366c6c6ce1a6b638d86cd8d9b0db1ad834ec6d86b41ce39c39c35c6c36c751a6b638d9b0399cc738e706cd8d99ce07368d8da6d86d8d9b000
  decide +kernel

theorem part_lrrrllllrlrlrlrllll : start.l.r.r.r.l.l.l.l.r.l.r.l.r.l.r.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.l.r.l.r.l.l.l.l (by decide +kernel) part_lrrrllllrlrlrlrlllll part_lrrrllllrlrlrlrllllr

theorem part_lrrrllllrlrlrlrlllr : start.l.r.r.r.l.l.l.l.r.l.r.l.r.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1d5b360ecd366c0eccc6e6cc0ecc6e61ba0d5d8dc1b2d7306cd9c396b607998d9b1b361b8d9b036b8e61b36366c371b8074d99cc373473639c0ecccd9874d6c6b1b36366c00dc6c5b1b38b46b6366c39b4339c6e8369b61b85b3606cd8d8b66c371b16c366c6cc6cd8d9b072d9ce06b6366c366d0ce66e8072b94d9c5b388d69b8d360d56cc9cccb71b11ad35a69b6300f3639c1dc781d5b4dc0ecd39b01d5b360f339c0f47b01cb393670d74dc1b36c39e078d96e035b872db06ce4758db1ad86e3703b1b636c39c01b38b939b1b1738d88d9b85b49b636c39b0ce6d1ce10d69cad472b936716cc835b36386cd9b1b06b5a359ccd00
  decide +kernel

theorem part_lrrrllllrlrlrlrlll : start.l.r.r.r.l.l.l.l.r.l.r.l.r.l.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.l.r.l.r.l.l.l (by decide +kernel) part_lrrrllllrlrlrlrllll part_lrrrllllrlrlrlrlllr

theorem part_lrrrllllrlrlrlrllrl : start.l.r.r.r.l.l.l.l.r.l.r.l.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6db30d5ce0dc3a9d99a18eb1b35a36c1b68d9b1b075a6b60ed36c07366c6cc6cd8d9b03a9b36366c359b3603b5a1d6d80366c6cd86d9b072d1b35b0dc3361b34d98d69b360db1b835a6cd86cd6872c1b36366c366c6cd836673c0d9b1b361b366c1cb60d99b26cd8d9b06cd8d9ad0d9ce06cd8d98d9b1b360d9ce1cd806d8e2cd99636c6c5a6d8e2c366cd86d8669b368d8b46cd8d9b0d9b360d99c8d9b361b61a78e00eb4d9b079b1b81e3c1dad0eb36c0e741ad8db1b0dc6b0ed8da1cd9b03ad1b366c3686dc36b46c1d9b26cd60ecd8d9b006d8e2cd9c58d9ad1b361ac6d8e2c36c6cd873619b361cda362d86cd8d9b0d9b1b360d9c6e0d69b361b366c1cb0395a72b46b586e38b664db1c5b32366cd00
  decide +kernel

theorem part_lrrrllllrlrlrlrllrr : start.l.r.r.r.l.l.l.l.r.l.r.l.r.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1d8e6c73839cb60db36366359b36074d66b61cd680e9b36366c1ce6c7381d5ad8d703b34da6d803966d1b361ad39b0e670dc71cb074d8d9d0e5b83966d0d5acd986cd8d9b0d9b06b4e6d8366b61ce00e5729b38b6646cd9a1b32d9939c6c5b8d88d69b393981ad395a8db0d5a6ccb946cd680ec5e746c3c879c783b0ed8d8e9b6079c6e01e54ee48d9c5b38d96e0d981ab665ca3665c9b8d8b6710ea6ad68369ad61cdb00
  decide +kernel

theorem part_lrrrllllrlrlrlrllr : start.l.r.r.r.l.l.l.l.r.l.r.l.r.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.l.r.l.r.l.l.r (by decide +kernel) part_lrrrllllrlrlrlrllrl part_lrrrllllrlrlrlrllrr

theorem part_lrrrllllrlrlrlrll : start.l.r.r.r.l.l.l.l.r.l.r.l.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.l.r.l.r.l.l (by decide +kernel) part_lrrrllllrlrlrlrlll part_lrrrllllrlrlrlrllr

theorem part_lrrrllllrlrlrlrlrll : start.l.r.r.r.l.l.l.l.r.l.r.l.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6b66c6ce0d99b36366c0ea766683a9d66870eb1b36366c366c6cd81d99a366c6cd86e366c06ce9d839c6c39b1d38738e70366c6ce706ccd9b0d6cd9806cd8d9b0d6d86cd8366c6cd86cdb0db6036667339c3673a0738d8d98e67386ce70035a6c78d9b06cd8d636706b66c6cc3666cd8d9b01ad9b1ac3666cd8d9b03a9d99a07666366c6cd86cd835b363586ce36c0e9b36366c366c6cd81d998d9b1b361b36366c03a6cd8d9b0d6c6cd81d6636c6b61cd81b67386cd86cd8d9b03a6cd8d9b0d6c6cd800
  decide +kernel

theorem part_lrrrllllrlrlrlrlrlr : start.l.r.r.r.l.l.l.l.r.l.r.l.r.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1e9d98663a738dc1d8d9b0766c7360e73639c0766c39b360d6cd8d86ccd9b1b3601ce362db0d9b16c356d8da1b368e706cd366c39c7380d7386e361ccd8b6c1d98db1b61cdb036cd86cda39c00d7b0eb60e9d983a766186b62e366c5c3a73639c1d8dc6c0e9b361d8d9b079b1ce0e738dc03665c72b1cd8d8b6c371b16d81b362d8d9c5b0d5b361b8e70734dc336c00
  decide +kernel

theorem part_lrrrllllrlrlrlrlrl : start.l.r.r.r.l.l.l.l.r.l.r.l.r.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.l.r.l.r.l.r.l (by decide +kernel) part_lrrrllllrlrlrlrlrll part_lrrrllllrlrlrlrlrlr

theorem part_lrrrllllrlrlrlrlrrl : start.l.r.r.r.l.l.l.l.r.l.r.l.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x7c58e6b6366c36c6b60766369b61b3681b3364d9b1b360d9b1b31cd9b01b36358d9b1b360d9b1b361b8f035b363661b3366c6cd806ccd98d9b360db1b61b8366b61b3686d8d836b351b36366c369b3606b66b0d9b361b3680d5b36366c1ad8d9b0e6b606b34d6c6cd8369b61ce075366c6cd86cd8d9b03b3346cd8d9b0d9b1b3600376668dcd98339d461b66c39b1ce0d5cd86e360eb4d6c366b607366d1b603a6d36c366d0758e6c7381b38d8d9b1b360d9b1ac78d9b00e6d1b16e1b8e2e1ad36c366d1b0da6d86d8d81b636369b60db1b839b1b16d836ccd986b6366c35a6b606b366cd0da6d86c00
  decide +kernel

theorem part_lrrrllllrlrlrlrlrrr : start.l.r.r.r.l.l.l.l.r.l.r.l.r.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6aeb98767381d3b330753cd0e0d99b361b873639c361d98db1b61cdb035b4d86cda36076639b1b0d6cd86cd839b635b0da6d81d6366d1b601b8d8b6367168d6c6cd86d8d6c1b706cdb0dc2d9b0366c6c5b361b8d8b61b334d9b1b360e5b60db1ac6d8db06b6c00d99d9c38eb9a1d9b80eb9877074dcd01b8d8b8d9c58d99b361b361b3639b0d8399ce1b1b8d8b8766366c6c35b361b360395a6ce2d991acd9a1b38b3665a366d1b85b361cd8d8b600
  decide +kernel

theorem part_lrrrllllrlrlrlrlrr : start.l.r.r.r.l.l.l.l.r.l.r.l.r.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.l.r.l.r.l.r.r (by decide +kernel) part_lrrrllllrlrlrlrlrrl part_lrrrllllrlrlrlrlrrr

theorem part_lrrrllllrlrlrlrlr : start.l.r.r.r.l.l.l.l.r.l.r.l.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.l.r.l.r.l.r (by decide +kernel) part_lrrrllllrlrlrlrlrl part_lrrrllllrlrlrlrlrr

theorem part_lrrrllllrlrlrlrl : start.l.r.r.r.l.l.l.l.r.l.r.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.l.r.l.r.l (by decide +kernel) part_lrrrllllrlrlrlrll part_lrrrllllrlrlrlrlr

theorem part_lrrrllllrlrlrlrr : start.l.r.r.r.l.l.l.l.r.l.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1f61ec1ce8763a30
  decide +kernel

theorem part_lrrrllllrlrlrlr : start.l.r.r.r.l.l.l.l.r.l.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.l.r.l.r (by decide +kernel) part_lrrrllllrlrlrlrl part_lrrrllllrlrlrlrr

theorem part_lrrrllllrlrlrl : start.l.r.r.r.l.l.l.l.r.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.l.r.l (by decide +kernel) part_lrrrllllrlrlrll part_lrrrllllrlrlrlr

theorem part_lrrrllllrlrlrrl : start.l.r.r.r.l.l.l.l.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6cf272c365c78e70d8d874d9738c0d67935b38c1b32dc71b8e1b8e1b30e71ce1ce1b31e4d76239da43a6ad5a1ce0e9b61cea0d9c6e386e380ecd89b32dc71b8e1b8e1b300
  decide +kernel

theorem part_lrrrllllrlrlrrrll : start.l.r.r.r.l.l.l.l.r.l.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1cb9363b26cbb1c9b41ba86e361b8e371c0e5c9b1d4d74c37643aa6b55a86ba60dc71b8e80f326e9c1bca1b8d86cd8ec367078d38e9b27643b27661dc3b380d5b38cd86ab98d699b38c0d9b1b0f9272ece1e41ceb21cd8d81ce37439c6b0d9c6ce0d9b63a1b39c1ab9c9b0d9ad36701b359a8d5a72b3543a71ad6681d35b0e750ea6b568733a00
  decide +kernel

theorem part_lrrrllllrlrlrrrlr : start.l.r.r.r.l.l.l.l.r.l.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1e4dce0de439b61b83a9b586ce98397272e43e1c6f41bc38762f3370790ece1c75cc3b3601cad3665b28d9b34367166cac73370e366c58356b46b5a1ad395ca35ad01cce7c90f2a6ad9c5ca1cea1d36c39d403969b1bc9d83c6c7b0ea06ad395ca35726b2d990db1b35a0da6d1b4da06cde439ada1b83a9ad686cea06aeb61d9c1e3d06f0e0d9b166ce2c798d9b0d6c6c1d8e35b163ce361d366c06ad4d996cc8d66cd0d95b29b38b6711b366c6d803672eb61c3b871e3d01b2b4d9c5b32366cd8d8367166ce2c763635b170356ad46b5a1ab4d95ca35b3400
  decide +kernel

theorem part_lrrrllllrlrlrrrl : start.l.r.r.r.l.l.l.l.r.l.r.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.l.r.r.r.l (by decide +kernel) part_lrrrllllrlrlrrrll part_lrrrllllrlrlrrrlr

theorem part_lrrrllllrlrlrrrr : start.l.r.r.r.l.l.l.l.r.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6ceb47387b0fc07b30f8f03d87b00
  decide +kernel

theorem part_lrrrllllrlrlrrr : start.l.r.r.r.l.l.l.l.r.l.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.l.r.r.r (by decide +kernel) part_lrrrllllrlrlrrrl part_lrrrllllrlrlrrrr

theorem part_lrrrllllrlrlrr : start.l.r.r.r.l.l.l.l.r.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.l.r.r (by decide +kernel) part_lrrrllllrlrlrrl part_lrrrllllrlrlrrr

theorem part_lrrrllllrlrlr : start.l.r.r.r.l.l.l.l.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.l.r (by decide +kernel) part_lrrrllllrlrlrl part_lrrrllllrlrlrr

theorem part_lrrrllllrlrl : start.l.r.r.r.l.l.l.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.l (by decide +kernel) part_lrrrllllrlrll part_lrrrllllrlrlr

theorem part_lrrrllllrlrrl : start.l.r.r.r.l.l.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x73e8cc38ce9b61e1a7638ec760e6c74db01d8d8f1e0e9b61ba0d9acd66b07363b1e601aec6b61ba1e30dd199d98f30dcc6b6c0ec6b61ba01b7198d5b63a6d837460e9f1980d678d8e6d837461b4d8e5d70e1ce3a6e01d4d74d6c3c36074d73c330f0766c766c361d8d8f1cc1ab9635b30d9b1b369b00f4d6e0dd0e9ad86ea03ad8d9ac39d837463672c766c3b3607670d8dcc6cd6c01d9b1d6c361e36c63a6e606b2e966b0e59b1d9b0d803a69ba1b1b363ae1b0db1d36c072e4e9b38399d361cc6ad5a3666b636c01aec6b61ba1e30e7619a6cd8ed86d8c36c74c73a003abaea638631cb56b670e66d83a79839e61874dcc3363b361cd9b06b66c399b606b670e66b43a6d98075374f30cd075374f30cd0c0
  decide +kernel

theorem part_lrrrllllrlrrrll : start.l.r.r.r.l.l.l.l.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6b35cc6cd873a1cec30e999a7670be1d0ec7474ec03a774660ea6ba6e619a1c3d9b0ece0ecd8766c0ecd876706d98d9b60367166b1d8d9b0d6c707638d7163b8d874d9b00765d9c387670bb361d9c0753a8d65d8e3601e635b38370dd18f38dc1d366c1b3669ac3671ce06cce6b0d9b1ce0db31ad9b00ece1d87637306e635b83741b66c69b3636366c0ee361d9b0766c3b36006b670d9b0e760e7618f38d874d8799b83b360766c3b360d6cd87336c03b361d9c1db0eb81adc399b0e9b981b966c6ce33658372cd63671ac6d8d8035b66c366b360e743a761873a334ecd8766c1b6635b3606b66c366d839d800
  decide +kernel

theorem part_lrrrllllrlrrrlr : start.l.r.r.r.l.l.l.l.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x6aee9318cdb31ad9b06e86e8c79c7383a6e360ecce7079c6e03b361d9b06d9b0d9b34d80766c3b3836cc6b66c0db31b36c1ce83a6cd8798d8766c7360e738d81e71b83a6cd83cce70771b006dacd1ad9b1b06e873ac30dd199b3366c6cd0d9b1ce0db31ad66c0db346b5a6c1ce806b6ce1ad66c1d3b3073a30e74669d9b0ecd836cd86cd66c0db386cd9b074f300e9e7586700
  decide +kernel

theorem part_lrrrllllrlrrrl : start.l.r.r.r.l.l.l.l.r.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.r.r.l (by decide +kernel) part_lrrrllllrlrrrll part_lrrrllllrlrrrlr

theorem part_lrrrllllrlrrrrl : start.l.r.r.r.l.l.l.l.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1f9375c38366e81e47b1c74db074d70e1b2ece1e43b386c770ec03e93978e0df2407a5d37074f0f06cbcc6c366c78d80f939788d9d903999e3b0e9b60e9b61c1e3370d63a5d6c3c875c38e9ad801e4e4be4d9766c3839c7953b207671b380f4d6c3750e9b61ba079391e6c766c3b360766c3b383b61d701aaf168d6b63436c59ac766c3a580f4ea365d9b0e839c753a800
  decide +kernel

theorem part_lrrrllllrlrrrrrll : start.l.r.r.r.l.l.l.l.r.l.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1d8e566a7638d7161cb358ecd874c1b5a36b0d5a6ae51ad980ec753a3572d1ad9836753a03b1d9b0e9b360ecd8766c0ece1e61b98d6d80d9c59b32c76366c35b1c1d8d9b0d6c58ecd874d9b007636c66b1d9b0e9b381d9b0e98ecd8766c072b2d9b1672b0d9c59cac76366c35b1600e9d8d8f31d83a747635b03566a9d38d7161b358ecc73807359b1d98d86cd8ecc7981ab568db0d5a6d46b6601b6c6b706e87a31d8e58ecd8766c0ec761b98d6e00e9d8d8dcc6cdb03731adc1ce8359ab1cd98e586ce58ecd8767000
  decide +kernel

theorem part_lrrrllllrlrrrrrlr : start.l.r.r.r.l.l.l.l.r.l.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x79c73b06e8c6cd8e9b0e6c6d8d9b00ecbc7439b1d36c0d56cd86cd8e9b00d6e6366e0dd0dd1874db0cd3b361d9c1ec3b06b6366c39d8035d8d6c3743d1874db0cd3b31c78ec1b6398e74074dcec3340
  decide +kernel

theorem part_lrrrllllrlrrrrrl : start.l.r.r.r.l.l.l.l.r.l.r.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.r.r.r.r.l (by decide +kernel) part_lrrrllllrlrrrrrll part_lrrrllllrlrrrrrlr

theorem part_lrrrllllrlrrrrrr : start.l.r.r.r.l.l.l.l.r.l.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrllllrlrrrrr : start.l.r.r.r.l.l.l.l.r.l.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.r.r.r.r (by decide +kernel) part_lrrrllllrlrrrrrl part_lrrrllllrlrrrrrr

theorem part_lrrrllllrlrrrr : start.l.r.r.r.l.l.l.l.r.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.r.r.r (by decide +kernel) part_lrrrllllrlrrrrl part_lrrrllllrlrrrrr

theorem part_lrrrllllrlrrr : start.l.r.r.r.l.l.l.l.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.r.r (by decide +kernel) part_lrrrllllrlrrrl part_lrrrllllrlrrrr

theorem part_lrrrllllrlrr : start.l.r.r.r.l.l.l.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r.r (by decide +kernel) part_lrrrllllrlrrl part_lrrrllllrlrrr

theorem part_lrrrllllrlr : start.l.r.r.r.l.l.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l.r (by decide +kernel) part_lrrrllllrlrl part_lrrrllllrlrr

theorem part_lrrrllllrl : start.l.r.r.r.l.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.l (by decide +kernel) part_lrrrllllrll part_lrrrllllrlr

theorem part_lrrrllllrrlll : start.l.r.r.r.l.l.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6d8e34b4e672e46cd91d385a8d566d4ab0d9ab44b671a5b3626cd8d8d8b66c6cd86cdb046cd66d81b638d2cd9b1c6ce1686ab999368d5aa706b1b3636366c35a366c6cd86cd8d9b066ce70366c69b361b2d721b8d8d9c366c6cd9b603666ce9c0366c71b361ad86adc70e666b40db1b1b385b1ad366c3570da6c33a67306cab3655a0e71b1a1aab562b63559b515aa1d2b52d56ca9b45624
  decide +kernel

theorem part_lrrrllllrrllrll : start.l.r.r.r.l.l.l.l.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrllllrrllrlrll : start.l.r.r.r.l.l.l.l.r.r.l.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x74d6c8d8e9d46c39c6788b65c96d8e371c26c732dc62d9b1a6cdc36135b21ab5938d6a7072cb66724d99c5cf0d8dc6c235a6ae5a439b61e068d6ad1b51b1d8e361738cb71c4d6b46d1b16d8e73839c235a6cb90e71973a70e70e626b590d5b29b1ad4da0d0
  decide +kernel

theorem part_lrrrllllrrllrlrlrll : start.l.r.r.r.l.l.l.l.r.r.l.l.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1b36369b4369b1b4da0cd9ce1b60dc6ce706cce6c3667606e3674db0356cd1b336c072d9ce0d6dc0366c6c9b36369b06cd706cd8d8d939c7386cd86cec370365ad1b2d7300d9b1a6cd8e705b3686cd66368e6939b26cd987364e720ce71a738d81b3634b4d6c6d1b4972d0369b46cda1b36366c16d8e1ae370d5b31ab660d71b86d4d6cc0d9b63606cd8da6d0d9b1b3683366c6c367386cd86cba3741b8d9ce0d5cc6b81cb73835b601b36370e786e0b5b26b646b4d6c86d936c8da73904dc71ad35c8d9b40d9b1b386cd8e6c16d386cd98d66cc39b26d0db26b661cd939b20ce71ac6e3600d6c69b4e0
  decide +kernel

theorem part_lrrrllllrrllrlrlrlr : start.l.r.r.r.l.l.l.l.r.r.l.l.r.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x6e38d98b66c6e1b363704d9b6360e66738d85b1b3634d9b1b360b60d65b2d989ad686ad94e839725ce36371c26b661b8e3662d9b1b87363704d9b6381b2e5a4da8d65b336626b5a0358
  decide +kernel

theorem part_lrrrllllrrllrlrlrl : start.l.r.r.r.l.l.l.l.r.r.l.l.r.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.r.r.l.l.r.l.r.l.r.l (by decide +kernel) part_lrrrllllrrllrlrlrll part_lrrrllllrrllrlrlrlr
