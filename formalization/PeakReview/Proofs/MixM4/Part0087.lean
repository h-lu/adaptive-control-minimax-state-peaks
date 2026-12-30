module

public import PeakReview.Proofs.MixM4.Part0086

/-! Mixed root 4, leaves 1709459 through 1728949 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrlllllrlrrlrrlrrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1cce935a399d0d99b139726b474ceb18d9b06d8db60d3668dc9b366c1b1b8d80d9b34d9b06cd35686b26cd9b1b360d9b36366c0d69b1b393603a6765a31b361d3386b64ce626cd366c35a6b60da69b43590da7361ce1b1b334d8d86b4d8e26e2d6365a366513566c6acd61ad3561b48
  decide +kernel

theorem part_lrrrlllllrlrrlrrlrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.r.r.l.r.r (by decide +kernel) part_lrrrlllllrlrrlrrlrrl part_lrrrlllllrlrrlrrlrrr

theorem part_lrrrlllllrlrrlrrlr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.r.r.l.r (by decide +kernel) part_lrrrlllllrlrrlrrlrl part_lrrrlllllrlrrlrrlrr

theorem part_lrrrlllllrlrrlrrl : start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.r.r.l (by decide +kernel) part_lrrrlllllrlrrlrrll part_lrrrlllllrlrrlrrlr

theorem part_lrrrlllllrlrrlrrrll : start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6cd36364b666b1b36366c135a96d5a2365b25c8d69b1b1b25ab524d99b1b36366c16b33669b342762ec46b66c6c2d6cd3584eb17621b36366c366c6b0b66c6cd86cd8d69b04d69b33616cd99b22366c6c6b26cd8d9b0d66c16b5366cb420
  decide +kernel

theorem part_lrrrlllllrlrrlrrrlr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1b363635692d9b1b361cad4d5a8d5684d9d31b1ab25b36366c3566c6cd82366c71b25acb648ec9d9856e89ab1b3364cd6a625ab5363635924d9b1b361ab536366c16cd8d9b0d56c6b609b36366366c6cd82d9b1b31b36366c11b36358d9b1b0b669b1b636c13599b363616ccd9b1b36087662ba535a8d5a9ab50d99a6cd86ccd8d9b067563ad0d86b64d6cd82ba75183a5d25ad46ad4d86b3366c3666cd833b1d8635b361b66c15d3a302d69b1b361cb936371586cd8d9b0d69b1ab535a0635a5a6c74ad26ab363b276615b26ad416cd8d8d59366c6cd86cacd5820
  decide +kernel

theorem part_lrrrlllllrlrrlrrrl : start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.r.r.r.l (by decide +kernel) part_lrrrlllllrlrrlrrrll part_lrrrlllllrlrrlrrrlr

theorem part_lrrrlllllrlrrlrrrrl : start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b34e9c6366c6cd82d99b31b36366c1366cb516d5a88e99a6e31b363585b3366366c6b3609b3658b6ad44366c6cd86cd8d85b36366c366c6cd826ccd93669b0b65a9b336611b36364d9b1acd83356a6cd9a10d99ac6cd36685ab53666cc2762ec46ccd98d9b1b360b59ac6cd36684dad17621b36366c366c6cd82d9a6cd1b36366c135a6ccd985b3666c88d9b1b361b36366c16cd8d9a366c6cd826b4d99b30b66ccd9840
  decide +kernel

theorem part_lrrrlllllrlrrlrrrrrll : start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.r.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1b66b0cd6cd61397236ccd919b666b0c72e4366c6ccd9a19cd8d66cd09b5b0b73446ccd9366c6cd833666cc6cd8d9b0636cd866d5a20db45b689ad1d68b6b44d686cd9ac366d60f1c36359a9b36366866cd3669b3431b5a2db10366c6cd872d363969b06cd8d9b0d69b1ad36035b0d6ccd9866b666cc274b91d99a8bb336139721b3366366c6cd833666cc6cd8d9b0635ad35a19b3666b08d99b31b36366c19b3366366c6cd831b5a6b4335b3358605b59ac2d6b344e5a3acc5d989cb43666cc6cd8d9b066ccd6366c6cd831b66c2dad11b3364d9b1b360cd99ac6cd8d9b0636cd85b5a209ad3635a6c3b1749ac762e93582d9b1b361cb93639726c10
  decide +kernel

theorem part_lrrrlllllrlrrlrrrrrlr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.r.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1cb93635a6c36b45b5a26b475a2dad135a0b5a6c6b4d86d8bb135a3b17626b41366c6cd86cd8d9b05b36366c366c6cd8235a9b1b361d662ecc4e5a3a574a6b505b36366c3ac5d26b46ad4d6826cd8d9d30d9b1ab4d82d9b1b361b36366c10
  decide +kernel

theorem part_lrrrlllllrlrrlrrrrrl : start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.r.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.r.r.r.r.r.l (by decide +kernel) part_lrrrlllllrlrrlrrrrrll part_lrrrlllllrlrrlrrrrrlr

theorem part_lrrrlllllrlrrlrrrrrrl : start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1acd9b1b0cd969b36366c18ecc675688d5b266b366c6cd831d33ac4366c6c6c9b36366c366c1b1b64d6ccd8361b36364cdb260e359b3636619ad3669b3431d62ec46cd9b1b30cd66cd36618eb17621b34d9a366c6cd833666cd1b36366c18d99b36366c19ad3666cc30d9b1b31b363619b36366c366c6cd831b3366c6cc3359b33661818e9726c6b9361ad4db343364da5a19ad3635a6c36b45b589ad1b58b6b135a0c356c9acd9b066e8c6d92d86cd8d9336a626b366c359b360ce718db361ad9b06738c366c6cd86cd8d9b066d9a35b360c6cd8d8d9b0cd6b1819b2cd8e593659b4d874e8b4e58360
  decide +kernel

theorem part_lrrrlllllrlrrlrrrrrrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1d62eb44da3a5d49b0d66cd8d9a19ab4d9a6cd0c7668bb11acd9b1b0cd66cd366863b25d8833b17626d1d2e9361acd99b30cd66ccd984ec5d235b336619acd99b309d8b904d9b1b366c6d81cb4d8e5a6c19b36366c35a6c6b4d823a574a6d46ad4d86b64b5b363613a5d623a5685ab5363566c35b34d985ad99ac2762ec47598aecc53a5d2826cd9b1b360d9ad36c0d69b1ab0b66c6cdb186b4d8d5a9b410
  decide +kernel

theorem part_lrrrlllllrlrrlrrrrrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.r.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.r.r.r.r.r.r (by decide +kernel) part_lrrrlllllrlrrlrrrrrrl part_lrrrlllllrlrrlrrrrrrr

theorem part_lrrrlllllrlrrlrrrrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.r.r.r.r.r (by decide +kernel) part_lrrrlllllrlrrlrrrrrl part_lrrrlllllrlrrlrrrrrr

theorem part_lrrrlllllrlrrlrrrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.r.r.r.r (by decide +kernel) part_lrrrlllllrlrrlrrrrl part_lrrrlllllrlrrlrrrrr

theorem part_lrrrlllllrlrrlrrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.r.r.r (by decide +kernel) part_lrrrlllllrlrrlrrrl part_lrrrlllllrlrrlrrrr

theorem part_lrrrlllllrlrrlrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.r.r (by decide +kernel) part_lrrrlllllrlrrlrrl part_lrrrlllllrlrrlrrr

theorem part_lrrrlllllrlrrlr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.r (by decide +kernel) part_lrrrlllllrlrrlrl part_lrrrlllllrlrrlrr

theorem part_lrrrlllllrlrrl : start.l.r.r.r.l.l.l.l.l.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.l (by decide +kernel) part_lrrrlllllrlrrll part_lrrrlllllrlrrlr

theorem part_lrrrlllllrlrrrll : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlllllrlrrrlrlllll : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1b36366c35cc6ce60
  decide +kernel

theorem part_lrrrlllllrlrrrlrllllrlll : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1b334d9b1b360e3666cc6cd8d9b070d6cd8d6c1c6ad9b1b30c356cd8d9b066b366c6cd831d6c6c33b336618366c6cd873b06cd8d9b0e7606b4da366c6cd83666c9b36366c078e371c1b36366c399cc6cd8366c6cd8768d9b035a66cd8d9b06ccd366c6cd80f91e1e8e036669b36366c1b3366366c6cd81d69b0eccd906cd86ad9b1b360cd66cd8d9b063ad8d867666cc306cd8d9b0dc36cd86e0d69b46cd8d9b06ccd9366c6cd80e6ce60d9b1b361d8d9b06cd8d9b0e706d3366c6cd836669b36366c06d9d300
  decide +kernel

theorem part_lrrrlllllrlrrrlrllllrllr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.l.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x6b66c6cc35b363660ecc7660eb1d986c366c6cd87386d9b0dc1b36366c366c6cd8366c6cd87366c06cd8d9b0e6cd8366c6cd86e0d9b1b1b36366c1b36366366c6cd8036b46bb1c1ace359a87366d8f036a7335b1d80366cd8d9b06ccd9b1b360769b0db33606d99b0d6cd8d60e9d06d9b0dcc366c6cd87386cd8d9b0dc0d9b1b361b1b66c361b3635b0d9b1b360d9b1b31cd9b00736c366b436b98735d8e00
  decide +kernel

theorem part_lrrrlllllrlrrrlrllllrll : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.l.l.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.l.l.l.r.l.l (by decide +kernel) part_lrrrlllllrlrrrlrllllrlll part_lrrrlllllrlrrrlrllllrllr

theorem part_lrrrlllllrlrrrlrllllrlr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1b366c6cd83666cd8d9b03a75836ccd86b66c6cc1ce83cc746cd8d6c36366c6cd86c1b36366c370db361b0d69ad1b36366c1b336636cd803a6d1b95a35cc1cda39b37180d9b1b1acd8d86d9b0dacd981b366c6cc359b36366c0ecc6d99a0798da39c3b386d86cd8d9b0d8d9b1b361b01b8e6d8371b5b00e7619ce31b3366363666cc6c36cda1b59b303666cc6cd8d9b06ccd98db360766c36ccd9806b4d68e659a9b638b3950da71b3635b01d68db350d8ec75a1b0e66cdb360d9b06cd8d98d8d9b1b361b0dad8d686cd99b300d9ad1ab35687336c6d00
  decide +kernel

theorem part_lrrrlllllrlrrrlrllllrl : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.l.l.l.r.l (by decide +kernel) part_lrrrlllllrlrrrlrllllrll part_lrrrlllllrlrrrlrllllrlr

theorem part_lrrrlllllrlrrrlrllllrrl : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1d2eb14d6a356a6c366cd8d9b066ccd9b1b360c766c6b4335b36366186d9b1ac335b3635853b319d668a0e974a6b51ab5361b366c6b60e66d6c0ed31d99a0d9b0db34d866b669b0a7662ecc50366cd8c6cec760766633b334636748e974a6d41b36367630eccc6766689ae91d2e94da80
  decide +kernel

theorem part_lrrrlllllrlrrrlrllllrrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1b66335b384ecc67668c3b319d9c31d33a90d9b1b66c1b36361ad9b1ad8366cd8d981b361b3366c6cd83669b36366c0db36361ad9b1b30366c0dce19ae709d9b0cecc61e6337384e97521b38d8d9c6c35b3635b06cd9a6cc0d9b0e66cd8d9b0738d86d9b1b0d6cd8d606cd80e99d49b346b4d86d99b30cd9b3636618ec675a30db3636619ad9b1b30c76633b2c6074ba935a35a6c35b336619acd99b30c7633ad186d9b1b30cd6cd8d9863b319d6300
  decide +kernel

theorem part_lrrrlllllrlrrrlrllllrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.l.l.l.r.r (by decide +kernel) part_lrrrlllllrlrrrlrllllrrl part_lrrrlllllrlrrrlrllllrrr

theorem part_lrrrlllllrlrrrlrllllr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.l.l.l.r (by decide +kernel) part_lrrrlllllrlrrrlrllllrl part_lrrrlllllrlrrrlrllllrr

theorem part_lrrrlllllrlrrrlrllll : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.l.l.l (by decide +kernel) part_lrrrlllllrlrrrlrlllll part_lrrrlllllrlrrrlrllllr

theorem part_lrrrlllllrlrrrlrlllrl : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6b34d5a6a3566b350e66b4d86d635a740
  decide +kernel

theorem part_lrrrlllllrlrrrlrlllrrll : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x6cd8d8d9366cd86cd836666c9b334d9b03b1ae70366c6c9c6ad93839b1a6cd8e46dad04d9b361b361b366c36c1b334d9b360d99a6cd9b01d8dcc1b36366366c366c6cc6cd835b36361ab66c6cd80ec7606d8e70d9ce0d9b1b361e3706cd9b0f1ba039ccd9b1b60366c69b3639c1b36364d9b1b8dc073672d36c00d999b26ccd939c6c1e3d0753b33643c781ab64e3a9c1b363936669b236c6d826ccd399b360d99b26cd83c70eccd91d99b21ce0d6cd8d86ad9b360738753b2c39c0d9b361e39c1b366c39d81b3364d9b0d99b26cd81ade1c366e381b3639c4d9b1ce39c0d95b26cb366c0de4f21ba7400
  decide +kernel

theorem part_lrrrlllllrlrrrlrlllrrlrl : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6ccd98d9b1b360d8d99b31b36366c1c366cd8d9b06b1acd9b1b360c3666cc6cd86d86cd8d9b0d9b1b360f06ccd9b1b0dc365a6cd8d9b0780d9b1b361b1b36366c361b3366c365a6cd8d9b01acd8e59ca1b3634d9b1b60d66c9b34d9b035b1b2e63603666cc6cd8d9b066ccd98d9b1b360c6cd9b1b360cd66cd8d9b061b3366366c6cd838d9b1b361b36366c1c3666cd8d9b071ad366c6cd8381b36366c36366c6cd86c3666cd8d9b06ad366c6cd80d9ab0d9b1b361b66c1b36366c3706cd8d9b1b360d99b31b36366c06ce36719cb00
  decide +kernel

theorem part_lrrrlllllrlrrrlrlllrrlrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1b366c6cd8359b36366c0e9d60db331b666cc1ce8366c6c6c6d9b0dc1b36366366c366c6cd86d9b01b3634d9b1ce0d9a6c9b36366c0359c6d8e2ce561ab8d639c6d86c5b1ce8e2f01b4e66ce0eb4738d9b8036669b36366c1b336366c6cd81b66c36ccd981ad9b1b30d9b36366c0ec6d681dc70dce0d9b1b361b1b36366c360d9b1b361cf06d9b0e706cd8d9b0d9b1b360d9b1b361b66c01d4d730e71b4cb8d5839ae61d399cd8dc00
  decide +kernel

theorem part_lrrrlllllrlrrrlrlllrrlr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.l.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.l.l.r.r.l.r (by decide +kernel) part_lrrrlllllrlrrrlrlllrrlrl part_lrrrlllllrlrrrlrlllrrlrr

theorem part_lrrrlllllrlrrrlrlllrrl : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.l.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.l.l.r.r.l (by decide +kernel) part_lrrrlllllrlrrrlrlllrrll part_lrrrlllllrlrrrlrlllrrlr

theorem part_lrrrlllllrlrrrlrlllrrrl : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1d33a94d9a8d5a9b3630d6cd8d871b3366c6cd838766c68e36cd8d9870764ecd82d374703a67529ad46ad4d86b66c6cd838d99b36366c18ecd8d6866b66c6cc30ecd8d9866b66c6cc29da633b3345036cd1b1b361b363636cd8359b1b06ccd8d99b0d6cc6b669b01d9938eccd1c36d1d30d5d29b34d9b01b399a6c6cd8366c6cd86d8db03b3319d99a31b3a61d33a539a80
  decide +kernel

theorem part_lrrrlllllrlrrrlrlllrrrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b66336ccd863b31c76630ecc676631d33a9836669b36366c1c6ccd8d9b1b360c6cd8d9b1b360e3666cd8d9b0706ccd9b1b360e36669b36366c1c365b36366c1e1b3366c6cd8380db3466d9b0c76633b31876633b3463a675306b34d9b1b360d66c6d9b036cd8d6c1b366c6cc0d9cc3666cd8d9b066b36366c6cd831b2d9b1b360e3666cd8d9b0700e9ad87531b66c36366c1b36366c6cd86c6d9b0d81b666cc38d9b363661c3b1c75a30db363661e1ad9b1b30e1d98e3b2c701d33a98d9b0d9a6cd8d9b036ccd9866cd9b1b30c7633ad186d9b1b30e35b3636618ecc71d96300
  decide +kernel

theorem part_lrrrlllllrlrrrlrlllrrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.l.l.r.r.r (by decide +kernel) part_lrrrlllllrlrrrlrlllrrrl part_lrrrlllllrlrrrlrlllrrrr

theorem part_lrrrlllllrlrrrlrlllrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.l.l.r.r (by decide +kernel) part_lrrrlllllrlrrrlrlllrrl part_lrrrlllllrlrrrlrlllrrr

theorem part_lrrrlllllrlrrrlrlllr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.l.l.r (by decide +kernel) part_lrrrlllllrlrrrlrlllrl part_lrrrlllllrlrrrlrlllrr

theorem part_lrrrlllllrlrrrlrlll : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.l.l (by decide +kernel) part_lrrrlllllrlrrrlrllll part_lrrrlllllrlrrrlrlllr

theorem part_lrrrlllllrlrrrlrllrll : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1ad8d8
  decide +kernel

theorem part_lrrrlllllrlrrrlrllrlrl : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd68d9b0d9ad1b39682e738366b1b361b358d9ac16e0e6738dc3636c6c1b38d8d9b0d99b36366c1b336cd806ad4e6c730e6731b9c36c06cb674e81b4e70d9ce363636c6c0e59cb91cb4e6730339c74ec0366c6cd9b1b3606ce5c8d66cd06738e9d06cd8d9b0d9ad1b35a0b9ce07336c39c6c3738d86b5b1b035b386b6707663b30366c79c36c1cd8d9b1b361b1b36366c36039c71ce36c6d80e71b1b361b339c738399b5a06cdb0d9b0db8d86b66c0733536c6c366c763606ccd9d3a00
  decide +kernel

theorem part_lrrrlllllrlrrrlrllrlrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x6cd8d9c366b635b06cdb1b60366c39c7386cd86cd8d9b06e0dc66c6cd8d9b0db361ad9c0dce1adc1d8ec06cd8d9b0e6e0738d8d98d9b36c366c1b36366c36cd86b9c0369ce03671b1b636c36c6d839d1ce06d39c1b36366366d8db06d8cda6d80d9b06d8b6c53ac679c28ec57629d2ba50d9b61ccd86b9c6c366cd81e1b370d9b0dce361ad9b02db036c6d874ec171d2ec4d68c6cd8d9b0d6cd86cdc0e366c6cd86d9b0d6ce05d00
  decide +kernel

theorem part_lrrrlllllrlrrrlrllrlr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.l.r.l.r (by decide +kernel) part_lrrrlllllrlrrrlrllrlrl part_lrrrlllllrlrrrlrllrlrr

theorem part_lrrrlllllrlrrrlrllrl : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.l.r.l (by decide +kernel) part_lrrrlllllrlrrrlrllrll part_lrrrlllllrlrrrlrllrlr

theorem part_lrrrlllllrlrrrlrllrrl : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1ad8d9ac3a70
  decide +kernel

theorem part_lrrrlllllrlrrrlrllrrrl : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6d398d9b33639c6c0d5a9d33b186cad9b035b39835a731b3986b3972359cb905ce3a740d9b1b66c1b36361ad9b1b360d9b36366c06b670d9b3635b03b31b666c06d98e6c3b38d1b66c0d9b1b3634d9b1b01cdcc39ae60dad86d6c06cd8d8db1b0d9b1b36366c1b3636cd80e66d6c1b38d86b66c6d8366cd8d980e99d31b69b0dcc1b6398ed361b980dc71ce36c6d8035a6cd86b4d9b81b3686ad89ad686cd9b1b360db1ad86e636e0359b346b539b0339c763b01ae4d6cd83a7660e9c367584e6d86e1d88d9b361ccdb06d66c36cd81b6635b383a7606d36366c6c6d8d839b1b3634d9b1b01b6c39b60ed86d6c00
  decide +kernel

theorem part_lrrrlllllrlrrrlrllrrrrl : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1cb9396c8e395ca72b694369ad86b935ce0786cda366d0b839c73859cb93972386d8d6c36cd1adc0e36c6d86d636c1740f319b98a76633b31474af314e95d28733670ce71b3636863666cd871b3366c6cd830d726cd9c1674ecc381b62dcc53b319e628ec57629d4ae94399b4d873361ae71b0d6b4d81b361b366c2e66d84d6e3705b369b4237300
  decide +kernel

theorem part_lrrrlllllrlrrrlrllrrrrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1b3636635b1b361ad9b0d6e06d8db0ec6d80e6cd873c0e71b86cd86cd9b1b360db1ad86d98db01b39c0d73866b9c26dc6c335b36186e70cdce13b3619b670c1b38db360d9c6c3666cd8d9b06ccd9b1b360366c399b3635a1ce36b606b66c6e0d9b3635b01b3606e70db83b31e60db0dcc5b989d9b0cdce1839c6c6e361b3366c738399b5a078738db0e71b0d738dc1b35b1b40d9b00
  decide +kernel

theorem part_lrrrlllllrlrrrlrllrrrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.l.r.r.r.r (by decide +kernel) part_lrrrlllllrlrrrlrllrrrrl part_lrrrlllllrlrrrlrllrrrrr

theorem part_lrrrlllllrlrrrlrllrrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.l.r.r.r (by decide +kernel) part_lrrrlllllrlrrrlrllrrrl part_lrrrlllllrlrrrlrllrrrr

theorem part_lrrrlllllrlrrrlrllrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.l.r.r (by decide +kernel) part_lrrrlllllrlrrrlrllrrl part_lrrrlllllrlrrrlrllrrr

theorem part_lrrrlllllrlrrrlrllr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.l.r (by decide +kernel) part_lrrrlllllrlrrrlrllrl part_lrrrlllllrlrrrlrllrr

theorem part_lrrrlllllrlrrrlrll : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.l (by decide +kernel) part_lrrrlllllrlrrrlrlll part_lrrrlllllrlrrrlrllr

theorem part_lrrrlllllrlrrrlrlrll : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1b3364db1b61b1b636c370366c6cd86d0d99b8c6cd8d9ce06cd8d9b0d835a6c6b9361b3339c6c6c1accd69b0d999ce34d80dc66cc6b4d8d9b1b0ec760d6cd3586cd9a6b6073b01b36366c366c6cd81d3b0cdc6366d8db0733639c6c3ac6d9a0366c6cd86c1cce4da399d8c6cd836c6d86c6b61b59b30cd6b36618e99d8c0e5c9b4733b18d9a1b8db0d8d68db361adb06e1b3600d9b1b371b606cd8d9b06d361b36366c366c6cd8346ccd98d9b1b360db361b0d99b31b36366c1b3606d8d8d9b0db1b60d669b66c1acd6361d636cd0366c738d835ce1ad8366d8e6c1b36cd86cd81b36366c1b2e0e719b8c6ce70da6c6d361e3c06cd8d69ad0d6c8738ce786367386cdb1b6035b3586d00d6c6cd61d36c0
  decide +kernel

theorem part_lrrrlllllrlrrrlrlrlrl : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6cd58d9aacd60d6c6ce60
  decide +kernel

theorem part_lrrrlllllrlrrrlrlrlrrl : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1cd8e6c39c366d86cd8738366c6cd835b26d0d9ce1b36366c39b81b36366c1b4d83666c9b636c3636c6d87381b36366b0db3606ccd98d9b1b39c0d9b1b361b036ccd986cd99b307386d99c8db33660dc1ccd9b1b1b358d8366c6cd86c6d9b0d86cd8d9b1b360d99b26d9b006d8e3599cab5439c6d8d6c06b4db34366c6c3b1d8366cd3661ad366c6cd81cec0e66c74e35b1ad1b1b3366360399b63686ce6d01b8cd98d69b1b36361d8ec1ad366c6cd8359a6d9b03b1d6035a6b46ad355a1b3635a6b40e786738c6d8d8d9b0db1b60d66cc6c6b366361b5b0db3601b3635a6b435b300
  decide +kernel

theorem part_lrrrlllllrlrrrlrlrlrrrl : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x6b666cc3366cd8d9863b19b5a30db33619ad9b1ac31d9b0cdb336183666cc6cd8d9b06ccd98d86d9b0dacd981b361b336366c6cd8366c6cc6cd8d9b036b4da1b666cc0d9b035acd866cd66d0c766336cd186d66c335ad3618ecd866d99b0c1acd6363666b1b0db361b66c0d9b0d99b1b36366c1b36358d86d69b436ccd981b360399cc74d8733b18db386d81b5a336cd618e674c36ccd9866d99b30c74cec6073398e68e67631b6360dad19b66c31cce46d99b30cd6ccd9863a676300
  decide +kernel

theorem part_lrrrlllllrlrrrlrlrlrrrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1b636e0dc366c36cd619b359b30c7633b18366c6cd87386cd86cd36cd0d9b1b0ec6d8366c0db1b61b1ad1b66c366d8370d9b0736366c39c366c36c6c6d8d878db06cd80d69b1b39361cb935a3b19b6272e41ad3635c9b0e719b1e370d8d680
  decide +kernel

theorem part_lrrrlllllrlrrrlrlrlrrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.r.l.r.r.r (by decide +kernel) part_lrrrlllllrlrrrlrlrlrrrl part_lrrrlllllrlrrrlrlrlrrrr

theorem part_lrrrlllllrlrrrlrlrlrr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.r.l.r.r (by decide +kernel) part_lrrrlllllrlrrrlrlrlrrl part_lrrrlllllrlrrrlrlrlrrr

theorem part_lrrrlllllrlrrrlrlrlr : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.r.l.r (by decide +kernel) part_lrrrlllllrlrrrlrlrlrl part_lrrrlllllrlrrrlrlrlrr

theorem part_lrrrlllllrlrrrlrlrl : start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.r.l.r.r.r.l.r.l.r.l (by decide +kernel) part_lrrrlllllrlrrrlrlrll part_lrrrlllllrlrrrlrlrlr
