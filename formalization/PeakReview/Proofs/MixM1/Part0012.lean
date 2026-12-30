module

public import PeakReview.Proofs.MixM1.Part0011

/-! Mixed root 1, leaves 234934 through 254763 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M1

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrlllllrlrlll : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1ad2cd5b316c8dd26cb668a359a35a59ce38e71c331b65ccd139b1b616b886b636b9283a365ae4ba4e94d1aab56b4956a44d9d2a69ba4cd66b169d28d685d4a356ac969d28d659ce38e635723c1b9c6c738dc1d4371c6ad91ce21b363b26b4b906ace578b918dce3c39c365ccc1ccd96c8d6b40d9b1d9365b206ab66a6872e4b5b1365ccd168d6356c6cd8e8738e39c3a39ad11b93650da5a966ca6ab6692a6a9ab356366c5b259ab528d69a83a46d5ccd13752359ac66ae589aad962d0e66b4ac3738d8e71e0ea1b66733611acd635b0d66b18d9672c5aad621d9368d696b49ad2835a8e9599ab998bd13a94d1aaad56cd315a74a9aa186b4d34da726c2ea7544d56cd4c5a0
  decide +kernel

theorem part_llrlrlllllrlrllrlllll : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1d2b339731789ad4b46c35a55a96b2ce535a54d50
  decide +kernel

theorem part_llrlrlllllrlrllrllllrl : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1b3635a6b4366cd68366cd86d9b0366c6b46cd8d9a1cc366c6b4d46cd9ac1d4f41aad6938366c6cd351b3635a6cd06cd9a366cd81acb669a8d61ad33669aa35a30d59aa72cd1e2b1ad3566a8da669e286cd354d9b1ab50754e1ad593aa272b2e59a6a68d55ad48c8db1d874c6cdb0da361b63b0d3669b11b36366b4366cd839b361b6c0d9b1ad1b3636686c366c6cd46cd9b0753d06ab5a6306b4d68d669b4cd0d9ad4d6a0d9b1ad351b369b40da66cd1a35a69a6cd46ab5a1d23566a9cb3478ac6b4d59aa39a66a78a1b34d5366c6ad41ad5386ad593aa20
  decide +kernel

theorem part_llrlrlllllrlrllrllllrr : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.r.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x736c36c9b439b68399a738d8366731b3668d5ca366cd341d355ad3036c6d1cc6d8dac35726d06cb661ab66356a69b34d5a39583d036674cd19d6ac89ab64b439b45ce639c1ccb66b44d69b353681cdb0db1b2e90dc6d8db039c6c738e60e669d361ce3668d9a728e71b34d9a075355b34d01b6363a70d5b30d69ab3568783699a6d3972361d474d5ab220
  decide +kernel

theorem part_llrlrlllllrlrllrllllr : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.r.l.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.r.l.l.l.l.r (by decide +kernel) part_llrlrlllllrlrllrllllrl part_llrlrlllllrlrllrllllrr

theorem part_llrlrlllllrlrllrllll : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.r.l.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.r.l.l.l.l (by decide +kernel) part_llrlrlllllrlrllrlllll part_llrlrlllllrlrllrllllr

theorem part_llrlrlllllrlrllrlllrl : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x6cd8ce6731c72d23d19b3364b56c90d696b1b4366c672d363591e5cc38d96c96cb6486cb658d6c0
  decide +kernel

theorem part_llrlrlllllrlrllrlllrrl : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.r.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x78e366c6c371e1d8e1e370e70e60dc73a1ce706cd8738d9b439cd839c738738e70366cd86d9b073636c039b46d8db07366d81b38d9c1b68da6ada60d9b5a0d9b1ad35a1b369b40dc6c6e3706c1b636c36c6d960da6d86d8db0366c36a9b961cbc4da1b4dab0db4c6cbb107334e71b06b4d9b0d966ac6e2cd960d69ad1b363566ac0d680
  decide +kernel

theorem part_llrlrlllllrlrllrlllrrr : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.r.l.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6e39d0e738366c6cd839c6cda1ce6c1b366c36cd81ce39c39c738371b039c74da1ce3a741b361cd8da6d839c6d36c0e71cc738e70366c6b4d686d8d9ad06cd9a366d00da6d86d8db2c1b4db0db1b606cd8d9b06d5372c365d89b4369b561ab698d97620d9ac6b4d95b286cd8d69ad0399a738d86c1b636c372c6cbb20db1b61b658d5cb0366c372746c6d635c8d986ad91b36366c396672366c6cd86e2cd9639660d5c80
  decide +kernel

theorem part_llrlrlllllrlrllrlllrr : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.r.l.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.r.l.l.l.r.r (by decide +kernel) part_llrlrlllllrlrllrlllrrl part_llrlrlllllrlrllrlllrrr

theorem part_llrlrlllllrlrllrlllr : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.r.l.l.l.r (by decide +kernel) part_llrlrlllllrlrllrlllrl part_llrlrlllllrlrllrlllrr

theorem part_llrlrlllllrlrllrlll : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.r.l.l.l (by decide +kernel) part_llrlrlllllrlrllrllll part_llrlrlllllrlrllrlllr

theorem part_llrlrlllllrlrllrllr : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x74da8f1c6cd8d86e2e4e6e1b1b03c5b1e2ec4d91cd8da6d0e6da0e6730db46d356d3073686cd8d69ad0d9ad06e3639c340f26d478b58d9e2ec4d99035a6b46ac6cd8d68d666c86d8d9686b4d8d9a6b46ad436c6d03a72d9c1cdb0b9cc738397589ad3669b4072d63671ad0dad1b1d8e1ab661acd59ab0e07936b43c5cce1ae4db601b536a3b1726e32762d36643b17626c9ad346b4d69aa366b4366cd46cd835b1355ac6ad460da9b51d8bb136c8e5a6d406ad6c4e5cc5e2358dcb46b34da46d3943669b2b51ab51b363668d69a80
  decide +kernel

theorem part_llrlrlllllrlrllrll : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.r.l.l (by decide +kernel) part_llrlrlllllrlrllrlll part_llrlrlllllrlrllrllr

theorem part_llrlrlllllrlrllrlrlll : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1cf0e70f1ce0e669ce360e669cd86cd8d9a366cd81d356b4c0dc6e1ce1b370e6c1b2e71a1ab6635a6a6a9b34d68d6a0e0e669ce361d1d355ad309b2e668bd10e71e1ce39c39b81ce3366c6365b1b34d366c06cdc39b0e6e1cd83671b1b3c39839d1b1e398738d9a3668f1c6cd81d4d55b3534078dc39c39730d69b36361e839c6c738e61ad91ad4d56cd3430369b361b66c16ccd68d639c6cc6cd09b3668db382d5ac91b363668d6c6cd82d55ad35344da66cd4586cd8d68d9b1b42ea4d56b4c53596cd3515a1d8cb9c7386cd8738d9b04e65b34d4e66cd08d9b361b66c173358d639c731b3426cd9a3730b56b4c4366c6c6cc5b2e49b34e3662e91b3635a366c6d0ba9355b34d140
  decide +kernel

theorem part_llrlrlllllrlrllrlrllr : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.r.l.r.l.l.r.ok := by
  apply Work.checked _ 0x79c783738f0db1c0ee1c738e6c39c7381cee0f0ec70e6c731d8e6d06ce70d9cc366c6cd80371e1ce39c39d81cda3c36c760d9a731b363668d9b01ce371b60ec737039b1d31cd8e6c0f1b474c6dc369b41b3639c6cd0d9b39c06ad98d9a9a6cd8d6a00f38dc1cdcf0f0d9b1d80771372ec439e1e1ce39c39ce0736c3e0db1d839b46c7361b363668d9b36003d8e1ec61ec760f63b01ccb66c6cd86cd9b04e65ad8d9a35b3608dad8761cc6cd8d9b0d9b1b3609b6c3b0b669a6cd8d6107a63cc37629ba51cad6c6cd86b66c1395b4d9a36b6080
  decide +kernel

theorem part_llrlrlllllrlrllrlrll : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.r.l.r.l.l (by decide +kernel) part_llrlrlllllrlrllrlrlll part_llrlrlllllrlrllrlrllr

theorem part_llrlrlllllrlrllrlrlr : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1f383dc9d03d8f0732e71ce1ce70479c39ce1b70738e70e71ce0733980fb1c1e4db8c8f3878e39c738739c0e80e71ce3709cf0e783b1ce0d9b87386cdc39c0c6ce69b38734e60e5c9ce3639c6c0f8e1e701b3634e71b8738dc1ccce71c1ce39836cd366c1d6a1cd8db0d9a6cd836c6d87501dc7139c786cd8e70d9ce063cce6366c1cb4e71b1ce36079c3b0366c676370e70e71c738e0d6c1d9b1b360eccd9b036c6d86cd8e6c1d8e369b800
  decide +kernel

theorem part_llrlrlllllrlrllrlrl : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.r.l.r.l (by decide +kernel) part_llrlrlllllrlrllrlrll part_llrlrlllllrlrllrlrlr

theorem part_llrlrlllllrlrllrlrr : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1e9cb7143e0f386e7191d9a6c371e1e3639c39ce061cb66c356b2366c6cd878e398dc66e30c1d9c3ce3c18ec9b51ccd9b0d72d180f1e71372e907c1e5ca6b943ce0799396cd839c78738e70e7381ce3366c635b1b34d36680d6c6ce35b076370e70d9730d69b334780f38f06d5b2872e668ece1ad3680d6ca6b51ce366c6cd86cd84e71ad34d6886ad4d58d99a5b26acb41ada53ca366ad46cd5a00
  decide +kernel

theorem part_llrlrlllllrlrllrlr : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.r.l.r (by decide +kernel) part_llrlrlllllrlrllrlrl part_llrlrlllllrlrllrlrr

theorem part_llrlrlllllrlrllrl : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.r.l (by decide +kernel) part_llrlrlllllrlrllrll part_llrlrlllllrlrllrlr

theorem part_llrlrlllllrlrllrrlll : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6ccda668bad544d5b25a3636e26d1b1b5368dd261ab646b64d5a99b34d4d50c6cd369c6c3a3a6b5511ad4b4d43669a9ab1b363668d69a86cd35366c6b07549d54a6aad5a9a3aa29d4aa6cd8d9a6ac366c6cd3668366cd1b366c0d696cd351ad0d699b34d51ad18d9a6a6a9b3668d56a1ad34da6a1d52754a3c565b34e5346aad5a915d4a835b27550
  decide +kernel

theorem part_llrlrlllllrlrllrrllrl : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x6cd8b4dd4a358d9b19ad92d5b246b65b3146b4b30
  decide +kernel

theorem part_llrlrlllllrlrllrrllrr : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1ce8da6d839c6d368366c6cd836c6d86d3686cdb0dac6d06cd8d9b0d9b1b3606cd399b0da69b3580e9d1b637074e8db1b606b3586d38d8db1b4730d6c8d69ad1b2d1b35a35a6c87540db1b872e8e1b636c365d472e81b34d9b06cb699a356a69ad3535431b8e36371b8730d68ea5ab54839c74da1ce3a741b36366c1cd8da6d60e71b4db036c6cd86cd9b039c6c738e706cd8e6c073a369b60e71b4da0d9b0d9b61b4e1b36c36c6d06cd399b06cd8d69ad0d9b1ad35a0d69a6b4d601b636c372c6cbb20db1b61b658dcb0366c6cd835726d1b1b9635748da61ad35a3956a35a6b46cad94e541ab64d6836c6e1ae8e1b636c365d91ae06cd86cb99a2e5969a6cd8d64e9440
  decide +kernel

theorem part_llrlrlllllrlrllrrllr : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.r.r.l.l.r (by decide +kernel) part_llrlrlllllrlrllrrllrl part_llrlrlllllrlrllrrllrr

theorem part_llrlrlllllrlrllrrll : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.r.r.l.l (by decide +kernel) part_llrlrlllllrlrllrrlll part_llrlrlllllrlrllrrllr

theorem part_llrlrlllllrlrllrrlrll : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1ab2d65d27529a39556ab4e54d0
  decide +kernel

theorem part_llrlrlllllrlrllrrlrlr : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1b6a36a6e90e6d983666e360dacd46d95ca1b636ccc1d2eb1836c6d1b1b636c369c1ab661ad9356a66cd3535430d973316ba49ad92d0f1738d86db0d8e9c6c1cdb0db1ab439b5b0399a738d8366731b3668d5a8d9ad341d356b481d36398d68e99d31d0d99b4da361d1d6aa20d9b1b35a1b366c1b66c3ce06d8d8d9b0d86cd8d6a366cd0ea74356c91b3635a6a366c6b4d68366cd1b366c0d65b34d46c35a5b34d51ac46ab535354d69aad474ae50d9a69b3635683a93aa94d55cab531aad6451d8b937193b169b32366c6cd686cd9b06d9b0ec1b6368d9b0d86cd8d6a366cd0e74356c90d69ad3a51b35a1b366a366c1cb626ab5356a31ad39539535a6b46d2bc50d9a6a9b36356a0e93aa940
  decide +kernel

theorem part_llrlrlllllrlrllrrlrl : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.r.r.l.r.l (by decide +kernel) part_llrlrlllllrlrllrrlrll part_llrlrlllllrlrllrrlrlr

theorem part_llrlrlllllrlrllrrlrrl : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6ce3670d68d69a6366c746b92d690d969ad28d99b26b46b2c6cd8d9a39699ac86d365a0
  decide +kernel

theorem part_llrlrlllllrlrllrrlrrr : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6ce70dce0dc7386cdc0e71cda1cdb07366c3ce06e370dc6e0e60e71cd86e39c1cce6399cc1cd8da6d60e71b4db0369b361b366c0e71b1ce39c1cd8dc0366d1b4db28736369b41b38e61b9c4da8e5ad26d0da9b46d9b1365e20d9b1ad355a86cd8d69ad03666cd1b06d368dca6cb4369b46d94dca0e66c73360da6d1b1b58d5d23661ad35a3956a359ad1b2b54e541ad93580f19cdc361e2e4e71b1a1b39c3738399cc6ce60e71b368736c1b366c36cd81ce39c371b836701b6369b439b4399a369b9c4d5a1cda1b366b4366c1ce3708d9b46d36ca1b36369b41b3636706d372c365e26d0da6d51ab5365d88366c6b4d56a86cd8d69ad03666e361b00
  decide +kernel

theorem part_llrlrlllllrlrllrrlrr : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.r.r.l.r.r (by decide +kernel) part_llrlrlllllrlrllrrlrrl part_llrlrlllllrlrllrrlrrr

theorem part_llrlrlllllrlrllrrlr : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.r.r.l.r (by decide +kernel) part_llrlrlllllrlrllrrlrl part_llrlrlllllrlrllrrlrr

theorem part_llrlrlllllrlrllrrl : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.r.r.l (by decide +kernel) part_llrlrlllllrlrllrrll part_llrlrlllllrlrllrrlr

theorem part_llrlrlllllrlrllrrrlll : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1b339c6c2eb544d5b3168d58e6d1cc73b0e706b646ad98d9a9a6cd8d60c7334dc6c6c3a3a6ad5911ab662e4e943669a9b36366859d529ab592a752a9b363668d9b1b360b556b4d4d135a66d35163669a9b3635a16754a3596cd3515a752a0
  decide +kernel

theorem part_llrlrlllllrlrllrrrllrl : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.r.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1ccd9ad46d68399cd68dad039c6cd96a366b50738d5b50366cd86cd9b078e1ccd358d9b1b34346cd6366cd0d8d6a91b363668d9b360e9c355ad344d56cd143b68ec1ec7606b6b46d6835b5a3b407366c3b60e6366c6cd86cd8d9b04e6cd87685b34d366c6b08d9b361cd9b07386cd358d9b1b3426cd639b3433aa40
  decide +kernel

theorem part_llrlrlllllrlrllrrrllrr : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.r.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x7370db839e1ce1ce39c0e71cda1ce6e07366c36d81b339c6c36731ad1b3636680dc73c1b8e781b4dc36371b86d381cda3639c6d30db1ccd86cd9b035b31ab3399a9aa039e1b64da1ce366d06cce71b06ccda66c36731ab51b363669a836ad641b4da36371b46d30d5b30d6c9ab33669a9aa183c6738e70e7381bc3c3b18e71cc739c1b36366c366cd806ce70e6e0f1b478dc1e363c6c0e786cda1b8e6d81b366c36b606cd39b46c399cc6ad4738e6399a01ce39b60e73839c6c738e7039b46c78e6d06cd8d9b34366cd81ab663669a6cd8d603c6e1b4da1cf0db1b6074cd3a6c6c1b3369b46c399cc6ad46ce63669a83a6ad5900
  decide +kernel

theorem part_llrlrlllllrlrllrrrllr : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.r.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.r.r.r.l.l.r (by decide +kernel) part_llrlrlllllrlrllrrrllrl part_llrlrlllllrlrllrrrllrr

theorem part_llrlrlllllrlrllrrrll : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.r.r.r.l.l (by decide +kernel) part_llrlrlllllrlrllrrrlll part_llrlrlllllrlrllrrrllr

theorem part_llrlrlllllrlrllrrrlr : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1cbb364e720de38d9b89b3640e71b63b06e39c367383b1c39e1ce1cf0e707381d8f0e7273439c7361ce39e074e363c6c730763b0ec7600f72741cbb364e6c81ec760e738770738738e70e71ce0d839c6d361b8e70d9ce0f1c738738e7039c78e00ee1d86cd371c278e39d0f1e1ce836673343b06e3599b38d60f43b4da1a86b358d36673345b3688e66cd8d9b0ba9078f0e71ce13c7873b073c39e06cd8d8d9b873818d9cd35c39a6ce06b4d5ccd07b1d83b80d66c6c9ce3639c73835b23b1c741cd5b30cd9b1b361ab646cce6880
  decide +kernel

theorem part_llrlrlllllrlrllrrrl : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.r.r.r.l (by decide +kernel) part_llrlrlllllrlrllrrrll part_llrlrlllllrlrllrrrlr

theorem part_llrlrlllllrlrllrrrrll : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x1ce39c39e0d99ce360d9b361ad9a1cd8db072ea60f1b4731cdb0e741ab661ab66366a69b3635830d99b8e19d2f189b2d98b439c6738e39c1b4d8d8dcc71d30736c39c3e1ce0e71b1cd8e60e669cd86cd8d9a366cd81d356b20738d358d99b1d0e71b1ce361d474d56d308369ad89b3646cd35366c6cd09b364da3aa46cd8d9a4da6cd88d56b493699b3511b36336c62e4d5b253596cd3151ce366c6b61b36139c6cd34d9a2366d26d46cd35366c6cd09cd9368ea90d99a5b26b2c6cd8e35b18b9356c940
  decide +kernel

theorem part_llrlrlllllrlrllrrrrlr : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1dc70d96ce6c360f1c73c39e0ec7381bc3c398e71cc739c1b36366c366cd8037178e70e707339b0d8e6c6b6686cdb01ce39b60e7360e71cc738e7039b46c78e6d06cd8d9b34366cd81ab663669a6cd8d600f38f06dce3c36c701e4e5b6360dc78738e70e7607368f0db1d0e9a731b363668d9b003cc7b1c1e4f4e074e366cd86d84e9c6cda36c2366d89b646cd8d9b0db1b3609cd936c8d699b3510793a39729cb9474e366b61b6139c6cda3b080
  decide +kernel

theorem part_llrlrlllllrlrllrrrrl : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.r.r.r.r.l (by decide +kernel) part_llrlrlllllrlrllrrrrll part_llrlrlllllrlrllrrrrlr

theorem part_llrlrlllllrlrllrrrrr : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x7ce0f6c7603e3874e371ce1ce11ec760e6e1dc1cc738e70e71ce0d03e706e5ca3e3c1b4e39c73873b040f3337186e39c3782e9b61ce1cdb0e70478e3669b3439e1ce1cf0e706d363636c6c73061b36366c366c39c6e1ce385b2f12366c6cd8738d8e71b0d6c8e71c07719cc3c573b0e70f1d82396cd3668738e70e73836c6c738763639c0c39b1b1b361ce398b97246cd8d9b0e71b8738d873337186b600
  decide +kernel

theorem part_llrlrlllllrlrllrrrr : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.r.r.r.r (by decide +kernel) part_llrlrlllllrlrllrrrrl part_llrlrlllllrlrllrrrrr

theorem part_llrlrlllllrlrllrrr : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.r.r.r (by decide +kernel) part_llrlrlllllrlrllrrrl part_llrlrlllllrlrllrrrr

theorem part_llrlrlllllrlrllrr : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.r.r (by decide +kernel) part_llrlrlllllrlrllrrl part_llrlrlllllrlrllrrr

theorem part_llrlrlllllrlrllr : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.r (by decide +kernel) part_llrlrlllllrlrllrl part_llrlrlllllrlrllrr

theorem part_llrlrlllllrlrll : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.l (by decide +kernel) part_llrlrlllllrlrlll part_llrlrlllllrlrllr

theorem part_llrlrlllllrlrlr : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1b6c6d835b36366c0d9ce2ec7846dce21b2d91b35b45d236763c2d6d10d99b303e386d9b1cd81b38d968d9ce2ec7846cd5ce21b33640d69ead983b3a0e7643d9c6ce07ad81ce0d5b3306b4ecd89ea4731dc71d0eccd9a23ad270741d96e24ead9886b4f666cc1ecd81ce1ecb43d9b039c1b5a4cd8dad26c73035a79c6b60f3639b0e83b2757243b366c1e6c6e1ad0764f2e48356cd03b8b93a1e65ce240
  decide +kernel

theorem part_llrlrlllllrlrl : start.l.l.r.l.r.l.l.l.l.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.r.l (by decide +kernel) part_llrlrlllllrlrll part_llrlrlllllrlrlr

theorem part_llrlrlllllrlrrll : start.l.l.r.l.r.l.l.l.l.l.r.l.r.r.l.l.ok := by
  apply Work.checked _ 0x7670d8d9c6cd86ac356c6b4d6360ece1b1ad360d6969a9a6b2d35a358356d647636718db21cd3566b4a1b3ac6366ac1ad50d9b1b361b8b92d91b3633999b8961b34e8d366c5b06cd8d9b0d56a366c66e2e4d68c35a6b46c6cd8cd81ab59a61b2d6935b25a366c5d26b528d74a8d6b26cb92d6c46cd8e8d69366c5ad21ad35a574a0e8369b46c6da3619acb589b4d3369b1b0b5a90f1e16d35a366c399b06ce35a66d30766c36366c66ad630d6b1b1b34cd839d31acd835a6b1ac6b4d6c366a0d5e1cd9b11ad68d9b1ad0d66cd886d3723569ad2d06ec3b361c369ab41ab59aa606ce33568d66c6369b1cc6d639c1d46cd4cda620
  decide +kernel

theorem part_llrlrlllllrlrrlrl : start.l.l.r.l.r.l.l.l.l.l.r.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1f1e4d86397a3a743d987663ac0d83e16ad8db360f1b606f51d93a8363671b58e5ac6b0da6ac373600
  decide +kernel

theorem part_llrlrlllllrlrrlrrl : start.l.l.r.l.r.l.l.l.l.l.r.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1f0b6c6d6c1e3a0de8f2741b1b535a6a35a36d03a72c78b71c3c5c9b8cd078b4dcd871a8e6cda1cd86b1b537326d9b10e6e710d9b35a1b360e66c41d36a3c5a78bb136c81b34d8d96c9ad1b2c36c6d0db1acd8d86d8db01e2e6c6e0e5b386da36399b0396ce1b6636366c1cb670da9b1b3603b1b38d86d36398d5a3a674c61b668e366c3671ad0d5a9b1b2cd6c535aa1b339969b06b61aad5883a72d9c1cb670e5b381cb58d9c6cd6836cd871b38d9b06ce359d00dad26b2e91b363a35a4d6c51b3a546d4d5ad2396b1ac6cd8e8d690d69aae500
  decide +kernel

theorem part_llrlrlllllrlrrlrrr : start.l.l.r.l.r.l.l.l.l.l.r.l.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1f1d384e5bd4764e8360ee5ca1f0798e5cca3ccd86d38e71ce1cf043b361ab51b638d9b0e6696b483ce1cb9c51e4d8d6cd86ad901bc9cb6c6c1cb670f380de8e9d03a6b66c1ce339c6c73836c6c6e633981d9c3b3839c6b936872d9b01b671ad0e71a6b46cd8e83671b361b38d686b3635b0d9b10799396cd83b3879c0d6c6ce359ad81b38d9c6cd83671acd6800
  decide +kernel

theorem part_llrlrlllllrlrrlrr : start.l.l.r.l.r.l.l.l.l.l.r.l.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.r.r.l.r.r (by decide +kernel) part_llrlrlllllrlrrlrrl part_llrlrlllllrlrrlrrr

theorem part_llrlrlllllrlrrlr : start.l.l.r.l.r.l.l.l.l.l.r.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.r.r.l.r (by decide +kernel) part_llrlrlllllrlrrlrl part_llrlrlllllrlrrlrr

theorem part_llrlrlllllrlrrl : start.l.l.r.l.r.l.l.l.l.l.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.l.l.l.l.l.r.l.r.r.l (by decide +kernel) part_llrlrlllllrlrrll part_llrlrlllllrlrrlr
