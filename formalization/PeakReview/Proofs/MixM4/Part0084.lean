module

public import PeakReview.Proofs.MixM4.Part0083

/-! Mixed root 4, leaves 1650180 through 1669709 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrrrllllllrlrrlllll : start.l.r.r.r.l.l.l.l.l.l.r.l.r.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1ab669b30da6cd86d870d9a6cd36686da38e0eb46cd8d9b0da1d9a35a6cd86c0d5b3636706cccd66c6c3666cd8da06cce4d9b1b360d69b361b5a1b6075a366c6cd86cd8d9b03b33646cd8d9b0d6a039b361ce1b8db06b3666cc3669b6681b4e38e66369b1c6ce306cd8d9b0db1d68366c6cd86cd6c0db33661ab669b3035ac9b4739b41ae4d8de06ad64da36c35b26d1e00d9b661b36361ce86d38ce58d69ad1b3886b3669b343669b34d9a0dd0d6c9b46e1b4d8e1acd5b0d6a356a6b501b36366c366c6c6d8d835672cd0e6cd86cd86e35b06cd36cd0d9b1b81b4e3396369b1c6ce300
  decide +kernel

theorem part_lrrrllllllrlrrllllr : start.l.r.r.r.l.l.l.l.l.l.r.l.r.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x73b0d9b360d9ae1ad43669b31cec1b34d9b0e70369c69cb1ad9368dc369c60d9b1b361acd68d99b3606d8d9b0d9b1acda06ccd9366c6cd8366c6e31d8d9b01cb935a371ce835a7473835a5b3671cc31ada46e3a6d072d6a4d68e6e00d6c6b46b6361ad8d68da6d06b586cd686ccd9b1b4365b30d66b86cd60d6c6b5a1b335a61b35b0d6cc0d66d38d90d69b8f13980d6c6b46ce31ce36371b06b961ae35b4359b2c35a9b46e0d9b1b361cec1cd9b0e703966d38da41b4d8d369b1b3838d9ac6d872e61ad635a35b1b41b41ad8d99b8d8d835b1b3580
  decide +kernel

theorem part_lrrrllllllrlrrllll : start.l.r.r.r.l.l.l.l.l.l.r.l.r.r.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.r.r.l.l.l.l (by decide +kernel) part_lrrrllllllrlrrlllll part_lrrrllllllrlrrllllr

theorem part_lrrrllllllrlrrlllr : start.l.r.r.r.l.l.l.l.l.l.r.l.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x733acdb0769b41ceb06d99b30d67366c0dc0ea6da19ba31d9b31b583cd8d83d87703ae4d9ad06d9ac6b60758dacd00e750
  decide +kernel

theorem part_lrrrllllllrlrrlll : start.l.r.r.r.l.l.l.l.l.l.r.l.r.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.r.r.l.l.l (by decide +kernel) part_lrrrllllllrlrrllll part_lrrrllllllrlrrlllr

theorem part_lrrrllllllrlrrllr : start.l.r.r.r.l.l.l.l.l.l.r.l.r.r.l.l.r.ok := by
  apply Work.checked _ 0x1ba2d3b361d9b06c76c3b60dc0dc673b0c7671a6d8d9b03b36364ec6d8039d60d9b1b38c6cd8d9b06b395a1ce35b0dc6b4359ac6e1b6637036666a6d38cd9981cb34e66728d9369c71b331b8d8d9c61ad381b3634d9b1b3838d9b1ccc6cd8d9b06d0e59cb19b38cd9c6ce0c39d1ce81b6c366c36395a9b3639436cd86cdac1b86d38cd998da6b46cda0366c6cd86cd8d9b06b3561b36366c35b61b360e666a6ce33940d9b1b361ce1b3586b6366c370e56a6ce2e506cd8cd9b1ce0d6c366c6cd86cd8d9b06cd600
  decide +kernel

theorem part_lrrrllllllrlrrll : start.l.r.r.r.l.l.l.l.l.l.r.l.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.r.r.l.l (by decide +kernel) part_lrrrllllllrlrrlll part_lrrrllllllrlrrllr

theorem part_lrrrllllllrlrrlrll : start.l.r.r.r.l.l.l.l.l.l.r.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1ce339c6366c6cd8366c6cd86cd8d9b03ad1b666cc0d969b39c36d86b61b81cec33718d9b1ce3a7601d3ad03ad1b36366c366c6cd81b59ac35b1b361b66c06cd366c366c6cd8366c6cd87381ce363b1c730dc66cd86e3366c0e6c6c7363986ccd9b0e719b36039e19cec31b36366c1b36366c366c6cd80366c6cd86cd9b06cd8d9b0d9b06b3666cc35a6ccd981b363a761b0d9b1ccd8366c6ce706cd8d9b036ccd986b366738c07668d6c6cd86d0db361b4d83b3668db0736c6c0eb391b36366c35b3606d66cc366c6cd86d06cd8d9b8369b360d9b1b361acd6c00
  decide +kernel

theorem part_lrrrllllllrlrrlrlrl : start.l.r.r.r.l.l.l.l.l.l.r.l.r.r.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1b8ccd669cd9b06ccd8e7074eb41ad9b1b30d66cd8d9b039c0d9b1b85c6e362c6b66cc369b61b6835a6d86e3606ccda6b60d36c366c6e170eb346b6366c35b1b3606b59ac369b61b6806e38b3958dad1b19c6e38b0e6d1b85b61b8e2e1b36366c366cd83939b8369ad86d866e00
  decide +kernel

theorem part_lrrrllllllrlrrlrlrr : start.l.r.r.r.l.l.l.l.l.l.r.l.r.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1b6ccd986ad9a6cc1e1d4eccd0c3599b36366c1b635b0db606b36366d8336c1b36366c3666b61b2d9b0366c6cd86ccda3666b601d99c8d9b1b361ad8d9b035b3636706d8d6c39b60367636c1b636c39d073639c39c7381b36367636c0d99ad8734e7006d8d9b0e6d0ce6e0e6d1b16e0d9b1ce31ad366c1ad8d9b0db06d366c36c39370366c6ce706d8d9b072738da6d06b6366c39b43367381ce339366c7339d80d9b1b361b8dad0366c738c6cd8d9b06cd8d9b0d9b800
  decide +kernel

theorem part_lrrrllllllrlrrlrlr : start.l.r.r.r.l.l.l.l.l.l.r.l.r.r.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.r.r.l.r.l.r (by decide +kernel) part_lrrrllllllrlrrlrlrl part_lrrrllllllrlrrlrlrr

theorem part_lrrrllllllrlrrlrl : start.l.r.r.r.l.l.l.l.l.l.r.l.r.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.r.r.l.r.l (by decide +kernel) part_lrrrllllllrlrrlrll part_lrrrllllllrlrrlrlr

theorem part_lrrrllllllrlrrlrr : start.l.r.r.r.l.l.l.l.l.l.r.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x6db346b619d3ad0c366c6cda1b361b636c31d8d9ad1b60db61b63606cd3669b360d6b61b0d66c6d366c1ac3a9b36366c369b3606d9a366cd86da01b638b39536c6c66ce30da6cd86d866c6da362c6b358d9b360da6c366b1b61ac037169e70f30e760f8761b81b38b395366c731ce30d9ac6cda1c6d8d8b1b66c366b46c35b61b380d5a72ad46e38b39536c6c673280ed8d8739c1b366c366cd606cd3668d9b1b360d9b1b361ce0db361b359ac076366b46c36c6ce0f3873983b46b6366c36cd81b66c366b46c1db1b0e6ce01d9c39a3a70db6361ce706d359ac36c6d603c7619acd9b1b381d8da6c36c68ed8d8739c00
  decide +kernel

theorem part_lrrrllllllrlrrlr : start.l.r.r.r.l.l.l.l.l.l.r.l.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.r.r.l.r (by decide +kernel) part_lrrrllllllrlrrlrl part_lrrrllllllrlrrlrr

theorem part_lrrrllllllrlrrl : start.l.r.r.r.l.l.l.l.l.l.r.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.r.r.l (by decide +kernel) part_lrrrllllllrlrrll part_lrrrllllllrlrrlr

theorem part_lrrrllllllrlrrrllll : start.l.r.r.r.l.l.l.l.l.l.r.l.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x6b59b36366c1acd939b36073a86d99ce30d5b36366c0e0d99ce31b36366c1b36366c3706cd8d9b0d66cd8359b361b0759a35a6cd86cd9b036cd986cd9b0d6b01b8b9366c7339d0366c6b4d61b6359ac0e7619ce8c6cd8d9b06cd8d69b0d9ada0399b1d38d86ccd9b0dc66cd81b3639c6c3666cd86e3366c01b366c36c2dcda0db1c5bc0d9b361b3586d6361b58e2e0d9b1b361acd9b074c7368d9b1b3606cd8d9b0d9b360e4db1ad8d9b01b36366c366c6cd8366c6cd86d8366c6cdc1b36366c1b66c3600
  decide +kernel

theorem part_lrrrllllllrlrrrlllr : start.l.r.r.r.l.l.l.l.l.l.r.l.r.r.r.l.l.l.r.ok := by
  apply Work.checked _ 0x1eccd91b669b30673b8ce430d5b36366c1b36366c366c6cd81b3364d9b1b39c0d9b1b361b66c06cd8d9b0d6c72d9b0366c6cd86ad8d96cd01bb1d871ce8c35a6c6cd8e9d06b358d9b1b360356cdc3b46d86c1acd8d9a6b4366c6cd8d680e71b636c1d38ecd86db301cd8e70d9b1d3a073363a71b6366c0d96cd86cd8e9c01b36366c366cd839366b4d9b0359b361b61a7369ad80d99b31b34d9b06cd366c3706cd366c366cd8366cd86c0d9b1ce1b361b35b0d9b0dc1b36399b0d9b1b360db1c366b61b36366c06e334d9b0d9b1ac6cd836673b0c6cd8d9b06cd8d66c39b6800
  decide +kernel

theorem part_lrrrllllllrlrrrlll : start.l.r.r.r.l.l.l.l.l.l.r.l.r.r.r.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.r.r.r.l.l.l (by decide +kernel) part_lrrrllllllrlrrrllll part_lrrrllllllrlrrrlllr

theorem part_lrrrllllllrlrrrllrll : start.l.r.r.r.l.l.l.l.l.l.r.l.r.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1b3636730d9b1b360d98e9b46d6c0d9b1b361b366c1a6e360d9b1b39c1b36366c1b366c36c36d81b36366c366c6cd836d1c6e0366c74e1d38ee1d81ad3668d59ac73360736b0d8da6d86d8d9b01ace63669d8e0d9b1acd6836635b1ad86d9b01b363a768639c731e63b0e70366c6b61cad4da399ce06d8d6c366c6cd80e66c738dc1b3639b1ce06b6395a6ad0e6d836c6d35b0035a6cd86d8669b35a362c6cd8d9b0d9b360e4e746c369b361b61a7381b3639c6cd8366c7335c0e4e9ad86d0d9b1ccd61b366c19a35a6c6cd3a6c1b3635b1ad0736c386b6366c361b3635a6cc366c6cd8371c3a6b61b00
  decide +kernel

theorem part_lrrrllllllrlrrrllrlr : start.l.r.r.r.l.l.l.l.l.l.r.l.r.r.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x7667236ccd9833a76668639b36366c366c6cd81d4d9b1b361ad366c0759b35b03ad36c07366c6ce1b36366c0ea6cd8d9b8366c6cd80db38e7186ad9b1b3600
  decide +kernel

theorem part_lrrrllllllrlrrrllrl : start.l.r.r.r.l.l.l.l.l.l.r.l.r.r.r.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.r.r.r.l.l.r.l (by decide +kernel) part_lrrrllllllrlrrrllrll part_lrrrllllllrlrrrllrlr

theorem part_lrrrllllllrlrrrllrrll : start.l.r.r.r.l.l.l.l.l.l.r.l.r.r.r.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1b363669ad0d9b1b360d98e9ad86c366c6cd86cd9b07268da6c6ccd86cd8d69b41b58e36c781b36369b0d9b1b360e98e9ad86c0d66c6cd61ab3670734e687331b3636361b38d68d66c6ccd60d9ac738d683670d6c6cd86b906cd8e70db1d0d9b1ac366c6b46c6b63639b0366c7386ce63b1d06cd35a359b1b3606cd8d9b0db0da6b61d366c00
  decide +kernel

theorem part_lrrrllllllrlrrrllrrlr : start.l.r.r.r.l.l.l.l.l.l.r.l.r.r.r.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x738e63b1d1ce0d69b1b34e6c0db1ad87386cda36c6cd80d9b1cd8e706b368d69b307368d8e71cdb00e7619b8c6cd8e71b06cd8d8d9a6b4366d1b36366c06cd8ec6d870d9b1ccd8359b1b3635a1ad8d66b600ec761d8db06b6366c39d60738e63cc79836cc738758ece01ace5728d5a6ce2d990d9b5a0d9cc6ce706cd8d9b01e63a3c70ec746db0d6c0d66b1b361e38d9c3b6361b6700dad1b395a87386b635cc366c6cd8072b9c73b06d8d6c3703959ab1cace561ad98e8b8db1c5c366d871b38b81b36366c356a6ad46cd80e7619b89d38e63b1d87636c06b3636730dc7171ccb86ce2ce9960d9b1b361acd6366c00
  decide +kernel

theorem part_lrrrllllllrlrrrllrrl : start.l.r.r.r.l.l.l.l.l.l.r.l.r.r.r.l.l.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.r.r.r.l.l.r.r.l (by decide +kernel) part_lrrrllllllrlrrrllrrll part_lrrrllllllrlrrrllrrlr

theorem part_lrrrllllllrlrrrllrrr : start.l.r.r.r.l.l.l.l.l.l.r.l.r.r.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x6ea2cece39c6366c6cd81cd9b1b361ad366c07666c8db3636606e2b9c6c3667389ce398e71ce039e71680
  decide +kernel

theorem part_lrrrllllllrlrrrllrr : start.l.r.r.r.l.l.l.l.l.l.r.l.r.r.r.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.r.r.r.l.l.r.r (by decide +kernel) part_lrrrllllllrlrrrllrrl part_lrrrllllllrlrrrllrrr

theorem part_lrrrllllllrlrrrllr : start.l.r.r.r.l.l.l.l.l.l.r.l.r.r.r.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.r.r.r.l.l.r (by decide +kernel) part_lrrrllllllrlrrrllrl part_lrrrllllllrlrrrllrr

theorem part_lrrrllllllrlrrrll : start.l.r.r.r.l.l.l.l.l.l.r.l.r.r.r.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.r.r.r.l.l (by decide +kernel) part_lrrrllllllrlrrrlll part_lrrrllllllrlrrrllr

theorem part_lrrrllllllrlrrrlrl : start.l.r.r.r.l.l.l.l.l.l.r.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x7ad1b66c19d3ad08d9a6cd986cd9a361b358d6b0db1b0736c6d83b1b6381ad99b30d9b1b361b66c0d69b36366c1b36366c360e9ad366c366cd81d68d9b361b601ad636c336c6c636c6d1b386ce398366c6cd86cd366c1ac6cd366c359b360d86b358d9b360d9b361b0d9b31b36686cd8035d8e8dc36b361b6b061ad636c366c36c6c63b1b386e3983666cc6b4d9b06d9b0d86b366366b60d9b076366cd86b583ad1ad636c03959aa738ce661b35a362e36c71635ac6d86cd86d8da300
  decide +kernel

theorem part_lrrrllllllrlrrrlrrl : start.l.r.r.r.l.l.l.l.l.l.r.l.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1d9a36d8339d618ecd6366c1cdb1b076c3b81d9b31b35839b3636c0dacd1b6cc0366c6cd86d1a6d3631b34d9b0d69b360e58d9b361b35a1a1b36366c35b360dc66366c6cd86b4728d9b1b361b36366c1b68e3c1b36366c366c6cd8371981b32e53671728d6c366cd86d85b3626cd9b0db0b66b46c46cd680
  decide +kernel

theorem part_lrrrllllllrlrrrlrrr : start.l.r.r.r.l.l.l.l.l.l.r.l.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6e8b3ad36c1db1b075a36d81ace6cd83666a73839d60366c6cd86cd8d9b06e331b36366c35b360e586ccd98d9b1b360db1c70d9b1b361b36366c1b3306cd8d9b0d9b1b360da6b61b86ce740d9b1b361b36366c1cda38e703666c9b36366c1b34cd9b1c359acd81b34d98d9b1b360d9b361b61b601b8e38d36d1b16366c6cd86d1a9ad8d9b0d8d0d99b361b36707331b36366c366cd834d1b36366c366c6cd836c71a366c6cd86b661b3300
  decide +kernel

theorem part_lrrrllllllrlrrrlrr : start.l.r.r.r.l.l.l.l.l.l.r.l.r.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.r.r.r.l.r.r (by decide +kernel) part_lrrrllllllrlrrrlrrl part_lrrrllllllrlrrrlrrr

theorem part_lrrrllllllrlrrrlr : start.l.r.r.r.l.l.l.l.l.l.r.l.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.r.r.r.l.r (by decide +kernel) part_lrrrllllllrlrrrlrl part_lrrrllllllrlrrrlrr

theorem part_lrrrllllllrlrrrl : start.l.r.r.r.l.l.l.l.l.l.r.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.r.r.r.l (by decide +kernel) part_lrrrllllllrlrrrll part_lrrrllllllrlrrrlr

theorem part_lrrrllllllrlrrrrll : start.l.r.r.r.l.l.l.l.l.l.r.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x765a3738cdc60ce765a18d9ce1b6366c370733639c6c1b3636763b0399b1ce3606ad9b1d8ec360d969b36366c06d99a36d98363ac796870f31d1ce1d9c3ce0db3635b06b360366c6b4d873a1b666cc35b660dc1e638e70ed8e1e7078e80dd3b0ce7186aec6d86c758eb43600d5b363b1d861b334d9b86cdc073a1e7466e30d5b68db0d8e9d61831b36366c365ac736360d9b1b361b3358d96cd80d99b31b36367381b339c6366c6cd80e71d8db06b4d8d99b31b0e9d681cd8e70e6c74e81ce363b1d1b6c35b0366c7386ce63a701b2d367386d8d6c37039c66cc6cd8d9cf000
  decide +kernel

theorem part_lrrrllllllrlrrrrlrl : start.l.r.r.r.l.l.l.l.l.l.r.l.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x76668d9b1b361b36366c0d6cd8d986cd8d9b0d6c6cd80d9cec1b635b0e70738d8e71ce07336367636c0e6c6c73639c0366c6ce9d81b398e6c39b1ce06cd8d9b0d99ad86cd8e701d3b0d8d98e71ad8d66c1ce3b386db00db1ad873a1d3b0d873639c39c7380365a6cd8d9b81b6368d6b46e60e746d35b01b3366366c6cd839b586e1cdc079c66c8d69b46b4e61accd69ad036cd8e7186b358d69ad0e66ce01ab9c73b07636c370366acd46acd66a1cd6c366ba700d99a73398e674ec07368d9b60db61cdb00f3a3391ace68d9c7670ec0d66b46b358d9b01bb1b61b1cec30d9b1b3661b35a39c6b400
  decide +kernel

theorem part_lrrrllllllrlrrrrlrrl : start.l.r.r.r.l.l.l.l.l.l.r.l.r.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6ae66e1d8db0e0d666ad46acd63c66ac1b635b0db1cce700e719c9ccd8e71cec06cd68d66acd50e6d1b366c03b2d1ad363669ce0d66c6b4d681e7619b8c366c6b361b3635a6b00db635b0dc39d1873359b0e66cd60e71acd61ce3571ac072b9c798db41d8db0e740d9ce1b367073678e0e71ace01d9b0db383b8760ecd87986ccdb360d99a6c0e9c758e1cd874e3ac70ed9b0d86d9b00d9cc79c3cc1d9b0db0ecda1d9c0758db438d9b0eb1c6d99a386e39c00
  decide +kernel

theorem part_lrrrllllllrlrrrrlrrr : start.l.r.r.r.l.l.l.l.l.l.r.l.r.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6ce636758ec0d9d31d8e1cd8e7036731b361ce8cd9b0d9cc736039d866cc738db61b60d66c6d361d8dad01b635b0dc3a761c39c6c738db1b3600ec6d86e1b8e1ce39c399adb0d9b01b3a760e9b61b839b1ce1cce701ab6b361adb073a1d3ac360d99a6cd8d9b0db386d99b036cd1adb074ec00
  decide +kernel

theorem part_lrrrllllllrlrrrrlrr : start.l.r.r.r.l.l.l.l.l.l.r.l.r.r.r.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.r.r.r.r.l.r.r (by decide +kernel) part_lrrrllllllrlrrrrlrrl part_lrrrllllllrlrrrrlrrr

theorem part_lrrrllllllrlrrrrlr : start.l.r.r.r.l.l.l.l.l.l.r.l.r.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.r.r.r.r.l.r (by decide +kernel) part_lrrrllllllrlrrrrlrl part_lrrrllllllrlrrrrlrr

theorem part_lrrrllllllrlrrrrl : start.l.r.r.r.l.l.l.l.l.l.r.l.r.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.r.r.r.r.l (by decide +kernel) part_lrrrllllllrlrrrrll part_lrrrllllllrlrrrrlr

theorem part_lrrrllllllrlrrrrrl : start.l.r.r.r.l.l.l.l.l.l.r.l.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6b3666cc3669b34d9a0e760db8cdc61acd9b1ce307839b3668db0758db1b606cd8d99b34366b1b34d9b01b36366c35a6cd8366c6cd86b4d6c0d69b36366c1acd98d9b1b3600d99b31b36366c1b336636cd81d8db41b339366c6cd83666cc6cd8d9b03a75a074d9b361ad60ec6d636c0f387983a9b34d9b0d9b3607668d9b361b35a06ccd98d9b1b360d99b31b66c00
  decide +kernel

theorem part_lrrrllllllrlrrrrrrl : start.l.r.r.r.l.l.l.l.l.l.r.l.r.r.r.r.r.r.l.ok := by
  apply Work.checked _ 0x6d66b0d9b1b361ae435b33661ad36839b36366c369b36076366cd873680eccd91b36366c366c6cd81ab669b30d9b1b361ad81cd9b1b361b36366c0eb1b36366c35a6cd8035a6cd36686cd8dc1cec1ad3638da718d9b31ad46d36306b366c6cd83666b1b36366c0e758396b49ad1b61ad9368d86cd8d9c6b0d5b2c356d361ad600
  decide +kernel

theorem part_lrrrllllllrlrrrrrrr : start.l.r.r.r.l.l.l.l.l.l.r.l.r.r.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1d99c8d9b1b361b36366c0db34d986cd8d9b0d6c6cd80d9b1b361acd9b06cd8d9b0d69ad80ee2d1b36366c366c6cd81b9c71ce30d9b1b361b36366c06cd8ec6d86c366c6cd8366c6ce706cd8e66c0359b36366c1acd4d9b1b36073a86ad96366b0d69b1c366cd1ad46b58d681cad9b1b360d9b1c6ad359a1b4e35b1b40d99b26cd8d9b06d38db1b0e674e03b2d1b36369b0d9b1acd606d99b30d9b1ad361b36366c00
  decide +kernel

theorem part_lrrrllllllrlrrrrrr : start.l.r.r.r.l.l.l.l.l.l.r.l.r.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.r.r.r.r.r.r (by decide +kernel) part_lrrrllllllrlrrrrrrl part_lrrrllllllrlrrrrrrr

theorem part_lrrrllllllrlrrrrr : start.l.r.r.r.l.l.l.l.l.l.r.l.r.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.r.r.r.r.r (by decide +kernel) part_lrrrllllllrlrrrrrl part_lrrrllllllrlrrrrrr

theorem part_lrrrllllllrlrrrr : start.l.r.r.r.l.l.l.l.l.l.r.l.r.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.r.r.r.r (by decide +kernel) part_lrrrllllllrlrrrrl part_lrrrllllllrlrrrrr

theorem part_lrrrllllllrlrrr : start.l.r.r.r.l.l.l.l.l.l.r.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.r.r.r (by decide +kernel) part_lrrrllllllrlrrrl part_lrrrllllllrlrrrr

theorem part_lrrrllllllrlrr : start.l.r.r.r.l.l.l.l.l.l.r.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.r.r (by decide +kernel) part_lrrrllllllrlrrl part_lrrrllllllrlrrr

theorem part_lrrrllllllrlr : start.l.r.r.r.l.l.l.l.l.l.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l.r (by decide +kernel) part_lrrrllllllrlrl part_lrrrllllllrlrr

theorem part_lrrrllllllrl : start.l.r.r.r.l.l.l.l.l.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.l (by decide +kernel) part_lrrrllllllrll part_lrrrllllllrlr

theorem part_lrrrllllllrrl : start.l.r.r.r.l.l.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6ba7716198be746c6e30db638e70e71b03750e9dc6618756cd8e70e71ce06ccd366c738738e701dc668f38d8e66079c6c6cc3ce39c39c6c0dd40746ebb1450
  decide +kernel

theorem part_lrrrllllllrrrll : start.l.r.r.r.l.l.l.l.l.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x79d69d09b0
  decide +kernel

theorem part_lrrrllllllrrrlrll : start.l.r.r.r.l.l.l.l.l.l.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x766336cd8743748d9b1b38734e61b38d9b1ccd81b366c3666c39c6c6cd9b01b8e366c6cd836cd8d839c6e1b366c1cb66c6cd803d69b0cd6cd8d6c1c3976620d66cd87661acd9b0d6cd81d9c335b361d074da6c3b398d9cc0eb1b3875b1ad80e71ce1b361b36366c6cd81b3635b0d9b1b366c01e4b671b36366c1d86cd8d9b360db36075b1b0ce5b38d9c1d00
  decide +kernel

theorem part_lrrrllllllrrrlrlr : start.l.r.r.r.l.l.l.l.l.l.r.r.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1b363673835b360d9b1b61acd9b0365ce3987646cd366c36cd80eb1ad8db0766ce1ad81b58da6c3ae63681b363666cd0d9b1b361b3983b31b4da1e67386b98037499ad8d9b360ec366c6cd86d835b3635b071b36366c6cd83b00d9b1b1ad366c1ccf381b34d9b0d6cd83669b1b366c074b66c6cd8db036c66db1c0ecc6d361d9cc6b60758d9c3ad8da01b6336c70e9768c366c6c73686d8d8e6c1b36366c36b60d9b1b61b35a00
  decide +kernel

theorem part_lrrrllllllrrrlrl : start.l.r.r.r.l.l.l.l.l.l.r.r.r.l.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.r.r.l.r.l (by decide +kernel) part_lrrrllllllrrrlrll part_lrrrllllllrrrlrlr

theorem part_lrrrllllllrrrlrr : start.l.r.r.r.l.l.l.l.l.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1e97631c335b638dac760e9763070de28
  decide +kernel

theorem part_lrrrllllllrrrlr : start.l.r.r.r.l.l.l.l.l.l.r.r.r.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.r.r.l.r (by decide +kernel) part_lrrrllllllrrrlrl part_lrrrllllllrrrlrr

theorem part_lrrrllllllrrrl : start.l.r.r.r.l.l.l.l.l.l.r.r.r.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.r.r.l (by decide +kernel) part_lrrrllllllrrrll part_lrrrllllllrrrlr

theorem part_lrrrllllllrrrr : start.l.r.r.r.l.l.l.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1d2e97670c71ccd8d9b0d9cc366cd8e6730366cd86ce706b4da366c0d99b36399ce075cc6d06cd8d8e66c35cce9c3673007b1766c31ba41ae71b83a3666ce70766c0ec99d9b0e0d9b1ace686cd8d9b0d9b06cd8d66b0d9b1b3606cd8d9b0e6730da71b39c6c0d9b1b4da1b36368d9b00d6b66b60e3666cd8760ed3619ad9b1ae60e01bb36361d1ad9cc6cd83b4c1cbb260e8f25b3366cd836cd8da0d9c6c6cd872e66c6cd80ecd8d8746b66c6cd83b4c07a5da70c700ec8
  decide +kernel

theorem part_lrrrllllllrrr : start.l.r.r.r.l.l.l.l.l.l.r.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.r.r (by decide +kernel) part_lrrrllllllrrrl part_lrrrllllllrrrr

theorem part_lrrrllllllrr : start.l.r.r.r.l.l.l.l.l.l.r.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r.r (by decide +kernel) part_lrrrllllllrrl part_lrrrllllllrrr

theorem part_lrrrllllllr : start.l.r.r.r.l.l.l.l.l.l.r.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l.r (by decide +kernel) part_lrrrllllllrl part_lrrrllllllrr

theorem part_lrrrllllll : start.l.r.r.r.l.l.l.l.l.l.ok :=
  Work.join start.l.r.r.r.l.l.l.l.l.l (by decide +kernel) part_lrrrlllllll part_lrrrllllllr

theorem part_lrrrlllllrlllll : start.l.r.r.r.l.l.l.l.l.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrrrlllllrllllrl : start.l.r.r.r.l.l.l.l.l.r.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1ab362b4e536656a6a2b53656b1b515aa2
  decide +kernel

theorem part_lrrrlllllrllllrrl : start.l.r.r.r.l.l.l.l.l.r.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x6ad4ad94acd9595a8
  decide +kernel

theorem part_lrrrlllllrllllrrrl : start.l.r.r.r.l.l.l.l.l.r.l.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b3636359b0d9b1b361b36366c0d5ac6cd99b20d9b1b1b3586b50dc669ac6d333661b3636361b2b5435a6b1ad1acd0
  decide +kernel
